import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s24588 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351037239301) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 963882478497087564) (lf 15637815465) (lf 15637815465)) (node (lf 44535523106831) (lf 972878684514353172) (lf 44535523106831) (lf 44535523106831)) (lf 1693419988264583272)) (node (node (lf 1812045835) (lf 981897974504865820) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026295952) (lf 1080983765390327898) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134423) (lf 1153011675298037792) (lf 14430134423) (lf 14430134423)) (lf 3309861)) (node (node (lf 12013756563) (lf 981880382318870574) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 124809066610724) (lf 34638576115755) (lf 34638576115755)) (node (lf 135805324288199) (lf 891816092124102704) (lf 135805324288199) (lf 135805324288199)) (lf 3473761)) (node (node (lf 1269911) (lf 1080962874669400116) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 1153011673955860492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114718383) (lf 8926265372))) (node (node (node (lf 1204363) (lf 810743593928343580) (lf 1204363) (lf 1204363)) (node (lf 12685025451) (lf 8043744299713359953998) (lf 12685025451) (lf 12685025451)) (node (lf 53331750412361) (lf 1153035863748902932) (lf 53331750412361) (lf 53331750412361)) (lf 2089087)) (node (node (lf 9887797105876965343236) (lf 117654187327516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363446580124630417428) (lf 1022407284762116108) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14832853195) (lf 882808891795603488) (lf 14832853195) (lf 14832853195)) (lf 3359035)) (node (node (lf 1252013892092182534) (lf 7527109350565335220276) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1548475) (lf 140752723509296) (lf 1548475) (lf 1548475)) (node (lf 132506789404901) (lf 1153049059767681072) (lf 132506789404901) (lf 132506789404901)) (lf 3375473)) (node (node (lf 10805772432) (lf 8855364999165921312826) (lf 10805772432) (lf 10805772432)) (node (lf 7047028805) (lf 1044953870201847820) (lf 7047028805) (lf 7047028805)) (lf 141303419117745) (lf 95666437783598))) (node (node (node (lf 122887) (lf 98961684070428) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 1026940568519524436) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823225868432) (lf 990893083158052886) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3178761)) (node (node (lf 1187857) (lf 139646433230876) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 1022407285298987028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2089175) (lf 1153030366995988512) (lf 2089175) (lf 2089175)) (lf 3260743)) (node (node (lf 3825475609) (lf 8043708256622689763380) (lf 3825475609) (lf 3825475609)) (node (lf 17114325167) (lf 124809335259198) (lf 17114325167) (lf 17114325167)) (node (lf 909355) (lf 120959031279678) (lf 909355) (lf 909355)) (lf 3449251)) (node (node (lf 15369412773) (lf 981886979791339578) (lf 15369412773) (lf 15369412773)) (node (lf 6107521035) (lf 1153009475066789902) (lf 6107521035) (lf 6107521035)) (lf 2007267) (lf 1035926879268028468))) (node (node (node (lf 1253511) (lf 1035930175722176540) (lf 1253511) (lf 1253511)) (node (lf 8781442908838841073806) (lf 8855419057754612645974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1531287650685304852) (lf 855787293628678170) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3227925)) (node (node (lf 11879456909) (lf 8855247898978539700270) (lf 11879456909) (lf 11879456909)) (node (lf 855785096216887446) (lf 1022418280818081818) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 107598678076773038304280644) (lf 140751985213476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539285)) (node (node (lf 12550627475) (lf 8486484157588052852788) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 127558584336488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584211047) (lf 972891881875308612) (lf 7584211047) (lf 7584211047)) (lf 95660598853639)) (node (node (lf 3825541159) (lf 927853679062138956) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 846761402273316884) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7852433461) (lf 125353251864660)))) (node (node (node (node (lf 155659) (lf 8053850117) (lf 155659) (lf 155659)) (node (lf 3959775267) (lf 1026932871938179148) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 855787293226024980) (lf 114912858300559) (lf 114912858300559)) (lf 1693419988130267192)) (node (node (lf 10403029131) (lf 1080977167783411740) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 125352379449440) (lf 12550840499) (lf 12550840499)) (node (lf 119311374549144) (lf 990883188224344096) (lf 119311374549144) (lf 119311374549144)) (lf 3309863)) (node (node (lf 46732801122323) (lf 8043744282121173909550) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957909018) (lf 1022418281623388198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394310) (lf 1044938479454978096) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 1564823) (lf 918836584202731578) (lf 1564823) (lf 1564823)) (node (lf 127008023044291) (lf 846777894411108364) (lf 127008023044291) (lf 127008023044291)) (lf 62129722695729) (lf 126452897726492))) (node (node (node (lf 1597587) (lf 95663149137948) (lf 1597587) (lf 1597587)) (node (lf 12684976269) (lf 981897976518230094) (lf 12684976269) (lf 12684976269)) (node (lf 101553901283135817486237712) (lf 140752253517844) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1720444884832075838)) (node (node (lf 918813498284261508) (lf 117655797940252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11363716797751741415444) (lf 124809066414092) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14698504347) (lf 120958896832544) (lf 14698504347) (lf 14698504347)) (lf 3506491)) (node (node (lf 10268893331) (lf 837768493180338228) (lf 10268893331) (lf 10268893331)) (node (lf 8523341883) (lf 124809066774584) (lf 8523341883) (lf 8523341883)) (node (lf 1080992019110461608) (lf 140750106329144) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3482023)) (node (node (lf 11476983971) (lf 981886979388637242) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 7231790287708884205582) (lf 14564270279) (lf 14564270279)) (lf 1153054011731607728) (lf 981880385338818606))) (node (node (node (lf 1171591) (lf 1026919677798285340) (lf 1171591) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 1144034160575987796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 1153035863883120662) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 5435957263) (lf 1144039658134208540) (lf 5435957263) (lf 5435957263)) (node (lf 12416606375) (lf 1022424877485293588) (lf 12416606375) (lf 12416606375)) (node (lf 23623114784) (lf 120960775880736) (lf 23623114784) (lf 23623114784)) (lf 3457357)) (node (node (lf 14563877015) (lf 9371873829932193398836) (lf 14563877015) (lf 14563877015)) (node (lf 3825606689) (lf 1044959921273897028) (lf 3825606689) (lf 3825606689)) (node (lf 109412288176133264657432618) (lf 120959433932868) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3187075)) (node (node (lf 56628003266595) (lf 981886981401952314) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980235) (lf 7674638246268285353998) (lf 13758980235) (lf 13758980235)) (lf 2023635) (lf 102263507550266))) (node (node (node (lf 1253509) (lf 927853678659469340) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 117655798022230) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 990899680496353306) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 14027202705) (lf 7896044228741662457902) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974287171734) (lf 1044959918455324698) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 134705812644005) (lf 990893084231794726) (lf 134705812644005) (lf 134705812644005)) (lf 3473751)) (node (node (lf 14698373275) (lf 1026919677798645812) (lf 14698373275) (lf 14698373275)) (node (lf 112713432342723) (lf 5903624713299868942348) (lf 112713432342723) (lf 112713432342723)) (node (lf 8523735143) (lf 1153035867104346182) (lf 8523735143) (lf 8523735143)) (lf 98965106622492)) (node (node (lf 7046766629) (lf 9371873843126332932172) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 6789122476433113088020) (lf 121509793849541) (lf 121509793849541)) (lf 2023543) (lf 139646903238740)))) (node (node (node (node (lf 548883) (lf 139646903238752) (lf 548883) (lf 548883)) (node (lf 1532075) (lf 1035940072535146572) (lf 1532075) (lf 1532075)) (node (lf 13893198023) (lf 1044938477575929876) (lf 13893198023) (lf 13893198023)) (lf 17248985309)) (node (node (lf 11476787339) (lf 119852807913500) (lf 11476787339) (lf 11476787339)) (node (lf 1466531) (lf 1144040757645852768) (lf 1466531) (lf 1466531)) (node (lf 14564262040) (lf 972874287273082912) (lf 14564262040) (lf 14564262040)) (lf 3211569)) (node (node (lf 83418980732527781374738436) (lf 8855419035764380090414) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648923) (lf 124809066627110) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129454243941) (lf 1153025970023153712) (lf 62129454243941) (lf 62129454243941)) (lf 3359079)) (node (node (lf 2214830105) (lf 8855355991966666555450) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 118759873413132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13577312605488510795824) (lf 9060679708))) (node (node (node (lf 106501) (lf 1026916379263352860) (lf 106501) (lf 106501)) (node (lf 12684927117) (lf 1144027563506270286) (lf 12684927117) (lf 12684927117)) (node (lf 132505178595473) (lf 846764700942467094) (lf 132505178595473) (lf 132505178595473)) (lf 1153061708850118846)) (node (node (lf 81605370723237347941498886) (lf 1035947767908483100) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973625493) (lf 1022399588314824718) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698602703) (lf 972881983854592032) (lf 14698602703) (lf 14698602703)) (lf 3408193)) (node (node (lf 14429642899) (lf 918833285667848244) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 124807321976894) (lf 1564859) (lf 1564859)) (node (lf 1080992018976014504) (lf 990906279579484216) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424627)) (node (node (lf 55528894275619) (lf 102262635135034) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638012101) (lf 6493929531958414721038) (lf 15638012101) (lf 15638012101)) (lf 958515) (lf 837768495663366196))) (node (node (node (lf 204817) (lf 1144013269854748700) (lf 204817) (lf 204817)) (node (lf 131403519221927) (lf 8053850196) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 990879889286758426) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 3288604689) (lf 131949449314332) (lf 3288604689) (lf 3288604689)) (node (lf 16577454265) (lf 1044959918052671508) (lf 16577454265) (lf 16577454265)) (node (lf 827491) (lf 140752253616160) (lf 827491) (lf 827491)) (lf 3178833)) (node (node (lf 12416458905) (lf 1144013269855010868) (lf 12416458905) (lf 12416458905)) (node (lf 175925618933792) (lf 124809066971216) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859787) (lf 14765719740) (lf 1859787) (lf 1859787)) (lf 3383707)) (node (node (lf 10847144907794593103878) (lf 102262635233338) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504331) (lf 118759873429518) (lf 14698504331) (lf 14698504331)) (lf 1728691) (lf 1026922978548154426))) (node (node (node (lf 1384593) (lf 112156629106716) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 1080981566367072342) (lf 7583703081) (lf 7583703081)) (node (lf 14564384979) (lf 140751985131546) (lf 14564384979) (lf 14564384979)) (lf 3162395)) (node (node (lf 1812127763) (lf 8855274920576303972398) (lf 1812127763) (lf 1812127763)) (node (lf 8120639541) (lf 124809066577952) (lf 8120639541) (lf 8120639541)) (node (lf 1044961022799544484) (lf 972891879862042662) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3440987)) (node (node (lf 15944730714125) (lf 1144013269855109172) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 1153002877862707212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194343) (lf 140751985573968) (lf 16175194343) (lf 16175194343)) (lf 5637373957)) (node (node (lf 11342766245) (lf 1026932871938080844) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 1153009475469443092) (lf 121510062301325) (lf 121510062301325)) (lf 8523800679) (lf 1035945570965700694)))) (node (node (node (node (lf 1335429) (lf 125353252028516) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 981897974504915022) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 1153025968144105492) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17181868252)) (node (node (lf 7453250302387237781643) (lf 131948912214044) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1080990362460094566) (lf 1482805) (lf 1482805)) (node (lf 1558312547386998810) (lf 7674674284960909033504) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3424565)) (node (node (lf 810731505810817156) (lf 95665565466670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846779546229620890) (lf 124807187660848) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66527500754985) (lf 972891880533131312) (lf 66527500754985) (lf 66527500754985)) (lf 3506535)) (node (node (lf 6509830173) (lf 7896134307331279798330) (lf 6509830173) (lf 6509830173)) (node (lf 4899528773) (lf 1153025967607234572) (lf 4899528773) (lf 4899528773)) (lf 141303419363537) (lf 810743599498428462))) (node (node (node (lf 1155205) (lf 1144009971319816220) (lf 1155205) (lf 1155205)) (node (lf 103365502861452) (lf 1080981565829988436) (lf 103365502861452) (lf 103365502861452)) (node (lf 941365585509941392) (lf 1153009475603660822) (lf 941365585509941392) (lf 941365585509941392)) (lf 3416479)) (node (node (lf 13892722831) (lf 125351037239324) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 1022424877082640398) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794255) (lf 990899680899006496) (lf 1794255) (lf 1794255)) (lf 3547567)) (node (node (lf 2214797335) (lf 8855355988668131672116) (lf 2214797335) (lf 2214797335)) (node (lf 17114325179) (lf 14497054819) (lf 17114325179) (lf 17114325179)) (node (lf 893003) (lf 140751985377336) (lf 893003) (lf 893003)) (lf 3252619)) (node (node (lf 12148056227) (lf 8486466146488078221370) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 6493974567954688507918) (lf 1663051) (lf 1663051)) (lf 811059) (lf 98964972666932))) (node (node (node (lf 598041) (lf 963872580610506780) (lf 598041) (lf 598041)) (node (lf 105015105872015) (lf 131949449314388) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380672499858) (lf 1153018271965249562) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293455)) (node (node (lf 10805715087) (lf 7600869301964008489006) (lf 10805715087) (lf 10805715087)) (node (lf 12819259559) (lf 1022425977131155478) (lf 12819259559) (lf 12819259559)) (node (lf 1859779) (lf 1153018272636338212) (lf 1859779) (lf 1859779)) (lf 3391829)) (node (node (lf 1269787) (lf 963869284357554228) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 15235514584) (lf 14161584323) (lf 14161584323)) (node (lf 7584194661) (lf 1153035866567475262) (lf 7584194661) (lf 7584194661)) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 9371981919621785370682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386436) (lf 5903633724897170210836) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8121131093) (lf 1026932874152804428))) (node (node (node (lf 1646761) (lf 112158239719452) (lf 1646761) (lf 1646761)) (node (lf 16174686383) (lf 1035947767908532314) (lf 16174686383) (lf 16174686383)) (node (lf 135804250415303) (lf 846766900636844064) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 14161191059) (lf 7896125293534955274286) (lf 14161191059) (lf 14161191059)) (node (lf 12416622761) (lf 1022408385884373028) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798918) (lf 990893084902883376) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 1319063) (lf 9371972909123995729972) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1153006176397639692) (lf 1630279) (lf 1630279)) (node (lf 17114718439) (lf 17181671640) (lf 17114718439) (lf 17114718439)) (lf 117653515763719)) (node (node (lf 11879653541) (lf 1144026463994544204) (lf 11879653541) (lf 11879653541)) (node (lf 990906280989769868) (lf 846773496901402644) (lf 990906280989769868) (lf 990906280989769868)) (lf 2089207) (lf 119855827910746))))) (node (node (node (node (node (lf 155653) (lf 125351037239303) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 9371909871923351961676) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758551622) (lf 990893083023835156) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 13872496543863466164280)) (node (node (lf 1812062219) (lf 113256140750876) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 1144034160576233562) (lf 1466419) (lf 1466419)) (node (lf 16577650887) (lf 6494001599448057430048) (lf 16577650887) (lf 16577650887)) (lf 3162407)) (node (node (lf 14161240211) (lf 95663954755630) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115739) (lf 124809335046180) (lf 34638576115739) (lf 34638576115739)) (node (lf 135805324288167) (lf 936852088397889584) (lf 135805324288167) (lf 135805324288167)) (lf 3490145)) (node (node (lf 1269903) (lf 9372026952319524274228) (lf 1269903) (lf 1269903)) (node (lf 118210990497987) (lf 846767998806310924) (lf 118210990497987) (lf 118210990497987)) (lf 16040714415) (lf 9060483100))) (node (node (node (lf 1335435) (lf 837765192095219740) (lf 1335435) (lf 1335435)) (node (lf 11879669901) (lf 8855401038958056620110) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192783) (lf 120960775782420) (lf 62128917192783) (lf 62128917192783)) (lf 1720444884832141422)) (node (node (lf 9887797112474236461060) (lf 1026938369496236060) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11363716797751741530148) (lf 1022418279878557708) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14832853147) (lf 891816091050360864) (lf 14832853147) (lf 14832853147)) (lf 3391803)) (node (node (lf 10256777027746147745798) (lf 7600896326860307644468) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548469) (lf 124807187726392) (lf 1548469) (lf 1548469)) (node (lf 132506789404873) (lf 936852088934760504) (lf 132506789404873) (lf 132506789404873)) (lf 3408241)) (node (node (lf 2617548835) (lf 927843785873408058) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 140752253452300) (lf 7047094345) (lf 7047094345)) (lf 1153054011731804368) (lf 963865986695086126))) (node (node (node (lf 188423) (lf 963869282075574300) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 1035947767908483156) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 1153022669743390742) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 1140973581) (lf 1035953265466703900) (lf 1140973581) (lf 1140973581)) (node (lf 9002857884217955877012) (lf 1022408384810631188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2089167) (lf 972891879459389472) (lf 2089167) (lf 2089167)) (lf 3342663)) (node (node (lf 10268893333) (lf 927840485727911988) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 140752723623998) (lf 4228325425) (lf 4228325425)) (node (lf 811083) (lf 1044939579771912254) (lf 811083) (lf 811083)) (lf 3473785)) (node (node (lf 8412526037914533249156) (lf 8412697184591615311930) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 6493992582353198022670) (lf 13893214411) (lf 13893214411)) (lf 2007251) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 1080966172666970140) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651726) (lf 981902374564741206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308434414017740820) (lf 118759873527834) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3277077)) (node (node (lf 14026940557) (lf 9371756733043346669614) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287270054) (lf 124807187480602) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 107598678076773038304280612) (lf 1044956070835716132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359063)) (node (node (lf 14698111123) (lf 8855419039062914973748) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 140753059471464) (lf 1613893) (lf 1613893)) (node (lf 8523751535) (lf 1044953873959944260) (lf 8523751535) (lf 8523751535)) (lf 95666571690012)) (node (node (lf 7046766631) (lf 7896134317226884448332) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 990876590349172756) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2007269) (lf 126452763508820)))) (node (node (node (node (lf 286731) (lf 8926462048) (lf 286731) (lf 286731)) (node (lf 3959775243) (lf 112158239883340) (lf 3959775243) (lf 3959775243)) (node (lf 14027448519) (lf 936852086518841364) (lf 14027448519) (lf 14027448519)) (lf 1040507)) (node (node (lf 11476770955) (lf 113257751363612) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 1144039658134208608) (lf 12148170915) (lf 12148170915)) (node (lf 14564376728) (lf 1153012774809681952) (lf 14564376728) (lf 14564376728)) (lf 3457327)) (node (node (lf 46731190542357) (lf 9371909855430677545006) (lf 46731190542357) (lf 46731190542357)) (node (lf 11585104751532957843482) (lf 124807187578918) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266394278) (lf 140750106263600) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 1564815) (lf 7896125300132025040954) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 1153022669072302092) (lf 127008023109831) (lf 127008023109831)) (lf 62129454063665) (lf 8053293061))) (node (node (node (lf 1597603) (lf 963865983540641820) (lf 1597603) (lf 1597603)) (node (lf 12685025445) (lf 1026933971449806926) (lf 12685025445) (lf 12685025445)) (node (lf 101553901350691461298487312) (lf 1153049057888632852) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17249067255)) (node (node (lf 1171471) (lf 1144031961552699420) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 124809334849548) (lf 101716973740197) (lf 101716973740197)) (node (lf 990912328639266970) (lf 1044938478381236256) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522875)) (node (node (lf 1253527) (lf 8855274923874838855732) (lf 1253527) (lf 1253527)) (node (lf 8523341871) (lf 124809335210040) (lf 8523341871) (lf 8523341871)) (node (lf 8855486620552901755048) (lf 7674701319752812838968) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506545)) (node (node (lf 12013854883) (lf 102261024522298) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 990873291411587086) (lf 15638012103) (lf 15638012103)) (lf 1153054011328954544) (lf 95666572099630))) (node (node (node (lf 1237127) (lf 1035926877187244060) (lf 1237127) (lf 1237127)) (node (lf 97318524510351) (lf 125351037239380) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 140752253534230) (lf 6107586627) (lf 6107586627)) (lf 3326217)) (node (node (lf 2214731789) (lf 1080990361923141660) (lf 2214731789) (lf 2214731789)) (node (lf 12416606359) (lf 1022431474555158548) (lf 12416606359) (lf 12416606359)) (node (lf 193520556703776) (lf 1044953871544025120) (lf 193520556703776) (lf 193520556703776)) (lf 3490125)) (node (node (lf 10805780629) (lf 981883680853753908) (lf 10805780629) (lf 10805780629)) (node (lf 175926021652528) (lf 140752723673156) (lf 175926021652528) (lf 175926021652528)) (node (lf 1958115) (lf 118761215983696) (lf 1958115) (lf 1958115)) (lf 3219847)) (node (node (lf 10846892702916925472774) (lf 1026922976333529146) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13893198019) (lf 1153018271159943182) (lf 13893198019) (lf 13893198019)) (lf 2023603) (lf 963872583899070522))) (node (node (node (lf 1384581) (lf 112155823800348) (lf 1384581) (lf 1384581)) (node (lf 3288719401) (lf 1144031961552781398) (lf 3288719401) (lf 3288719401)) (node (lf 1540295949585891398) (lf 990906277566218266) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3277079)) (node (node (lf 1204243) (lf 8043618181331607306286) (lf 1204243) (lf 1204243)) (node (lf 1107989973884518550) (lf 1022407286104293408) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 128108474179749) (lf 936852087726800934) (lf 128108474179749) (lf 128108474179749)) (lf 3490135)) (node (node (lf 981886983751221386) (lf 1035926877187604532) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 6051198665889813790732) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927759) (lf 1153049061244076102) (lf 7449927759) (lf 7449927759)) (lf 102263507337244)) (node (node (lf 3825606697) (lf 963882476215369804) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 846764700808249364) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079) (lf 981902372551442437)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400971) (lf 1080976068808933452) (lf 1400971) (lf 1400971)) (node (lf 13893197967) (lf 140750106034196) (lf 13893197967) (lf 13893197967)) (lf 17248985277)) (node (node (lf 13624270987) (lf 6443139100) (lf 13624270987) (lf 13624270987)) (node (lf 1466515) (lf 131949449314400) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 990888685782564896) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 83418980840614172431630340) (lf 981880384332185646) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 124809335062566) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755045) (lf 972885283463266352) (lf 66527500755045) (lf 66527500755045)) (lf 3408231)) (node (node (lf 53328528777241) (lf 918836586618650682) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489772093574) (lf 120958896668684) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13577312605488242360368) (lf 139646903238684))) (node (node (node (lf 172037) (lf 1035923578652311580) (lf 172037) (lf 172037)) (node (lf 103365905563812) (lf 1080977168320561230) (lf 103365905563812) (lf 103365905563812)) (node (lf 132505178579145) (lf 7305631311597431685142) (lf 132505178579145) (lf 132505178579145)) (lf 17249067249)) (node (node (lf 9961593105863934074886) (lf 1080983764853276700) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 134702591025317) (lf 1022405085873045518) (lf 134702591025317) (lf 134702591025317)) (node (lf 17114554583) (lf 990896382364074016) (lf 17114554583) (lf 17114554583)) (lf 3473729)) (node (node (lf 1761431) (lf 7896125296833490157620) (lf 1761431) (lf 1761431)) (node (lf 17114325179) (lf 124807724630084) (lf 17114325179) (lf 17114325179)) (node (lf 909421) (lf 1153035866164822072) (lf 909421) (lf 909421)) (lf 3473779)) (node (node (lf 10773132748219717271556) (lf 1144016568389894202) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564335817) (lf 7305586271203111387150) (lf 14564335817) (lf 14564335817)) (lf 974947) (lf 918833288956182580))) (node (node (node (lf 335889) (lf 918836583665713180) (lf 335889) (lf 335889)) (node (lf 131404458762415) (lf 139646433230932) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 1153009475872096282) (lf 14430134419) (lf 14430134419)) (lf 3211535)) (node (node (lf 5436088337) (lf 1144046255204073500) (lf 5436088337) (lf 5436088337)) (node (lf 12416508055) (lf 140752723279892) (lf 12416508055) (lf 12416508055)) (node (lf 843875) (lf 1153049058693939232) (lf 843875) (lf 843875)) (lf 3211601)) (node (node (lf 14563942553) (lf 8043744285419708792884) (lf 14563942553) (lf 14563942553)) (node (lf 4765294659) (lf 1044959922079203408) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 17181638844) (lf 1859755) (lf 1859755)) (lf 3408255)) (node (node (lf 11745419427) (lf 1144016568389992506) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 972885281181564942) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1108019663920054450) (lf 1080966174076698682))) (node (node (node (lf 1646737) (lf 1026932871938015260) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 9372026971011221946454) (lf 7583703057) (lf 7583703057)) (node (lf 14564384967) (lf 140752253567002) (lf 14564384967) (lf 14564384967)) (lf 3195163)) (node (node (lf 10134659219) (lf 837765196256067630) (lf 10134659219) (lf 10134659219)) (node (lf 8120639529) (lf 124809335013408) (lf 8120639529) (lf 8120639529)) (node (lf 1099004218327990436) (lf 140752253665318) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3473755)) (node (node (lf 18143888187405) (lf 8486529193584326639668) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 990874390789013516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114734831) (lf 140752254009424) (lf 17114734831) (lf 17114734831)) (lf 8926167068)) (node (node (lf 11879653543) (lf 1035940071327039564) (lf 11879653543) (lf 11879653543)) (node (lf 121509793800333) (lf 7231862348601457147924) (lf 121509793800333) (lf 121509793800333)) (lf 8523800663) (lf 117656670634070)))) (node (node (node (node (lf 1597573) (lf 1080990363332509798) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 113256140800078) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 990899680093700116) (lf 1712209) (lf 1712209)) (lf 17181868220)) (node (node (lf 1155085) (lf 8053751836) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 1144040757646000230) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696388194831515674) (lf 990893083829141536) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3506485)) (node (node (lf 98966046916740) (lf 1144009971320225838) (lf 98966046916740) (lf 98966046916740)) (node (lf 855786745484361882) (lf 124809066709040) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642341) (lf 1153035865627951152) (lf 66528037642341) (lf 66528037642341)) (lf 3457387)) (node (node (lf 6509830169) (lf 927843784262795322) (lf 6509830169) (lf 6509830169)) (node (lf 5436416071) (lf 990899679556829196) (lf 5436416071) (lf 5436416071)) (lf 141303419363505) (lf 837765197128482862))) (node (node (node (lf 1220741) (lf 837768490630152220) (lf 1220741) (lf 1220741)) (node (lf 103365905514636) (lf 117655797940308) (lf 103365905514636) (lf 103365905514636)) (node (lf 8855378520966094717072) (lf 6125057705276382412822) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3514795)) (node (node (lf 11745222795) (lf 126450683084828) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 124809066430478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2089179) (lf 972886381901168672) (lf 2089179) (lf 2089179)) (lf 3195205)) (node (node (lf 3825410071) (lf 918833288083767348) (lf 3825410071) (lf 3825410071)) (node (lf 1564847) (lf 15235481788) (lf 1564847) (lf 1564847)) (node (lf 892971) (lf 1044956072177893432) (lf 892971) (lf 892971)) (lf 3375481)) (node (node (lf 15369281699) (lf 8855401027962940342330) (lf 15369281699) (lf 15369281699)) (node (lf 5302231115) (lf 846764700405596174) (lf 5302231115) (lf 5302231115)) (lf 679987) (lf 981883683739484212))) (node (node (node (lf 598057) (lf 981886979388424220) (lf 598057) (lf 598057)) (node (lf 131403384938639) (lf 1144046255204073556) (lf 131403384938639) (lf 131403384938639)) (node (lf 46734814781461) (lf 846777895350632474) (lf 46734814781461) (lf 46734814781461)) (lf 3326223)) (node (node (lf 11879456911) (lf 7896017207143898185774) (lf 11879456911) (lf 11879456911)) (node (lf 12819161239) (lf 124809066496022) (lf 12819161239) (lf 12819161239)) (node (lf 1859747) (lf 990893084097576996) (lf 1859747) (lf 1859747)) (lf 3424597)) (node (node (lf 50031738724379) (lf 9371909858729212428340) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 127558584303720) (lf 13624729795) (lf 13624729795)) (node (lf 7584194637) (lf 120960776126526) (lf 7584194637) (lf 7584194637)) (lf 3539327)) (node (node (lf 1384489) (lf 1080966173204283450) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 6789077440436839301140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8121131061) (lf 112159112495180))) (node (node (node (lf 7379454317793767374980) (lf 1144026463994478620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 132503030849681) (lf 1080983764853325914) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441649815) (lf 7231862355198526914592) (lf 119311441649815) (lf 119311441649815)) (lf 3178785)) (node (node (lf 10403111059) (lf 918829987938271278) (lf 10403111059) (lf 10403111059)) (node (lf 12416622745) (lf 1022418281489170468) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798886) (lf 1153022671488221232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375457)) (node (node (lf 1319055) (lf 8855473082258443518004) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 846764700271378444) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 140753059381352) (lf 16040911055) (lf 16040911055)) (lf 117656804573212)) (node (node (lf 12416524453) (lf 8043744298613848326220) (lf 12416524453) (lf 12416524453)) (node (lf 990904631520952460) (lf 990888684977258516) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577781975) (lf 1026940570734198874))))) (node (node (node (node (node (lf 548869) (lf 126450683084805) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 981896877006602316) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 8560117993903508357140) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1693419988264583224)) (node (node (lf 5033385995) (lf 1026933971449659420) (lf 5033385995) (lf 5033385995)) (node (lf 3959857203) (lf 1035953265466703968) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 846768000148488224) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 95665565368366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 1044959919126413348) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108608413863) (lf 118759873708080) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 1564827) (lf 1144013269855305780) (lf 1564827) (lf 1564827)) (node (lf 118211393151171) (lf 846773496364531724) (lf 118211393151171) (lf 118211393151171)) (lf 9372026984762097385646) (lf 125353251864604))) (node (node (node (lf 1597579) (lf 918829986595848220) (lf 1597579) (lf 1597579)) (node (lf 12684976293) (lf 963883578008715342) (lf 12684976293) (lf 12684976293)) (node (lf 62128917192781) (lf 1044953870738718740) (lf 62128917192781) (lf 62128917192781)) (lf 14093884496544902529086)) (node (node (lf 13758472331) (lf 1035945568885194780) (lf 13758472331) (lf 13758472331)) (node (lf 11363716797751741530132) (lf 124807187365900) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733439179) (lf 936852087324147744) (lf 121510733439179) (lf 121510733439179)) (lf 3440955)) (node (node (lf 1252047977019793414) (lf 7896044232040197341236) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1564735) (lf 1022424879901212728) (lf 1564735) (lf 1564735)) (node (lf 132506789388489) (lf 118759873773624) (lf 132506789388489) (lf 132506789388489)) (lf 3441009)) (node (node (lf 11208532131) (lf 9371873833230728282170) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 1153049057351761932) (lf 13490512069) (lf 13490512069)) (lf 1153054011731804336) (lf 963865986829303854))) (node (node (node (lf 319495) (lf 981883680853491740) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 1080983764853276756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 118759873495062) (lf 5839167571) (lf 5839167571)) (lf 3227913)) (node (node (lf 2214731791) (lf 1080989262411497500) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424645268) (lf 1022418280415428628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139652608213198) (lf 990906277968871456) (lf 139652608213198) (lf 139652608213198)) (lf 3375437)) (node (node (lf 10805780631) (lf 8855364995867386429492) (lf 10805780631) (lf 10805780631)) (node (lf 4228325409) (lf 1022431477776384068) (lf 4228325409) (lf 4228325409)) (node (lf 811051) (lf 140750240579646) (lf 811051) (lf 811051)) (lf 3506553)) (node (node (lf 1368103) (lf 8486484160886587736122) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 972868788506902542) (lf 13758980291) (lf 13758980291)) (lf 2007219) (lf 98964972961844))) (node (node (node (lf 1646727) (lf 102262634922012) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715618958) (lf 9371927891819419615318) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308434414017740820) (lf 120958896783386) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162391)) (node (node (lf 11879587985) (lf 7600896323561772761134) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287270038) (lf 124809066528794) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678076771388835266596) (lf 846773498109362214) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408215)) (node (node (lf 12550627467) (lf 981883682867068980) (lf 12550627467) (lf 12550627467)) (node (lf 55531042086981) (lf 846754804666581004) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211023) (lf 140751985475652) (lf 7584211023) (lf 7584211023)) (lf 98959536390149)) (node (node (lf 3288670245) (lf 8412643151291691417676) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1153006176934510612) (lf 121510062301387) (lf 121510062301387)) (lf 2007221) (lf 131950321729620)))) (node (node (node (node (lf 548875) (lf 8053850119) (lf 548875) (lf 548875)) (node (lf 1433771) (lf 1144026463994642508) (lf 1433771) (lf 1433771)) (node (lf 114912858267791) (lf 118759873478676) (lf 114912858267791) (lf 114912858267791)) (lf 1007707)) (node (node (lf 13624254603) (lf 1144027563506122780) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1080990361923141728) (lf 12148170899) (lf 12148170899)) (node (lf 119311374549144) (lf 846773497706709024) (lf 119311374549144) (lf 119311374549144)) (lf 3506479)) (node (node (lf 46732801187861) (lf 981880382721572910) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 1022425978204897318) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870067985174806694) (lf 7674701315354766327856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 855771900466610318) (lf 918836585008037946) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 855787292689154060) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13577312605488510992464) (lf 8926461980))) (node (node (node (lf 7158066364012550996100) (lf 981880382318559260) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620749) (lf 1080977167783559246) (lf 11879620749) (lf 11879620749)) (node (lf 132505178595533) (lf 6125039690877872898070) (lf 132505178595533) (lf 132505178595533)) (lf 17249067247)) (node (node (lf 9961448974183116652550) (lf 119853210615836) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996995733) (lf 1044959917515800588) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832853197) (lf 140750106132512) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 14429659287) (lf 9371783757939645825076) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 1044959920468590648) (lf 69823216705583) (lf 69823216705583)) (node (lf 1049465172316979368) (lf 990896383974686776) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359091)) (node (node (lf 8338730055520019054755) (lf 1035930175722389562) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 5903633721598635327502) (lf 14027399365) (lf 14027399365)) (lf 974965) (lf 1026916381478387758))) (node (node (node (lf 1368199) (lf 1080962874132037660) (lf 1368199) (lf 1368199)) (node (lf 105015240155303) (lf 126450683084884) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 1153049058022850582) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 3288473613) (lf 126451891093532) (lf 3288473613) (lf 3288473613)) (node (lf 12819308711) (lf 124809066479636) (lf 12819308711) (lf 12819308711)) (node (lf 193520556703776) (lf 140751985180704) (lf 193520556703776) (lf 193520556703776)) (lf 3440975)) (node (node (lf 12416393365) (lf 98962489638964) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652512) (lf 124809066889286) (lf 175926021652512) (lf 175926021652512)) (node (lf 1958091) (lf 120960239239248) (lf 1958091) (lf 1958091)) (lf 3416479)) (node (node (lf 10847144904496058220550) (lf 1035930175722487866) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698537163) (lf 990893082621181966) (lf 14698537163) (lf 14698537163)) (lf 1859795) (lf 102263507648570))) (node (node (node (lf 1646725) (lf 963882476215304220) (lf 1646725) (lf 1646725)) (node (lf 3288719377) (lf 9371972927815693402198) (lf 3288719377) (lf 3288719377)) (node (lf 1540295949585891350) (lf 1153035864151556122) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3293463)) (node (node (lf 1543675923) (lf 837765194645454894) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 124807187529760) (lf 1515577) (lf 1515577)) (node (lf 1099005867797004484) (lf 118759873626150) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359067)) (node (node (lf 18143888236565) (lf 1080962874132398132) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 846758103201513484) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523735119) (lf 120960776274000) (lf 8523735119) (lf 8523735119)) (lf 102263641554972)) (node (node (lf 7046832169) (lf 981896874993287244) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 972865490374623252) (lf 121509793849485) (lf 121509793849485)) (lf 8121147495) (lf 981902372551442439)))) (node (node (node (node (lf 1138821) (lf 1035953267547095140) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 1144026463994839116) (lf 11745452195) (lf 11745452195)) (node (lf 13893165199) (lf 7674701299961603538964) (lf 13893165199) (lf 13893165199)) (lf 17248788669)) (node (node (lf 11476885643) (lf 125351037141020) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 1144046255204073568) (lf 12550824099) (lf 12550824099)) (node (lf 1558312547387064394) (lf 1153018272367902752) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3375413)) (node (node (lf 810731505810817156) (lf 1026916379263762478) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221098) (lf 1044959919260631078) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66528037642343) (lf 1153029268558086192) (lf 66528037642343) (lf 66528037642343)) (lf 3424615)) (node (node (lf 2214830097) (lf 9371864826031473524794) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1044938477039058956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577312604388730732592) (lf 139647037456412))) (node (node (node (lf 303109) (lf 1080959575597105180) (lf 303109) (lf 303109)) (node (lf 96768433094796) (lf 981902372551442516) (lf 96768433094796) (lf 96768433094796)) (node (lf 132505178579089) (lf 972865490508840982) (lf 132505178579089) (lf 132505178579089)) (lf 17249059056)) (node (node (lf 96216999387275) (lf 119854821228572) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025301) (lf 1022408384407977998) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794263) (lf 1153025968949411872) (lf 1794263) (lf 1794263)) (lf 3506497)) (node (node (lf 1253401) (lf 8043699249423435006004) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 124807858847814) (lf 12819325103) (lf 12819325103)) (node (lf 893027) (lf 120960776077368) (lf 893027) (lf 893027)) (lf 3506547)) (node (node (lf 10773348921001831055364) (lf 8043744288718243676218) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638077641) (lf 7674521152677973508110) (lf 15638077641) (lf 15638077641)) (lf 974931) (lf 927840488210939956))) (node (node (node (lf 598033) (lf 927843783054671900) (lf 598033) (lf 598033)) (node (lf 131403519221903) (lf 125352379449428) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569923) (lf 846773497304055834) (lf 14698569923) (lf 14698569923)) (lf 3244303)) (node (node (lf 5436219409) (lf 139646433427484) (lf 5436219409) (lf 5436219409)) (node (lf 16577405095) (lf 1022401787874983958) (lf 16577405095) (lf 16577405095)) (node (lf 1876195) (lf 8560036937906308562980) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 14564139161) (lf 963869282746941492) (lf 14564139161) (lf 14564139161)) (node (lf 13356277955) (lf 140752723771472) (lf 13356277955) (lf 13356277955)) (node (lf 1663147) (lf 17181671612) (lf 1663147) (lf 1663147)) (lf 3441023)) (node (node (lf 15503515811) (lf 8855473085556978401338) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1153035863346249742) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 102263507845178))) (node (node (node (lf 1384601) (lf 1035940071326973980) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1144031961552978006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577667287) (lf 1153049058291286042) (lf 16577667287) (lf 16577667287)) (lf 3244315)) (node (node (lf 10403094675) (lf 9371783754641110941742) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 1044959918857977888) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 846777896827027504) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 1279039888305586188) (lf 8855464075059188760628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1026932878448541828) (lf 846761401736445964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194319) (lf 1153049061915164752) (lf 16175194319) (lf 16175194319)) (lf 5637373959)) (node (node (lf 12416524455) (lf 1080976068271833164) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989769924) (lf 1153011674492731412) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986798679) (lf 1144031961552699397)))) (node (node (node (node (lf 1138823) (lf 126452763656294) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 113257751412814) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 8560172037099036901396) (lf 53331750412365) (lf 53331750412365)) (lf 17181671612)) (node (node (lf 9887580933094851559428) (lf 139646433132572) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 1144046255204139120) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 1153022670414479392) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522869)) (node (node (lf 98966248267908) (lf 1080959576134516782) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685107381) (lf 124809335144496) (lf 12685107381) (lf 12685107381)) (node (lf 66527500738633) (lf 140751985311792) (lf 66527500738633) (lf 66527500738633)) (lf 3506539)) (node (node (lf 6509830161) (lf 8412643141396086767674) (lf 6509830161) (lf 6509830161)) (node (lf 7047028807) (lf 990906276626694156) (lf 7047028807) (lf 7047028807)) (lf 141303419314385) (lf 918829990421299246))) (node (node (node (lf 1351813) (lf 918833285130780700) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 1144031961552699476) (lf 1433647) (lf 1433647)) (node (lf 1080978823360118928) (lf 846773497035620374) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3547567)) (node (node (lf 13892968591) (lf 131948912312348) (lf 13892968591) (lf 13892968591)) (node (lf 9002857885867424759972) (lf 124809334865934) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 17114521807) (lf 990900780410650656) (lf 17114521807) (lf 17114521807)) (lf 3227973)) (node (node (lf 2214797333) (lf 9371864822732938641460) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 127558584074344) (lf 17114325167) (lf 17114325167)) (node (lf 909411) (lf 140752253812792) (lf 909411) (lf 909411)) (lf 3408249)) (node (node (lf 125906229436579) (lf 963872582892437562) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 7674566188674247294990) (lf 6107537483) (lf 6107537483)) (lf 111830139851395718072385586) (lf 98964972765236))) (node (node (node (lf 79791760605869320014184452) (lf 102261024309276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7010555477762724118670) (lf 139646433427540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1531287650685304900) (lf 990893083426488346) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3178773)) (node (node (lf 14026940559) (lf 8043591159733843034158) (lf 14026940559) (lf 14026940559)) (node (lf 16577454247) (lf 124809334931478) (lf 16577454247) (lf 16577454247)) (node (lf 1876069) (lf 972885282657959972) (lf 1876069) (lf 1876069)) (lf 3473749)) (node (node (lf 10404224881745549475850) (lf 981883681256456244) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161600707) (lf 17181638755) (lf 14161600707) (lf 14161600707)) (node (lf 7315693645) (lf 1044953873557291070) (lf 7315693645) (lf 7315693645)) (lf 95660598853637)) (node (node (lf 2751782949) (lf 9372026955618059157562) (lf 2751782949) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 972859992816402452) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7852564565) (lf 113258624122958))) (node (node (node (lf 1138699) (lf 113255335444508) (lf 1138699) (lf 1138699)) (node (lf 16174686377) (lf 119854821277786) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 972867690203217952) (lf 135804250415255) (lf 135804250415255)) (lf 3211553)) (node (node (lf 12013723795) (lf 918829989548884014) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 124807187562532) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563297027211302) (lf 855787295105073200) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3408225)) (node (node (lf 1564833) (lf 1035926878395613236) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 990879888347234316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911023) (lf 140753059414120) (lf 16040911023) (lf 16040911023)) (lf 119855693643804)) (node (node (lf 15637749925) (lf 963882476886474828) (lf 15637749925) (lf 15637749925)) (node (lf 990906280989720716) (lf 1153018271562596372) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023655) (lf 1080983766262743130))))) (node (node (node (node (node (lf 90119) (lf 126450683084807) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 9371927886321861476428) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 1153022669609173012) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1693419988264484920)) (node (node (lf 9597722763) (lf 1035941170838618140) (lf 9597722763) (lf 9597722763)) (node (lf 1482931) (lf 1080989262411497568) (lf 1482931) (lf 1482931)) (node (lf 14564376776) (lf 972868789714862112) (lf 14564376776) (lf 14564376776)) (lf 3260711)) (node (node (lf 1220629) (lf 1144009971320127534) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 140752723410980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 131407143297191) (lf 120958896963632) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 1237135) (lf 7600977394952135344186) (lf 1237135) (lf 1237135)) (node (lf 127007486173379) (lf 1153018271025725452) (lf 127007486173379) (lf 127007486173379)) (lf 1974385) (lf 126450682527751))) (node (node (node (lf 1335443) (lf 927837185984806940) (lf 1335443) (lf 1335443)) (node (lf 11476967565) (lf 9371909873022863589454) (lf 11476967565) (lf 11476967565)) (node (lf 101553901350691461298487368) (lf 140751985082388) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1720444884832141374)) (node (node (lf 13758505101) (lf 1080981565829988380) (lf 13758505101) (lf 13758505101)) (node (lf 11363716796102272647188) (lf 1022431474018287628) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698569883) (lf 118759873576992) (lf 14698569883) (lf 14698569883)) (lf 3473723)) (node (node (lf 1252047976952643590) (lf 8043618184630142189620) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228341807) (lf 1022425979412856888) (lf 4228341807) (lf 4228341807)) (node (lf 1080992019110461640) (lf 120958897029176) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457393)) (node (node (lf 12013838499) (lf 963872580610719802) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 846758103335731214) (lf 14027399367) (lf 14027399367)) (lf 1085498367650955440) (lf 981880385204600878))) (node (node (node (lf 581639) (lf 98962489376796) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169870) (lf 119854821228628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107603027) (lf 7674701301061115166742) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 3288473615) (lf 125352379449372) (lf 3288473615) (lf 3288473615)) (node (lf 12819308723) (lf 124807187431444) (lf 12819308723) (lf 12819308723)) (node (lf 23623114832) (lf 1153035864554209312) (lf 23623114832) (lf 23623114832)) (lf 3440973)) (node (node (lf 12416393367) (lf 927840487338524724) (lf 12416393367) (lf 12416393367)) (node (lf 4228259873) (lf 124809335308356) (lf 4228259873) (lf 4228259873)) (node (lf 614443) (lf 118760410677316) (lf 614443) (lf 614443)) (lf 3539321)) (node (node (lf 56628003282983) (lf 8855419042361449857082) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 846773496498749454) (lf 14698520779) (lf 14698520779)) (lf 2023651) (lf 1144013270325116980))) (node (node (node (lf 1187973) (lf 1144016568389681180) (lf 1187973) (lf 1187973)) (node (lf 8781505959233624260750) (lf 1026938369496318038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531287650685190164) (lf 140750106083354) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3211543)) (node (node (lf 14027071633) (lf 837765193840148526) (lf 14027071633) (lf 14027071633)) (node (lf 1107986675349635222) (lf 124809334964250) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 134705812644037) (lf 1153018272770555942) (lf 134705812644037) (lf 134705812644037)) (lf 3424599)) (node (node (lf 14698111115) (lf 9371927873127721943092) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 990869992742436876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584210991) (lf 140752253911108) (lf 7584210991) (lf 7584210991)) (lf 98964972404764)) (node (node (lf 3825541157) (lf 927853681478058060) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 6051252713483388846100) (lf 114912724082829) (lf 114912724082829)) (lf 16443547829) (lf 8926462036)))) (node (node (node (node (lf 286739) (lf 9060679776) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 9371972922318135263308) (lf 1400995) (lf 1400995)) (node (lf 131405666967695) (lf 120958896734228) (lf 131405666967695) (lf 131405666967695)) (lf 1007675)) (node (node (lf 10403045515) (lf 117653516222492) (lf 10403045515) (lf 10403045515)) (node (lf 1532083) (lf 126451891093600) (lf 1532083) (lf 1532083)) (node (lf 119311374549144) (lf 7674638256163890004000) (lf 119311374549144) (lf 119311374549144)) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 8412697177994545545262) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 1022431475763118118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1908841) (lf 990896383437815856) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 1318945) (lf 8486421110491804434490) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 936852085981970444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13577312605488510992432) (lf 8053293063))) (node (node (node (lf 1089541) (lf 95663954444316) (lf 1089541) (lf 1089541)) (node (lf 12685025421) (lf 113257751511118) (lf 12685025421) (lf 12685025421)) (node (lf 132505178595529) (lf 6789122477532624715798) (lf 132505178595529) (lf 132505178595529)) (lf 17249067199)) (node (node (lf 9961593089371192508422) (lf 1026940568519524380) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447573) (lf 140752723214348) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832845004) (lf 7674701306558673305632) (lf 14832845004) (lf 14832845004)) (lf 3375425)) (node (node (lf 1237139) (lf 7600977391653600460852) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 140752723574840) (lf 12819325103) (lf 12819325103)) (node (lf 1080992019110232232) (lf 1153025970560024632) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3391859)) (node (node (lf 1351717) (lf 1080966172667183162) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 6124994650483552600078) (lf 14564270277) (lf 14564270277)) (lf 958547) (lf 95666438078510))) (node (node (node (lf 1630343) (lf 98964099989532) (lf 1630343) (lf 1630343)) (node (lf 97318524477583) (lf 131948912312404) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 846764701210902554) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 5435957261) (lf 1144040757645852700) (lf 5435957261) (lf 5435957261)) (node (lf 12819308695) (lf 124809334915092) (lf 12819308695) (lf 12819308695)) (node (lf 193520556703776) (lf 1044956070567280672) (lf 193520556703776) (lf 193520556703776)) (lf 3457359)) (node (node (lf 14563877013) (lf 98964100251700) (lf 14563877013) (lf 14563877013)) (node (lf 175926021586976) (lf 1044959921408114758) (lf 175926021586976) (lf 175926021586976)) (node (lf 1958059) (lf 140751448539216) (lf 1958059) (lf 1958059)) (lf 3359103)) (node (node (lf 10847144907794660253702) (lf 1080966172667281466) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13893197963) (lf 936852086116188174) (lf 13893197963) (lf 13893197963)) (lf 1859763) (lf 102263641866298))) (node (node (node (lf 1253521) (lf 981896874993221660) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 9371981935014948159574) (lf 7583703087) (lf 7583703087)) (node (lf 12618104419007622332438) (lf 1044953871141371930) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326231)) (node (node (lf 1812111379) (lf 8486340039101441851438) (lf 1812111379) (lf 1812111379)) (node (lf 3825639449) (lf 1022424878290599968) (lf 3825639449) (lf 3825639449)) (node (lf 1099005867797004452) (lf 972885282792177702) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391835)) (node (node (lf 18143888236557) (lf 98964100350004) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 990873291277369356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735087) (lf 1044953874765250640) (lf 8523735087) (lf 8523735087)) (lf 113258757996572)) (node (node (lf 7046897705) (lf 112156629172300) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 990879888884105236) (lf 121510062301381) (lf 121510062301381)) (lf 8121147479) (lf 1026938371710943318)))) (node (node (node (node (lf 1204357) (lf 1080989263820882020) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 963883575726997582) (lf 12550791339) (lf 12550791339)) (node (lf 16040714383) (lf 990896381558767636) (lf 16040714383) (lf 16040714383)) (lf 16443482301)) (node (node (lf 13624369291) (lf 126450682986524) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 139646433427552) (lf 12550824083) (lf 12550824083)) (node (lf 1558312547387064346) (lf 846777895753285664) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3391797)) (node (node (lf 83572884127876) (lf 1080959575597514798) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221082) (lf 1022418282294476848) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66527500755017) (lf 1153030368069730352) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)) (node (node (lf 53328528777233) (lf 927843783457488954) (lf 53328528777233) (lf 53328528777233)) (node (lf 1646665) (lf 140750105968652) (lf 1646665) (lf 1646665)) (lf 141303419363561) (lf 810743599364210734))) (node (node (node (lf 565253) (lf 95665565057052) (lf 565253) (lf 565253)) (node (lf 103365905563788) (lf 117654187327572) (lf 103365905563788) (lf 103365905563788)) (node (lf 1080978823360118984) (lf 990879889018322966) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3293443)) (node (node (lf 11745239183) (lf 1144034160575987740) (lf 11745239183) (lf 11745239183)) (node (lf 103915996881045) (lf 124807187382286) (lf 103915996881045) (lf 103915996881045)) (node (lf 17114554575) (lf 972885282389524512) (lf 17114554575) (lf 17114554575)) (lf 3522881)) (node (node (lf 1677910037) (lf 918833286473154612) (lf 1677910037) (lf 1677910037)) (node (lf 140200551866543) (lf 124808529936464) (lf 140200551866543) (lf 140200551866543)) (node (lf 1007725) (lf 1044953873154637880) (lf 1007725) (lf 1007725)) (lf 3539315)) (node (node (lf 10773348927599102173188) (lf 963872581281824826) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 15638143177) (lf 990876589946519566) (lf 15638143177) (lf 15638143177)) (lf 974899) (lf 927840488345157684))) (node (node (node (lf 335897) (lf 102260219002908) (lf 335897) (lf 335897)) (node (lf 96218744414351) (lf 1080990361923141716) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 990888685379911706) (lf 14698569875) (lf 14698569875)) (lf 3260687)) (node (node (lf 9731956877) (lf 6862999539014284247086) (lf 9731956877) (lf 9731956877)) (node (lf 16577405079) (lf 124807187447830) (lf 16577405079) (lf 16577405079)) (node (lf 1892579) (lf 846773497975144484) (lf 1892579) (lf 1892579)) (lf 3375445)) (node (node (lf 7969822190145161576596) (lf 8855401024664405458996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624713411) (lf 14765719651) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 972886383914434622) (lf 130857051963562) (lf 130857051963562)) (lf 3473791)) (node (node (lf 15503581351) (lf 1035930176930496570) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 140752253468686) (lf 44535388872717) (lf 44535388872717)) (lf 8121131109) (lf 963882479503720524))) (node (node (node (lf 1646745) (lf 1080976068271767580) (lf 1646745) (lf 1646745)) (node (lf 11879702697) (lf 1026940568519573594) (lf 11879702697) (lf 11879702697)) (node (lf 14564384919) (lf 6493992592248802672672) (lf 14564384919) (lf 14564384919)) (lf 3277083)) (node (node (lf 12013707411) (lf 918829987132964910) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 140752723378208) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 7674674293757002055728) (lf 57731273252903) (lf 57731273252903)) (lf 3539291)) (node (node (lf 1319067) (lf 1026919679140855860) (lf 1319067) (lf 1319067)) (node (lf 1026932878649892996) (lf 990876589812301836) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175194287) (lf 127558114541672) (lf 16175194287) (lf 16175194287)) (lf 117653515763717)) (node (node (lf 15637749927) (lf 112158239785036) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 846767999343181844) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114783975) (lf 119855693693018)))) (node (node (node (node (lf 1204359) (lf 139646903238776) (lf 1204359) (lf 1204359)) (node (lf 11879669925) (lf 1144027563506171982) (lf 11879669925) (lf 11879669925)) (node (lf 62127843434573) (lf 990906277163565076) (lf 62127843434573) (lf 62127843434573)) (lf 16376365244)) (node (node (lf 81000833945388945089052676) (lf 981902372551442460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 1022398488668962828) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853203) (lf 855787294031331360) (lf 14832853203) (lf 14832853203)) (lf 3277113)) (node (node (lf 1237015) (lf 1144009971320422446) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1044959919931719728) (lf 12685107381) (lf 12685107381)) (node (lf 66527500738601) (lf 140752253747248) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 10625756950164750401552) (lf 8486430117691059191866) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 1153035863212032012) (lf 5436416069) (lf 5436416069)) (lf 141303419314353) (lf 927837189810274350))) (node (node (node (lf 1613957) (lf 927840484519739420) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 119853210615892) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080978823360086160) (lf 1153018271696814102) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3383707)) (node (node (lf 7600842263877932630150) (lf 8053850140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 1044959917650018318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761487) (lf 8560181050895361425440) (lf 1761487) (lf 1761487)) (lf 3211591)) (node (node (lf 3825410069) (lf 7896134304032744914996) (lf 3825410069) (lf 3825410069)) (node (lf 2089151) (lf 124809066823742) (lf 2089151) (lf 2089151)) (node (lf 909387) (lf 118760008024126) (lf 909387) (lf 909387)) (lf 3424633)) (node (node (lf 12148088997) (lf 9371909862027747311674) (lf 12148088997) (lf 12148088997)) (node (lf 6107553867) (lf 990879888481452046) (lf 6107553867) (lf 6107553867)) (lf 2023669) (lf 1026919680013271092))) (node (node (node (lf 1187975) (lf 1026922976333217820) (lf 1187975) (lf 1187975)) (node (lf 8781505959783715651750) (lf 981902372954128470) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 1153022670011826202) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195157)) (node (node (lf 10805715085) (lf 810743596881182766) (lf 10805715085) (lf 10805715085)) (node (lf 16577257623) (lf 1044959918186889238) (lf 16577257623) (lf 16577257623)) (node (lf 57731139018789) (lf 1044953871812460580) (lf 57731139018789) (lf 57731139018789)) (lf 3490133)) (node (node (lf 10404368996933625331722) (lf 8412697181293080428596) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161633475) (lf 17181728984) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 140751985426494) (lf 1957999) (lf 1957999)) (lf 95666437472284)) (node (node (lf 3288670247) (lf 1144016568390189114) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 5903651739295679725588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7852564533) (lf 119855693643860))) (node (node (node (lf 1006739467) (lf 963883575726948380) (lf 1006739467) (lf 1006739467)) (node (lf 16174686353) (lf 1144034160576036954) (lf 16174686353) (lf 16174686353)) (node (lf 14430134471) (lf 8560027928508030550048) (lf 14430134471) (lf 14430134471)) (lf 3195173)) (node (node (lf 14161207443) (lf 963865983540953134) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 882808892869345328) (lf 131407277777063) (lf 131407277777063)) (lf 3440993)) (node (node (lf 10403111055) (lf 9371981916323250487348) (lf 10403111055) (lf 10403111055)) (node (lf 98531217785703672605851654) (lf 1153009474932572172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17114718415) (lf 119855827861532)) (node (node (lf 12416589993) (lf 8855401037858544992332) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 846777894947979284) (lf 1695823) (lf 1695823)) (lf 2023639) (lf 119855693889626))))))
set_option maxRecDepth 524288 in
private def p24588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3862381c60b0e050c1e3078306861f183c18743098c1e0c22186c60f061912663068498892b183424a44978c1a125a24dc60d0935138e26884e289cb13442724ea9809e3aa2634c4d918d13a1e26b8e869cd3013c7344e6d841a39b26ffc1f31bfd38ce26a8e329c03013c7004e258422389275ac56d1c39104602784109bbb00ec6ee4ddf8076377a348c2030d21076602681d88723013c1c84395809e0e521c7c04f071d0e36027838c8727013c1c940a9807202a20d6c4db03590d8626c8360823700ec08d41178076045a05fc049017d143626b850c9b8b00ec6e241198076046208ec03b023913be26a84ee8a17135c285450989ae14220e1c03d03850dc601f837086df00fc1b74375807e0dd21b9c03f06e50dde01f837689e3135427844f389aa13ca718c04d1c613ace04985569d630174087865f0c853abe1c884d906ba174a228c45108a600b273fce7f05c53ab66568d290692342a755c56909f53aa61ad838e9d4f0a3c19883ce9d4b136c2a981c304693a8e603816d18bd3a860a981a098d30ea41d7836096ef05b40b98b769737306c634817117353a7e2ba842d0b513a765ba8be09d370efc6c44d879b0e0d326cec2071b393a660e2826904893a5e5f88b7f02e2314a74ac29f19013a4e22484968d9f1ca43674b7596ea2dec0b88c4e96eb05b40b98b749d230a141514e8f807200f413c820d0469371e6e385bc9d0b017474280a29d1b085c19782669d1715cc3184e89807200f42d2854f04693a1e2b8850a9ceb1a8435746ed8dda1d4437d84c68e1b1ca438646458e72191402e4e739ce601720d9c05d1cea06ca126c24d03b119963a486648e5f1d3439785bc8cbf1d2c32f4e858c9a190a741c0ed0245382e025804d05d51cc63a087310b791a5e3a686968ca31d2432844f98bea11ac70584f88da71b4c326c74b0c993a060c584189cff06241734e7d82660b9a73dc64d0e96199a73cc36308b939de36b84609ceb19fc3214e738c8a1ce436a4e718092099a737c0dd00f536de6c3834a8deb17cc22484970dea1c1435487591b6e0c2a736c2791cd715dc131449d8616399424e4e69889e0d741c64e679caa12ac2ab845708aa084c107802c852f0a5c14a8e2a9ccb1aac35c86f69cc717dc2bc86309cc3132c31cc6390dd918a630686288dcf1d043734e5f8d721aaa38bc7290e2d18a619486288c4b182c31285b7060d39762c7826904bd396e22484949cb3186c2e283149c1b134c7064e578be215a43114e558aa217342554e5386f613e2728c1ff05f9360e1e183f48ce31d2433846478c8e017210ec555043608746c14e4f889211b2726c5050a59392e2b186228e371c6c2a44e49883e1642723c28f1c21391671585569c871abc1a74e418ea21bb271fc60b0c5138f637e84ca9c3f0e2c6c047038ada18a231dc63b0e05122e1988e1e862f0a3c1988316890f121c03b848a879f17fc09982ea87970f3c1e5802c9c77182c2f885690c4913f626984fc9c730f0c6f34e378c6618c271ac33d0c6138ce0fb81f109dd38c626b84db03b138be6f5823304f20762716c63b0de91bbe3a686ee9c1308441478e089c570f241e2802c9c53188c21ec43d0ddd389e04b835f020600b2712c3210465388e12682808e2b1c543aa4e2189b2136c0164e1f851e0c6a70ec5f30c451b2639486c89c37158c70cc60b0c49385e26a85e309dd2e6665a8c1902e62e6270ac217066a098a709c4d51bcd38462ff813305c91c563a087149c1f081c1224e0d86f613f2705c7170e521ba2704c3310629188e30586229c0f1bb43a886c49c0b055417e468b8e521a2a323c71f0c8d380e14985d301fe0b92700c355071d37fe02684ff04a20762162c03d03e206940e142bb857617141624dfd81ca06826fdc0f901ee174a6fcc289062937de10c85569beb0a1c172411580760a1c14981149b0317f46c04df388e211d42e94df199760e6c6614def89ae141c2ab4ded809e0d6c1e1838c9bd707cc0f88232882310441ad838c9aff35fc6f483930722102c1aa83f49bd30e941d383f49aff10446bf4de78422155a6f2c57b1bc70f0c2ab4de1809a07d403d4ddf81ea04526eec0f5029a04526edc0a91bb308346ebc3c70aad120e241847f0ba537561d3840b087d374e2ce84409ba3013c1d5807a9b9f334c2c58cc69b9b135c2fb85d28d230ed42ce852e8003002c000827503661a4433fc74b0cfd372e108823904660c6404480e1015137262f1861a9b8f1cc43a086a49b8b03cc08d4dc380de12226e0c44508d536fe0b1816700591a863a886a09b7b05fc175474f9b4a131a31cc7510df510f631c8752886f10dc039843c8c7f1d3c31f8dbb8df613226dcc41d099536de2a086249b6b1bec6d94db18c160cb46d84db3833213226d8c56f040e18a46cf830a89db13542764daf8cd21ce432a4dad8bfe174a6d5c3c7095536a6305856d077e188c2da84948d6f1d6c1a7863d8c7a1ada6d3c28f0ba536966c286fa9b470dac0164da1851e0c526cfc7530d471d343514d9d850a0c1a6cdc28f1b33085c18a4d97883a131a6cac3b10a5d364e32887490da1364614783169b1f17bc6c6c5db1b170bc43024d898c1a111c24a4d878d5e36163a8874e9b0712ac22a84570059360626b857d03ae14326bfc35b072914a61dd837b0805149e29380790a51) (q (ReplayFast.packedGroup 6 0x2f3c06a84271ce60e7c5e94427806600dc5d441d183a22ec421381df0d061a24347866d04ea048406380d517692ec667880d5176210a45e1c39f19dd2ec636a86d10cd2194409080b3175d07466728d191762073c0e8805300b6077400584291786364c0574bb18d0a1a2432a866d02422ec406480b2885703247bb442783be073a02ac42700aa10aa7bac5fd0a193a061e1842d0aea135c26a8f75040614b41d58e809eeb062c2c38575085a1d2c2d382cd07860ffc7ba84189eef07747394f7587aa2d445888b5b03c60e8c55d80c908521b543428f71045a2c040d181cc9ee3135426c83f7074a0dca3a5c42d078615d43a58e8095632d3458884f716b51a0634086428e973dc421683c309ea2ac4234874b07ea15d430a8b3b0aad3dce54b851315153dc621683c309ea2ac4234874b07ee0fd42ba86110aa6088c2d383ab1bd13dbe038806f05f92ac621685751562169c27a83ab04063d9e757852c9d773aec4c285e114b93aee2ec85db12a13abe26a83c30bc637a616882c709063aba558c4f5085a0f0c558807301c20fdc163874b06aa3db47b78372848f081c123474b874a1d2a55cc6f90ea92ac616681ff0b3e013c21683c31ed215d416382cf1ece0bec2f2807b074a37a41fb861515622ace11185569563068421683c31ed2013c03d83a507ee0e5c1ea8587045a0b0c08b80eb01ea2cdc1ff8ab3082a2ac2559c05108521b54334812715b52ac67b88ab1156a2acc55c8abf0086048c0f180d3006e3aea7b8c0c908521b5436886690ca2048c057808315a93d9e16382d109ea07fc21683c305fa01dc75783851eda3d9c2414f6f89aa120a7b6c6110bc63dae1b983f49d5f013c757874b0c220fd27b4c03f00720fda7b3c4d9097e0e427b2cd5f1a720d0c68e4f639c7e3d866d284ca9ebf0de42374f5b84223d6c79c4f5d829e04727adc5c506313d66147831a9eaf04347aac44508c13d4e32f86669ea315bc70c4f4f821a0a924ffc41d13fd3d3614782e49e9718ec2644f4983d2191a7a3c55d09c93d1614283089e8701bc140431b865e085c18d4f4186ba116279fc10d08c93cf62f586269e771bfc2644f398642186a79bc1d705d51b4e36980a09e6b16d429f84949e6717e419986309e630c7c30d4f2f820e0bb415f4f2d835e138a795c57b0bf60e2c2844f298ade38fa793c5e50c353c962fc85811c693c8e2f687309e430a440ec4f1f841a08da131c20d04c53c762f385d29e3708342ab4f19888e125a272c36509c93c5e0e082c29e2b24e420e89449e270c442e943cb8796155a761c5e71d853c462a184948deb056c37a4f0f838213ba786c50f0a153c2e32286549e1301e4783c07509213c16222846c9e07155411b4f018892111c51c4eff81be0fda77ec63b0e893bee0e084f29df30a141864ef78b06155a77ac6f90d493bce2f9863f0c4d3bc6108831485371b6c37c873108c20a6c3024eef874607bc739ce7308513bb671687590c4d3bae1088df89dd306e41194ee79b0a125429f86229dcb143c1bc85089dc738b424b4ee186aa0e3236ec55d0bba11141b2845d07b21b2436e4edf8bae11247694edd8af217dc286850903ee14c205ac219016a098a76dccc7198210045e04ed98dde125276bc5e30c313b5639986010dc71b8c39d436d86da13b238ece2d0e393b4e1b28ec49da30554248452b840614aa767c5d70a26180a766c2030a5d3b2e37c86f09d9311ac37386f09997321c27b8cca823337ec08c4ec78a2635fe2ae8d7e9d8b38bc3a04ec383820af2760c7530dde1d0275fc365088a177422e4ebd82463aee33286369d73178c27646398c721322755c4e11d4b1174749c6df0e1d3a1625686188a5310742944e838892396e1de84949ca70efc24a4e2f88ba376e36d86f09b3b17643004d7f86ca1382187c207061d1d46100852e8d9b1b343a6c6e708d51d2e1aa83908e93144c3004741877a362239fc0311d091276307849c8e73135475244f989a613e237ac60f0de91cde0268e2e8e6b00e46ed400183ca0002399c5f51ca51cb60278d7e8a5315ac294472989a63aaa393c60f1b391c7e0218e82849b013412647118c163a4a384c60d1cb50c2e307830a89c31344270410f8066043a0dac03503690d9e01b8366814300c4050409d8062027204fc031013d028e01880a28247010c09141278086049a092c043024904860218120822700cc08940ad808202b2058c041016102be02080ae8167010405941cd808a07320e5c0450395074602281d0836f00d40db41cf808a073a088c03302210dfe023837e8703011c1c0437d808e0df2313c60b0c4d13ee26984fa8db31d3436c47058e9a1c22324c7510c911b8e3a887108d831d4437146878e3e1a1a32bc71f0cad1af638f86c08d731ce435e46858e721a12334c7390cd1198639c86608d3b1ae434e46eb8e0a1baa36fc7050dbd1b2e38286ca8cf31c1433c471b8e521c6a385c7290e4d1be63a0873e8d331d0434c46db8e821b6a361c7410e151ab635686c28d271be434946898df21a22340c6f90d011aee3a586ba8ce71d2c33946838e921a0a2dec7370b791c7639a85bc8c971ccc2de46498e5a16f22a4c71d0a910176325805c8c87192402e46418c86017231bc64100b9004e31b80129d6f0d942ae85dd07c2026c11c81af09c91aae35586b90eb6) (ReplayFast.packedGroup 6 0x3f04271475d9f8e1812179cfc70afe20d431988390bd6384c31387550df20bcc7c182f485e715fc41a8633107217ac70986270eaa1be47e386110c0220e470985eb1f8e143c1798bcf0a66157470c88310eaa13bc37c81c105eb362c41042f38bd620bc7e387610eba20942568829105a111c79e87550ea61d6436d86f90dde18ec22e86051ca6131c26483a105ea0bcc0ce8e72979f384c2f5882f179e107441386270ea61bbc6c1882b1d0612e44164d8387aa12c42574bcf8bd62f3c29f8d830c4d384e194882304223f7a6c1c50f0eae1b246c183d8979f143c5e78d8386c613b4418836510512f3e5e783d507b20eec25784b9104d2f3e2f58fbb0d891ba67e086008aff161c7e386351b0618445e788211c2615fc0d781c110621564271870d0dd115fe417857f08463fca2bfc57f106215645e788211c263fac3858ff48aff2f3c4108e131b063bec2bf8feb1f7e1c2c299855b0b262094134875f87e608ea2bfc4ef1df60ec426a8587105e1d7c3b18423084a209c412857f07860dac1f985570476083c1098751005a17dc1468dfb05853efe5e788211c26360c7f68fea9c27143c28d8fdc979f360c7df8831179e143c28a84ed09de20cc0d785790bee14241d2835506de0d8c7e384ad07d220a44168e13088e208c22e86e10d3a3a425e7c2f11b063f1c7f88bcf0a72156c41284ad105220b422386091db21cf27f8cfc70e8618225e7cfbf10620bc46c1870b179e06bc7f88ff58b1a15947f9c4c3104d3fc6178882f1f8e108c2128827104a15fc1e18e13104618247488fef8d2e1cf25e7c82f1f8e13cc1b18fed084a20942568829105a111c5e786089fdb0d8c38586c90b1a165429f826907b208ec1f988249f7f360c4178fc70a3615647f48825084a3fac386870b09c616340d7853f1f7d3fae7e386e89f7f1b2438583df0b2a026c7df4fe989a20bc47e384ad105220b430684470c121d0c39e873b0e1a1b642718461053a19242f78fe7898220aa6c1cfc70c3e3e0c2f18829104220c4178851b0ab218243a1873d0e8a1c3438586a30c761384271836306ca06bc4128fe704d2163c2ca85650836360c4134fe78c3e178c418882906ca20941b185591f0620844178e2504663e14411820507ea0a14183841b0b2a0d1c2674fe59c3215041834fe38df218127f0c6f90e493a461788e909fbf0c946d04fdd9e1e20c27edc3d90836168a7eccab91c313f5e79988389fab0bc4142872f0e7a180a7e9c70d0de51c3e1f086cb0e1d3f461bd8eb50eae1b3c2014fcf86c60f627e6ce7506953f2e2fc8f769f8f3f1c41b4fc98a1e09a42c74fc78bb220a26e6c5fd0ba51ba63a186e9098220ac2f786010c0a143c28a82ed05e220cc41085790bee0cfc14385091bea37341bc811f088611ba7decfbd0ead1c8e0e082328e0b1c143914bc397861d527e2c51b09c63f043014fc38a3613827e0c7050e793cb63868f2c9f7f09a411d4fbd8e16163a7ddcd850c453ee66d286229f5737ec7d54fb781fe03f42e94fb58786160c78d465b8d5a196a7d9c57d04bd3ec67d386369f5f15341fb4fad87da155a7d5c14b022d3ea612d8f1a9f4f199409044798a0211e41c84fa58aaa0fe27d1c17301453e86077816d02211a4e2f384f284eb190c34982749e8701d47a1400f8242003c0e54f9f82a206827cec1e30e7d3e6e0a98f951f3301cc0d04f978a9a0fe27cac153091d3e4e35086af06993e4607981169f1f0394140807503413e3606f8ea09f170e743224f8981d210fc03c82809f0f17f42be81d70a151ace38586b29f0b15541194f838bca187a2e5c3e70aad0ba60f38035008604ec32342e185d2172c1704f8188e612227bfc40d017d3df60808089062205aa325c7170c953dee08085d29ef303b40884f77850e174a15cc1fd004e37ec15c8f6d89d2070a7b5c10f001202727b4c46909113d9e07a81169d5f0b5c16585d29d0313ac1b94de987de0dba6c9c38f0a4210fa68cc0890151344e332871e8ca719343294cf1821e3d4c0914cef852600b2058c07f01611b5636a865489cf139c1b94ceb823e0564055818c8c4b3614350862499071ac435786a31b0a189263bc5cf0b8e0b9a38dc60f0b661c6c35387570c4916ce2d985b9187738646cf830697e7022c07180a897a707e40e1405d827210ac07886550cd2048a008c64700ba19ac356812300220df25e7c45d178b1b6439e4bc38df2180a4a7c5dd0bbe175c4a74bb98bde11aa5dac6490e750e162db830683a3062c216857507861064216857503a2169c740838517630b441668e86870b0f0c2ab8bb11d5e0e125d8c3a504460fda1c2c3c3070a18446f4438587861cb41fa838506e507461e1842d0aea080c0c5841907563d9c21683c30aea062c20c83ab07160e1c28085050a4205f425c81d11ed52ea607881208e97031c0628c8e8d1f053415782fc8857020c057442781a603245dc41d1878615d47408557085a10641d58f6d04060b3c2cf874b1ed20f541ff85870c2a0dcc1fb82c70ba6116407c80eb014e089c6e8813503a21a0c2138d03175210ac3478c7697530e7c689442b8d1e10aa36ac669024110ae5dc8c83008210aa347c0d308521b5433481211879109e2138ceb0d0603545e28041178610a473986d503ca19a40908c3a8d0700cc01b803517e5109e02281df0482))) (q (ReplayFast.packedGroup 6 0x1a24548832916062d040d882cd039a2c4a56cc6a10d292b4e0c78b210c2a3ee2557c05d14aa0c8c2a5855109aa135c2938ad30a5a01dc1da83b105fa2b6430a85a9045e0fdc557902d126d2abe5aa8b4b07ae2aba56cc4d709aa149c2e086190b3e2caa569cad309ae1354293861520412b4e1008203165520ce01080a880bb135426b883320560ecc02e8f070a592af6425851310911106178901087df04e4091405d906640ac1d9903314aa0c8c26a84db09223d7403a81550386017430a8af716c6152c26a90310b4a08bc5978ad3160e0fbc557829f02e6212202ec32309aa136c419902b0766124403a81c3090e11a40aa81492066170430c84d909aa0dcc2a8805d201a0fea074c04700862b6202ec0e90aa6110421c85a107fe08d40548089010e2bcc58e8ae715ba2af4068805c96c32d8430a8b62a0670c8c41980e9206540d62e385cd09ae1364242840b071d20ce1918833203a3fb4819cea1205540b61788b2e906729548158833205a2bdc26b84d50a4e40c45b1502d8a96135426b85a30b5209f41db852c906740ac52a83210646152c26a84d70c2a2bcc8168b61206218cc2d3827904d208bc5559033119e212c4308833065215bc178820719060d2a818d03103322312819c5130bda2124464885f106215a41948e191b3e1c9a462c4d509ae232c28988c4a063135426b85150a360664461502f8b8e173c26b84db03b20cf4172502d89aa135c293859f076e14b41018fb8a0572d7c30a8b58a0530c342a3849a9d5715741b28eaaa04f112424b5025821a2b4a811c27f0b511ce626a84d906e503a6033807101c603a439c501f848209d27f3c7670ed201ea52aca550c2a13547f388c7203e135426b83ef204214b41db8b5ea04301c403a827d0406068459043ef8a96135426c85a30b4a2d8c1158b0709be2d2c1b8c3ef075a0dc280fc4d509ae149c80c8b629fcf0c8c7f38a550c2a066480f8af6a03707dc1714a559fce0c8419185c10c322954319901b09ae23544278865119a0ca471d87530d461c9c41b833b1681406e80f901a9feb00ec7fa501f9ff6405680e8fed2013068403a8145164b171c2e784d709b60b94173833b03b129567f3832309aa135c26d84d90a4e40547fd901d1fda068403b80750296070c1b98a5512fa25dc804898094ab135c26a8527203e406452a8b02959f171c2e7833f05c9295656784d5021a0a7c5928a54a03f2c14568829f1659407603380690341405680a901920370664579501989aa135c80bc8c711a21444466501589ae13542938b60a027053408e501189aa135c426884b0a222122807c7530d460c22806c22f1f71402e26a84d9075e0dca592cafb09be2c927dccaf316572cac1a48b1c95572bcc555817302de2b3c7dc8ae6a01314445b04ffb9ff6054403381a0a00f135426b89cd139614444e750058aa2173426a84d7139625a445c8a851c761d4c3518f4502b2056c2558a76a007055403d81ff03f608d2800c0e308713ffe0b381631c413ff60fd81c296432bdc597834916413fee7f68f9e9ff309e42d24ff581ea02247104fed80e2039406f87389fd701c40d04fe98dee397c1844fe786420c8c2e3854b12de22fc4e88fe715263fa47f58a971c6e3fb43548e2d1fea12ec2618a7d145e3fde1df84989feb056c7f8c4bb14f93fb61928727068224627f5c4d7151e152c2f883290ad238643ab87530e2e1a8c7a2872702b6246453e8279096a12e42d28a69145e143c3994fe989ae2a3c2a885cd0c2a18cc54b85f1065215a470c87530d463d140ac815b095629f27f3c4d51512135c54785870a22149c7f384d709aa161c2938a8f1512144431a8b629fcf135c54784d909861304517839514d20dec5a74fdf81d210fa7eec5e30c3d3f5e2b185eb1c313c3e2f38f0e9c9b0eac0fb8e4c97730d541b9447b88f60ea4246467d8cfa197c087429588922ee210dc29504360c527e1c4f303fa13b27e0c36b09e53ee60a78dde9e63175c7e14eff81ce3bfa3aec5eb1f7213222bfc0e51d410bd6101815105f90bce17982f50bca3cc217ac821106e15fc41c85eb05ea1d7441542f38afe20e417a882b05e6208441b85eb0ebb0bc43ae873b1b0a188c2b684bf104d0bce18f82f3106d15fe7f382f58afe20d417a88390ae63f0219cc73b0c090bd62f983390c461d543a986ef0df23f5c416871102b20bd27ebc6f902d20bd618b85f31f8e20dc18f82f4867315fc41a8fc70a7e0ce431988390ada209c25c882d105e20dc22485f3092a1bc47168e410df21d6437d8fdd0c4d0ce67eb88390672130c73188270ad620ca7ebc56d104e12e44168fc70abe3f5c41784490a7e12543788e2d1c821be43ac86fb0c4e20dc7eec4c9068a18127ebc5f31fad1cce26987329f8318cc7994d89877e36227ddc211066637e2657c6ef1ca532663768e528aff15fc7dd88391f8220b464c882b08923f1c41b85ef0642372441885590a36180439e86ef1cb6209430e861b1fd21794410457f864215fc41b4c999f76130441c4c8f991e32bc1a18c989f833eec25d88389dab159426985151da93efe28d86009f773eec2f588369f773eec41b4d899b1220a27ddc5630c461d5437c86210b0e18d41908dc91062146c2f58fc70c01379626b8de49c2707641714d8b8c66186a6c1c5f9179f15cc19f8e368ec3) (q (ReplayFast.packedGroup 6 0x2ccc59b8ad709be034c02181b68e6f3d9c4c042f78aa6173c26a84db0b8208dc1198ff505ed1a060a3807d00ba2c8c340805d028e1cdc555807700fa17042e78ae302de2a9411682bd02391cde03c87371067173c02e869f00fa171c26b84db167a110413c81d91cfd2016065808101391cde02e814700fa1a4234fc14700fa170402e861b09aa135c293859f0d232c8c340c349163119fe26a84db17a519de0a784908a33045c15f439580ee3e6213bc277057d0bde15f81c284ef0b940a1c1431f21071e0c9814b1bfa08da0a3c07d0b82017430d8147038e173c2e08277057e2bb4167c0e504ff052c0d0427795da152c2a985191f1e068431a827706820514817817b04cd07260e4897c838f051c03e805d09ae136c13e827f04f2076457681a1028a31da0d9cac7053e2bf20cbc6470d3e0bda0a3c05d0aa608dc0a38aed0327052c06f81a0828f154c02e823300fa17042e784d509b60afc0e1807100ea0684576407d80ba154c26a84d7096e01f4101852d076e2bc40c9807d09ae1354101852d07620edc2e0805d0c36149c32185530b3e08cc158823707560e5c03680650d22051c2e68aaf0b0e173c16780e9030a04147108087159a04f45a880d316222c6c55d81df203d064e2e6807d09ae1354101852d0b82017430d85270c86154c2cf8233056208dc03680650b9e23120a3cb19068e2cc2084c3f1015101f62a9805d096e2bb40e380390b82017430d85530c3e12dc1ca85c70a9617342e784d709b620cc54385a703fe08b413f8737032620040cd819d0d0229540cb868f03660a6417e8061029a05540a38acd05d619fc0848185020a38840c5807d014a20142578647092619ac33b815f02422b52553c4d509ae2af44274a5589aa136452a468183d2078c57c41b78d0206da347c037006a2bfa0cbc3a307422d120c9c4d509b22a9c0a68a5505fa0a643478193032e06ce57e8b37161600d40f483a3008a068c0d9468f89aa135c57e8b0b16662cec26f868f150a13dc59a4aa78c66171c2e685cf09ae13642e082c31556190c17e8d1902aa051c25682eb03a20e3c24284c4950f154c2d083f101c608cc68c8a8705620a645538aab958e05b45714aa781c602a40438d191002066c0ce8ac716322b8c55b803303da03bc020810f0cba198c328864708560e5c1ff90009067017459e4787829a3d9a0e3c5c100ba186c2a984b7072a08e411b81fb150e0ac42d082790532071c26d805d0aa608e40fd84d70b82186c25b8395046e09e40ec8a870b420ac42a884d509b22a9c1ea8f7106e60e5c1d78aed13022cf4566813d1066135c5588b1115521e1c7ce4aa789aa13641ba48338196034c5534801955622fa0e3c4db09ae07642a883f715da26044008ad1155a2d245a98b15027a032c1eb839f008a1cfc43a81c7104920064c0880101a60e8c5528ac716662c2c1eb813d008a3e72400caaf15962d145538b0f027a0e84065804503c61914320864f0cbe3daa25bc1510342039406f8236872b170402e861b0c3e171c2a985cf09aa13641ca8233047207fc0708281096e053452a8833095a18d408b833d01ea03cc175824f15da200444b8b3c906701742a98395047208cc0ff84b7029a03844194a5587e60dd225bc5cf0b820b0c17e815516750e562e0805d0c36187c54382b1072a29541f88437095e12dc31a4aaf806600dc5644395950e0ac402e8395045a2956576898108822cf24c0caa502e62b1a1caca87056207ec01e839500ba17342a985cf046e260402688c585a623140438e21030604124c0caed166e2c2c26b8b3d08822c6459a858b09ee066454648c58a96135c26d81d9059a098a461c2b1150d20ce4198116912f0664220480190022ba456f8ceb157d20062e7855306321354220900716662b8c57e84df02b629da1cac5c100ba186c26b84d910020e54403c4c10c69201602280411569200e04380be9003170402e861b098618d2347c15507521242341c66b024519fe26a84d7112e2254289889a8c8701dc321444189aa135c220464380f20bf228cc0671fd9145e0a5811c8883406446281cd8a2a146c46141c98a2226020dac0f502350646220901880bb0c8c0c8805d202a072457b405d8322017452a83230a96135426b8ffb150e2bac0d88af5036a2a1428d84df151a2bbc0e485a3075a1ce20e4c61515e506d60c883231ff629540d88af500ba0c8426a85130c862bdc4e58615039906c626a84d7040614b403b82fc8323017452a83210646154c26a84d709b620144038aab032206544008a87046a06c40ff86150d1e0bf403b87390d062abc28985170a32190c4b488031496190413c810d0cfe076448a8ac1158607240da4aaf89ae25ac8128a4c950f135426d8ffc9003295402e8807155606540c88805031e0c8c26b8a870c2a2d7c5908f5d045620044b582f1154605cc562480189aa135c26d85130a2e1464321896910062004320827d04f20bc433f81d9122a2bec0da81c916112aae26a84d71176144c45c4a87831e2aac5ac4807955e2d82402caaf00ba29541908323046208bc5698b610a96135426b81b10c2a16943218a850a362a32321c5130a2a2a1a0d8c4d50b8218640d885130a2a272c54381cd8c663dcc19490048363135426b89cd100a201c542896b1176146c28e851f0322065454686430c66) (ReplayFast.packedGroup 6 0xae4085425782a612420a2c3f31a0d042e085803300a603ac0148c8d02da05cc62a8b851a0e03ec12b8c3d00862bcc6828abd19fe0514681839f0c8e19ac1f78469090d05161f88bf30465044e02b8cd717f22bcc0a28c3d022634121c0c04305af00cc029825884af03040698d1907e2340a089c13701d6124412b81550cce33d432f829f02250ae6579805b02a634120a2c01f01f631540b68171191a2e140a2842881b30edc248405780ae30f46828149076e015c5438c3c80b7124468240578052016c680805719fe03641cf8d050816340a0cac15301ce2b2a06cc05b1a022fe409b80430066014c68280d90329096631b81e18cca095a0cac137008600cc02980eb002e009c0148dd102a6323412b86670cd6197c32381e103860a640ca810e84af03ac09041e182a632341d580d3018a340c5e3840d1b25036607580c11f61016e02d839900ae33fa02dcbf9026e00cc682805719fe121c1a983b70086014c075801f002e11a409183810cce19ac27a86bb0d7a191c1be80c107fe01ec0a98c8d0a5a032c06984dd170a340c1b383d52001015e014897c80a70b5c67a81ef1a122bcc16b8cf503de34240f38cd703c2339406c8c3d00b6015c02981db01d600a458c825901ea03e415c8c550b7e140c583823d0bfe14b41c884dd09d6340467f83530242199c33586bb0cae0d9c34783d5178e095c56e823684b30b5c67a81ef1a12079c66b81e119ca076c0138b19161e3db433781d90526341412c85d30d5b17fc2434259847a0b5c67a81e119ca036461e805700a603ac58c85c90206380c62a8259178e1b54347466f9a0a00a416b8cf503ce335c0f78d0912fa33fc0f08ce50a0a34041a984f5090e036461e805b00ae03ac234838187021ab43378122961f0b5c1468b0b8bca0afa583c02703b20a4c6e64aeb89fe07642bb852e8cfb19f40cf42d78042007c00b802700522c645758cd703ba07a46728d0905aa0b5c2828af908a239345738d051607055456a42d79a022bac66b81dd19ca0b540f48d090526036461e805b00ae076c0758021003e005c0138029163234140aa83b705ae11a422881230ba619ac27386bd19fe0d4c1c084f50a5a2b9c56a4aff82e2055a57ec3b106e52bae57582d50bfe33940f18d0905ae341257cc3ab07212bae58c8aeb03b60aac7028d0495d7114c2438d0485bf0fcc05442d782aa0edc24641299f4e197206cc1db1632036467a82d305ae33940f181dd1a122bac66b40d981b22c640f081e703de339466b8d0905be04a2274c3d5081f037c054412989d23eda06cc0f315f20aec07e82bf0bce00a457e8d0912fa33fc67a81e119ca04a416d8cfd01b20d1464640d983c233947268d0103b62bcc00f801700f614c421480d901ce161c5c28bc71a0610042074af995fa342457c81db16320b4c2fe8ce515d6077466b4af995f2342457ec1e303de33941698cf495f3076c58c8af91f6e179c579852c95f303cc07e85bf05ae0afa579c3b71a092bbe1ea83d701522e12575c0ff004e3edc1558f6c95cf0a1c78e4ae386aa0e941b74adf819e0f5c04f41578102027a088c1370222055a56ec08701ae02a256bc2d1058e174a56ac20305f91cde07a873695a7011c7c54acb802e007c03d4ac9802a007403d4ac79bf6045a155c2b30556174a561c06f00e6124255fc043026e18dc3328f690245102e1d9840b08e60e3255ec3f306dd2ade1da8dd2956b08347a14ab18556070a557c2030a592ab609e8fa09557022c0468556954f0ecc552c149150f11dc244497d87623a024bbc401015d0dfe1a984f706fd1b4e03f83d7014110a601c80df00f5103e1cf80c907ae01fc369842888131024207855692eb0c9c393497386463e0a12ac35906e9092e12582550aad2316077829f021d20ce1d585051d5113a627482c480e301cc03883730056070a39bc14f022d1a7e0398dc282233d4c08840058d7a191c002837c8123024412580be849f093c0ec8023017d1a461d68de88d1f020c05642b5856a404a340cdeb049a0b9225bc0cb1f4506ce2a981b285ef12bc30f427d888e32620e3c4b7038e0afa0fccd850c4d06ce11c867f046d064609b815781da04820a3c4d509ae25cc4bb851512e901f609e8acc80bb017403e81470d2206cc2e7805d02ae17040a3807d045a0af40c88aab1eba2cea0c8c5cf00ba01f42e081b3045a0af434f8b23106609f40c88b3c8367055c0a3805d03662b8c0b78aa4836701742a98239046e07e4419415780ba055c03a81b309222cea0abc5c100ba187c03e85530b9e055c00e801f00be0bdc68c84ad02d6061418a42f780c2007c2e0805d0aa6173c26a84db047214640e1415789aa170402e807d0aa6173c26d82f702ae01bc070873682af017403e82f709b213542e0861f03660dcc34f8147031e154c0db807b026a1a040448ff51c4203ec0ab848708d234641f8822d0d1e3fd45918b3d158e2ccc56b8b3703de0e8402180d31a2618da340c05d00fa13542e085530b9e136c11c81c3057e053c59d41b7807a00e411c41b38d3e051c03e85c100ba187c2a985cf09aa136c032806d00e601dc03c83970d020bdc0db81b30e6f08e40e18f67057d06ce1168ff50b9e170415e8b3d164606cc55341b785ee2cf459181ef02821cdc11680891a323fd457e8e2107e60fc455781b301f6)))) (q (q (ReplayFast.packedGroup 6 0x36047c38abd87560e32558c56f04de1adc71f4aa78b76126a552c2111cb1000e021800288fb179c23e4a879c622c1a07fc0f101fd292e2b68fd08b6714f42d9497d888e3b124bbc5dd1da5073e25681ce918b04fc46241138192044a411c4d515cd1b4e0fb8aea849f032436940db81b6093a402c5ed1d9d0e461d5839082230f24088480383f62ac23a5c5591e611cce0b788048e5315ac399471f86423d6a058c0c301611b56064874a884f035421346bf8be21ca235cc1370e3d09360f9824c8d2315cc71b42f385e6208a1d2c3a517711a0e06b88028cdf179c77d4589874a3b8229bc3a51c0114d62c180bd04cd13d613784f48a4b0ccc6d042b9851a0ae223ec1c11df60fcc11c408b81160e5e20689aa8117022c527855b13de0e5c2568a3f112614e4299853b02b611f4529832908160c2c2da86a91c5a126a23ec08b149e1564525855b13de224c1cb84ad147e056c2f184d50a7214ec23e830b0d4a1aa435086f91c5a1abc24d84430b5e16d42928fcb129914960458a4f14a20bc41a585890c0511f60458a4f0ab2292c2ad89ef11260e5c2f184d50a720c9c4818581041a3c6c2fc8e3508fa3eb41f486150de208e477d8a510d3206bc4a684f78bb63a421cbc08b149e156452588930a6e14d429d89731fba253419089ab050a13dc5298a510bb60e5c25d84c1061a28fc51b86a5089217bc39845039e360fac11a44f78116293c2ac8a4b1dae188431a44f5864e3f344ba44e984f23c7a273c52506d90e5e0ad839688fb12b451f847b82b61262045c08b1b06294a215c3231e4d022e44985330a7610344d5808b085616dc142840b129a28fc23cc4ad12e510ae194842a811710344d5832901162534142842b856a17ac52842df95c61422045c9ef0aba292c2f1840d13560ca44b983231e1e070477d8dc90a4214942cf823b06de2934119808b05be00a42f8806f056a045c14182c2881b0c84704440b8652056c355830a881317e43184397897628fa15ac5330a7630ea008c2010a6100160a682b5158d000e008800500061a0a03cc07900e60a02048c0db017e024475943918a0a0e3a1c0c0e307e234621bfc54f04650b5e04b80950aad0ae6145802c856715d46f142ab850a25d456c82a484ff0eec1ec4265874e0e3a12ec42b01e21b5212cc2650a9e09720f0c4c31335073e1e381030b86187a0e1c75b1c7d06562e282e4828b17d476a4111814a02661098098821315c4284410382ee12aa07ec0ed022103ee09b8f7881f3040c7bd40f380fe03ca07bc0751fd503ce061809e80b7089c2ab405380a601d403c805a80b3068c0e540578b9602a2029c05301d600a402b80f3187a010c07d8c8d0272016468180fd178e031468280f901c62e1401881091a0205141f7866b0c8e0e6407b8cfe828b11a434f410980b2340c0848d0481fb016468180dd00ae01646818d0501f3007c00b814f076601ea07bc6911a0d016607d8c8d00ae03cc61e80f901ee014c0758021005203f407f8b85032a00dc67f814501ae01620a2c05701f6323406980f3187a04e407a8c5501d62f1c0a28d010daa044a0a2c195006e33fc01483a506de065401b8cff01d6014c02b80f3187a03ec646802901ee03e407e80ff028a2e120cac02900ae03dc07c80fd01f6323406980f3187a04e40ca4129875201ea089c08312ed03f61cb83a30736342407e8d0081ff00c40698139025103f658c839f19fe03fc68240fb80ae03ec07e40ff89ce11e42e940fd8cee341207dc07304fe015a05cc14b01ce068202bc0571a09016616f8d0680af015c68481131a060e8c07e8c8d01a603fc68083a900b22fe40198053005211cc1c683ff038630f407d814918aa2b2c05c8bc700823c2c21541c381a60e020cac05301d604a60218fb0822703fc68081098052102a07fc0ff1a0604245538c3c821300845fc80fd191a03fc68181090766016402b8d0900a603ac00f8017163204a406080cb018a01ec5c28121178e0554336866719ea1a2432f810f053e335c1138409100608f40ca825b022506561d985cb087104a65fc80571a120e74023805905ad04260b98b851a0e038c084411399ca13dc0e740ff81fa323407f8149022630f207fcbf90066011c02b8d09073a014c02c80fd191a034c32086bb0c8e198c0758021004e03fc56583af19fe0d4c577836709ba137c0898cd7187a070c07d829918aa05b40874113808e014c02b8d09073a01645fc803301a6096207fc07301fe04a461e40ff80ae34241ce8bf901fa3234069803300a603ac55f40fd80b2015c6848bf90066014c0ca8d0301fa34040bb817b18aa2f1c064808308022b4c32a80ae81fb0ea40a98f8080b3015c6848bf9004e04d402c813d026e04fc6468c3d1a0a33d407d80ff18aa03f45c281710102078467f847b1a020d4c0898d03032b0ecc0ca41e1875e04a6098848c82272c641eb8adf0c9e1ae41b384dd09be335c0e182ab08fa121a07ecbf9026e30f407e813f19ea341409e8c8d00b204d402b8d090042007c013842907520ebc1d98d0119fe340c1a9811309d204a435f86bb06ce137426f8cd703860acc11381c682530dfc1698ce4822710040c38bc6821704a408740579a0a042c02b8cd717f20edc0898aa51879044e09b80eb0226043c14c829f160633d2089c1e10cb9042e02b8bf90226) (q (ReplayFast.packedGroup 6 0x411c818904d03323a4c82dc2f1021a3ba676a901316c2308a76acd3520a2326a748c5d91d22340c2238ae310e224dc0ad8eb79e5a1a5472084969a071764456895d05e23cb434e874718ae130452f4ae38bb22b8c4b688bd1dd23cb2571c5d915c6056c75b8d030de21a6437c8f2d12d2178c76a8f1d1f7225f276ac4c112a92b8e223860f0bb2211c17884f5050a20bc19e820d0e821bcc378870d0d323c8c76a84f7117622e40d78c3d0bc62b8a748c4af205621c449b898d05e204341908e90a05740ac82cc28f06663bc61908ef0a0af12bc4b95055898622226b6c4250986130421b84871ad9414e0ad8199209d41465618ea0a09f18e478c504d898621a2818c4252061412e37f84ce9f171a7426087471f1541266a88b611a4d411e211827c978703641db8bc29b330cdc6cc45098af21422822c05d1e353a4e261892e9a0309bc68044e38bb2146c2ac84e30c120bb415e8e93057d138e3a1873d0e1a1b642718461035e041c16150439a9618546b65041875e0dda7c9c32705e23e4c4ba503f8986251281ec70b0e0140ee2f184f2a05f09bc8174ea58bb23b5428d8ea50e1a16d43a18600a0730bc427a50379be6121a819c41d20612676261899ca0631bb43a0502f8ace1642816c03f007a13ca749c107035e118474984e29927176473c86090d8e324a752c5d906ca3a9476a502b938224a4178902b0df2315c26089b6a0571bc43a04dd184de37440f0502989862682649c50f192539e62ec86db0df21824302850f0b6a39e42764977888e25da768c4871c222d863218ed086af0d5c5b05025835e0a9a33ec16d0cf938de2228e36a043069411a501f878e0fe27dec2111f7904c609884530209406e19d8e6ca033056c78c50158a423e1a791c4d31e45404678e8ec59f721172349c1c10d263b14719500d86ca1172803c34918b53ede178891e9b873edc6e1500582d20c627fdc33b15dd3fd6223815b09353fb62bd85089fd715142dc83069fc709a411a4fd1823e07141754cf997e633e21b3c4df06cd3f3e2e184aa96fb05c45be4fcd821a1f1a7e2c2171f7b05a42454fb98a1e0d8c2764fb782b2122a7d3c37b0e99341e0ad8d069f471a8472084471e0f056c7834fa182da11827cec04d009e14327ccc55504691a1e0e586870cd53e46333867302b93e2e4b18a611f070bc462b43df877a0f7a687c36508c92fce5f98d0e9f0306940ec4f7b8ac214542f684fa9ef30ccc6f14c9986c63262659c343069232ca7b8c0ef021d19f6077813d0cf93db628a85ed0c05149610885249e63056c798830a9d03134c7404dfb9bf6046a009c68900252c561488b149ed7086410a802c9ed3107c13f4f5b82b60c2a7a9c33b178d3d3e08384608bcf14fc24d430b864e081c18544e78bce139a79bc44702b60c2c798cee30d513cb61788ed89e4f06bc27b4f1f82b63adc732830a9e3b17647594f17867630f2786c6ef0d463c1e24d8efb8a8e0c2a62bc5d918ad2d162ec8b449dd739043a04ee99d6e390434a4ee18b060f342ab4ed9850a3d3a76ac3650e953b4e044816a9d9f0dcc1fe44638d260d8c2314d9b8ab2138c6cd87070b6e390435090289d9b0f5c60f4ec586c6041c2324eb782b6370a231c5d909de0b04287810708c53ace2f786009b2b16dc1524ae389de13cc1008ae31b023652754c0f902d52f0e03a853088c72f0c23142d185a2001274cc5590a361632382c5650a3615641b2841f0e961c142c64e919a4e404c6074c5d82da3172740c5f50e6139a6345870b048a163c0e28f0c9cbb158428d8559100a2d4c3a181c50e16397259ec2870bce070459e4b4589a617b45a24e598a1e3c3a726c5d91fc5341e2238dd28a070834683820d09aa19bc0e085029a0f13543378d070761392601e8039047538de2f7846c876319bc78783b106dd38d61e183f89c67179c78b4e098e4a1be43044e01863a0cba6fcc5fb1d0d37ae1988de29bd3303c5c9817319510f4e1ab83d286330844144831d0631378e18e8eea9ba70efc24d4dd18aca39226e6c3eb0aad370e2238d929b4708442454da18e1a1b2475b4d9b8ab23f126c9c3bd0935344e55580a89a13156428d874b0e0a163a683c3570aad340e2ee85590a36111c1b283bd09c23f4c24d4d018ace163a67fc73d0d2e0a920dec4ed037a13ba197c32f1b35324e7e784ec963b0cd458e4c578bde18125fdcc9317f605b462b4ceb809e0e240164ce583ea076264cc41b07f930f60eb8fb297e70d146494bd39772155a5e3c5fd1e6d2f1611b8add04c502fe03780be97872f143004bb986be11625b0cfc30a5e13b25aace3303b12d4e2f685610a2a13ec371860296930ff41fc803f1c552d1630684470e5d2d062778d9509e52cf627784f307623654766901a966f17640a241bd837a368a51dc5eb0be628ea59ace1d08923b643a94b318a36175c2ac8b031fae09a43ab8f2d04652cbe2b885a71d323a1a595c20f1dd12c8e14381b916292c860eb85fd1f0e0b8c28782ed0c052c7610b8df8963309bc5814b15842a074c0d644119f0e36041d58e69082212aa0eac1d503592c4e1e38de6961f146c583cbc31fad1a4634885bf0c35080e10185309607158c2ac8fd70a363ef2579c9af1132056c5224aef8afa3e1c0eb850f1cb92bae2bb820d04f2097c573c2c504652b661088da0957f) (ReplayFast.packedGroup 6 0x81c2ec81590d621afe17686048d631e0c3c084e78bca0a1c2ff82e7038a092405581110646017415e85d30372114213dc1c714fe246c46082071e6d02d614385ff038e04cc19d8bc71bea0bac17681c504f6139c4e989cf0f9a273405a89cb0a26201437186be89cf0a1c2ff82eb038a37d417681c7065232bc54a881114fe23042f6844702b602d45458f73100a1d0c39e87170dde179c27d40b58aee074c17d85ff050e382c27380b5104509ee14385ff067604cc17581d31bea0bec7058bc70bca071c13d89c113a627342238e3b0ea61bbc25f8e53133509ee3588a77088e09ec1b6c15b1e1a1d4c79e427b838a0bb445e8781117615dc71d87570eaa1c5c37c86bf100a143c40088b906da174c05acde108a209ec05a4a77838a0bb453d87f714f215dc71d87570eaa1d6c38b86f90c7a1afc402834b0a1e29dc1348eb68d630bb40e385d9152a204453f88c1152215dc223815b0bda3c34358873d0696180c134850f1ee63ade1b685a7086a3782754c43d1e313a7629289d3065623b2745c1c713a629fc6ccc97110ee2302657c325065214945e38a90966f32bc3a940a180fe030c050490f8aee3c6a31cc3af0921149619483271235138e39e8c5684ef26dc4cd8b371399071e25d8d99038e243c13b9059088e18e4494427784ee071e6c181c71e4a3664681844709c621dc29244e39b063664271896d14f621dc45e4e4399a230a40b98ba29b33360c0e3842a9b2b0c8c30d4cff8bca3a1267ec30b1e8a237a204c33f08112b662fc833f1d15270e2228638933b3fac3974961936e3e0c494494188aa115c7b585568f6f10b471a429787860fda0e3c6c7038e0a5c0f046398bb20bc408684610dc21b7c34e87451b290a5e4ce85d9052e18e44b19059138e3e2c796463980ba06643db86390b023ed4106904512820ee42118565099e0cf438086cf0e2e100c2028379015636041338961038a3dea3dbc5d905e2043467e85b50b7633fc3024639833223741379059124e0c9c4e1834e852f066431c8297207e21dc82c9028852f066431c844700ba33f456c8fb50f6e1ed414b89231adb056c8274ad9888e33f40cc863920b22b6267ec1990bb20bc408684610dc21b6c36f863d0dfe1d146b684ce95b333f47218ad899fb130c46c4ad98986248a4cec05d133a21144598ad9105a16047da904511020f14260889f157e2cdc4584ad9a072416442d499d80ba267442682f115b220d47da88891d361bc437c8e9c95b3213482c886312ea1aa47168e9b20a9267602e9047133a16047da9045107e0ee417884c110fe1c247658c56852f16048228321052d2676823893905e2267482c8916933b13d47f94939898620fa0f0c1c703c2340c487d059138107860e381e112da22f443b9059139d07860e386c703c2111c02e84e310ee14942c08fb5208a0f14260894312aa2afc59b896a90ef056c22385d91d6d149679888de89c7017442382f109ea20bc2c08fb5208a220c1e284c111422afc59b88ba83c3071c0f0444386422b620f0c4430c260c8449482f103c1110e292892905e2412430881e0852f0a5c6cc4277a0b221720e3c877133a110c4598199050e17e47bc89c70bca0174191833f04ee0bec2718327038e2442271cd3f193e2b0c0d04443933a24e47548199050e17e42f2805d06463f2c649844309c6243c0e3c20d206e071c653490f921e0c9c137833f19fa3e3c64f4ea9850e17e42f2805d06463f2c649844309c622ba6cdc62f031924e64ce893893873d2c35a4939850e17e42f2805d06463eec6498fcb1272270a4cec99d1b36414c82a8e9b0de21be419f82870bf21794191827705da3a7662b84c1114d366e4ce8d9b033218e47bc90288c7318e474d4e918e8e18f41a64d9b9ef2218a4cec99d20a6366a721c32704de3e8c7214d9ba08e111c6cd410b81da04dc0854d9b850e17e42f2805d0646324c2718885898622126b6c3510b1618224ced047088e3de414385f90bca01741918c9309c6267248bc4c310a921de3638877122e29ec14385f90bca01741918c931f9629dc49cc44309c5245e49c88bd02b63a4448b830b0d5238b468384c3145924e66b682870bf20bb42f28323127135b622385d91ada056c6cd8e91850e17e419e8e0b0b02179402e832312e6083459190451f9609dc0db8fad038e389c0028e9c9b370a1c2fc815b0bca01741918c931d22146c6cd81af1d270af400282c29d233cc448a4d6d850e17e422385e500ba0c8c64984e31171324e71980051d85257e16b8ea890ef21dc7bc89c090ef21dc7bc89ce92730cfc13b487792e6185422385e50bf20a1c2718f791396135419f8277000a38ca437cfad046d078643786f11d360782437c5d90df239e4304851b13951b1e25790571d2221dc4af89390d8e06646b68e928d8f21bc42284251d4a156c17884f5115e20b42f185811cf2411436383b919260f6439e83630d2e3c9c279495f895e258c45982f1021a06647744939895e24e40cc895f1d27416c49a495f833217642128ea5099e1bfc34c86f912be0bc40868d959b2a18124afc92712be26461908fdc927321bc42284251d4a0bc445785e31cf21bfc26348779272414c74988772066415249cce93206221dc4c8893903320bc40868ed5051e0ccc7689013184540c6749903320aa066482d903e9d27))) (q (q (ReplayFast.packedGroup 6 0x13962f28fca88c70bb41b285d90d861b6c27281af0576041c233438b8976078620681e085ef0cac7a842df8ae20b7a0f0c2f7138201544c681e108c615bc2b185690ada23b41c589ce88c701544c685eb1c521d021c5c9cd133640546c089cb07163b7c4db42f783c217ac19485b30da20bdc4ae844708c61ac217bc32305ed118e0ad8f1f1e1a150423142f783c21b442d983290bb20bdc1de86bf1b92186c2f289690aba1bd446f870f041a2cc44b646f5840e15bc38d46bf83c2188431a82f70da216cc19485eb0d7e1bd47608e188deb15bc2b488df12d6405437a42df8a420b7c27642f780aa16cc17b895c8e1f15741b2857704f2411410683b91f0a08dc0d7809b0e1e1392368c5b300aa24dc19180550b660bdc49b41e183c229fc4e986d10646366237ac33b15d51b4653f8d990d7f015417bc5e505ed07860f086bf00aa40ac4c641e183c22b6435f8d030da2015457146bf86461afa368c055126e21dc43844ef8aba0d941de85730e821bcc38686c909de35fa35fc1e100aa14962578d5489df143c7ed44e39c5a1d020f0c63303c112ae1068279178909ee256861e838f1cc43778f10837b15d421685a6816b182c13d4055881a015405a81bd038e17ac35f8329065611144b088ed0e7636143608e5708d627341b6c3791b01071e02a80b5090e071c535897113a607e6142860f05e217bc22285d918ae1cf434b872f09ee13442698b5d167206bc5458a910c6a184c29084ee837b015405a8487038e06f42f581f90956258439d8d8506da38642b788ec895706f402a86b103f212b405a86bf088a17ac24381c70bb216cc1b688df040e15bc70c86250ea61b5c3518cfd1ab63e840be8cc886db0cec6af8b3f04da18d20fcc0b5037a015435f81f90b66257437a86b083f317ac4b081f90e7506f602a80b5038e1764535897113a611142f782f1050a138c0b1c60f0d46267202acdeb00a90416776871080ab04142f58287038e06f422285e509560ca419587cf0f9a23b402a83c7095a33fc31a857706da058c0b38fff1bae085401684550972174c4cd85fd1d6a27347d3875480ab041425583290656179405a8487038e3654476863506460152059cfb5098901562c383d5098a0ffc21680bd1a962f4402a80c90da2194405944ab837a041414385e5088a17ac2ec86270eaa1b6c37c878088c71d4c70c41bd820a02d44db88a108f206f21b6ce55128212aa0dec329016a297c223836c820b37ac05a8487038e041431a83231aa5041605a81c714d6274c2f78445050e06f4192852508c629fc082873b0d8212e4236846b1462047c1bd8cae820b15dc2f782870bb2315c78e8b2105da2a440828f73043213546eb4463838e274c0de80b514d623040ad84630e7a1bbc78c44638a4a0c942f782870bb23c74590850f15223c3c7b941bd816a071c53588c113a61e0c23c8a7e820b0cec2f284ad0c3e17bc222881110260a1c2ec8f1d1642143c5488f7308c606f415b812f08ae058c08247838bca111414385d902b63c347d1873d0dae1e0662b846105da041c19182be8dc707c40ec46bf92aa16cc4db46b190ba16cc42340b5896a02d233ec33b1be909b62bb8dd8816b10342ec80b504da17ac2b186b11382111c33e892905e21afc192832b11da04cc42e810d0c461d5434c86f9054a3db41418bc713991afe2f585d91fae2c3c58387551396143c36d85e309da0d8c79f885c8cfb19f405a46b1865216cc7eb87530dde1a8c33e895d088e3c1c423467d838e16f62c382a98c6a10aa136c1c713a629fc6cc81c714fe111c4e980b50bfe176414388c102663cc448d833b1bea0f3c5e382ed038a2d4c54840b5816a17641368e8b0bd616f44e0892911da111c178832b0ade38643aa86db0d321be4301850f10ba04341548465035e0d8c26f84f1139516f62f585b312ba237c103856f0816211a273c283060d09b605a85d904da16f44e087cf139e1f34223857709ce0c94099867d139a1afc7b786430d620f3c6f081510dc605647548e568dc7063405e899b166e395a358c60b0d611afe3058e110d630a0c79187551cad139e49489c10676139c42e9013021a30646048615182d19f619d813309ae36045e38291052633ac7158df689cf0cec0998e1105c20a0c0eb84e7139916f62f585d9065216cc4ae84470b7a0bb4423815b1f463c3439d87530c0638ec2878f8712d516f619d81331c220b8414181d709ce25aa2d9c3290bd60bc41428e4d09f71a9427d427b84f616f43988e5f09f71d547f244e79c762d143a9427b8a8a16ca136ce8b016b071c05a8e9d038e02d409985d904f627044e989cf11da111c2f5856f1c321d5c3aa87530d161c5c37c86ef04da13ec0c284e689f717ac17686030a1e2ec44e685131e1e272a273c56f0bd60a1c2ff82e7038a139c26b84d5139a272c28984fa89cf15bc2f285d309ce151c24a44e7838a1f343e785e5049202ac088832308a2069415e426d91da15bc70c87530dde0a1c2ff83cf1c2207d41768e31000a3c642b78e190eb618f414c834b069a09b433e8323181109ee05a813304f617ac35884e7088e056c78687531c32150429f849c89cf17ac2ec890d040e15bc3128e190e761d5c3a9868b0d460c2c0ac86bf0fee1fe427346b184f617ac41788ad0ade38643ab87550ea61a2c37c86ef1e32) (ReplayFast.packedGroup 6 0x17434d8a850b520ed41848a7d079a37648008a51046a178467f4309881a27444ba8919050a0c241948f25152d341e25c8a7c8e270efc2a443859c5a1d6437b8e5f07090d5e286850b06b62af2049c5f9151e1354407880b0b020cf410685570e26099c4ce8093167a178c0c382eb05c21fdc32183568e27071452884c3145e15ac2fa8a7d081a27445178e0d0e261bbc68388be9baf18d430e4dd18e0638fc3138e57145e15bc2f98a8f1232387c5344dc78ad638326ccc5e1021a0a9a2f4c5e90be21d2c5474d95898628ba355cf1914a1070e72f81c2861f16ec2da832d0d560c3a160c5e5007a00ec1604d938bca3a4a6a3c6151a8d1ace359834e800f03bc0034d7f954a1c343a18d9d0b6a3aaa6aac41b099d198e0e28662823f047c7af4d4b9c823b9a4dcce9b087b10f44dc4d2f8bd623ec55c8a5e9a4736141c2c3290709343e2f988a89a130cac7944cfd896a29a21c2ce3f0c4e15041c2446f9fa211ba678c4471a1d2c8619489d093b30cb471f49d78ac638fa4eac5110e5127362888b20938b0cfc731467189762a02331c2691c1d001e0ce8199021e197433186710c8e001c0af430b85ee367c18549b98ada188a477c3bf11dd1b7620e83bb0db926b63a08fd316c5267e17885db0c050a5614a89cc91df15b459a48618ac62cd214ac8ef137221847208d85052a275445c89d9135a275c4cf8e9b097627124ebc861052a275447789b91b0a22e426189d8852b21846c288ef1372275c2f78d8313b23ad4311899f052a33c2558c32b1561263e2f5862291df13044ec88ef131e275c2f586230ea61bbc25a8cfd1389340e6c282f699ff04348124cfd9d3626b2678c4b9138933be011802702d5263e26089d90ada23be25f899e852b15a42b6899f0ac627542b788ef052a263c7418e4110c31bec264819910c10a562af853f078610b46578379052a1c243724caf817a1062007c6690d0a003a649c07f015930ee1a38d2e98330f0c21683f48e3b183474184490e390b5e02e82d68b4710b42ba85a2982f085c77b4bc58892394a5dac15b1fed09862bb820d04f2098411b4bb18e161a9a423c4d5108d0d9e1d0836696330cac58c49558be625525b1c5dd1e8d0e2e2f8838a954b17746bf41d585220752348c6330d21200e1908aa4834f069c401429b8bb60a6a13fc55d04fd140e2bb82790a0514262fb85088a8b1bc437b87311cbe151418647098dde1c22409c6db0df2204a5a2c51b166d09fe1b2841d04fd2cfe28d8a5f1fc22cde2b284230b192c862b0858c90df15dc02e897304f20834191886e960f178c2ec86db0df22c1a587c3630a1e3ae2583cec51b392bae2688bb514bd2b8e0768cf09523081c1834a8b8aca108c74c4519838214641d882bb00de00a408b4a858aee3fe253fc575083129ee2878d9c94f3108c2c84a77884a156c2c84a6789ae15f46ec43cb8aea0f2a1eec58d1f720f72391cf0f1f921c8a184c15b0611297e2eb8fbe93cb1be427d49d3884610944f2492f884a24ba4e5c56d0eb927061068bc4936f160c131499d841a15dc13c825e8bcf397c3ad86a91c5a11242f38e1892e31454394496182b6364a39acaab0e69257621184c6928b15b44a249558ada3862130cadd04c1204e2ec8812928312b430e49378b0641123afc1c10ebe19ba494c5d91ea9246e7cb83fb075a10fa48ac04b009206323a5c5e305bd10e61da84388dd3146c374874a921b176476348fb8bd6392a46fc56f11771c4421e8e1c9173158c70e48ad85ae05aa0e3c60d0c461d540e3875290ef0c8c649484789ae149c5b148238bfa3fb2409c445202120062ff8dfa8f9f15c42fe81f88d7f17bc35f478382da309a3a6c32d0ade081c61d46bf8bb211143248e7689fb10f424b44a98e621bc424a4255888e04342ec828502b6095424d85470a86371c18644a18e9a1d52235c54f046d11861b58360882336143508fe4871715a427e42778a362a1212ac5d90de21b6c23041f98bde111437386f908d63b9478e40db83e6036a0f0c783126d015602a8fbd03c1015612a81e10d7e07e44db85ef00ba01544e989610e76361475a899b05ee23b41068ee080ab07e402a898d0d7e09544b087430e1609dc4768d83139e156c6e8427783f2017435f81e1041a16047928ee10aae18cc25084a9139e104413b41f987161afc24387cf0b6607e453547cf80ba1f3c12a81e112e225542f58329088a200446f856f1c321d5436d86f91e3a143c2ec845d201a0d8c75c89689003083477089431d6a1d54373846b06f20dec6c0896a8fef0a4467747cf84aa015450685b3126d1c3e30a8d228a333c3c1d881c10b3e0094054823a84ab07847de838b0bca0c8c30d86350bb21fdc3e7870f1d3a1fdc19185e50f9e0d9402a81e1100201742278487050e34fc6a3837506ee0954014807715ae14623e7c38b0646078402e844f0bca01544008487050e17644e58a8b14ce0ca42228d3f06761f3c48a4801850e0ec47618e3300521fe617d81168fef078402e844f090e1794191838b050e01542ec8a0d13fa263422283291a7e0cec47d87cf840e15bc31286d70e7611847978c568f9b121c6bc44e580ba1392231c55d08c51e0e4b6841f12851e060b68c0c889f113c2ff86c28deb00f401d82c28da315b41dd871a8d8717947bb46bf896a0782358c5671a11)) (q (ReplayFast.packedGroup 6 0x2964519896e94d30ca414a41c989ae07240a34a59872a1ce2528c13715c5196634486589467402c5784a2f80c20682509c4d50749282e6d786b893b703d439c8077022d194e26c896f09aa0dd204ec653013927460a783b3091d25be5a58b470c2a2cca48cc1870909023e024808e8cff03bc48c42bf8b9e170411582bf0cfd24760768eb0923304f408746b78d6e38ea19ac5130a2205fa18dc31b009a152c2a983351ce20c6a468cf0b0d1d0c6e2e7831a811f00ec26d84d9011e03d401648bf82e62a8243bcb5b07462d421b8c4d509b20dc2407c1511bf90c6e18d816582c20594710480d82861fe2404cf9f201107de0fb81d88ff3171c2e784d709b60b941268c768e9307dc718473595860ecc21f46b38d6601ba391cfcd0f251c6646a8985021a2972389c8d51192144c467470f919e235428a88d28d6b15dc70a46b380aa294a1c5c48506f20e2a355c3b31cdd0e2e72b871507151aa602a806e8d1b00ec01c803d17ea2e040b98c808ce30cc47238ea703ea01a46f182fc8be3340c39d43398bd617646a583388bd31fdc6d645e79cae0a522dcc3bb149516de2f687488a3315b44c744fb8af217dc7ce43578afa075c1ab904487c309bc359902e87b7351c6b243b18bfe0a442e9435f8e1e34c2122c3471a8904a6027812882ff09140bf84b5150109160bf8a8100de09142568a1307621d6431d8d9706bd091624382450c6a35e21dcc6351d090ec61228a9d14e205fc5408eb506bf12e451942458ce205fe4688245153a18d40bf87530dde0d7c0ac815b0e3e276a1afcf1914b10a9e7b78f9e848b234403782a7042f39046da417f848a395c192832906562a644ed891d051e3d6410b857d03ae2f1c0bf8266860b112474042a78982130c5388bc5146509860b98b8c848b38fc3138e3b0e0615bc2f98a991466247470f8a70813711246e940938db6412a037c3b914a201bc1af8a7d095a024c2f0809a81270d7c53e806f095a024c04dc97312dd024e1af8a7d07b62a5c20689d1050a02d467e406f848a25bc20689d1050a01bc1838e5f0eb60f6c6e88a9680df294420689d1040e2464130835f14fa08141828a9300ba3b8451782790a8e14ec45f824512de0a1450583db152e1784086806f046a06bc15386951b0a255467e406f8aee01741af8a7d01261b2c04d823100de1cd41f0841b20460d8c1b2861309e62a22130c305152609e42bb9045117e10344e8824512de0a141ed8a9704c23e1452881af058a178408685e9054e1a6427d4245860a2a4c50580930d9610344e8832314a209141d8853b0a8e081c1f08919013613a21d8c3b10b6e28ba1d8c40d13a20c14549842b0646179450583db152e1b442ae8a890762070428c828700521fe416145b786be341a290c5211c2d0c161ed85870c6a2a5c45f840d13a2282c2ad835f14fa024c365805d085625bc52882850bc2043405a8a69060a24641068ee1145e10dc7b4841f1a9e0d8c1b28c211ae6185c544811d1bf63ae47e180770bf614ba182c40d13a20f6c2c38635085625bc1428a51152e178405a8a690ab6081c3a683050da217c42878a2f1e562a3a2a4c6331e490f8e2fa8dc687b70d7c7f843b986be29f420689d1065212ec54b40b5888a17cc05a435f881a274445f815b012638b4355434b865217cc224815b0936179c77d434182b63be2037c0930d96026c1ea834106c60d94544834b00de178c1848dc88697024c365809b06820d945448fdd01261b2c04d834106ca2a241b185e3061308c4279406f8bc63ae430a84f306120704037430981c62ada037c8bf12de043418480a900de0474605434187c614e41ed4309917e009401083b1023625bc0868c0a860b25d45d88d008603135c26a852c848b0d8c1b2866f1511065e73181d88127065c1848a930eb21cac354840d13a2024c54b8563065238ec1838a91151e081429d8ffb1231024e0cb830915261cac38c86a9081a2744122896f12ea246445f84c1068229a42618a2f0976159453e815b061a081429d8aef151e024c18042458bf20c245498719081a27442728245064a0c9c2618919145e13042c0904514d20d7c55f8a8f167a0c063948511151109160cb86a9081a2744122853b060d0916191819706122a4c39586a9081a27445488307123208142a0833d0e462bbc5448a8f0a4e14446a14197881a27440cb8301061209142dc8a930c1e0c1454b84c3145e12ec2b2871314f90c160cb840d1641091620689d1050a25bc1418a930ab22a24215805d0646070431a85f91b25065e20689d1050a25bc1418309152616dc54b85f9048a065c2ac8a8900ba21da122c40d13a20a144b7880f1016081c18289190b020cf42728323208a2c8c7138c60832f16dc54b8309152610344e885b90e561ad4346860f101a20240cb89190b0241141dc85490aca36520cbc2850ace09bc680902f069e0d2c12382450746078c0648141032d16de2db830915261d6470d43098eb210344e8830912de10ac1918633152e0ca471d8a8f19fe16dc17b891910de075c1304cff861225bc2f2805d0eb210ac3198a97081a27441948e3b151e17f414385d30ae225cc3548a911232411443784a5095d0c2620689d10eb21aa44ba8919041a09e41848633152e0ca471d8f17151d0c26354840d13a225d448c8577208a09e41068285117e) (ReplayFast.packedGroup 6 0x1f6c12a820d04720dd43ff83230f1a1f5422387c502b60ca4142845a853b0dd41b8802f066a0a74178806b00d20bf401d806d0fa21f2474787d30a621dac28d810d18090a7600a85b3053a1f8219ac371002a00e401e87bf041a3a3c11a83750f8609a43d8832f86522c0a12ac039007e0952160cd850a3109561e384ad07f5001e00387e706e21f8412a8fc50f920a762eb80150bd60cdc19486270eaa1be430188050a1e123212ac2550f920c8419742558fbe1dcc1de801502b61264716875911f63a3c3f2400786e200543058007005e0b042f585d9053a01ac0368007005e0b041b8803b007e09543dd87fb021a0d9474784d90a62307212ac0150bd60dc430587410de21b6c19a87bf04aa04343e889290ce21fba19ac7410de21b6c379870d0bb20d942ae890d09c233c4287810d1f0e1f0214ec06900ce01ac03687850efa3f9c2688365088e1d044d686f10db61cc414e846485830dc440c87c50ffe17741b284470e821bc436d8465021a1e32017c32306d9001e21d806900da1244003803b058200bc6138615066900be1b8803f021a00bc3df42c186e200fc3c2802f86ca0f6a003c06900da1244354849306e2019c01d802f007a00fc0358299050e0db416086151f3e33345af849f09461b0c2fe852d1af6309c6b28ce118e20e840f4813d000d10ee1b8803b007e10ec40c878d06ca306c0868d4906461f1221dc97306e20f5400a806700da0834747805d066a3b8421d83210b1e168c08685b30ed5168e3df87c30e0a1ed22c7c03b007200fc5b78ecd183514461de8b3489e3365c6d2851889b31ff428d87fa896306647308bc488b73fa424b444197de2df4628410f83322fba00ac10f0856043c0358069002a207c3e382fd05e201a403684911a710cf65b68beb02de2f82087c0151d1e18d204ec2f11a69005604e810f002e005425d816a821f3c940878e8f02fe01a4033806b00da0dc429888190922202c7c3881d0a22130c21f87dd084635ba181c37b1b81043e747809d088201a4036810f0fa60cf424883710c1e176401d803f00d601b429888171f0e134440d85ed0a2636746128d6318de357439e845b06061cba087c44100aa01ac03684b109b21c9437f806900da1244278851b18de00e45d08081007630940778171007a337c01f8d6300d201ac26484c7027a2b7c3278661021e231414c82fd1a6d13c60338039007a00fc0368f870b1e156c27887d900ba0cd47da8615087e0ff22c7c039007a0dc440a85150ac208347f1858e89b3110437c84ef09b1154e1b887d089df17b428a8d9c89b3176426c850f0a363e1c1b8881489b33acc26c84c10fe11366035806d1f0e12c61b88530891b3e1c3f14441867a1f9c2c0806b00da0cdc31983710fca1f8429885d71f0e1f8c1068e5c866f0bb417887b9050e0b0204ec33701390dd61908334866f3d640c083370bf20a3c034806b05ca3de417e409d865e0c7440f87e900d200ec035806d0f8e0bf439182f10ce21234600407f80fe030c04e8c9286e3178c816436d8bca0a1c37a4335841a06da15fc04d009215542a6826685373d742f28ac683d71aa444940ff81fe219c43281eb10b20a6c42a85e51076215c258885b088e0bc419c41eb90ca03fc43385e5107607ac42b429b90ca03fc43385e5107617ac28c82658eaa1be46c640ff90ae099443185d50bc618cc432885f0976216c07f84ef10a50996432826510aa215c14d85e510760bc42ea85c10ab2146c6bf860910a61d0c7da870b1a020bca132c5e510760bc442e85d504ca0a6e2f1885e84cb156428d8e09168907ae2f582f118ae1cec6c286c105ee395c6e082f303b70db414a40ff888e183426885e5107603fc43384c110b217bc14d86f11d36245a07fc4470bd634bc4dc8d4b10c6215439d8a7b0b4503ce2e385cd090a0e9c81a40e989ae136413240a386a60df2028c0510241027e3438120811f167421f407d92de402c4b784d509b22bf451984d709b601f40ed808f16b6027c0f681e903c62c6c588822d01d2028c0ec40e9930208ac45f8ac0814708ac2748440811f01f404788c3013f2d6c0f48b0080fb25bc26a83a5011e0bb404f80f3155228cc4b78b5906e22d44069887701d2194c1ea873901462b9407f815715b6193c322814300f9028e4b78b5906e221dc04f8aa9011e0bb407980e90ca60f545198b5101a601dc7b3807d159a19040b9864d0145055e0b7815681e700cc01a803114b22a7a074c97b05a603a204fc96f14aa2d62047c96f16b2027c04784d509b20dd41f98aa8813f171c2a985cf09ae136c04f81ed03de07a40f18b1715f62c2411582bf02861a0204fcb2d03d6079c58f8b05101a0afa047ca33066a25bc5ac837110ee023c04f8a33019625bc26a84d906ea0e941ea8b4f008e1cfa04fca3312de05cc0b78ad113b62ba2047ca3312de023c04f817302de2b144ed8ae0813f25bc5ac8371011e28cc065833510ee284c04f8b26811f28cc0658031066a25bc26a84d901e62b3439c8375074a01dc1ea8b4d1ece2b4c572864f02de023a079ca33066a25bc5ac837110ee284c5a681ef146605cc065896f013f011c26a84d906ea0f5439f408f813e03cc0408abb011e2b9252ccaa111862a8a4bdc047008a2c3219ac1411651072602a894c828f135c0a381c9066a146c4bd4a3392de))))) (q (q (q (ReplayFast.packedGroup 6 0x1af62c18cae8d57056c1868e650e211a3e2b189448d1b012c02682e08d0f3b8421b43df8d921bbc31d83de8d0317742f0897884c3098464f467f884a10744444671917a21c420f8882805f00bc4c68423130d198662c8c6d0b1631d2061cbd501862e7a32cc15b1175116e0ad844908b516ee5648acb02d511ee35186ef02b611ec24b85470b75195e3ac863b1b7116be2128f608933066477941058be60412130c26118110f7e1de855b084a0f7c24c44f98b5e13e2201c70b0d9e108c59b8271080a100c1ce88d08ca70a14183423984d208e2258c423096119066c985e500ea07ec5638b0a8c7317643024637960e1bfa318c6db1e7502d62f08285016918961c382948af7361445c438783ae0e1a29ec3291c32367c7a2435986b20dca02bcaab00ad033e0678afe87bf132c0b783de882f034c3028601082e3bba254c53f0a7a12a2271c0f102bd0af67718216815b138c10b409f842e189c71f8e2d1e69003e14382bc801700cc09e80d10c6d00260ef800f0caa02b4004800b013d0e1e2bd8f75070e02f419d8267043208542d1802d025e3d4a305c4730989085e3ac8e3f0ade189c2f987031e7a38ec30587590c4e16d471f853f042e1252305c8cd111622a470f88368c07015450d45f18ae2155a2f4c34f1cea1c9a009c045002601620e5c48d0cb2072a2eac3c506c1171e39487151d6916ee2dd830c80a303c4328866500a21a3a2b5c5f506f615ac1df84490d9a100a003c0070d550c6e003831a82cb001c0b24129800e04a22e0c0070bd10f2e00383ca8b47001c3fb458f800e36fa2b9c00719d50ae600382b88abb001c8014451800e114210ec0070439154e0038e668a6b001c7154531800e3782273c0071b9500b6003802c80f7001c03d44e187c61c544aa44db8ada17cc3118da51b2d13662c0857903b1065e792819686af17f41ab43b189b60ec2187c56f061d0e662f08ed881470e6405141dd82da19fa02cc1dd00b11236062868e8187030c6494131852604c215ec5e505790b0e2f282c28903153448d44678bae1ba2232ccb317e5117e1ac8afc81970f5c0654459995a0d14694443b8bc23d5a20bc1410c09102e3a08fd315490f6e20b84130aad0e3600387f7079d0df60038e031c890dd61fd83f9075a037421f400d8cae1af4057800d06f90dc601880c30c6d0db60a7863886cb17fc0998484866f0b8479082e482af02f42c18e8c8197032c0ab4305806600c45b4429b829e0a6a171c5590bde2cfa155c5ef14bd0a3621286ed1d0502760eb853506ad01b66098173172d01ae012802902d501a60348cb506863272034c3491875019e06e8f7e807f084c0528234807b00d47a440398bca0a34161402f884a107c4cd401b88ce16bc22f40178aaa0fda003c017000e01a403680198922354a003c017005e001c0338039007a01ac31982810475005e1918017005e17e419f8631000e019c01c803d00d6153c2b98374802f005c25d802e802f1854034806d0922005c04e860f005e18cc00c806b000e006c0ec85f905fa0dc40338039007e0d9421f83fd067e0b8c170828302660aac1038327066e139c40c881d0fe61ffc352894f06090d96261802e803700bc1b8801b00da0d943198edd06da130c1c6436d898200ba19bc6c70f721f9419b84f486cb271401742ab86e2001c3d687af0f2e1e6c3d187a70f3a13442eb82850555005e035806905fa00bc1b28613000e005c00d806b0bf20a3c19982e505c638c46d38481097611621b2c06b00d20bf40178007003217e4799828f066615e470942ab8bde1c7201dc10d184500be01d82ab005e1f1a155c03b0f260a64408819900d2019c0d082ab00d6207c17e82f1192e185464d42ab80762044034806700d6207c21587c705fa0bc43c981a10332327214ec27f1c0e3a6a102c55909be340201dc03b053a0aac1b283db04090d96003806700d600ec140803d1c490aae14e800700ce01ac01d828106ca00f458c82ab1c4a154a155c365053a2c641b8803b20720f6c3df429d80760d940bf832b13ae001c033806b00760a0401e829d1c4a1f5214ec03b06ca1d4c351897507b61f12102c5eb00760d943e987c3036f0a143a6403b86ca00ec1b682051c9206dc13482110555095614285eb0e99081601d8e4904d20db412a403b80d2019c03683230642081430a81a10922027401d87670f7a043e0cc8cc8807701a403381a106ca00ec142874d0bd61e34037810f0fcd0276035806905fa1f5404e87b0840b0c841b2820504d20a74155c7d50f6217ac178832b1b6e3d4214ec26904ab0d942b7832d04aa070c393425586ca081c2b7832d19061d9c1a781990f790816035806905fa0dc41b2856f007200f411a8e89040a143c21d832d0c4a1c1c15587bf0ece1f142f5840b0f76095414e87b885570d942b7832d190600ec01c82850e9a16b42f5878d05561194246901d17e1123608687e688cb00ec0c783490d1a0a7c5fe42ab85562e2c0b9834c88770d943ea85530f6217ac2eb82f10be2180a1b2c02f06c90f6e003806700d60c8c1408e4886cb0d94003879700d201ac03687af05fa12441788d2486cb001c19087a1000e0d943d74375850208d21b2c0070f3616cc3cb433582660b8214ecaa50f6508e66db8e3e821f04340874015870a396a003c015007200f4003829d0fce) (q (ReplayFast.packedGroup 6 0x2a521fec4650f4e33e21f7cc51197a2efc65c80a319890ede1db83b30b4d0fa62ff867c878b25d47328e9a876b13240cc88908613066443540b78aee02dc13142bf864e2a4213bc4471c5e3a6a125cd851b51052620e8f62805f352c37d401188f60ca43a9809e8017002c008857f0982135426b85870c6a211c57b889704ed004601784bd005e052400585870afe004431a83091dae08bc1918fb520823d743868e4310f621cc6978878805f13040088149001609a42c3822f0642092c31a8ed7005e35ca125c63507f9004625a84750c2e37cc005857f0292161c2578221045e0c8c190822b15860c245b080111c2e0cec12583f71f5e0afa197c3ef180d092e1d783e906e6092c0358476857f0afc3b040cd8afa257a017c5870e7e0334017832f0cfd004610083b70ea2004414084f307d20ed20b2c16507f1033606687f7084627a2184cf4300f212420b2c3c51d9d05262c3800b076612fc7ef400b80ba002a066c4250fed002e066815301b2002a061cc210186282c62440cd8b0e002c1db80d900ea14bc2fd814902aa01843e180cd0c2e12d40c2816512be13fc17040cd8e66002c3e18587019a2f0c01e83f30c2e0c22066c7c3096a12bc00583b701b204cc0aa867707aa0332120cbad048230b21f7c173171509c63ed8bfc819b11a41f78c9516fe033413843ef896e30fc5c383ef18b112de25b834917160fbc62f44b78692310a091c6b9024603c45ef427197e22dfc62987bd1871002e00585870e69002e00587c3007b12d4257400b82661ccc234847508e612dc2c5804305361f1409b86b90cd619947c687c50f6a0e7401e8271001512de399847507aa2b0c14d8ea108d2162c3e286b90cce19343e384b70f691cce30a87c2801b1ae4006866a807b346c69080d3074600f41188cd887df03c41f786670c9a1cca3dec6b91cf62bfa1fec7bd07f91ff62d182e48f4707cc71147738bf21dca32dc13d0cb517c626b85f088c30f1423041f183e21e8a1bec68d06f90f762ad83dc8acf159c734409d8bfa02723fdc5d715d51fde518841f14190dc61d183708fa3039c21f447788ee063239ac4bf0e691f0e25f85870fee3b5c5e187350f8501a603487d11a211fce19087f28fef161c40347f38faa05aa188cf7d1c21059618881651be51f667cc83fa818f32545e080c70fb1138e04184e28f7b3b5c1d787bd20811fc661b8bbf001232223f7cc0f195205b463247e997562d9c0b88bb6846706a411947e799a22e8c0b78c728fcb03d40b545558aaa06b429a4751876e1d423f1c7bb19291f7e06480d5179501b60368cac8e231f7c3da46519d2e1c443288be48fc30ae416147df8f8e05cc3e247dd82aa12223edc173170d1f6664a8bc11872002464547d580ba03e23e9ccc7173e05cc61047bd87fa3b5c1fc83c506e51e8611485568cc31ed433087bd02da1e823e8cc95068a33ea3e4ce630e8119460b98b788b17313461f858b1891034606886508347068c009413b818e04ea3d9c7b319511f1e5c38ba50b162e7a3a0cf250e811f165fe8c2b0b1630823e1cd731a3e162c6be45818b0241123d0cbfd0b1630aa220c7a108811f066358c1f02da33123dfcc2919a205b463947bd8cc21ed40b68c208f772ff40b68c588f73307c5ce817118d51ed66e78c948c0f0d24654413b827600222cacc8f0c0e16523d9cb9302de31923cdc79b19551ec61a18c8c8f5f15441fd41cd839a32aa3d6c2871615173e58582bb0b9e016a0f4c04303d1011e023804318651e9e1a38d2c8f47069426c47a196ee2f8c0b78b6e8f3b379c4af479b972a05cc608479797f20d245ff479382aa190c247467f93a628ac4e9841f14110fd61fa80a8839b32342c58ca48283161c0e6413f828204fa338c5870ce219fc2118868839b073480b4609844a155a303c349068e34aa2d6c6070b5a18223b0c29106f915662ac85d70ec2297a14fccd719ea0a7c5fc477386663d3239fc71d00dd17a613785e88b2340f42c841ef8ee62faa0f4c0470e7d04fe09f8bd902762fa20f0c58703c2108c4974031806600d40188b6a83cf07a40f381ef19c51e3626186828f0b305407e8c468e8317e419b44278b16333a022c043008907f6297852703fa13ca068c0d1084d19463288426828304f40a0465181aa1d021b8c39b197d02c61b88651016101160228041175d07a666d81e91a751df60f381ef18fd1dce64b829f18f11dae0c0848484ef09dc037413f827e04f409b8c2e8dab013403d439d8daa35d41ce8d688dab0e8c1cd8d6a8b2b33dc1a28d0c8283050409c8bda8b27012406b807a884f1b542138bc884ef145413b45338b2a14cc2c947678afa3e7239cc13d0e711d060638bbc8e7f01045d94739826e30d232dc13917b9103e20782348803010c06a8ebc822715441fb40a38802044c32d80a28e6303d44564725924a256c19688da8673111c19c47238d52293a38ec17f084a108c4f347158bf6121219ecb750679002612080088e2305bc0b68b708e1b35cc5d183d71acd1bb65e584011a2d12a63768bc4838f12a40e3458d88923b245e244038cae1462139c27308050c6e18d8c1687b3156c38586c907b22c3c2c647058bca135c2fe8f76876b15f482240078092001a047c3b5011d1bd61948ef286970e141a545e9864e17a2374ca4b0b16171a363c74f1171) (ReplayFast.packedGroup 6 0x664183871a856b024c15a84110e450ad615a8734812718d40cc857b00ba14f40498983127a156c21284cf0e021b3c385902f093a238a049c6350af6066429e809300ba121c5ae86030b8e10943ff8d71041a1a1a2bdc1990af6066431a853d0ece1fd22a0cd8d1dfa132229ec4ad1d0a0f1c2e184870206333224ec20d1dc20d5c4a4852912fd0c0e2fa8302882306643188411069614f41de8988882329142d789ec880f1644265430783320c1c7da84070bd218c452d44078c62241a183c1990c62292452d84b1143d0ad602e8199056a0c1c7da8541156218c44734307860e3ad445c89a0860f1d543a986db0dde10ec4d48bc5132d0ad62f9828506960ca40db80b50c4e0ad42088a4512021d4c35787210ac608347da8ffb0d460d3c24e8a43080e0c1a049c9dd132a109404989b28fff06642f48425120e024e049843a8feb18c44c485af135d1d9e0cc85f3050a0ca42088dba8e6b06642f986f5124e1124392cd4b1b751bd60cc86f48e470664391834b125616bc490472392c616bc49a457b9de6132419486fb0af624aa38dc9b30c6318c421d45af8b5e22e238cd0431ae11ba637489e3084a288a374c42313fd1b1e21186c68da306d408d84571b55072e0b481ca8953108c25441c3865a070c54841eb8c1e121c52481eb0d732ce435c8b568a8b1124142815b0a891afe38c8c228d7318545ae46b7817a406a355c9c9036e244a15ec953124a236c392815b061e0af212ac9b51212095453145418be61aac2248d4b0a821b5c21d89ae8d57271c0db89108d4f200c0c2871e8cb32a0c52e90191bb610ea2a0c5f3050a06dc2a089108a2317cc28881b70cb2244a288c9c90a22264a301c60f142a07ac4fc45c78c1e05fc0f58a5a87bf1d5c3a983df0eb115162a290268b7301ac346816b025e1ff2213cbfb084e1f022d4cc9b18ba300a2b3c2eb05ca190c298455f8bea17bc54d411f851e047a21ec43d1fed156658a81d3045636f412c40bf804202fa29ec9b310c226ba009c7f52072242c009830d14dd14e674d8e2d0eb21462270c51b0ab1082e2b6820a82c717cc194816312a912762a08a18893716cc0bf446f944a16cc49f409b92a22974524809b143d058e0b187528417056c105444d869628a2225c41f07b1026e2f7809a8873081c196871a87c732b45cb816f18cd0efe0a1833c870f17ac2f989bc861b17f43b38386823f360408f8bc685470f8c14a420b877e0e1455387da841307b413a41eb850a07aa04dc44902b6202c04d41eb821a1afa045c1eb00ab022c82c808b1b06022c26180550871004e28a85ed09a6183c2ed82f1050a267c29c8b530e7a112c22686a30d2e0c34151820b0412004a02ac08b093a12ec2fc833f00de015429e89ab089201bc2f7815b0abe28b454684e1077e0dec143849b0de61bc438b86e708dd157e0ad844900de015430183bf09361bcc38b8971149914e62ed8fd489c3056c516896d077e176c14284e0893b10e404584c301160d5c2bc85f7097601bc02a853d089226ac481815b064e081c7ad849d0d4e14e41df8a2d04de159a29ec055147d11be23783e28a43016c1fb408b811607aa270c5450935022e206808a891706bc290431b99ca0baa10ec3c30635072e10e848a81171ffc359808b0d5228dc1a58a3e81171acc0e5808b095a0f1c03787350d5201744b9890f0d71022e21c81cb00ba022c48783cd0d520cec1ab8a1b149a267419481c509c1022e74e86a90116240c4f782070da212e450d41cb839610e63548a36839710e42f986a90e4618d419d808b0ac60ca470c8d4516861d5c385820d03962bbc77085a883970ca40e544078a8e1ba20e5c5f300ba37642af8e190eae1c5c3a984ad12e63ed453383c70676072c0b1896d12d6250c1f189d50b8e07144b4850f1c2e08ac118837504b1072e2f98e190ea61a8c3ab86cf047a293c50d894d149a171c270853d0ca60dec0f185470412101c0e586b68b5327bc50d8a4d083e16e20b1c44502c510e603786a90e4618d448190390856253205bc577067609e473689c1016e02f430a85a908722a122a0c15b0d56150445d480b850a176c2a2c60f0a89026e0ad809a900b0c8c76147ff8d5226aa35bca4d146e286c37486b68c970154527458b888a192a27fc22f0f4213fc2c547f7850e0baa39ac5eb0e691fc62bb868289db13b427985970c11058e2f0816282db304c656816d18cd1e5e220861506791d463cb816d0ea11f96190861e8fb70ca48078e3e84e309c464a47c798c230240b88b8c8f8b2e245ff817118b51ce634687fc8cb7196c39c8bec822701f41b181128f871a3417287fd0ba217523d7c07d06c61eba3decb55058915362a685a68f6311ac2d347a78a9e169a3cecc9f0f62325a122c2451a151d468038c548e7f02243f247358bde29aa399c037006a31ea386c46b0f39136e6658cba832b16fc0ca443189b6222a1b0c3ad074e0d82217c42f08622b2a35cc94d036e240a33fcf0502163d520b1c28502c519f64ad8979129224f436e8950802b112400a4677841e00b22fdc1b91b25172e2cc85568b1715342d4452f9f5e257a27fc2290b96400225ec7f106922f346748009188111962e585a883cb0cac6c382f683bf07b40f281df19a90ff623283fd193512de2f58329050a27946c641c7888e071a23bc9cf0652))) (q (q (ReplayFast.packedGroup 6 0x18cc30a8613087e1ebc07c895f1b4e2ee41fc40a183320f545768beb18622eec0c886670c9a32a40508fad0c2208444af403b80260cfc086803b0026398c0958dc5023a01d43a0412b80aa066403e810d007606ac034822f0ca1043601d807d00260154315862f122a04346e2811b005200843fe410d8332065c3cb8615045e0ff201dc48700fa01540cc8ccd002617e480986431ede121c03e80550332130c25d80b70c5a043431987970c2a10fc117804702560b4c56a850b084e0e4c01d84db14ad011e30a84c30c6610fc3e08797045e2fec06a86130c5a0cfc6cd878d047a41141068c3d04be08c46f683eb03fa14c439980471be2109c6bb8135041104365768c4f062e0cf43f78beb1f5a0fcc1f8810d0c661844113822309e62bcc10181cc83d71dcc4af40a181422dea0d5c459193d065e3ce81ef045a0cf208acf6f1b8a053408a856680fb004c26180b702ee05ec0bc817d01ee006c15385f900fa0b8417281ab0b8a1744149819709b214d408c863303d618543d0811107f21ce40738361087d07ae03e82a71e363e6c7c781cf02ea016c14f41cf9a4a0d0c69f41198296046203ec55100fa20241b18efe82eb2fe45c2817118a902de02a80130976066400980b7039e0a8c0f584370dd205d41538d3305e228940bf8a01067e15942ad82731ab107ae0f582a3839e02dc0cc80130c6610dc374826d054e05e426586fd0dde0d7c1788a2514c62ed43b989bc84e70d0c203426d998a185465241cf816e066400981cf04da10dc15182a702fa09cc38e8d331ab20d0c7928f8f1a350a8e21b8cc70e3a0bc464e8793199909b60e781eb95b2004a0e7c0b7002618cc0e78f9b086e0664139871d0e31073e0cc8487199218546534175886e1ba466340b78986004a04dc5770955024e31d8db28027022c20680128037017c51740138126066400984110126026c0cc801b0126004c0cc81ea8027024c009809b130a12e44ad8951088a17bc49e89490cfa18dc6cb40138136024c0cc8013003726fc5018a7505e228f408683990d3618ec33c86df099e05d41eb801a8027024c00980b71366270c4ef40b79d7602dc52e890705e217bc3028ef512e902de21d86d70dc21a8434e89751f6e0e62009c0130136024c24381990e3615dc82283d1041a09e405b81991992103c28b81af0d7e13dc2f78fef1b19026e0498199039e10440e780930332026c4df8a6502b629948278a3c8137024c0e78199013609b4139c5ef0a8109b64ef8a8304e60a1422d41eb9d761c6c32c81eb0bde151204dc093039e01740cc8fb50c62026c38d41cf8126004c0cc84ad039e24b40a488e3064e121c12accc902fa356a0e7c013095a024c02e819904da09540e789bf14ea3e4c4854255821a121c3688c22839f017425681cf04da12e41e3825504e60bc42f78d8d0e861d143a387170c7618f41a882a30ae21e846aa901e8547241c193823f05462692139c9df064e247a12ac2550bde297212aca5d05e23a446c641cf839e07962438ca68127103404981e50e6a09ca0f2c1e50126066412a893312b2100c25c893e84ab066425c82550992272c37e86fb12461a8c6914255927609544a341e58126079415a873505790ad60f2809303320ad44ac84b9139624fa15ac49906560ca446b41e58026024c0a481e504e72494008895283cb004c0498735029315dc059c3c72089024e20680930332052405981e5033217cc2a085110d5615bc1a588f2816705240498013056a1adc0cc80b305e209cc20189990022288215ac1990be6150415a82550d6e11344d142b5940a0d2c4c941498126052212ac6571d6905260a484b904a909ce4c589e30652361c28c40b3833202ca12ac1990166272c4cc846f142d02ce50089bd016628920a4c4b9033218c40a484b71312100c4cb4149833227dc4d88a1d01670ca42b68148812710340498199016609cc0f2c255002226f41c381e484e712b424386d1007609ca059c0b30025079617881e511d109ce4d388ff147606da049c013012602ce02e826d0165040e031806105fa1a32049c1990c6217cc04981b703ca0bc44d8409391ce12dc4824013881a0664049810304e6256c53989bf14ca056c15a801314e90ad65328a2708f6108c71e42738206024c1f0856304e60ad4492893312a60f7c31442b583320ad43e589b513160f7c558824b1cae23a43128998856b158c0cc828506520ad417789fa87c326ec0088a6084e7040c049856304e624944a9847b0ea618a2139c1030126066413989b5156223a41258999069f0f0c49b43078c6a3722125c42309961bf437d86ef049509ce2b181030126066414285e904e60f0c15a893712110ad60ad87da84e706642f48329050a158c3ed8e3f02b61d5c3a9875b0fda1fac51086a30c7a194c1a68273069d040e0498103056a12e45398a270332280c2128a3d060e1c0426743078aca0eec364844b04fe29b215ac1030126066415a8957124a24cc2b1832905df10947b142b58206024c0cc82b51376262c2ad842505de23a425c89991b721bec6c283570bcd0bbe19583e0856b040c04982b5093628e215ac56303320ca47b184b90dd1040e31a83c7095a066474285c302063342139c53b0a8e0bbc13940938c6a024c15a84af0f990ad615a809303320c1c208c92d12a235b44b3430780ba) (ReplayFast.packedGroup 6 0x13b201dc1ab0206004c206806b0bfe002401d80890b7207c41c681f51c0a39b46a0810f1d39014e0d58013097e17fc099800900a6063402b84410f66184c02e8dfa80af040c2ff8add010e1a0c02e820d0aee26740e9904500ae169c6e688330a6a1f0c08a813080a7004c2ff800900a6184c02e806f1bf61102037c0130356014c02e8613031604cc0048231045220045fd805701a21f0403a82cd058e2b5c2418df3035a196c037859715aa2aac030845080df004c099840d0356161c01d846903be01dc0cc806f0d661aa409584b7135501d60d5805300ba08a402b807480ef07a40f583710c8e09d43358123048101d60048013007606ac25f818b00a6184c02e880117f616a4234807d0b2e2aac3d0807500ee182c1a483ee80fb004c0d580090266062c029861300ba20040688bfb027e0cec2d3857100ee11c478483b103b212f203bc00917f616a41a48cc880a700243f790130236349c303805280eb0fac1e940578b32038c02b402989ae15c4111401780d63d746ef80f51bba0d9403b816b05c20e3c04a8dee8013004c25a84af002e06ac00480130b2e17fc20684b50c22008602e895e802f004c0998021072a06ac00980090052095c30882f5003616742cb80750bfe044c25f817d05ca17443b0848503fa005a03ac2f5017d00a60048021072a03dc00d80130356165c7c6819307e610a4096861106022aac7d6820f00ea114438a81310ae500860d580090b3a00840898273002500860d58009002600841f983ed0b2e184482285ff009a1d242ab8aab1bf606a409881f708a200b428285d48043004c09981ab0012165c009861100422aac2ff80291f3a14341c485a3090500a600981ab0012165c01486150c2217fc0108dfb07da155c1f980751e12073a03ac22709e614b2014c5ff076e190c1d58e7f0ba21212010c1b118ed0026010817700420e5407b8009035600a403a843501723e7c30a817d00f901d62d3821b0aee15c40ec802b034a385c1b9402981ee0fc42d385770ae2076430a81968043004c0d58009004200a425a86150c2206d43d885990bfe10340f0402987e21e9c1f986151d722b9a010c0b7004237143cb4021816e00240d58013009a18443cb8f5d02360474014802108a601d454385770b4e03cc2e040b787e20fcc0d585a70c2a002475c82c506fd00260098133001206ac2bb85a707ca4112004c009035610d405b8f9f017f05f417040b780120fc405b8185017d02de0d5800908660fc40098df9037a1e5c08d8f5d0052114c1254009801205f415382e0801300240c280b7017f06d430a82e116c205d205bc009030a004c25a81ab0b4e1e9c30a8611016e10340448013096a152c769806b003e1702004c1ab037a00240c686830f2e046c05f811c8013004c0d585a70a960024139c7970c222002004c0130356169c1f986150a9618444008013031606ac2d3854b00121d445b081ce84db15c47c0425f8bfe0cda125c38f06c908ce5c18bf702e63212111c5ff081a257a10dc54d07ed00fe5c9803f18c902de2e88453016d08266f481b50f6507f61aa839083e3184c3f941ef874610020f5c033006a2f9a0f2c1e51ade0e846b041cf839e329a0b7cca702de318a0f2c39f0746358a0e4c1c91a0907864af898115d9033626b80cc839f1e0463141cd8256073c0e6842309961bf437d86ef1b0a078474d824b12a107864b388fb12c907364c181cd02fd073e0958949128e0736347875c81bb03746ea417582ea329a0e4cd25188a2f4409d8cec82df05bc5c841479816051c136400981a211a45f58c31194a072409b848305b200220e4cc4f177632840518ca2835700ec31a4197834a08ca074c06b071e0e9c29b852f01d2044a0bacc0d02e62e420b8c20f08a100265dd8c31190a0024646414782e62e3a095c1c900dd04365dd8c9f0486321205bc089062a05aa023c21b19dd00ee2608013802612ec02a804700262b6400984c303320434023803b067e3c940958cb5064e200c05b412b91c2236c46e84b111b1043600982a701ee011c0bc817d0f9102de4958925124612c449340478076015400984c30c66011c21b80b7033209b47cd8718816f078478a4047802618cc02a81990076011c0bb81e5016e135c26a81470a4e2bd205bc613002618b431584bb12be03e41898bd31e25011e02e801300aa18b431780b70c261854319862b0986043402383fd045e1e5c6e28e03122a366c17282910ec214d41148374808f004c31789150c2a18b4315805503323dbc3218793022a011c220812f05960b4c11885550f41043600980550c5a18bc05b86130c2a18cc31584c3054e05e400d82e51c061d841488535044a08a411087d907f20eb43e840b78332121c59d8c63194e35441538517039e30346828171172202861118fac80fb1f140ba83430f8d00fe0b88c0e807702dc00984bb007606140c080a100fa398c2fc874105c21dcc20481f103e600fc2dc407d814200ec0da8181030a004c03e8055097602dc315862d021a184c56781ea821b0664576879d03de087c08182e50b8a1d82050c48700fa01540cc8ccd002617e401d81b50302060c0c2848700fa01540cc84bb016e18b4050810d045e3df4114826305d607d47188fad1991043600980b70976015403e803b030606040da8f6f0bf218b405086430986)) (q (ReplayFast.packedGroup 6 0x60c058838109461cfc7698cef00d600e411684af07da002401484c500fa0aca022c0b9008a000c2f28287206e05ba022c0b9030a1a440c280b1000601140238de30006128c07a842b0b3622b2023c0030172061405884a3008a060c02380a10d6a0252050c4a30306011c05f8e6b012b1e1c036cdf5001e0b842fe86e2808b02c425181850172000c0c180a100da16840a3859f0f360e8c2cd80470052131402a8de307fe1eb43cd85e512be0b5402280c103322fac6188137012903061198261021a090c5d3817316c9028605c81850162060c25180030bca37ac781823708d608ec0df821300d602840b58b0b0e1a011c17d8029098a10bc03e40b18006179405c861e812b08cc5dd8b7b03c602c203eca7f00fa2be43d34037889e12ba014c5e5050e088c01485ff0aee025201ac037006a337205fc54f09461cc205cc323000501be0378ccc8143040445640998286063204bcd910c5e1c7a04ac31b05c9024625686d081133f3c30c407d8f4e140453f40778016121a018c5ff05cd005e1d28296802717ac7ec8604801303e4769400380ee00240098003002e37740bb840d0062017425a8cef00d617fc7b78643030a040c0c184bf1c86185c3f98223012e02542ae809103fe022414080cd04a20e3c03e4091802e06040bb80031bba190c0c2810300623dbc0048013098210342ff8077096a390c30b87f3012a157432d8097173233bc0358183097e11a411a827103f63ff42578089087e1f4c1fb84eb0e2211dc0cc8c3917e20c1466980ed03da07ba044c5ff1cda17c41c781d900fb1dac2e883ce80ef002400180171bba05dc0368031802612d400b8003081a33bc03585ff1ede190c0c28103030212fc004808908a2168c2b3815506ca0e3c26b85c1016e000c00b8009002605dc0c2840d1ede06042ff8103096a01ac04485a30ace055432184bf19de11441b2838f071a141c30e8031048a32b2013c5d108a2015c1e74017802e0a9c00140178026009c25f84b5000600243218f6f16c2005c21f86510f7e12bc0b683f3046208bc30b84f3040619840bf864b0332333200bc0030c86004c01384bf096a002403b805d0ca21efc118822f09fe12bc30b857107e60fc4279801680ef009c004816c804f404c0014017955e16aa001c013001212d4001817d1c2217142ff80f702f22c9414982910ba20cd40bd81770c36186400b857f04420d94257811106fa15cc128825e802f0024001817d20a23d92001c077004e004c0c2833503e638442e885c50bfe103425a85b9012e0224677818302661fe425f800908d2186c111822b04a237fc00b825f01422e6409f80290a0e0d141408f8919820e7461c8edb0efa0304001402780ee004c09987f90bfe002401387e700fa1942013c0130bfe0024070822f0c3618742e280311c2239f43d18571049a009c08d816c80fb02441f1407780ee01f4009800900ba17fc03481850fce1944048c6171bf501de03e8013096a01dc0c2831080ef01f41188013097e12d4260800901721f8c0488099069201da04cc009017202443f1807d0f7e185c114805d00260264099813f031a0d2406382d91be6333205cc07d00ba004c0048f5d0bfe37ec05bc6171af1028e2ff87fc814302841178d2881430cbc64e409995ba3a7c3f8846481233a8c64e407d80123ab203bcc9d17e23a540e6405380a6346a037c78318e1014e68b8bcb1a2a028c62c4041989633cc69e8d1f02762f5a018c05d00e900260d580090b36004c25a806f00fa00c40bb80411bd217fc16b81f0808306d4018c013001201bc03e8077088215fc0d5859f101e014c00d80e501ee0e5403d813502f205ec2d084690456385c0b2837703ca00c43f487b91736079c02080c90c8e1914335864f024a093c5b9405380fa01bc03b800900261104407805280ef01dc00984bf035600246e282cf031a166c13c805d012101f600984bf096a06ac004859b00fa07fc04c86110c8638142ff840d0052088c035838f0b9a1daa04cc00900fa203c03790130f2d01f600984b5035600242cd861100fa06043fc822280fb004c00481ab00de167c25a807d0f2e03dc0bc817b0c2a01dc27484af022217fc708833702620a442b9810880fb00241678dc5002606ac004861500de01dc25f859b031a13a40d9809080df01dc00984bf035600242cd80e1013201bc0ff81331f3e06341178d1900fa38146a8405380ee014a037c06f0012004c03b822f00a5026613c868280fb01740504077801205f40c2807700fa1e5c0a68e5080fb002403b818502fa08bc03790130fdd01be00480e10356166c02e806e80ef004c2ff8189030a00240be87f900ee01f43d984410c2637ea03ec00902fa01dc0c487f9002617fc0c286111bf61e5a03bc00903121fe40c2817d0356166c03a822f0fde3d746a8407581c201be0508d128013004c25a800880af06a4810403b8a0a07da004c0130bfe04cc0d5803b02ee05ec0be8009003603dc02e8e6d0c26046415381311c220b8419b85d1052215c402b806f1f3202642b990510e2901be2b8805d044a0b143b0874a80af037c11487611a25002601d817d054e002400980539c22171430f403b802610342ff8133001206ac0298183030a01ac677803b0412184c0f8802900ba39b404b80950b960fe411a87bd079e0b840d3864306de) (ReplayFast.packedGroup 6 0x3362003c00d00a22f2c09d800702aa01a4028818b179501660288187179501460288c591a3a003439b8bfd00b201cc2348181030a30fc528829916c201a2039c4871a39014602880598172342a029c0590ce901460068053187e325409c80c504ba003464a8053187e04e4062807b033e020c039805119f60abc6854051810617940298c3f001a01cc64a80c505da0144756866b055a0adc66c82e90842346c68e80a113a101ee0298c3f001a01ec64a4083801a32540418053187e000c0438139018a0cfc028825d0cce0ffc33984c50926138a043c159015601cc2348d1d029e021c248408380e60564055800d013101ce0398c3f00a7014c0c4800d1a2201a412182d319cd01ee33d866500a101ce5fe80ef001a325409e81590fc6014c04180c500e6195433a80af02ba057c03d86670cbe2ab41e28f7080f700340288c9480e7003464a80598cd20142029c00d192a123432a866900a6014461f405380a6003402c82d300d1016616d80538156014c19d825880a7339c0068c95091a1954342805919b201b40ac800d192a000c3dd82b71a15014609c8ba8801b01440068d1c80a334740398ea0801b00342348f94801b34740bc8c3f02ee3164078817d1a2205ec5e5818f0276054c043800d0836039c03d86d519ce096412187ab0f4a014409384cd096a11d425f84710cba1a341e780f50cda1bfc3d4879f05da0a0c00187990d121a6413e80fb00b20a82006c1530276003409484730d3d00360bd8d1b0fbe05e461f81771796345c029813f073600341b68bfc810f0ecc1d783a900a5019e04383e701ba0334033413f82f61bb209dcf091a390096012835b07e903660aa80d8826f21e437a8a01026e01743a9847b140904de1948e3f1c761c0c2b78a1113ce387c47e41359dea267a06ac6a901530e5c09a80a9129a03541544135815225342f2813714a604d46c5413781522534449808b01d612fc51f820b143504d605c889281530a6405440d58982022a054c003112502162f78f050c1a176422286ef0db2021424a867f050a150c3974085888a1bbc36c8497092a24a404280f11f220642008ca010152280c00885eb10da1f5c0018289063e2c7447c82f70ea61bbc21582110632139c31a815902d205840dc89fb01aa3fdc4f140a990da02a44fe8199017200fc6564011931627f4436801113f606644e584b913c5037e2238724815327f431984c3086e1ba443680b9007e0664652409f8bd63cf455c8d9c813715c474386630b49023626985f50b161ca2036c09b105a01b40468479104902360468839013620b403680eb105617cc17983290c4e1d5436d82871f8e0c8c41484451d7e1a4c418406d811a01b441c409b85e6023441c8329105e085c37586df1c5a3f1c04d88271052111c04f84950ea6151c3518653097e20ac2f9867e8137023441c882f05e60ca410b8e2d1b1102367f9808d0c6620d441784bb105a411c414408d89762b644178829105a20d42619047104d01b6414882105e616cc41b403f807e000c00482a8807f000c0be817702f205ec25d803e80830a1c070403f803603dc1ca803f01be02a42148f9f011a052c2e7862d0a4900fe036823b08d6098c07b85e5095e00fc0a582b1017e045c2e4862b150e0102036c80f1bfa052c15d822d095e00fa004c003000205f40bc813101ee0e5404d812f165601b40a88f9f0852039c11d87b103822abc382800912e504be407812e8263006c000412f859e1eb2096c85310f220f425b887a825717cc70e84490941049617880128247015445585ef11a904761098676823722dc44688cf115604661bd858c822b178c2fe82de80bb03ac001403780ba00da000c05d0001044e02e87a0821f017408c410d80ba1482084c05d0bf5040602e8ab281f301742e540f580ba1b0a02dc05d00b503ce02e860881db01743b040eb80ba113a072c05d0535038e02e85c081c301746c940d580ba0f2a068c05d1c71033602e890e8193017458940c780ba0aca060c05d158d02fe02e8faa8147017424140a180ba37ca04ec05d0aad025e02e85d2812b1d7c2cf8f0e80fb117c14b40758e76105a02ac5eb1a1d011e34680a2808b15bc21c40398ade070a018c33b006100d619080968063083404e4005894616ea000c0030bca02e46c5800102860014000818101721fbc01883f107da12b409981870172000c2f284c514fe1eb4757812f1e8100c605c80010302000c2f287ef0f5a3abc004c49f095d0016000818101720efa000c0010006179405c8d8a8003011405c80030bca02c400080750b36186a000c0030012000405c85e500620a1c2ff8df3000a073a000c487006202c4022803907da002405c80030bca011c0c680011f522672000c00300620be417d80450012179405c80b100720fc42438055008e06342c98b2b050e0fcc2c382990d060f6c20a81bd044e148c0fb82c3006a045c0758199198632446588cbb190e32dc63e80d506a608fc00081a2808f2b5c168849f02da074426240318162011401c83f107e60fb405c8003008e0a1c2ff83e90062003c320826d0a41011e05c8003001e0114058803907e20fcc1f685210aea12b426240398162002402280b90006179456e84af031a127c25a848715ae063436182dd039100a600f8061022d00260018deb008a02e400185e5030a)))) (q (q (ReplayFast.packedGroup 6 0xbac30986d3028235ea00fc1670092012c2ac401b8b0e0aa4001858707aa00641548079095a0f1c6eb833b031606140888dab003e115c22a854f0b0a006c0ea823103760fec038848080f30f5400c808d0b0e0aa4206832501aa275c3a986ef0d46040c0508079067601b2050c563020e21f405085b51ca5041e2238e9b092a20fc2a3865281b3161c06c410390b6215474d885681f71614129825105c1023600c80cb01f60c84433860f0646214414288d505e2040c446858701aa18d4211889d011a002c69c8d710c863dbc21f40fb911a22742c380d50c6a411c4a088b6811b23542ec888d06ae22ac467870f0119006607c834f0032032c2de840d0205032e2c380fa8033103400c80f880f32114393885a8033158c1a785870c6a10ac001806d0656032c00c81070eaa1d4c37c86a3022e17642778125109500666f2834f00da161c137800704422ad403c8018822f00344ba8864820f3f5c71d88cc820720e443388d52072214207cc5870552103407c82ed000621ec41e88530ac60ca427a806d0b060cec05e823904c503e607c85630b0e18d42158103079a24dc054800310f220f441285d901c5040e2c38635085614941908003025903ee31a842b000503e643d80f9140e000c19180eb050e1eb40548a031d86041c50785dd1eaa1b7c3a282ab142903e6249887b016312bc05840ef80520392042c6c1010903b613e8c9904ed03962ff80f481c70cac09240d7817209ea065c0cb0bd6161c31086350ac6263c3aa86990df2000c420899f0a1e146c44a85e31c2e3ce40d784f710ad032e2c386210c6a10ac001889a815302a44fc80cb11ee0cac04d80d71fae27da065c06313123804065406380c602a626080a9013627ac26189e1097600c4258886a81af1d6431d80a906121322031c06313f1026e06589f5013627e4031898910d60c7c004409b8bca362c05c886a80c7026c03189f28137039407689f70a2614544f880e313e9018e4fb832901ca03b428785eb0bfa3e1c47b82070ade06dc18582f712621d5c3a987050d161a8c43580d702b627c4018851b08ae11544fa809b165e25cc03184a501f103964fb85eb06521d547a880e511ed03b64fb86f90bd6267c49880e701c627c42eb860081cf188415440e593ee17ac19487551c7638644f9856d061a2782071c0cb022a27cc1948e3b0ea61a8c06bc86b0c42035c15440d98c6a186a06bc0d900623d6c06b40d981b202e47ee40d9865202a406c88f701d60cec2438d5f0c2a34fa06cc1990652081c2b782bf19060a0c1a682ed1009035e28188f68197000c43540c5877a10941ec404f84b6013a049c1331ea500c60188323018900c652380931492130401840938126240406c89a90652032c3ac863b076a02a2065c5eb01963862049c0a9112203644d480d7149215bc19385eb1c32024c3ac40d7847a035c071894b0bca362a071c0d9135240e46c18a4481b3224452380e3149217ac06c890105ee1d6431d8db30151038e00185e501c603646c580d681c7224418e800281b322447008002806303646c1803081b3360c06c40318062035a06cca47148a130451a8a430ac214542618a1906f613e40a240d7948a24041378a470152130c2608a19146a0b8c52088910152108c0018199099a1c043858e590a65033e4b98f0f08560c8c257875f0b3e18d2065c5690ada290c1868a18818b000c44840af8ade2762050c6230eb218ec4ae4099864a3bc2043c1c101c101be1a7806c80d33a0c7658d8e800b00140344059800a0162032c0050395018e002811c804f00140134061800a2d2202fc0050fc1013e00280ec809b0014071404b800a168a024c0050b1d00b600282b880530014228401f800a154a00ec0050a69006e002802c8027066c2644005803600140c2801f0026007403080650052122403740058092007c00e806100be018c0328915000a123c6bc4049802637ac001401f810e004c0268002803b006c00f801d0092012c04c80a10966013c0b58d9a809f013c050c099010f021c31a4099802602e400d840d0026018402f806300ca00a40b684b50b75021e0988012805f00bc26340838e9e188a026c04d009617e419f87f6809f17e4199828f1c15004e027801306621db2009c04f00260cfc3ca40138f22013c19285eb01060bb4043806d0ade1d342d88012810f0cec0274083809e020c19d8762810717ac0418061003e06dc3b481170f59020e02780830eda0cfc19d879500da1e442f581b706461da2041c331009f020c3b68061009e007c00e8065003624540b584bb096a12e425387950ef6123c3b7832902061c146ab837b0f11020e030805f034224540ac81690efe1e4404187950bd6021c21e876e810f01340ab84bf00da237c3bd408389f6130426187890ef61dbc2fa81188103159453c407b8bee07e2039c13512e901a62f282b9012d016604e821302e101462b283bb083e1012006c003109d001e68e800d192a016461f813900a22f2c0c18c5901e2001c3338120800f001c35680e4800f1aec339865f0c9a016461f80511796003464a80071a36060c62c80f1031634445fe87e3155a07741a285e119f603646908069170e020406780cb12fa057a034c00d192a01445e5818b1a220d1467d81550276035c2c98129075e345c68a8353048a2b7411883d506ce) (q (ReplayFast.packedGroup 6 0x1c046cb407381aa226c14e84bb116900f603880590aca156c03988d501aa226c01e88c704fe1b1436486cb1b0a1c043958e3f1b720d1c040403d81aa1b1c45483d5007a3f72039c0710b0e0c1c06a805900e613c446440739d4a2a2c44e82c10e4101c603383d50b0e10dc03b871880df1304012406b896612ba02cc88b00d622342f5858700b20aa43aa883f0df20bc431c887c80d7220c260887f051a12ec440406787aa19c2032c33b097e02f44db8269126e0f0c04580590eae1c2c2b1862114ee03e202cc40d0ac6019402c83291c7d01660338325065601b41068059009715f40eb8d810126099c1c480bb0095019e7eb886480cb158c70e802480b3275c028ce5714d1013e206886480931c147c38d8101260c341ae8abc808f232402388b6804b007445580251142229c261887f0976227c823888e804b00746c188aa803b0074453885900920ffc012404990fe15b40248287065222a402a8e190eaa016402740498092210a027c8a1000e229c028889f0bd6013a030c30d00d9014643f80258d6e01b42c380550c4222a43bb877900a2210c14388a105ee1d5402c889f111e033c01288a280b31be44b98323095a223c008863905da118c76188a280a3176c2b780e2809f26e44474049911e16cc454401d9142001e0248757000e0074036400780921d5c38585630c4209bc53b800680930154725401d8c420074003c0070021007638585630ab608347fd870b084a156c36786c9047a158c45289cd1146178c062889f097221fc1dd805100fe0f7200bc0491192011c45b84ad002e019443340178092232402388b710a2235400b81490ae2233c389806d0bda01ca00bc04f10a20c8c143801701ca17fc02c84530212007200bc04f10a20c8c2f2827b116e227446a80cf11921764455812300c2005c46785b700af1cf4042873a802f10b402b870500fa005a030c8ab116e223408d8e9b0f9e1bc2027c2990092232446a804f008e048c25a88b680af0a1c191897307e20fb41f9810d0bfa0382027c2f1053222740238639116e1cf40a480c90d4601b44ba8866809301247ee804f00923f7442888d50bb62304446889d00ae018407688b7203e0f1c21a808f01e6385a030c23102260fac81d40579fba16642cb8f970462385a027c42d018e08a471a40498bc6214446a82f1095a22dc44e8e790d4a1bc474d888d078615d4068886712ea24dc0364047800610344338851008e111c26e8681009223540278e410d42394c4ba806f1119013e17886950dae1cec27b845d09be16b2026c6490e7618e200bc017104501260238049009a000c433404d809a0ef41088057009e1bca02bc2111b860132027c3211b41012603086d7009e015c26f80490bbe011c223845c80c3011c0248eeb0d4239044fc887b0682151c7fa405780ae151c0308e4100ce27e47fa887a80cf26b4023406180921c1c0308b63008d015e02b8447008d015e02b80490e0e01845b1889d12c239941a040618d2a0a144fc8d9910f5015e02486a1068221ec02486a1068226b444e404f808e102c026c00310f501260018850808f000c44e401f9e96085a00dc8ed11e6006c00f88e911ea239c03681990eba13242b185690dfe23c4013c7cf0529006e25d88eb00da007c47488ed089223cc2f781991b661c9437e88f50dde394c00d401f803e130447a40258bae17ac22380df12ee352c03a802e803f007c25f88e4803f12d447588e70a7223ca00dc4c311c9002e1148fa4800f161c00f8007095a0f1c31a8088800f007c1ea8019011a032c06a801b0886161c15484c50bfe04cc0058007072a1f440bd8111054e0cd41728195038a17441498291021e0e2c1b28573052a22c44438a69070a108c74d8784800f0f5400c84c50266002c2ff801f0036063401380a7014a1a0c1068047009201c4118822f162a00a448c8097009a019c16483831f823ecc2c38537004a14ac30a87b51abe0d1c0034047826617fc19a82e5032a013a013c01b07aa006400f84c50266063400585ff011a032c06a8587008e009c19a82e5038a036c2e8838b1232221c06e8078804f011c00d83d50032007c2628133031a002c2ff8587009201c40138919012e0ec406e8537052600741fb4027826617fc2e882eb01b6015c67280bb004d011e00d83d50032007c2628133031a02ac00585ff011a032c22185870ac601240388047090a36042e8806d05d60cac0e289d70eae1d4c34586ef0492081c081404781ba11fc051838907620a4c025806101761854036832b1abd007e00d844307aa006400f806b098a06040c185ff0016028419a804705ca065405282d70ba20d9428380e88143002c2ff84690036110c1ea8019011a032c06a85870552377402480710faa3b4c2c386351ede190c21f8d5f06560ca4061842310a901c630980b68093002c1ea808d0196006c221858701b2375c07f86110652357a005c01b0b0e0aa400580d916c2065200fc3d5011a0564065801b0886161c00f806d1b6203fc1dc401f8b0e0f5400c808d00e2060425a84ad1bae129c1e3817702b2032c06a801b0886158c1ab80b30092007c63487dd15860b9407d843f05061f6c42a807988461652038c5bf077101260c084b5095a0f5400c85871bae129c065801b06ae02cc396801f005611842ea8369009217141dc4049812e) (ReplayFast.packedGroup 6 0x6c00188d5000a000c00b801b009e006c1428039070a01b41a7888b001b3a6c44d4009800a005c00d800301aa001c45a88d510f2226c056832506523bc44324005800a002404e8213041e03ba004c42b064625cc01b80e50bfe002401480a508d6166c40340058bfe25cc003800d0646001401480f4801b0f2425740058056008c002400985160422003c007000600f400480e6800f004400680d5007a12d40034011803a000c075803d004e0ca400e80030bca03540cc800d0012188425c8a230e061d6431d8db907720042013c01d000600340048027200a26ea013c05d003b003400484b5114d00360068009007a188431a84b90856000c03b801b11150036004803d0c4218d425c842b000601dc00d889b0d4e058c01f4009804e00f419482ff096a003414c8047009217ac004801d1e7a1d5436d86e71e0a042c4944009896a121c013803d065203540cc8ef300120044256825480130f5400683230011012601e8621001a12d4013832901aa0bfc25c8973095a012c02481991de628942b6841d00cd0126218801c808f00f400685e5004e0ca406a80470e061d6431d8049113606646dc80d700c501260068973008e161c06a803d095a13c404d4047807a009c19480d5097221f450e81990c7e3cf2006c003096a009c01e800d000612e403b801b11350036006801b002d003619482ff001a02d400e4027881a009a01fc4b900ca2192013c4b5007e00f425c8855003a219475a88570eaa1b9c1818026807f00fc02387590c7636cc06a4047807a000c72b8d09009100fe8028002807b035401f84bb0972014443d803d11a62274446804701d622ac36e88c9022a233c2af8052808f00fc25d84b9008e01da032c01b00e5014601f84bb095a12e446a801b12e601ca026c06502fd00fe00180eb0332000c2f28487017209ec01f8ca6809704dc50a404791aa006e02390590035011e02680470532000c06a886300a200946c787450c76012c4ae885480a3013402382990006218c06a801b122e000c25a885b208e215a026cd830035012e261801a808f011c00d82f1050a183c17f82990006176c2608487004a17bc22286b90099011e178828500360a6400185db008e012c2f78d8f0e7a1cec35186970d8225d4152806d0a9212ec07e8e4f1165012e17f801b0532000c03740478036130c2ed828505e20a6400182ff003640e403684c1004a363c39e8697054a1cec36085ef0b0201ac1e38047089200c2023c0fd08d9006e14c8003008e17ac00d8265081a17ac17b806d0096014479e401b8532000c023801b081a007200dc2990006011c2f5801b1b1e12dc39d8d850d820bdc28c8f3d1cae01b41928069110221544438449023d01a614c8003008e17ac6c7873b1b0a0bdc036801b061a22c45348069043a21d2023c01b0532000c45b82f1113a011c2f18e790de23a6c44684bf024622ac02b86388037103403884b5096e12e400d4071896a0a64001889d10ce0a1430782f10bb6048c01284871b1a111439e804d0d2e13442698b5d09ee2324467848b0c69006e2f58d8d0e76361436082f70a32006c4cb89991b82395c0ed406b807a02a2032c03d10f101867bc82a88093006c0248294805b17642f5802d088e0ce41418d4b05da2c2c36b8f4e80b3204c37f40438a36175c6ce87fb09c21cf414181af0db23d3c1614033808600cc48e404b8096024c6c0821504320a4c2b94053888a14a41bd86cc802f000c005c079108a002c41f807110a2003429c8840801701e4422807110a2002c06a84bf108617cc2248d4b0df6005c41d8841095e132410e806d0ade0cac46f8b35042e0f043758f0501e2014c0ae4017802e20f41e1807110a201e442280d5097e210c22485f31a961bec1ff87651082131c264841b01a600641bc839b0d7a01b42b78059065a02bc10b87570dd61a2c782813900d60974022c26b048d00662f98dc102561b9429f8708802f01e4422807110a212fc42183bd166a15bc2b48060801701c4428800b109a005c41d899104220c843f28849001a171404c8b30802f005c005884d00e2006200bc00b109a01e4422807110a20ef42ad804500ca01b2005c57500fa10b406383c30f6e30640689045001604041b1801700d901f603c8845107a0354038885100fa02b4420407d80e22144192807d00da0cb4221883a80fb03342098e6c80f312e403bc00d00e701cc41e883f00e2214427880d480e700340388851096a210c41f85190eaa1b9c2f58841090e02447828073021618d461340738dce0c0c3e7884a80e3210403980710c662132038c4c10c4200342ec88430bde01c478e873d0e761b64360867e80e724e406a8ad9109a13044218423067e12ec73188450ad6212a030c061109501c62878851001a145442585090a36212442085d91d720d8c261883f0b1209dc2598844802f187c7ee861d12e6210400680ff10920c9c038884d0c66005c2d385eb1ea23614287873b1b3901c613786b080970cec0254049850e0122016c60d038d00160168005021200a201dc1a9007501ae078804301a63ec2033c19906523d8a02cc0af061e13f201ec05900ce0f542c38071007a01cc21b80d500ee0b8c752888f00d6353203bc4bb07aa01dc2578fdd112901de06a9047095e3f744574073807a01641dd856500ce035403988c707b2))) (q (q (ReplayFast.packedGroup 4 0x66c0ce86db0dce147c28e8929006638da007c0050012006c005842b001a18cc09180070b0e03541ea8011098a002400d800b085600343198005064600b445585d90246031c02b8eb30c72143c17681bd043e003a008c88f0ee21dd444e8895089223bc01787250bae352c03a400d800a002400d800b0552018401285ef001a0044009801710fa226444a834f0556119c270806d0e861c2c1024017800a0094224860d0bde006c0058323110a010c82a4013855225cc19185e50cde3c3c0e0847d0ebe0dac1008b41041a084c7a185f70182017a008c005004a17bc00d800b0646001c42d80311166183c2228043050e17e404388ae801b006c00585e501aa0014003800d006222cc171895d00b222ba006c5ef09523c04729811911321bc4465857900f5002600388b5001a222c00488d5000a22a406a889b1d361bc43738303119a17dc5e7904702fd003600484c311a9002600288a901aa001c45a878f0f160f5431080550012222c1a783c300da3424195856f0eae1d4c3ac868b0d4618ec2068865022e0aa42c3842d0026226c00f8019010606741bc839b14fe39cc05580448013001400388b511de22a2002c007000a000c00b801b0012130425f88d5116a219444583850019002614784c1000a001c00180170036002445a8005002e) (ReplayFast.packedGroup 3 0x152403640098036415c00540038002001c0584001801202e400480010006003c154886f01ee0e54002800d000e13140bd817902fa00441e1842d0aea031c20c852d007614043fb4011800a001c262812f0379003e0048001001a000c21586330bca0e542fc80bf09861eb43e8828709ca3e7c40780e106b2029c781862d0219000600284870012001c00180010bca25cc21582a900c218ac316802102de0fb402d8040801b00240018973064610ac787875f0b3e004a004c0090036002c4b983230856003404a80090036002c006886f00da001421586330246001c06a800f116e227c01888af05ee0cac7798755013e)) (q (ReplayFast.packedGroup 2 0x130c0264009801a00160018007001e056400080090006001400388a9116a235408283250652110c432400f800600040028007001e368c01280110016006c45a887910ca005446a40118002001c82b400f806a0036000800720ae001400180250002001c005801b116a21e44328e830dee397c2618975009a) (ReplayFast.packedGroup 0 0x18001000e001400483211ef2149400586330036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24588 : (runProg 6 (evenMask 217) (s24588,get4 s24588 0) p24588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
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
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s24588 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4649 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R Z5677 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1984,(R Z7123 u44 44),Z1984,Z1984⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u1 Z180 1),(R Z4851 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1233 u96 96),(R Z5832 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2228 111),(R Z7410 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3495⟩,⟨⟨(R u65 Z430 65),(R Z5269 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1458,(R Z6382 u44 44),Z1458,Z1458⟩,⟨Z2647,(R Z7645 u30 30),Z2647,Z2647⟩,Z3761⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z5412 u124 124),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1789,(R Z6805 u64 64),Z1789,Z1789⟩,(R u117 Z2847 117),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4768 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1104 86),Z5717,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2035,(R Z7162 u64 64),Z2035,Z2035⟩,Z3211⟩,⟨⟨(R Z251 u22 22),(R (R Z4869 u78 78) u112 112),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R Z1309 u30 30),Z5974,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u111 Z2323 111),(R Z7445 u30 30),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3589⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5328,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z6490 u64 64),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2693,(R Z7687 u64 64),Z2693,Z2693⟩,Z3826⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5538,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z6876 u44 44),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2905,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4789 u78 78) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R Z5762 u106 106),Z1135,Z1135⟩,⟨(R Z2082 u112 112),(R Z7244 u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3351⟩,⟨⟨Z334,(R (R Z4888 u78 78) u112 112),Z334,Z334⟩,⟨Z1338,Z6114,Z1338,Z1338⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z7473 u64 64),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3647⟩,⟨⟨(R u4 Z563 4),Z5365,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1599 79),(R Z6586 u46 46),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u53 Z2729 53),(R (R Z7737 u30 30) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3861⟩,⟨⟨(R u86 Z908 86),(R Z5559 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1891 53),(R Z6945 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2932 121),Z4294⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4821 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1178,Z5792,Z1178,Z1178⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7353 u30 30),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3415⟩,⟨⟨(R u68 Z372 68),Z5204,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1388 91),Z6250,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2581,(R (R Z7560 u44 44) u64 64),Z2581,Z2581⟩,Z3715⟩,⟨⟨(R u79 Z637 79),Z5392,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1706,(R Z6694 u46 46),Z1706,Z1706⟩,⟨(R u53 Z2807 53),(R Z7803 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3983 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z5653 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z7058 u30 30),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2956 57),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4661 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z5687 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,(R Z7128 u30 30),Z2007,Z2007⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u65 Z206 65),(R Z4855 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R (R Z5840 u112 112) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7419 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3505⟩,⟨⟨Z450,Z5277,Z450,Z450⟩,⟨(R Z1470 u30 30),Z6406,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2660,(R Z7650 u30 30),Z2660,Z2660⟩,Z3776⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5522 u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1805,(R Z6829 u30 30),Z1805,Z1805⟩,Z2872,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4774 u78 78) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1110 86),(R Z5729 u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2053,(R (R Z7169 u46 46) u64 64),Z2053,Z2053⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4873 u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1314 u30 30),(R Z6010 u44 44),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u111 Z2336 111),(R (R Z7449 u30 30) u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3595⟩,⟨⟨(R u91 Z522 91),(R Z5333 u112 112),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u32 Z1557 32),(R Z6514 u44 44),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2714 u124 124),(R (R Z7696 u30 30) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5543 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1853 68),Z6893,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z2909 u118 118),Z4224⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4793 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R Z5767 u106 106),Z1155,Z1155⟩,⟨(R u57 Z2095 57),(R Z7282 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u4 Z341 4),(R Z4893 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1369 91),Z6138,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z7479 u44 44) u46 46),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3675⟩,⟨⟨(R u68 Z581 68),Z5372,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1623 32),Z6622,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2736 53),(R (R Z7744 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3866⟩,⟨⟨Z930,(R Z5563 u124 124),Z930,Z930⟩,⟨(R u117 Z1907 117),Z6976,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2937 121),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4838 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,(R (R Z5799 u112 112) u124 124),Z1182,Z1182⟩,⟨Z2189,(R Z7373 u46 46),Z2189,Z2189⟩,Z3425⟩,⟨⟨(R u68 Z379 68),Z5226,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1392 91),Z6286,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2601,(R Z7584 u46 46),Z2601,Z2601⟩,Z3721⟩,⟨⟨(R u79 Z641 79),(R Z5397 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1739,Z6733,Z1739,Z1739⟩,⟨(R u53 Z2817 53),(R Z7822 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3988 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5662,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,Z7071,Z1955,Z1955⟩,Z2999,(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4670 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5699 u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u111 Z2014 111),(R Z7135 u30 30),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u65 Z213 65),(R (R Z4860 u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5846 u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7429 u44 44),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3546⟩,⟨⟨Z462,Z5288,Z462,Z462⟩,⟨Z1479,(R Z6430 u44 44),Z1479,Z1479⟩,⟨Z2667,(R Z7659 u64 64),Z2667,Z2667⟩,Z3784⟩,⟨⟨(R u32 Z770 32),Z5528,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1815,(R (R Z6843 u30 30) u44 44),Z1815,Z1815⟩,(R Z2883 u64 64),(R (R Z4040 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4778 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5737 u112 112),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2066,(R Z7192 u30 30),Z2066,Z2066⟩,(R Z3259 u125 125)⟩,⟨⟨Z304,(R Z4878 u78 78),Z304,Z304⟩,⟨Z1328,Z6034,Z1328,Z1328⟩,⟨(R u111 Z2438 111),(R Z7456 u44 44),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3615⟩,⟨⟨(R u91 Z535 91),(R Z5353 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z6534 u30 30),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R Z2718 u124 124),(R Z7719 u46 46),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3837⟩,⟨⟨Z873,(R (R Z5548 u106 106) u124 124),Z873,Z873⟩,⟨(R u68 Z1860 68),Z6905,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2918 57),Z4258⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4798 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1162,(R (R (R Z5771 u106 106) u112 112) u124 124),Z1162,Z1162⟩,⟨(R u121 Z2123 121),(R Z7303 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨(R u4 Z351 4),(R (R Z4898 u78 78) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1374 91),Z6162,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7485 u46 46) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3689⟩,⟨⟨(R u68 Z589 68),(R Z5381 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6654 u44 44),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u117 Z2747 117),(R (R (R Z7759 u30 30) u44 44) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3881⟩,⟨⟨(R Z943 u27 27),(R (R Z5569 u112 112) u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1917 117),(R (R Z6996 u30 30) u44 44),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2944 121),Z4398⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4842 u78 78) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),(R Z5811 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u111 Z2216 111),(R (R Z7391 u44 44) u64 64),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3441⟩,⟨⟨(R u1 Z398 1),Z5231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1407 32),(R Z6330 u44 44),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2609 u118 118),(R Z7618 u44 44),(R Z2609 u118 118),(R Z2609 u118 118)⟩,Z3737⟩,⟨⟨Z657,(R Z5402 u112 112),Z657,Z657⟩,⟨Z1761,(R Z6747 u64 64),Z1761,Z1761⟩,⟨(R u117 Z2833 117),(R (R Z7836 u44 44) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u68 Z999 68),(R Z5666 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z7081 u64 64),Z1965,Z1965⟩,(R u57 Z3010 57),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4682 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R Z5709 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,(R Z7144 u64 64),Z2026,Z2026⟩,(R u126 (R (R Z3205 u118 118) u125 125) 126)⟩,⟨⟨Z225,(R (R Z4864 u78 78) u106 106),Z225,Z225⟩,⟨Z1288,(R Z5863 u124 124),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u47 47),Z7438,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3566⟩,⟨⟨(R Z490 u106 106),(R (R Z5295 u112 112) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1498 u125 125),(R Z6454 u30 30),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2675,(R Z7673 u44 44),Z2675,Z2675⟩,Z3791⟩,⟨⟨(R u32 Z774 32),Z5533,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1822 4),(R Z6855 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2893,Z4192⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4783 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u86 Z1127 86) u118 118),(R Z5757 u106 106),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2078 u112 112),(R Z7201 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3331⟩,⟨⟨(R u79 Z316 79),(R (R Z4883 u78 78) u112 112),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1334,Z6070,Z1334,Z1334⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z7464 u46 46),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3620⟩,⟨⟨(R u4 Z551 4),Z5359,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u79 Z1595 79),(R (R Z6549 u30 30) u44 44),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2724 53),(R (R Z7726 u44 44) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3854⟩,⟨⟨(R u86 Z895 86),Z5554,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1871,Z6934,Z1871,Z1871⟩,(R u57 Z2927 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4817 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1172,(R (R Z5783 u106 106) u124 124),Z1172,Z1172⟩,⟨(R Z2131 u106 106),(R Z7342 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3388⟩,⟨⟨(R u68 Z365 68),Z5197,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1378 91),Z6206,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3708⟩,⟨⟨Z599,(R Z5387 u124 124),Z599,Z599⟩,⟨(R u65 Z1694 65),(R (R Z6674 u44 44) u46 46),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2754 53),(R Z7786 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3885⟩,⟨⟨Z966,Z5580,Z966,Z966⟩,⟨(R Z1945 u46 46),Z7038,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2949 57),Z4490⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4846 u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1212 86),(R Z5818 u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2223,(R Z7401 u30 30),Z2223,Z2223⟩,Z3456⟩,⟨⟨(R u65 Z422 65),Z5249,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1422 91),Z6350,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2634,(R Z7639 u46 46),Z2634,Z2634⟩,Z3756⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5407,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1765,(R Z6778 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2843 117),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4015 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5671 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u118 118),(R Z7108 u30 30),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4624 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4651 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),Z5679,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1998 u47 47),(R Z7124 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u1 Z186 1),(R (R Z4852 u78 78) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R Z5836 u124 124),Z1235,Z1235⟩,⟨(R u111 Z2232 111),Z7411,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3498⟩,⟨⟨(R u65 Z431 65),(R (R Z5270 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1459,(R Z6386 u46 46),Z1459,Z1459⟩,⟨Z2648,(R Z7646 u30 30),Z2648,Z2648⟩,Z3762⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5414,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1793,(R Z6808 u30 30),Z1793,Z1793⟩,(R u117 Z2848 117),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4770 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1105 86),Z5721,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2038,(R (R Z7163 u44 44) u46 46),Z2038,Z2038⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z254 u22 22),(R Z4870 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R Z1310 u30 30),Z5986,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u111 Z2325 111),(R Z7446 u30 30),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3591⟩,⟨⟨(R Z515 u15 15),Z5329,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u126 (R u86 Z1544 86) 126),(R Z6494 u30 30),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨Z2698,(R Z7691 u30 30),Z2698,Z2698⟩,Z3827⟩,⟨⟨(R u1 Z814 1),(R Z5539 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R (R Z6880 u46 46) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z2906 u118 118),Z4218⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4790 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R Z5763 u106 106),Z1146,Z1146⟩,⟨Z2083,(R Z7247 u64 64),Z2083,Z2083⟩,Z3352⟩,⟨⟨(R u4 Z335 4),(R Z4889 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1339,Z6118,Z1339,Z1339⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z7474 u44 44),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3651⟩,⟨⟨(R u68 Z574 68),(R Z5366 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),(R Z6598 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2731 53),(R Z7739 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3862⟩,⟨⟨Z914,Z5560,Z914,Z914⟩,⟨(R u117 Z1900 117),Z6947,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2933 121),Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4822 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1179,(R Z5793 u124 124),Z1179,Z1179⟩,⟨(R Z2160 u44 44),(R (R Z7357 u30 30) u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3417⟩,⟨⟨(R u68 Z373 68),Z5207,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1389 91),(R Z6254 u30 30),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2582,(R Z7562 u46 46),Z2582,Z2582⟩,Z3716⟩,⟨⟨(R u79 Z638 79),Z5393,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1712,(R Z6710 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2808 53),(R Z7810 u44 44),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z3984 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5654,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),(R Z7064 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 (R u121 Z2977 121) 126),(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4662 u112 112) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R (R Z5690 u112 112) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2008 111),(R Z7131 u30 30),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z207 65),(R (R Z4856 u78 78) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R Z5842 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7422 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3540⟩,⟨⟨Z453,Z5284,Z453,Z453⟩,⟨(R Z1471 u30 30),(R Z6410 u30 30),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2661,(R (R Z7651 u30 30) u64 64),Z2661,Z2661⟩,Z3778⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5523,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1808,(R Z6838 u64 64),Z1808,Z1808⟩,Z2878,(R (R Z4037 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4775 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1113 86),(R Z5732 u112 112),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2054,(R Z7172 u64 64),Z2054,Z2054⟩,(R u111 Z3243 111)⟩,⟨⟨Z281,(R Z4875 u78 78),Z281,Z281⟩,⟨Z1316,(R Z6014 u46 46),Z1316,Z1316⟩,⟨(R Z2346 u125 125),(R Z7451 u30 30),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3596⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z5336,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1562 32),(R Z6518 u46 46),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2715,Z7699,Z2715,Z2715⟩,Z3831⟩,⟨⟨(R u65 Z851 65),(R (R Z5544 u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1854 68),(R Z6897 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2911 u118 118),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4794 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1158,(R (R Z5768 u106 106) u112 112),Z1158,Z1158⟩,⟨(R u57 Z2100 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3359⟩,⟨⟨(R u4 Z345 4),(R Z4894 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1370 91),Z6146,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7481 u44 44),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3677⟩,⟨⟨(R u68 Z583 68),(R Z5374 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6626 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2742 117),(R (R Z7754 u30 30) u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3868⟩,⟨⟨(R Z938 u27 27),(R Z5566 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1909 117),(R Z6981 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2938 121),Z4388⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4839 u78 78) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1187 32),(R Z5801 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7384 u46 46),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3427⟩,⟨⟨Z387,Z5227,Z387,Z387⟩,⟨(R u91 Z1393 91),Z6294,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2602,(R Z7591 u30 30),Z2602,Z2602⟩,Z3722⟩,⟨⟨(R Z650 u78 78),(R Z5398 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1744,Z6734,Z1744,Z1744⟩,⟨(R u53 Z2818 53),(R Z7832 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z3994 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5663 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z7072 u30 30),Z1957,Z1957⟩,(R u57 Z3000 57),Z4589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4672 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5702 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u111 Z2018 111),(R (R Z7136 u30 30) u64 64),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5847 u112 112) u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2295,(R Z7430 u46 46),Z2295,Z2295⟩,Z3550⟩,⟨⟨Z464,(R Z5289 u124 124),Z464,Z464⟩,⟨Z1481,(R Z6434 u46 46),Z1481,Z1481⟩,⟨Z2668,(R Z7662 u44 44),Z2668,Z2668⟩,Z3786⟩,⟨⟨Z771,(R Z5529 u124 124),Z771,Z771⟩,⟨Z1816,(R (R Z6844 u30 30) u46 46),Z1816,Z1816⟩,(R Z2884 u64 64),(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4779 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5747 u124 124),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2068,Z7195,Z2068,Z2068⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z306 u15 15),(R Z4879 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1329,Z6042,Z1329,Z1329⟩,⟨(R u111 Z2439 111),(R Z7457 u46 46),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3617⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z5354,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1592 91),(R Z6538 u30 30),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2721 53),(R Z7722 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3839⟩,⟨⟨(R Z885 u22 22),(R Z5550 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1862 68),Z6910,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2920 57),Z4266⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4814 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1164,(R (R Z5773 u106 106) u112 112),Z1164,Z1164⟩,⟨(R u121 Z2125 121),(R Z7306 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384⟩,⟨⟨(R u4 Z352 4),(R Z4900 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1375 91),(R Z6166 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3690⟩,⟨⟨(R u68 Z590 68),Z5382,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u1 Z1663 1),Z6666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R (R (R Z7762 u30 30) u44 44) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3882⟩,⟨⟨(R u91 Z954 91),(R Z5571 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1919,(R Z7011 u44 44),Z1919,Z1919⟩,(R (R u121 Z2945 121) u125 125),Z4406⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4843 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),Z5813,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2220 111),(R (R Z7394 u46 46) u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3443⟩,⟨⟨(R u65 Z415 65),(R Z5232 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1412 32),(R Z6334 u46 46),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2611 u118 118),(R (R Z7629 u46 46) u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3738⟩,⟨⟨Z663,Z5403,Z663,Z663⟩,⟨(R Z1762 u106 106),(R Z6760 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2834 117),(R (R Z7839 u46 46) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u68 Z1002 68),(R Z5667 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1968,Z7087,Z1968,Z1968⟩,(R u57 Z3011 57),(R Z4610 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R Z5710 u106 106) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7148 u46 46),Z2030,Z2030⟩,(R u126 (R (R Z3206 u118 118) u125 125) 126)⟩,⟨⟨Z228,(R (R (R Z4865 u78 78) u106 106) u124 124),Z228,Z228⟩,⟨Z1291,(R Z5867 u124 124),Z1291,Z1291⟩,⟨(R Z2320 u46 46),(R Z7440 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3569⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5297 u112 112),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1499 u125 125),(R Z6474 u44 44),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2677,(R Z7677 u64 64),Z2677,Z2677⟩,Z3806⟩,⟨⟨(R u32 Z777 32),(R Z5535 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1825 4),(R Z6859 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2894,Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R Z5758 u106 106) u124 124),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨Z2079,Z7202,Z2079,Z2079⟩,Z3337⟩,⟨⟨(R u79 Z321 79),(R (R Z4884 u78 78) u112 112),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1335,(R Z6082 u44 44),Z1335,Z1335⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z7469 u44 44),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3633⟩,⟨⟨(R u4 Z554 4),(R Z5360 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z6550 u30 30) u44 44),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u53 Z2725 53),(R Z7728 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3858⟩,⟨⟨(R u86 Z897 86),Z5555,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1874 53),(R Z6936 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2928 57),Z4282⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4818 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1174,(R Z5785 u106 106),Z1174,Z1174⟩,⟨Z2145,(R Z7343 u30 30),Z2145,Z2145⟩,Z3390⟩,⟨⟨(R u68 Z366 68),Z5199,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1384 91),(R Z6214 u44 44),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3710⟩,⟨⟨Z609,Z5389,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z6682 u44 44),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2756 53),(R (R Z7787 u44 44) u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3886⟩,⟨⟨Z970,(R Z5581 u124 124),Z970,Z970⟩,⟨(R Z1946 u46 46),Z7042,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2950 57),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4848 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1218,(R Z5819 u112 112),Z1218,Z1218⟩,⟨Z2224,Z7403,Z2224,Z2224⟩,Z3469⟩,⟨⟨(R u65 Z424 65),(R Z5251 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1423 91),Z6358,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2635,(R Z7642 u64 64),Z2635,Z2635⟩,Z3758⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5408,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1782,(R Z6783 u30 30),Z1782,Z1782⟩,⟨(R u117 Z2844 117),(R (R Z7848 u44 44) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u68 Z1010 68),Z5672,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u118 118),(R Z7114 u46 46),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3039 121),Z4626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4653 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z5684 u124 124),Z1023,Z1023⟩,⟨(R Z2001 u47 47),Z7126,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u1 Z193 1),(R Z4853 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1242 57),(R Z5838 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,(R Z7413 u30 30),Z2239,Z2239⟩,Z3501⟩,⟨⟨Z436,(R (R Z5274 u106 106) u124 124),Z436,Z436⟩,⟨Z1464,Z6394,Z1464,Z1464⟩,⟨Z2649,(R (R Z7647 u30 30) u44 44),Z2649,Z2649⟩,Z3763⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5416 u124 124),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1802,(R Z6819 u30 30),Z1802,Z1802⟩,Z2857,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4772 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1107 86),(R Z5722 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2044,(R Z7165 u44 44),Z2044,Z2044⟩,(R Z3233 u64 64)⟩,⟨⟨(R u86 Z264 86),(R Z4871 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1311 u30 30),(R Z5990 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2326,(R Z7447 u30 30),Z2326,Z2326⟩,Z3593⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z5331,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1553,Z6502,Z1553,Z1553⟩,⟨Z2704,(R (R Z7692 u30 30) u44 44),Z2704,Z2704⟩,Z3828⟩,⟨⟨(R u65 Z840 65),Z5541,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R Z6883 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2907 u118 118),Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4791 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R Z5764 u106 106),Z1151,Z1151⟩,⟨(R u57 Z2086 57),(R (R Z7252 u30 30) u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3353⟩,⟨⟨(R u4 Z339 4),(R Z4890 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1340,Z6126,Z1340,Z1340⟩,⟨(R (R u111 Z2448 111) u112 112),(R Z7475 u46 46),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,Z3671⟩,⟨⟨(R u68 Z577 68),Z5369,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1612 32),Z6606,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2732 53),(R (R Z7740 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3863⟩,⟨⟨Z917,Z5561,Z917,Z917⟩,⟨(R u117 Z1903 117),(R Z6966 u44 44),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2934 121),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4823 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1180,Z5795,Z1180,Z1180⟩,⟨(R Z2161 u46 46),(R (R Z7358 u30 30) u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3422⟩,⟨⟨(R u68 Z377 68),Z5224,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1390 91),(R Z6274 u44 44),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2585,(R Z7568 u30 30),Z2585,Z2585⟩,Z3718⟩,⟨⟨(R u79 Z639 79),(R Z5394 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1729,(R Z6721 u30 30),Z1729,Z1729⟩,⟨(R u53 Z2809 53),(R (R Z7811 u44 44) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z3985 u78 78)⟩,⟨⟨(R u4 Z982 4),Z5657,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z7067 u64 64),Z1952,Z1952⟩,(R u126 (R u121 Z2979 121) 126),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4663 u112 112) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5692 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2010,(R (R Z7132 u30 30) u44 44),Z2010,Z2010⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z208 65),(R Z4858 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),(R Z5843 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7424 u30 30),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3542⟩,⟨⟨Z459,(R Z5285 u112 112),Z459,Z459⟩,⟨(R Z1472 u30 30),Z6422,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2665,Z7654,Z2665,Z2665⟩,Z3780⟩,⟨⟨(R u79 Z752 79),(R Z5525 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z6839 u30 30),Z1813,Z1813⟩,(R Z2880 u64 64),(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4776 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1114 86),(R Z5734 u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2059,Z7189,Z2059,Z2059⟩,(R u111 Z3245 111)⟩,⟨⟨(R Z302 u15 15),(R (R Z4876 u78 78) u112 112),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1320,Z6022,Z1320,Z1320⟩,⟨(R u126 Z2382 126),(R (R Z7452 u30 30) u64 64),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3613⟩,⟨⟨(R u79 Z526 79),Z5339,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1568,Z6526,Z1568,Z1568⟩,⟨(R Z2716 u124 124),(R Z7701 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3833⟩,⟨⟨Z859,(R Z5546 u106 106),Z859,Z859⟩,⟨(R u68 Z1857 68),Z6902,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2914 57),Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4795 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1160,(R (R Z5769 u106 106) u112 112),Z1160,Z1160⟩,⟨(R u57 Z2102 57),(R Z7292 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨(R u4 Z346 4),(R (R Z4895 u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1372 91),(R Z6150 u44 44),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R Z7482 u44 44) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,Z3683⟩,⟨⟨(R u68 Z586 68),(R (R Z5375 u106 106) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6634 u44 44),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u117 Z2744 117),(R (R Z7755 u30 30) u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩,⟨⟨(R Z941 u27 27),(R Z5567 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1911 117),(R Z6988 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2942 121),(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4840 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1190 32),Z5806,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7387 u64 64),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3428⟩,⟨⟨(R u1 Z389 1),(R Z5228 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1394,(R Z6310 u30 30),Z1394,Z1394⟩,⟨(R Z2607 u118 118),(R (R Z7592 u30 30) u44 44),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3733⟩,⟨⟨Z653,(R Z5399 u112 112),Z653,Z653⟩,⟨Z1750,(R Z6738 u30 30),Z1750,Z1750⟩,⟨(R u53 Z2820 53),(R (R Z7833 u44 44) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3996 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5664 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z7077 u44 44),Z1959,Z1959⟩,(R u57 Z3001 57),Z4591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4674,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z5706 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2021 111),Z7139,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z218 65),(R (R Z4862 u78 78) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5849 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7433 u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3563⟩,⟨⟨(R Z487 u78 78),(R Z5292 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1495 u125 125),Z6442,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2671,(R Z7666 u64 64),Z2671,Z2671⟩,Z3787⟩,⟨⟨(R u32 Z772 32),Z5531,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1817,(R Z6846 u30 30),Z1817,Z1817⟩,(R Z2885 u64 64),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4780 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u86 Z1125 86) u118 118),(R Z5753 u106 106),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2072,(R Z7197 u44 44),Z2072,Z2072⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨Z310,(R (R Z4880 u78 78) u124 124),Z310,Z310⟩,⟨Z1330,Z6050,Z1330,Z1330⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z7460 u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3618⟩,⟨⟨Z546,Z5355,Z546,Z546⟩,⟨(R u79 Z1593 79),(R Z6542 u30 30),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2722 53),(R (R Z7723 u44 44) u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3840⟩,⟨⟨(R Z887 u22 22),Z5551,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1863 68),Z6911,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u57 Z2921 57),Z4270⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4815 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1165,(R (R Z5776 u106 106) u124 124),Z1165,Z1165⟩,⟨(R u121 Z2126 121),(R Z7333 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩,⟨⟨(R u4 Z353 4),(R (R Z4902 u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1376 91),Z6170,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7499,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨(R u68 Z592 68),(R Z5383 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1689 65),(R Z6670 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2751 117),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3883⟩,⟨⟨(R u91 Z958 91),Z5577,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,(R Z7026 u64 64),Z1924,Z1924⟩,Z2946,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4844 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1205 u22 22),(R Z5815 u124 124),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u111 Z2221 111),(R Z7397 u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3445⟩,⟨⟨(R u65 Z418 65),Z5234,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1413 32),Z6342,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2613,(R Z7633 u30 30),Z2613,Z2613⟩,Z3739⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5404,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1763 u106 106),(R Z6769 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2835 117),(R Z7842 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R (R Z4011 u78 78) u106 106)⟩,⟨⟨(R u68 Z1004 68),(R Z5668 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u118 118),(R Z7094 u64 64),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3013 57),Z4617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4698 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z5714 u106 106) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,Z7150,Z2032,Z2032⟩,(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩,⟨⟨(R Z249 u22 22),(R (R Z4867 u78 78) u106 106),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1296,(R Z5870 u124 124),Z1296,Z1296⟩,⟨(R Z2321 u47 47),(R Z7443 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3570⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5307 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u86 Z1531 86),(R Z6478 u46 46),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2680,(R (R Z7681 u44 44) u64 64),Z2680,Z2680⟩,Z3808⟩,⟨⟨(R u32 Z778 32),Z5536,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u4 Z1828 4),(R Z6870 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2902,Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4787 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R Z5760 u106 106),Z1129,Z1129⟩,⟨(R Z2080 u112 112),(R Z7228 u30 30),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3339⟩,⟨⟨(R u79 Z327 79),(R (R Z4885 u78 78) u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1336,(R Z6086 u46 46),Z1336,Z1336⟩,⟨(R u111 Z2444 111),(R Z7470 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3635⟩,⟨⟨(R u4 Z557 4),Z5362,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1597 91),(R Z6562 u30 30),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2726 53),(R (R Z7729 u46 46) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3859⟩,⟨⟨Z899,(R Z5556 u124 124),Z899,Z899⟩,⟨(R u53 Z1879 53),Z6940,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2929 57),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4819 u78 78) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1176,(R (R Z5787 u106 106) u124 124),Z1176,Z1176⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z7349 u46 46),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3412⟩,⟨⟨(R u68 Z367 68),Z5200,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1385 91),(R Z6218 u46 46),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2560,(R Z7541 u44 44),Z2560,Z2560⟩,Z3712⟩,⟨⟨(R Z620 u15 15),(R Z5390 u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z6685 u44 44) u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2759 53),(R Z7789 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3981 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5583,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1947,(R Z7048 u44 44),Z1947,Z1947⟩,(R u57 Z2954 57),(R Z4542 u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z4849 u78 78) u106 106),Z175,Z175⟩,⟨(R u86 Z1221 86),(R (R Z5820 u112 112) u124 124),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2225,(R Z7406 u44 44),Z2225,Z2225⟩,Z3470⟩,⟨⟨(R u65 Z427 65),(R Z5255 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6362 u30 30),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2639,(R Z7643 u30 30),Z2639,Z2639⟩,Z3759⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z5409 u124 124),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1787,(R Z6789 u46 46),Z1787,Z1787⟩,⟨(R u117 Z2845 117),(R (R Z7851 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4018 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z5673 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u118 118),(R Z7117 u64 64),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 (R u91 Z3040 91) 121),Z4634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4655 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),Z5686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),(R Z7127 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4854 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5839 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7418 u44 44),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3503⟩,⟨⟨Z440,(R Z5276 u106 106),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z6398 u64 64),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2658,(R (R Z7648 u30 30) u46 46),Z2658,Z2658⟩,Z3775⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5521,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1803,(R Z6828 u64 64),Z1803,Z1803⟩,Z2859,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4773 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1108 86),Z5724,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2051,(R (R Z7166 u44 44) u64 64),Z2051,Z2051⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u86 Z270 86),(R Z4872 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R Z1313 u30 30),Z6006,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u111 Z2334 111),(R (R Z7448 u30 30) u44 44),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3594⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z5332,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u32 Z1555 32),Z6506,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2713 u124 124),(R (R Z7693 u30 30) u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3829⟩,⟨⟨(R u65 Z845 65),(R Z5542 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z6891 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2908 u118 118),Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4792 u78 78) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1153,(R (R Z5765 u106 106) u124 124),Z1153,Z1153⟩,⟨(R u57 Z2089 57),Z7259,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨(R u4 Z340 4),(R (R Z4891 u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1368 91),(R Z6130 u30 30),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z7478 u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3674⟩,⟨⟨(R u68 Z580 68),(R Z5370 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1614 32),(R Z6614 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2735 53),(R (R Z7743 u30 30) u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3864⟩,⟨⟨Z924,Z5562,Z924,Z924⟩,⟨(R u117 Z1905 117),(R Z6972 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2936 121),Z4310⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4825 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1181,(R Z5796 u112 112),Z1181,Z1181⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z7361 u30 30) u64 64),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3424⟩,⟨⟨(R u68 Z378 68),(R Z5225 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1391 91),(R Z6278 u46 46),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2600,(R Z7577 u64 64),Z2600,Z2600⟩,Z3719⟩,⟨⟨(R u79 Z640 79),Z5396,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1735,(R Z6727 u46 46),Z1735,Z1735⟩,⟨(R u53 Z2810 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5660 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z7068,Z1954,Z1954⟩,(R u121 Z2981 121),(R (R Z4578 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4664 u112 112) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5697,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2013,(R (R Z7133 u30 30) u46 46),Z2013,Z2013⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z4859 u78 78) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5844 u112 112) u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2293 u112 112) u124 124),Z7428,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3545⟩,⟨⟨Z461,Z5286,Z461,Z461⟩,⟨Z1473,Z6426,Z1473,Z1473⟩,⟨Z2666,(R Z7656 u46 46),Z2666,Z2666⟩,Z3782⟩,⟨⟨Z758,Z5527,Z758,Z758⟩,⟨Z1814,(R Z6842 u30 30),Z1814,Z1814⟩,(R Z2881 u64 64),(R (R Z4039 u78 78) u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z4777 u78 78) u112 112),Z35,Z35⟩,⟨(R u86 Z1116 86),(R (R Z5735 u112 112) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2062,Z7191,Z2062,Z2062⟩,(R u111 Z3247 111)⟩,⟨⟨(R Z303 u15 15),(R Z4877 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1326,(R Z6026 u64 64),Z1326,Z1326⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7455,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3614⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z5352,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1590 91),(R Z6530 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2717 u124 124),(R Z7704 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3835⟩,⟨⟨Z864,(R Z5547 u106 106),Z864,Z864⟩,⟨(R u68 Z1859 68),Z6904,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2917 57),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4796 u78 78) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1161,(R (R Z5770 u106 106) u112 112),Z1161,Z1161⟩,⟨(R u121 Z2121 121),(R Z7297 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨(R u4 Z347 4),(R Z4897 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1373 91),(R Z6154 u46 46),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7484 u46 46),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3684⟩,⟨⟨(R u68 Z587 68),(R (R Z5379 u106 106) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6646,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u117 Z2745 117),(R (R Z7758 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3880⟩,⟨⟨(R Z942 u27 27),(R Z5568 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1913 117),(R Z6995 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121),(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4841 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),Z5810,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2215 u47 47),(R Z7390 u44 44),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3430⟩,⟨⟨(R u1 Z392 1),Z5230,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1406 32),Z6318,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2608 u118 118),(R Z7607 u44 44),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3735⟩,⟨⟨Z654,(R (R Z5400 u112 112) u124 124),Z654,Z654⟩,⟨(R Z1760 u106 106),(R Z6744 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2821 53),(R Z7835 u44 44),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R Z5665 u106 106) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R Z7078 u46 46),Z1961,Z1961⟩,(R u57 Z3002 57),Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4678,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R Z5708 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2023 111),(R Z7141 u46 46),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z219 65),(R (R Z4863 u78 78) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),(R (R Z5851 u112 112) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7434 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3564⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5294 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1496 u125 125),Z6450,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2674,(R Z7672 u64 64),Z2674,Z2674⟩,Z3789⟩,⟨⟨Z773,(R Z5532 u106 106),Z773,Z773⟩,⟨Z1818,(R (R Z6847 u30 30) u64 64),Z1818,Z1818⟩,Z2890,Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4781 u78 78) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z5754 u106 106) u112 112),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R Z2077 u112 112),(R Z7198 u46 46),(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3325⟩,⟨⟨(R u79 Z315 79),(R Z4882 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1331,(R Z6062 u30 30),Z1331,Z1331⟩,⟨(R u111 Z2441 111),(R Z7463 u44 44),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3619⟩,⟨⟨(R u4 Z548 4),(R Z5356 u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1594,(R Z6546 u30 30),Z1594,Z1594⟩,⟨(R u53 Z2723 53),(R Z7725 u44 44),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3841⟩,⟨⟨(R Z890 u22 22),(R Z5552 u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1864 68),(R Z6928 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2922 57),Z4272⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4816 u78 78) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1167,(R Z5779 u106 106),Z1167,Z1167⟩,⟨(R u121 Z2128 121),(R Z7339 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩,⟨⟨(R u68 Z361 68),Z5194,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1377 91),(R Z6194 u30 30),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7502 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3707⟩,⟨⟨Z595,Z5386,Z595,Z595⟩,⟨(R u65 Z1692 65),(R (R Z6673 u44 44) u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),(R Z7777 u44 44),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩,Z3884⟩,⟨⟨(R u91 Z961 91),(R Z5578 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,(R (R Z7033 u46 46) u64 64),Z1937,Z1937⟩,(R u57 Z2948 57),Z4480⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4845 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1209 86),(R Z5817 u112 112),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u111 Z2222 111),Z7399,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3446⟩,⟨⟨(R u65 Z421 65),(R Z5248 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1418 u27 27),(R Z6346 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2623,Z7637,Z2623,Z2623⟩,Z3741⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5405 u124 124),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1764 u106 106),(R Z6775 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2836 117),(R (R Z7844 u44 44) u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4013 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1973 u118 118),(R Z7097 u30 30),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3036 121),(R Z4622 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4726 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1103 86),(R Z5716 u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2033,(R Z7159 u46 46),Z2033,Z2033⟩,(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩,⟨⟨Z250,(R Z4868 u78 78),Z250,Z250⟩,⟨Z1302,Z5958,Z1302,Z1302⟩,⟨(R u111 Z2322 111),(R Z7444 u30 30),(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3585⟩,⟨⟨Z493,(R Z5311 u124 124),Z493,Z493⟩,⟨(R u126 Z1533 126),Z6486,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2681,(R (R Z7684 u46 46) u64 64),Z2681,Z2681⟩,Z3823⟩,⟨⟨(R Z780 u15 15),Z5537,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1831 4),(R Z6873 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2903,Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4788 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R (R Z5761 u106 106) u112 112),Z1134,Z1134⟩,⟨(R Z2081 u112 112),(R Z7237 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3341⟩,⟨⟨Z330,(R (R (R Z4886 u78 78) u112 112) u124 124),Z330,Z330⟩,⟨Z1337,Z6094,Z1337,Z1337⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7472,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3644⟩,⟨⟨(R u4 Z560 4),Z5364,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z6582 u44 44),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u53 Z2728 53),(R (R Z7736 u30 30) u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3860⟩,⟨⟨(R u86 Z901 86),Z5558,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u53 Z1885 53),(R Z6942 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2930 121),Z4290⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4820 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1177,(R Z5789 u112 112),Z1177,Z1177⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z7352 u64 64),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3413⟩,⟨⟨(R u68 Z371 68),(R Z5201 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1387 91),Z6226,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2576,(R Z7559 u44 44),Z2576,Z2576⟩,Z3713⟩,⟨⟨(R Z621 u15 15),Z5391,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z6686 u44 44) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2806,(R (R Z7790 u44 44) u64 64),Z2806,Z2806⟩,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5585 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z7053,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2955 57),(R Z4558 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4850 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1224 86),(R Z5822 u112 112),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u111 Z2226 111),Z7409,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3489⟩,⟨⟨(R u65 Z428 65),(R Z5268 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2646,(R Z7644 u30 30),Z2646,Z2646⟩,Z3760⟩,⟨⟨(R u79 Z742 79),Z5411,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z6792 u64 64),Z1788,Z1788⟩,(R u117 Z2846 117),(R Z4020 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z5676,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z7118 u30 30),Z1977,Z1977⟩,(R u121 (R u91 Z3041 91) 121),(R Z4638 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24588 ok24588)
