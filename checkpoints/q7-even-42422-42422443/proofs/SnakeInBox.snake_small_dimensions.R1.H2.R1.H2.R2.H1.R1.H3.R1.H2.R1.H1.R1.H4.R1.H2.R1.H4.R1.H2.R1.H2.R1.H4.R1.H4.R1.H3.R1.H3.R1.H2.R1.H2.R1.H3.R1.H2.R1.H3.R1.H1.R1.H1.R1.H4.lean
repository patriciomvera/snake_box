import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s24468 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113258758275150) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 1144034160575987766) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781650092016033906830) (lf 6493974567954688507918) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1711436586065690716) (lf 1044938479454978096) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1812045835) (lf 86868935229470) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 981902374027870294) (lf 131403519221903) (lf 131403519221903)) (node (lf 12765696388194831515674) (lf 8560027921910960783380) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3424565)) (node (node (lf 14161207443) (lf 138546787041324) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1022435873675477028) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076870068535266394310) (lf 846777895082197014) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 8043618172539877081226) (lf 8043708253324154880046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 118211393151171) (lf 6051252709085342334988) (lf 118211393151171) (lf 118211393151171)) (node (lf 17114718383) (lf 882808891795603488) (lf 17114718383) (lf 17114718383)) (lf 1026916381478387758))) (node (node (node (lf 1204363) (lf 1135032459349426276) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 8486430117691059191866) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1761491) (lf 6789194530728616263694) (lf 1761491) (lf 1761491)) (node (lf 3195139) (lf 140750106329144) (lf 3195139) (lf 3195139))) (node (node (lf 9887797121270329483268) (lf 9298077834343338311710) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 1135033558256975974) (lf 7583703057) (lf 7583703057)) (node (lf 140202699612319) (lf 1044938477575929876) (lf 140202699612319) (lf 140202699612319)) (lf 3211591)) (node (node (lf 47832447000599) (lf 963883575726948396) (lf 47832447000599) (lf 47832447000599)) (node (lf 483375) (lf 124806918537272) (lf 483375) (lf 483375)) (node (lf 892971) (lf 6051252716781923729434) (lf 892971) (lf 892971)) (lf 3506559)) (node (node (lf 1302559) (lf 1135006070465806388) (lf 1302559) (lf 1302559)) (node (lf 860233) (lf 6789194529629104635916) (lf 860233) (lf 860233)) (node (lf 2056403) (lf 1153040262600785952) (lf 2056403) (lf 2056403)) (lf 102263507337270))) (node (node (node (lf 1105927) (lf 927828389891768350) (lf 1105927) (lf 1105927)) (node (lf 12416524455) (lf 1035930176393625658) (lf 12416524455) (lf 12416524455)) (node (lf 14497120404) (lf 1153030365788028942) (lf 14497120404) (lf 14497120404)) (node (lf 3162383) (lf 14899707996) (lf 3162383) (lf 3162383))) (node (node (lf 113811198828687) (lf 1026907583976079390) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550824083) (lf 124804099964942) (lf 12550824083) (lf 12550824083)) (node (lf 827491) (lf 6051252714582900473878) (lf 827491) (lf 827491)) (lf 3539291)) (node (node (lf 3825410069) (lf 126451354222636) (lf 3825410069) (lf 3825410069)) (node (lf 8523210783) (lf 1044959922616074328) (lf 8523210783) (lf 8523210783)) (node (lf 1859787) (lf 8560117997202043240474) (lf 1859787) (lf 1859787)) (lf 86870344990750)) (node (node (lf 122606352326799) (lf 9371873829932193398836) (lf 122606352326799) (lf 122606352326799)) (node (lf 13758980235) (lf 140752387670028) (lf 13758980235) (lf 13758980235)) (node (lf 2023655) (lf 1044938478649671716) (lf 2023655) (lf 2023655)) (lf 927843786880041018))) (node (node (node (lf 1253511) (lf 783713204097630238) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 1026932872743518284) (lf 12550758563) (lf 12550758563)) (node (lf 135804116066455) (lf 7305604288900155785236) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162395) (lf 140751984623704) (lf 3162395) (lf 3162395))) (node (node (lf 11879456911) (lf 1144009971319816236) (lf 11879456911) (lf 11879456911)) (node (lf 846777897163571348) (lf 1022408385615937568) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1062977070778040516) (lf 8560027923010472411158) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3228009)) (node (node (lf 50031738740763) (lf 1144009971319881774) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 5903624713299868942348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484301) (lf 6789149504627947126816) (lf 16980484301) (lf 16980484301)) (lf 138547391594540)) (node (node (lf 88521290481808) (lf 927853678659469366) (lf 88521290481808) (lf 88521290481808)) (node (lf 129756131049612) (lf 6493929531958414721038) (lf 129756131049612) (lf 129756131049612)) (node (lf 140753998905528) (lf 1153030367398641702) (lf 140753998905528) (lf 140753998905528)) (lf 981896877879017548)))) (node (node (node (node (lf 548875) (lf 1035945571099918422) (lf 548875) (lf 548875)) (node (lf 1026919682161262724) (lf 1144039658134208566) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7583948873) (lf 7305631307199385174030) (lf 7583948873) (lf 7583948873)) (node (lf 139105000063164) (lf 1153029268558086192) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 10403029131) (lf 7600896314765679738910) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1144031961552912470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1126021967331803290) (lf 7231916391796985692180) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3359035)) (node (node (lf 1220629) (lf 963872580610506796) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1022413883576811558) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908841) (lf 103364160094230) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 10403094669) (lf 981880383795314734) (lf 10403094669) (lf 10403094669)) (node (lf 8486430125394151096454) (lf 846764700271378444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13577312605488510992432) (lf 122058408460320) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666572230702))) (node (node (node (lf 1597587) (lf 1135033558861054054) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 8412679170193105797178) (lf 2751782949) (lf 2751782949)) (node (lf 14698602707) (lf 7969786151448175050766) (lf 14698602707) (lf 14698602707)) (node (lf 3547567) (lf 8560181064089500958776) (lf 3547567) (lf 3547567))) (node (node (lf 918813498284261508) (lf 9298086841542593069086) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 1022401787203895308) (lf 97318457376912) (lf 97318457376912)) (node (lf 140202699514015) (lf 1044916484390486036) (lf 140202699514015) (lf 140202699514015)) (lf 3490127)) (node (node (lf 84023517546404981246148614) (lf 1135020364117164076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 450591) (lf 124807858847814) (lf 450591) (lf 450591)) (node (lf 811051) (lf 7969714100451206758426) (lf 811051) (lf 811051)) (lf 86870344433694)) (node (node (lf 18144022421519) (lf 8043618184630142189620) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638012103) (lf 7969786150348663422988) (lf 15638012103) (lf 15638012103)) (node (lf 1728691) (lf 140752387833888) (lf 1728691) (lf 1728691)) (lf 117656670355510))) (node (node (node (lf 581639) (lf 1035914782559272990) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 1144016568390123578) (lf 15637749925) (lf 15637749925)) (node (lf 12617969311018801217558) (lf 122055320895502) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3326223) (lf 140753059151976) (lf 3326223) (lf 3326223))) (node (node (lf 7600842271574581174406) (lf 1134993975838375966) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 140754333843470) (lf 31339638464533) (lf 31339638464533)) (node (lf 1859779) (lf 846764700942467094) (lf 1859779) (lf 1859779)) (lf 3490145)) (node (node (lf 5973155865) (lf 810743594062610478) (lf 5973155865) (lf 5973155865)) (node (lf 3825606689) (lf 17181728860) (lf 3825606689) (lf 3825606689)) (node (lf 9224444023323630321834) (lf 8560262112390119358490) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1144001175831429150)) (node (node (lf 122606218043535) (lf 1035926877858742324) (lf 122606218043535) (lf 122606218043535)) (node (lf 14698504387) (lf 5903624714399380570126) (lf 14698504387) (lf 14698504387)) (node (lf 16577781975) (lf 1044925280483508260) (lf 16577781975) (lf 16577781975)) (lf 1035930175722176517))) (node (node (node (lf 1253509) (lf 7600869293167915466782) (lf 1253509) (lf 1253509)) (node (lf 11068262641749675245580) (lf 1135019264605814860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178789)) (node (node (lf 792721505079378060) (lf 981883680853491756) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3825655847) (lf 138001327063072) (lf 3825655847) (lf 3825655847)) (node (lf 1062975421309026468) (lf 846767999477399574) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457387)) (node (node (lf 10671579275) (lf 8043618181331607306286) (lf 10671579275) (lf 10671579275)) (node (lf 13758931139) (lf 7305577262904345001996) (lf 13758931139) (lf 13758931139)) (node (lf 8523751535) (lf 846773497706709024) (lf 8523751535) (lf 8523751535)) (lf 810743599364210734)) (node (node (lf 11476967587) (lf 1135019264605519926) (lf 11476967587) (lf 11476967587)) (node (lf 5302181903) (lf 7969669057857863204878) (lf 5302181903) (lf 5302181903)) (node (lf 1040507) (lf 140752387883046) (lf 1040507) (lf 1040507)) (lf 112159246647372)))) (node (node (node (node (lf 1138821) (lf 1026940570868416602) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 139646433361974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 925773) (lf 8560009904213916385294) (lf 925773) (lf 925773)) (node (lf 141304358887647) (lf 1153040263674527792) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476787339) (lf 8486340030305348829214) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9371981937213971415130) (lf 1450033) (lf 1450033)) (node (lf 8389369947) (lf 999895884231999508) (lf 8389369947) (lf 8389369947)) (lf 3522881)) (node (node (lf 1243022085866012676) (lf 102262098051116) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224218816401005428890) (lf 124807187660848) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13282160193960214593576) (lf 8560181045397803286550) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473789)) (node (node (lf 12684894357) (lf 1135002771931398190) (lf 12684894357) (lf 12684894357)) (node (lf 1646665) (lf 720652912367501324) (lf 1646665) (lf 1646665)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931)) (lf 1144009971924451374))) (node (node (node (lf 106501) (lf 139646903238768) (lf 106501) (lf 106501)) (node (lf 3288670245) (lf 8412697184591615311930) (lf 3288670245) (lf 3288670245)) (node (lf 14698569875) (lf 828740402936217614) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 107764756742212) (lf 3227913) (lf 3227913))) (node (node (lf 81605370651179753903570950) (lf 963857189192777758) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959857203) (lf 124809469067276) (lf 3959857203) (lf 3959857203)) (node (lf 1144036915530023070) (lf 5903651740395191353366) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473751)) (node (node (lf 963853893275631750) (lf 1144031961552699436) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1040415) (lf 17181925564) (lf 1040415) (lf 1040415)) (node (lf 1941731) (lf 8560027925209495666714) (lf 1941731) (lf 1941731)) (lf 86865042718727)) (node (node (lf 2080595991) (lf 9371783757939645825076) (lf 2080595991) (lf 2080595991)) (node (lf 5302231115) (lf 7231952416195958210572) (lf 5302231115) (lf 5302231115)) (node (lf 7852564533) (lf 792723700545093668) (lf 7852564533) (lf 7852564533)) (lf 125351036895237))) (node (node (node (lf 1630343) (lf 6641611579735509680158) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 8486430127586663841868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135804250415303) (lf 5682272796012252938260) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277077) (lf 140752388128836) (lf 3277077) (lf 3277077))) (node (node (lf 139279) (lf 95661135872044) (lf 139279) (lf 139279)) (node (lf 11363716796102272647188) (lf 1022424877485293588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 107598678076773038304280644) (lf 720658409925640214) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424613)) (node (node (lf 14563877015) (lf 837765192095285294) (lf 14563877015) (lf 14563877015)) (node (lf 13356277955) (lf 5460875833932270125068) (lf 13356277955) (lf 13356277955)) (node (lf 7584194605) (lf 6789140497428692369440) (lf 7584194605) (lf 7584194605)) (lf 9060139052)) (node (node (lf 999887088878010510) (lf 927843783054671926) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5167947789) (lf 6789068429939049660430) (lf 5167947789) (lf 5167947789)) (node (lf 16577798329) (lf 846773498109362214) (lf 16577798329) (lf 16577798329)) (lf 102262098051079))) (node (node (node (lf 1384593) (lf 9297969747952281223198) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786243596) (lf 981897975981359182) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1549287205854838808) (lf 7305631310497920057364) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211559)) (node (node (lf 1812127763) (lf 102258474139692) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 124805307924512) (lf 1515577) (lf 1515577)) (node (lf 65427854647335) (lf 6789194535126662774806) (lf 65427854647335) (lf 65427854647335)) (lf 3441009)) (node (node (lf 14698111123) (lf 9371783754641110941742) (lf 14698111123) (lf 14698111123)) (node (lf 15369576645) (lf 5903633720499123699724) (lf 15369576645) (lf 15369576645)) (node (lf 7449927759) (lf 999895885037305888) (lf 7449927759) (lf 7449927759)) (lf 837765197128482862)) (node (node (lf 12013887651) (lf 113257214492726) (lf 12013887651) (lf 12013887651)) (node (lf 131406606491847) (lf 5903651735997144842254) (lf 131406606491847) (lf 131406606491847)) (node (lf 2089211) (lf 999900284157624368) (lf 2089211) (lf 2089211)) (lf 1144026464598868044)))) (node (node (node (node (lf 1138823) (lf 1135026961925505114) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 8486421110491804434490) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 8560027918612425900046) (lf 1728595) (lf 1728595)) (node (lf 1153061709118554334) (lf 140752387964976) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 7453250302387237781643) (lf 7600977379558972555294) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288703017) (lf 1035953266137808996) (lf 3288703017) (lf 3288703017)) (node (lf 140202699612375) (lf 828743701471100948) (lf 140202699612375) (lf 140202699612375)) (lf 3227973)) (node (node (lf 12147925139) (lf 1026932871938015276) (lf 12147925139) (lf 12147925139)) (node (lf 16980091067) (lf 140752723509296) (lf 16980091067) (lf 16980091067)) (node (lf 15638241449) (lf 1153040261929697302) (lf 15638241449) (lf 15638241449)) (lf 3383707)) (node (node (lf 103364831690900) (lf 963869282075590708) (lf 103364831690900) (lf 103364831690900)) (node (lf 7047028807) (lf 6789140486433576091660) (lf 7047028807) (lf 7047028807)) (node (lf 2023651) (lf 1153030366995988512) (lf 2023651) (lf 2023651)) (lf 927840488345157684))) (node (node (node (lf 1155205) (lf 810734797835304990) (lf 1155205) (lf 1155205)) (node (lf 7046832169) (lf 9371927876426256826426) (lf 7046832169) (lf 7046832169)) (node (lf 14497235140) (lf 103363623223310) (lf 14497235140) (lf 14497235140)) (node (lf 3178765) (lf 118759873019992) (lf 3178765) (lf 3178765))) (node (node (lf 113811198713999) (lf 8486484145493424947230) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 1022405085873045518) (lf 12550840499) (lf 12550840499)) (node (lf 761889) (lf 7305604289999667413014) (lf 761889) (lf 761889)) (lf 3391835)) (node (node (lf 2214797335) (lf 1144034160575987756) (lf 2214797335) (lf 2214797335)) (node (lf 8523309103) (lf 124807858061382) (lf 8523309103) (lf 8523309103)) (node (lf 1958115) (lf 792718202986954778) (lf 1958115) (lf 1958115)) (lf 963857190602063902)) (node (node (lf 88521357615247) (lf 9371864822732938641460) (lf 88521357615247) (lf 88521357615247)) (node (lf 6107521035) (lf 1153029266142167052) (lf 6107521035) (lf 6107521035)) (node (lf 7986798679) (lf 828752497564123172) (lf 7986798679) (lf 7986798679)) (lf 9060614198))) (node (node (node (lf 598041) (lf 7600842271570151194654) (lf 598041) (lf 598041)) (node (lf 3154468875) (lf 9371909871923351961676) (lf 3154468875) (lf 3154468875)) (node (lf 118211661586583) (lf 8559964871516177481748) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 140752388145222) (lf 3211543) (lf 3211543))) (node (node (lf 270353) (lf 963865983540641836) (lf 270353) (lf 270353)) (node (lf 103916265447589) (lf 1022405086678351898) (lf 103916265447589) (lf 103916265447589)) (node (lf 130307766132933) (lf 6493992586751244533782) (lf 130307766132933) (lf 130307766132933)) (lf 3408231)) (node (node (lf 12416458905) (lf 981880382318624814) (lf 12416458905) (lf 12416458905)) (node (lf 14161633475) (lf 6493893502061884063756) (lf 14161633475) (lf 14161633475)) (node (lf 8389500973) (lf 738678305993293856) (lf 8389500973) (lf 8389500973)) (lf 125353386082348)) (node (node (lf 270361) (lf 1035930175722176566) (lf 270361) (lf 270361)) (node (lf 112713566560397) (lf 1153002877996924942) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248755897) (lf 8560118003799113007142) (lf 17248755897) (lf 17248755897)) (lf 1144016568994218042))) (node (node (node (lf 1646761) (lf 927828389891850270) (lf 1646761) (lf 1646761)) (node (lf 3154436111) (lf 9298194954321929224270) (lf 3154436111) (lf 3154436111)) (node (lf 1794139) (lf 1153009475469443092) (lf 1794139) (lf 1794139)) (lf 3440941)) (node (node (lf 12013707411) (lf 119852807667756) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 1022408385884373028) (lf 3825639449) (lf 3825639449)) (node (lf 135805324288199) (lf 792716003963699222) (lf 135805324288199) (lf 135805324288199)) (lf 3359091)) (node (node (lf 102815008776339) (lf 918829989012013102) (lf 102815008776339) (lf 102815008776339)) (node (lf 56630687948871) (lf 8559964867118130970636) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718439) (lf 7231952427191074488352) (lf 17114718439) (lf 17114718439)) (lf 927837189810274350)) (node (node (lf 88253503491431971867082756) (lf 117655261069366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 999912930287337614) (lf 693632414114856974) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329366109) (lf 891816092124102704) (lf 68727329366109) (lf 68727329366109)) (lf 1026933973664432206))))) (node (node (node (node (node (lf 548871) (lf 1135020364721520718) (lf 548871) (lf 548871)) (node (lf 810740302977712260) (lf 1035953265466703926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231113) (lf 6789122473134578204686) (lf 5302231113) (lf 5302231113)) (node (lf 14020088513050675347548) (lf 140750106263600) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1812062219) (lf 1134993975837900830) (lf 1812062219) (lf 1812062219)) (node (lf 96218744414351) (lf 1026938370301657174) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610245066907) (lf 846767999343181844) (lf 122610245066907) (lf 122610245066907)) (lf 3473717)) (node (node (lf 12013756563) (lf 139646432886828) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 124805576359972) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 828744800982728726) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)) (node (node (lf 10805797013) (lf 927837188266770478) (lf 10805797013) (lf 10805797013)) (node (lf 127007486173379) (lf 6125039685380314759180) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040714415) (lf 891816091050360864) (lf 16040714415) (lf 16040714415)) (lf 1026916381612605486))) (node (node (node (lf 1335435) (lf 1135032459483644004) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 927843785336537146) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1794259) (lf 846773496498749454) (lf 1794259) (lf 1794259)) (node (lf 3260675) (lf 882806688208945208) (lf 3260675) (lf 3260675))) (node (node (lf 9731940491) (lf 9371864810638310735902) (lf 9731940491) (lf 9731940491)) (node (lf 97318457376912) (lf 1144040757645934694) (lf 97318457376912) (lf 97318457376912)) (node (lf 140202699579599) (lf 140750106034196) (lf 140202699579599) (lf 140202699579599)) (lf 3260743)) (node (node (lf 47832447049751) (lf 981897974504865836) (lf 47832447049751) (lf 47832447049751)) (node (lf 483359) (lf 124809469427768) (lf 483359) (lf 483359)) (node (lf 909387) (lf 6493974574551758274586) (lf 909387) (lf 909387)) (lf 86870344318983)) (node (node (lf 18144022454295) (lf 1144013269854765108) (lf 18144022454295) (lf 18144022454295)) (node (lf 7047159881) (lf 846773496364531724) (lf 7047159881) (lf 7047159881)) (node (lf 2056371) (lf 122056528855072) (lf 2056371) (lf 2056371)) (lf 102263641554998))) (node (node (node (lf 122887) (lf 963857187447603230) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 9298194943326812946490) (lf 15637749927) (lf 15637749927)) (node (lf 1761367) (lf 972855591012335630) (lf 1761367) (lf 1761367)) (node (lf 3211535) (lf 127555966140508) (lf 3211535) (lf 3211535))) (node (node (lf 6420178585566483398790) (lf 9298185920734395400222) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 837768498751226002) (lf 124809469083662) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 843875) (lf 6125039690877872898070) (lf 843875) (lf 843875)) (lf 3318163)) (node (node (lf 5972893717) (lf 138546787516460) (lf 5972893717) (lf 5972893717)) (node (lf 466993) (lf 15235530844) (lf 466993) (lf 466993)) (node (lf 1859755) (lf 103364428529690) (lf 1859755) (lf 1859755)) (lf 86870479208478)) (node (node (lf 87421577519247) (lf 963869283820683316) (lf 87421577519247) (lf 87421577519247)) (node (lf 13893198019) (lf 1153049057351761932) (lf 13893198019) (lf 13893198019)) (node (lf 2023639) (lf 140750106165284) (lf 2023639) (lf 2023639)) (lf 963872583899070522))) (node (node (node (lf 1384583) (lf 9297942726354516951070) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 9298185946023162839116) (lf 12550758539) (lf 12550758539)) (node (lf 9076798002144061571270) (lf 8559982885914686996500) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 140752388292696) (lf 3195163) (lf 3195163))) (node (node (lf 10805715085) (lf 98959670804524) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 1022413883174158368) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1062977070778040484) (lf 1153011674626949142) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3309929)) (node (node (lf 10404224882845061103626) (lf 7527109347266800336942) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11953940559313576148996) (lf 6051198665889813790732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554371768524) (lf 846768000148488224) (lf 138554371768524) (lf 138554371768524)) (lf 138547525812268)) (node (node (lf 1335331) (lf 963882476215304246) (lf 1335331) (lf 1335331)) (node (lf 1062962225558880396) (lf 6789077437138304417806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 135255501242552) (lf 8560262118987189125158) (lf 135255501242552) (lf 135255501242552)) (lf 981896878013235276)))) (node (node (node (node (lf 548883) (lf 117656804786262) (lf 548883) (lf 548883)) (node (lf 1026919682362613892) (lf 126451354222646) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 925775) (lf 7969714093854136991758) (lf 925775) (lf 925775)) (node (lf 2089087) (lf 8560181059691454447664) (lf 2089087) (lf 2089087))) (node (node (lf 11476770955) (lf 7896044219945569435678) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866318) (lf 1026940569324912730) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1126020317460381850) (lf 7305703368091958116372) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 10182836929063844724740) (lf 981886979388424236) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486450858) (lf 1022425978204897318) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 62129454243941) (lf 1044938477710147606) (lf 62129454243941) (lf 62129454243941)) (lf 3391869)) (node (node (lf 12684845205) (lf 9298140893534214635566) (lf 12684845205) (lf 12684845205)) (node (lf 8486466154191170060422) (lf 7231844329804901122060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974965) (lf 1044938478381236256) (lf 974965) (lf 974965)) (lf 1135002772535476270))) (node (node (node (lf 1597603) (lf 1135033558995271782) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 8486466146488078221370) (lf 3288670247) (lf 3288670247)) (node (lf 14430134467) (lf 792711605917188110) (lf 14430134467) (lf 14430134467)) (node (lf 3383707) (lf 1044936275599786040) (lf 3383707) (lf 3383707))) (node (node (lf 1171471) (lf 9371873817837565493278) (lf 1171471) (lf 1171471)) (node (lf 11879645328) (lf 1022405085738827788) (lf 11879645328) (lf 11879645328)) (node (lf 1144036915530088654) (lf 140747421220884) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3178833)) (node (node (lf 118208171532435) (lf 1144027563506122796) (lf 118208171532435) (lf 118208171532435)) (node (lf 1040439) (lf 15235252316) (lf 1040439) (lf 1040439)) (node (lf 614443) (lf 720660608948895770) (lf 614443) (lf 614443)) (lf 783713205506916382)) (node (node (lf 2214846487) (lf 8412553066105004310580) (lf 2214846487) (lf 2214846487)) (node (lf 14564270277) (lf 792710506405560332) (lf 14564270277) (lf 14564270277)) (node (lf 1126035161941164210) (lf 1153049058693939232) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 117656804573238))) (node (node (node (lf 1171591) (lf 86868935147550) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 7896134317226884448332) (lf 12416589993) (lf 12416589993)) (node (lf 12618104419007622332438) (lf 140747018567694) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178773) (lf 8560181070686570725444) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 1144001175227334686) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 1022405086275698708) (lf 64324987297813) (lf 64324987297813)) (node (lf 1859747) (lf 7231844335302459260950) (lf 1859747) (lf 1859747)) (lf 3514795)) (node (node (lf 10268893333) (lf 6862999539014284247086) (lf 10268893333) (lf 10268893333)) (node (lf 175925618933792) (lf 127558584352872) (lf 175925618933792) (lf 175925618933792)) (node (lf 1941613) (lf 1153049058291286042) (lf 1941613) (lf 1941613)) (lf 95666437472300)) (node (node (lf 720663361889681550) (lf 1135006070466281524) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14698504331) (lf 6051198666989325418510) (lf 14698504331) (lf 14698504331)) (node (lf 17249001705) (lf 140748494962724) (lf 17249001705) (lf 17249001705)) (lf 1035930175722176519))) (node (node (node (lf 1384581) (lf 7896017198347805163550) (lf 1384581) (lf 1384581)) (node (lf 11068532859376786292772) (lf 1144026463994773580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 6789122476433113088020) (lf 1777753) (lf 1777753)) (lf 3195173)) (node (node (lf 1204243) (lf 1026919677798285356) (lf 1204243) (lf 1204243)) (node (lf 3825655831) (lf 1022424878290599968) (lf 3825655831) (lf 3825655831)) (node (lf 1892455) (lf 747680007689912342) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 12550660251) (lf 8412553062806469427246) (lf 12550660251) (lf 12550660251)) (node (lf 125907840311491) (lf 666609716838957068) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211023) (lf 7231916398394055458848) (lf 7584211023) (lf 7584211023)) (lf 810743599498428462)) (node (node (lf 12013838499) (lf 1144026463994478646) (lf 12013838499) (lf 12013838499)) (node (lf 12322920480632667160590) (lf 675618015605342222) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1007707) (lf 846777896827027504) (lf 1007707) (lf 1007707)) (lf 1135019265209892940)))) (node (node (node (node (lf 1204357) (lf 1035947770123173978) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7600977394952135344186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 925769) (lf 1153009475066789902) (lf 925769) (lf 925769)) (node (lf 9445881521099734106334) (lf 122057602596912) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13624270987) (lf 837756399626174494) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 1135026961187209306) (lf 3288719405) (lf 3288719405)) (node (lf 68725718605901) (lf 8560081965106489327636) (lf 68725718605901) (lf 68725718605901)) (lf 3547567)) (node (node (lf 1243022086067363844) (lf 1144016568389681196) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1126002723126591642) (lf 138001327194160) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15638257893) (lf 1153030366324899862) (lf 15638257893) (lf 15638257893)) (lf 3506557)) (node (node (lf 12684894349) (lf 1144009971320356910) (lf 12684894349) (lf 12684894349)) (node (lf 4899528773) (lf 8560009903114404757516) (lf 4899528773) (lf 4899528773)) (node (lf 811091) (lf 891800693324169248) (lf 811091) (lf 811091)) (lf 98964972421172))) (node (node (node (lf 172037) (lf 139647037456496) (lf 172037) (lf 172037)) (node (lf 3825541157) (lf 8486484160886587736122) (lf 3825541157) (lf 3825541157)) (node (lf 14564352197) (lf 999900281875922958) (lf 14564352197) (lf 14564352197)) (node (lf 3260681) (lf 140750643232836) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723237347941498886) (lf 9298122870339612098590) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3557187619) (lf 140752723214348) (lf 3557187619) (lf 3557187619)) (node (lf 1144036915261587614) (lf 6051225692985136201750) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3490135)) (node (node (lf 963857191877664902) (lf 1026940568519524396) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959873583) (lf 1022435875822960708) (lf 3959873583) (lf 3959873583)) (node (lf 2056429) (lf 1153011674895384602) (lf 2056429) (lf 2056429)) (lf 837756401169678366)) (node (node (lf 2080595983) (lf 7600977391653600460852) (lf 2080595983) (lf 2080595983)) (node (lf 6107537483) (lf 828739303424589836) (lf 6107537483) (lf 6107537483)) (node (lf 8523800679) (lf 8560081973902582349860) (lf 8523800679) (lf 8523800679)) (lf 125351036895239))) (node (node (node (lf 335879) (lf 783713200205316126) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 9298086866831360507980) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 5903633724897170210836) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 8560262136579375169606) (lf 3293461) (lf 3293461))) (node (node (lf 2214731789) (lf 837765192095219756) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741415444) (lf 124804502618132) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 107598678076773038304280612) (lf 999887088273063958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457381)) (node (node (lf 10805780629) (lf 918829986595913774) (lf 10805780629) (lf 10805780629)) (node (lf 13624713411) (lf 5534662810227242549260) (lf 13624713411) (lf 13624713411)) (node (lf 8389501029) (lf 846766900636844064) (lf 8389501029) (lf 8389501029)) (lf 113258623778860)) (node (node (lf 999886538786652302) (lf 963872580610506806) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 6241755149) (lf 7231790287708884205582) (lf 6241755149) (lf 6241755149)) (node (lf 16577667257) (lf 8560081975002093977638) (lf 16577667257) (lf 16577667257)) (lf 102263641997370))) (node (node (node (lf 1646737) (lf 9371756724247253647390) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 9298140911126400680014) (lf 1433647) (lf 1433647)) (node (lf 1777879) (lf 7969714097152671875092) (lf 1777879) (lf 1777879)) (lf 3309863)) (node (node (lf 3422773267) (lf 112155286749228) (lf 3422773267) (lf 3422773267)) (node (lf 3825655861) (lf 124809469231136) (lf 3825655861) (lf 3825655861)) (node (lf 108203214782563847118798918) (lf 846773497035620374) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457393)) (node (node (lf 12550627467) (lf 7600977388355065577518) (lf 12550627467) (lf 12550627467)) (node (lf 15369609413) (lf 6051207673089068548108) (lf 15369609413) (lf 15369609413)) (node (lf 8523735119) (lf 8560081971703559094304) (lf 8523735119) (lf 8523735119)) (lf 837765197262700590)) (node (node (lf 8338730055520019054755) (lf 1135020364117164086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439662223) (lf 6125012664882062114830) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056411) (lf 8560118009296671146032) (lf 2056411) (lf 2056411)) (lf 963883579015348302)))) (node (node (node (node (lf 1204359) (lf 1144034161046044762) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 918836586081779770) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107619411) (lf 1153011674090078222) (lf 6107619411) (lf 6107619411)) (node (lf 1148555360443678942) (lf 1153049059767681072) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1155085) (lf 7896125284738862252062) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 9371981942711529554020) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245099679) (lf 8560117993903508357140) (lf 122610245099679) (lf 122610245099679)) (lf 3260741)) (node (node (lf 1253525) (lf 112157702848556) (lf 1253525) (lf 1253525)) (node (lf 16980091061) (lf 140754334122032) (lf 16980091061) (lf 16980091061)) (node (lf 1049465172316979368) (lf 122055857766422) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408255)) (node (node (lf 103364831690892) (lf 1026919677798301748) (lf 103364831690892) (lf 103364831690892)) (node (lf 598085) (lf 7231862344203410636812) (lf 598085) (lf 598085)) (node (lf 2023635) (lf 972865486616985632) (lf 2023635) (lf 2023635)) (lf 1026919680147488820))) (node (node (node (lf 1220741) (lf 86865042833438) (lf 1220741) (lf 1220741)) (node (lf 7046897705) (lf 8486529196882861523002) (lf 7046897705) (lf 7046897705)) (node (lf 14497235092) (lf 1044938477173276686) (lf 14497235092) (lf 14497235092)) (node (lf 3195149) (lf 122060287737944) (lf 3195149) (lf 3195149))) (node (node (lf 96217938911371) (lf 981871587702292510) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170915) (lf 1022408384407977998) (lf 12148170915) (lf 12148170915)) (node (lf 729121) (lf 693636812161368086) (lf 729121) (lf 729121)) (lf 3440987)) (node (node (lf 3825410071) (lf 125351842578476) (lf 3825410071) (lf 3825410071)) (node (lf 8523309087) (lf 124809469542470) (lf 8523309087) (lf 8523309087)) (node (lf 2056431) (lf 8560081968405024210970) (lf 2056431) (lf 2056431)) (lf 963857187447488519)) (node (node (lf 122606352326811) (lf 8043708256622689763380) (lf 122606352326811) (lf 122606352326811)) (node (lf 13893214411) (lf 972854491500707852) (lf 13893214411) (lf 13893214411)) (node (lf 7986798647) (lf 8560118002699601379364) (lf 7986798647) (lf 7986798647)) (lf 138547391594550))) (node (node (node (lf 598057) (lf 7895990176750040891422) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 8412697194487219961932) (lf 11745452195) (lf 11745452195)) (node (lf 135804653068487) (lf 6125012668180596998164) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 1153049061244076102) (lf 3227927) (lf 3227927))) (node (node (lf 401425) (lf 981880382318559276) (lf 401425) (lf 401425)) (node (lf 103916265447573) (lf 124807187480602) (lf 103916265447573) (lf 103916265447573)) (node (lf 130307766132901) (lf 6789140491931134230550) (lf 130307766132901) (lf 130307766132901)) (lf 3424615)) (node (node (lf 14563942553) (lf 1026916379263418414) (lf 14563942553) (lf 14563942553)) (node (lf 8338874188302428700867) (lf 6789041407241773760524) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 8560027928508030550048) (lf 7315497005) (lf 7315497005)) (lf 8926396460)) (node (node (lf 270353) (lf 102262098051126) (lf 270353) (lf 270353)) (node (lf 130305886822541) (lf 5682272792713718054926) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638143161) (lf 103365233836070) (lf 15638143161) (lf 15638143161)) (lf 927853682350473292))) (node (node (node (lf 7379454317793767374980) (lf 963857187447685150) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 9371981930616901648462) (lf 97318524510375) (lf 97318524510375)) (node (lf 12765696388745191374922) (lf 6493992585651732906004) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3457325)) (node (node (lf 14161191059) (lf 125351036895276) (lf 14161191059) (lf 14161191059)) (node (lf 11511025036863824265240) (lf 1022413883442593828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135805324288167) (lf 999895884366217238) (lf 135805324288167) (lf 135805324288167)) (lf 3391859)) (node (node (lf 102815008776331) (lf 9298077843139431333934) (lf 102815008776331) (lf 102815008776331)) (node (lf 98530627489893313900199942) (lf 6125012663782550487052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 828750298540867616) (lf 16040911055) (lf 16040911055)) (lf 963865986829303854)) (node (node (lf 88255274414891845003001860) (lf 1144031961552699446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071970524325265550) (lf 1153006176531857422) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020088513050675347548) (lf 972880885416919088) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 1026933973798649934))))) (node (node (node (node (node (lf 155659) (lf 1135020364855738446) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 125351842578486) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 647245) (lf 846764700405596174) (lf 647245) (lf 647245)) (node (lf 140754468946156) (lf 882802290162434096) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 5033385995) (lf 1144001175226859550) (lf 5033385995) (lf 5033385995)) (node (lf 792729753094504590) (lf 1035945569556414550) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1126021967331868874) (lf 6789194534027151147028) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522869)) (node (node (lf 14161240211) (lf 918836583665713196) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1044959919126413348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076843046387410583718) (lf 8560117995003019984918) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 10805797005) (lf 9298086850338686091310) (lf 10805797005) (lf 10805797005)) (node (lf 127008023109831) (lf 6493974566855176880140) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194609) (lf 972880884343177248) (lf 7584194609) (lf 7584194609)) (lf 1035923580867362862))) (node (node (node (lf 1597579) (lf 1144039658604183652) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 9298086856935755857978) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 7231916388498450808846) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 8560172056890246201400) (lf 3416479) (lf 3416479))) (node (node (lf 13758472331) (lf 8043708244528061857822) (lf 13758472331) (lf 13758472331)) (node (lf 11879694504) (lf 1144052852273938544) (lf 11879694504) (lf 11879694504)) (node (lf 122609976598687) (lf 972858889547218964) (lf 122609976598687) (lf 122609976598687)) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 1026933971449659436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1040443) (lf 1044959920468590648) (lf 1040443) (lf 1040443)) (node (lf 909355) (lf 846764701210902554) (lf 909355) (lf 909355)) (lf 9060139013)) (node (node (lf 18144022454287) (lf 7600896326860307644468) (lf 18144022454287) (lf 18144022454287)) (node (lf 13490512069) (lf 7231916387398939181068) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 1044923081460252704) (lf 1859795) (lf 1859795)) (lf 112159112134710))) (node (node (node (lf 188423) (lf 981871586225520670) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 9371981919621785370682) (lf 11879653541) (lf 11879653541)) (node (lf 48934106488855) (lf 999917874062229518) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 17181409372) (lf 3244303) (lf 3244303))) (node (node (lf 7600770206283894702214) (lf 9371972897029367824414) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1044959917650018318) (lf 1482805) (lf 1482805)) (node (lf 1876195) (lf 6493974572352735019030) (lf 1876195) (lf 1876195)) (lf 3375457)) (node (node (lf 3825475609) (lf 139646433361964) (lf 3825475609) (lf 3825475609)) (node (lf 466977) (lf 127558583386204) (lf 466977) (lf 466977)) (node (lf 2056395) (lf 1044938477978583066) (lf 2056395) (lf 2056395)) (lf 1134993976442454046)) (node (node (lf 122606218076311) (lf 981883682330198068) (lf 122606218076311) (lf 122606218076311)) (node (lf 14698537163) (lf 5534689832924518449166) (lf 14698537163) (lf 14698537163)) (node (lf 17114783975) (lf 1153030367264423972) (lf 17114783975) (lf 17114783975)) (lf 981886982408585274))) (node (node (node (lf 1646727) (lf 810734797969588254) (lf 1646727) (lf 1646727)) (node (lf 24741897609229) (lf 9371972922318135263308) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 6051252713483388846100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 17181687900) (lf 3244315) (lf 3244315))) (node (node (lf 11879456909) (lf 837768490630152236) (lf 11879456909) (lf 11879456909)) (node (lf 846776247694688404) (lf 1022418281220735008) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8707908163813707907236) (lf 6494001593950499291158) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359083)) (node (node (lf 10404368998033136959498) (lf 7600896323561772761134) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953940561512800755716) (lf 6124985642184786214924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1957999) (lf 8560036935707285307424) (lf 1957999) (lf 1957999)) (lf 139646903238700)) (node (node (lf 2617548835) (lf 1026932871938015286) (lf 2617548835) (lf 2617548835)) (node (lf 129756131000460) (lf 846759202847375374) (lf 129756131000460) (lf 129756131000460)) (node (lf 140753059381432) (lf 1153040263003439142) (lf 140753059381432) (lf 140753059381432)) (lf 1035940073541779532)))) (node (node (node (node (lf 548899) (lf 1144031962022789206) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 1144040757645852726) (lf 56628540153895) (lf 56628540153895)) (node (lf 647185) (lf 720654011879129102) (lf 647185) (lf 647185)) (node (lf 1720444884832141422) (lf 1153030368069730352) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 13624254603) (lf 8043618172535514284062) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 9371972930014716657754) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9224371956382669815962) (lf 7969786154746709934100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375425)) (node (node (lf 1243006692703223812) (lf 1026922976333217836) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126003273486450842) (lf 124805710577702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13282128667113555558440) (lf 140750106050582) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3416479)) (node (node (lf 12684845197) (lf 9371927869829187059758) (lf 12684845197) (lf 12684845197)) (node (lf 8486466157489772093574) (lf 7305631306099873546252) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 958563) (lf 140750106132512) (lf 958563) (lf 958563)) (lf 1135002772669693998))) (node (node (node (lf 7158066364012550996100) (lf 138547391594608) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 963872582355566650) (lf 3825541159) (lf 3825541159)) (node (lf 14430134419) (lf 8560081961807954444302) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1044957171689521208) (lf 3178761) (lf 3178761))) (node (node (lf 43433863667727) (lf 8412679154799943008286) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466419) (lf 124807187365900) (lf 1466419) (lf 1466419)) (node (lf 1004422578034032798) (lf 140752387735572) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408215)) (node (node (lf 711652314142883974) (lf 1026938369496236076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 385055) (lf 15235530940) (lf 385055) (lf 385055)) (node (lf 109412288176133264657432618) (lf 999887088541499418) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 783713205641134110)) (node (node (lf 2214846479) (lf 8486340042399976734772) (lf 2214846479) (lf 2214846479)) (node (lf 15638012101) (lf 8560081960708442816524) (lf 15638012101) (lf 15638012101)) (node (lf 8389566565) (lf 6789194542823244169252) (lf 8389566565) (lf 8389566565)) (lf 119855693643830))) (node (node (node (lf 1237127) (lf 1134993975837818910) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 8043708269816829296716) (lf 15637815465) (lf 15637815465)) (node (lf 122610110881991) (lf 140752387686414) (lf 122610110881991) (lf 122610110881991)) (node (lf 3195157) (lf 1044942872669552708) (lf 3195157) (lf 3195157))) (node (node (lf 1140973581) (lf 9372080983420424912926) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530148) (lf 1022407285298987028) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1876069) (lf 7305631311597431685142) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 10805780631) (lf 7600869301964008489006) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 17181925598) (lf 1597507) (lf 1597507)) (node (lf 7584194661) (lf 6125057710773940551712) (lf 7584194661) (lf 7584194661)) (lf 95666571690028)) (node (node (lf 8191075032088930599054) (lf 1144013269855240244) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1679437) (lf 6124985643284297842702) (lf 1679437) (lf 1679437)) (node (lf 17249001689) (lf 1153049058962374692) (lf 17249001689) (lf 17249001689)) (lf 102262098051077))) (node (node (node (lf 1646725) (lf 8043591150937750011934) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 963883577471844430) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5973401673) (lf 846764700808249364) (lf 5973401673) (lf 5973401673)) (lf 3260709)) (node (node (lf 1543675923) (lf 98963563118636) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1022425977802244128) (lf 31339772698647) (lf 31339772698647)) (node (lf 57731273252903) (lf 999890386807996438) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 14698143899) (lf 837765195719196718) (lf 14698143899) (lf 14698143899)) (node (lf 15369543875) (lf 8559955859918876213260) (lf 15369543875) (lf 15369543875)) (node (lf 7584210991) (lf 7969786161343779700768) (lf 7584210991) (lf 7584210991)) (lf 95666437537838)) (node (node (lf 11476983971) (lf 1026933971449659446) (lf 11476983971) (lf 11476983971)) (node (lf 122609439695047) (lf 8559964868217642598414) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007675) (lf 7231952435987167510576) (lf 1007675) (lf 1007675)) (lf 1135019265344110668)))) (node (node (node (node (lf 1335429) (lf 119855693824090) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 7896125300132025040954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 925713) (lf 6493992582353198022670) (lf 925713) (lf 925713)) (node (lf 1153061709118619886) (lf 1044931877553274928) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11476885643) (lf 9297996769550045495326) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1144034160576168026) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389369933) (lf 1153018271562596372) (lf 8389369933) (lf 8389369933)) (lf 3178821)) (node (node (lf 10268876947) (lf 927853678659469356) (lf 10268876947) (lf 10268876947)) (node (lf 12685107381) (lf 124806381666352) (lf 12685107381) (lf 12685107381)) (node (lf 15638257833) (lf 999917874599100438) (lf 15638257833) (lf 15638257833)) (lf 3539325)) (node (node (lf 12684796045) (lf 837768490630168628) (lf 12684796045) (lf 12684796045)) (node (lf 598087) (lf 1153009474932572172) (lf 598087) (lf 598087)) (node (lf 679987) (lf 999907979665391648) (lf 679987) (lf 679987)) (lf 98965106638900))) (node (node (node (lf 303109) (lf 1144052852743716988) (lf 303109) (lf 303109)) (node (lf 7046766629) (lf 981886980865081402) (lf 7046766629) (lf 7046766629)) (node (lf 14564352149) (lf 8560117990604973473806) (lf 14564352149) (lf 14564352149)) (node (lf 3293449) (lf 108864268369990) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590043142) (lf 9371909846634584522782) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3557187603) (lf 1022398488803180558) (lf 3557187603) (lf 3557187603)) (node (lf 761945) (lf 6493947550754970746902) (lf 761945) (lf 761945)) (lf 3211609)) (node (node (lf 963857191810515078) (lf 119854284357676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523309111) (lf 124807723843652) (lf 8523309111) (lf 8523309111)) (node (lf 1941707) (lf 6789194537325686030362) (lf 1941707) (lf 1941707)) (lf 918821194462494750)) (node (node (lf 2080563215) (lf 8412634130898297126964) (lf 2080563215) (lf 2080563215)) (node (lf 6107553867) (lf 8560117989505461846028) (lf 6107553867) (lf 6107553867)) (node (lf 8523800663) (lf 1153018272636338212) (lf 8523800663) (lf 8523800663)) (lf 125353386082358))) (node (node (node (lf 335889) (lf 6862972508620426952734) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 9371873843126332932172) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415255) (lf 6493929535256949604372) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326229) (lf 122059078991942) (lf 3326229) (lf 3326229))) (node (node (lf 3288473613) (lf 918829986595848236) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 1022405086409916438) (lf 101716973740197) (lf 101716973740197)) (node (lf 107598382910851810972958756) (lf 8560009908611962896406) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3539301)) (node (node (lf 12416393365) (lf 927837185984872494) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 5903597691702104670220) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 7231862355198526914592) (lf 7315693613) (lf 7315693613)) (lf 113258757996588)) (node (node (lf 1318945) (lf 981886979388424246) (lf 1318945) (lf 1318945)) (node (lf 51132458639373) (lf 666610816350584846) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248887001) (lf 1153018272770555942) (lf 17248887001) (lf 17248887001)) (lf 1135009369739460666))) (node (node (node (lf 1384601) (lf 837756396002263070) (lf 1384601) (lf 1384601)) (node (lf 3288719399) (lf 9298185947122674466894) (lf 3288719399) (lf 3288719399)) (node (lf 1777865) (lf 720657310414012436) (lf 1777865) (lf 1777865)) (lf 3326247)) (node (node (lf 10134659219) (lf 113254932594732) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 1044959918857977888) (lf 31339772813353) (lf 31339772813353)) (node (lf 108203214782563297027211302) (lf 7231916392896497319958) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3482023)) (node (node (lf 14698111115) (lf 7896125293534955274286) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 6493929530858903093260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735087) (lf 1153018272367902752) (lf 8523735087) (lf 8523735087)) (lf 918829990421299246)) (node (node (lf 1351717) (lf 1144027563506122806) (lf 1351717) (lf 1351717)) (node (lf 131406606491791) (lf 6493947546356924235790) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056379) (lf 1153022671488221232) (lf 2056379) (lf 2056379)) (lf 981897977390645326)))) (node (node (node (node (lf 1335431) (lf 1035953267681312868) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 9371864826031473524794) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107586627) (lf 6494001589552452780046) (lf 6107586627) (lf 6107586627)) (node (lf 17249067261) (lf 103366441795640) (lf 17249067261) (lf 17249067261))) (node (node (lf 9887652990688889487364) (lf 8043699237328807100446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 1135032458745348196) (lf 7583703085) (lf 7583703085)) (node (lf 140202699612367) (lf 972880883537870868) (lf 140202699612367) (lf 140202699612367)) (lf 3342661)) (node (node (lf 1482901) (lf 1135019264605519916) (lf 1482901) (lf 1482901)) (node (lf 138551150198964) (lf 124807187726392) (lf 138551150198964) (lf 138551150198964)) (node (lf 909421) (lf 1044957169407819798) (lf 909421) (lf 909421)) (lf 3441023)) (node (node (lf 103364428988556) (lf 1035926877187260468) (lf 103364428988556) (lf 103364428988556)) (node (lf 7047028805) (lf 8560027917512914272268) (lf 7047028805) (lf 7047028805)) (node (lf 2023603) (lf 999917875270189088) (lf 2023603) (lf 2023603)) (lf 98965107114036))) (node (node (node (lf 1351813) (lf 837756396002181150) (lf 1351813) (lf 1351813)) (node (lf 11342766245) (lf 1026922977138868282) (lf 11342766245) (lf 11342766245)) (node (lf 118761350267028) (lf 140750105985038) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244301) (lf 1044953873423073368) (lf 3244301) (lf 3244301))) (node (node (lf 113810124955787) (lf 9298140884738121613342) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170899) (lf 1022418280012775438) (lf 12148170899) (lf 12148170899)) (node (lf 193520221224992) (lf 8559982887014198624278) (lf 193520221224992) (lf 193520221224992)) (lf 3473755)) (node (node (lf 5972893719) (lf 1135032458745249836) (lf 5972893719) (lf 5972893719)) (node (lf 8523276335) (lf 1044959921408114758) (lf 8523276335) (lf 8523276335)) (node (lf 1958091) (lf 1153018271965249562) (lf 1958091) (lf 1958091)) (lf 981871589111578654)) (node (node (lf 88521357582479) (lf 927840486801653812) (lf 88521357582479) (lf 88521357582479)) (node (lf 13758980291) (lf 8560262104693537964044) (lf 13758980291) (lf 13758980291)) (node (lf 7986667575) (lf 103365099618340) (lf 7986667575) (lf 7986667575)) (lf 139646903238710))) (node (node (node (lf 79791760605869320014184452) (lf 8043564129339985739806) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 981896876469731404) (lf 12550791339) (lf 12550791339)) (node (lf 122609976533143) (lf 6493947549655459119124) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 122060286951512) (lf 3277079) (lf 3277079))) (node (node (lf 9731956877) (lf 1026916379263352876) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 124804905271322) (lf 101716973625493) (lf 101716973625493)) (node (lf 128108474179749) (lf 846766899965755414) (lf 128108474179749) (lf 128108474179749)) (lf 3457383)) (node (node (lf 14564139161) (lf 95665028251694) (lf 14564139161) (lf 14564139161)) (node (lf 1613893) (lf 1152999579327774732) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 1153011675298037792) (lf 16980484325) (lf 16980484325)) (lf 7516553223)) (node (node (lf 10805829785) (lf 1135009369000722486) (lf 10805829785) (lf 10805829785)) (node (lf 129756131049668) (lf 5903633721598635327502) (lf 129756131049668) (lf 129756131049668)) (node (lf 140753999036632) (lf 1044938478783889446) (lf 140753999036632) (lf 140753999036632)) (lf 927853682484691020))) (node (node (node (lf 1138699) (lf 981871586225602590) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1135020364117442638) (lf 97318524510351) (lf 97318524510351)) (node (lf 12765696388745191374874) (lf 6789140490831622602772) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3522861)) (node (node (lf 10403111059) (lf 126450682740780) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 1022418281489170468) (lf 12416622761) (lf 12416622761)) (node (lf 128108608413863) (lf 8560081966206000955414) (lf 128108608413863) (lf 128108608413863)) (lf 3424627)) (node (node (lf 120409073901723) (lf 9371864819434403758126) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217785703672605851654) (lf 6493947545257412608012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 8560118000500578123808) (lf 16040911023) (lf 16040911023)) (lf 981880385204600878)) (node (node (lf 99517145063587) (lf 1026940568519524406) (lf 99517145063587) (lf 99517145063587)) (node (lf 1071978770998050958) (lf 6051252710184853962766) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1711436586065756268) (lf 103365904924720) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 1035941173053407310))))) (node (node (node (node (node (lf 286731) (lf 1144027564110495822) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 1135032458745249846) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7583948877) (lf 7231844330904412749838) (lf 7583948877) (lf 7583948877)) (node (lf 140754468946108) (lf 8560172052492199690288) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 9597722763) (lf 7527109338470707314718) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866342) (lf 1135024762163953750) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126021967331868826) (lf 846773496901402644) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309881)) (node (node (lf 7748434236364146507923) (lf 927843783054671916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 140752723410980) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076870067985174806694) (lf 1153022669743390742) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 12684894363) (lf 963865985285799982) (lf 12684894363) (lf 12684894363)) (node (lf 7896134315035445444742) (lf 6789122472035066576908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584161841) (lf 103364831182880) (lf 7584161841) (lf 7584161841)) (lf 95666438012974))) (node (node (node (lf 1335443) (lf 126452897808486) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 9371873833230728282170) (lf 1384489) (lf 1384489)) (node (lf 1728659) (lf 7305703364793423233038) (lf 1728659) (lf 1728659)) (node (lf 3514795) (lf 999907981276004408) (lf 3514795) (lf 3514795))) (node (node (lf 13758505101) (lf 927828392173748254) (lf 13758505101) (lf 13758505101)) (node (lf 11879694480) (lf 1022399588180606988) (lf 11879694480) (lf 11879694480)) (node (lf 140202699579551) (lf 8560262109091584475156) (lf 140202699579551) (lf 140202699579551)) (lf 3457357)) (node (node (lf 84023517438318590189256710) (lf 113257214492716) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 450607) (lf 124807724630084) (lf 450607) (lf 450607)) (node (lf 811083) (lf 7231844337501482516506) (lf 811083) (lf 811083)) (lf 9060614149)) (node (node (lf 2214846491) (lf 7896044232040197341236) (lf 2214846491) (lf 2214846491)) (node (lf 14564270279) (lf 7305703363693911605260) (lf 14564270279) (lf 14564270279)) (node (lf 1859763) (lf 140748226527264) (lf 1859763) (lf 1859763)) (lf 113258757996598))) (node (node (node (lf 319495) (lf 1026907583170314270) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 1135009369001164858) (lf 12416524453) (lf 12416524453)) (node (lf 12618104419557713788998) (lf 1153040261392826382) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260687) (lf 17181687996) (lf 3260687) (lf 3260687))) (node (node (lf 7600842263877932630150) (lf 1035914783230836766) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 140752723230734) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892579) (lf 6789122477532624715798) (lf 1892579) (lf 1892579)) (lf 3408225)) (node (node (lf 5972959257) (lf 1144052852273938476) (lf 5972959257) (lf 5972959257)) (node (lf 401441) (lf 17180680284) (lf 401441) (lf 401441)) (node (lf 1663147) (lf 140750106083354) (lf 1663147) (lf 1663147)) (lf 1134993976576671774)) (node (node (lf 122606218076303) (lf 9371927873127721943092) (lf 122606218076303) (lf 122606218076303)) (node (lf 13893197963) (lf 5682263785514463297550) (lf 13893197963) (lf 13893197963)) (node (lf 17114783959) (lf 1153040262869221412) (lf 17114783959) (lf 17114783959)) (lf 1026922978682372154))) (node (node (node (lf 1187973) (lf 6862999530218191224862) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 1035940071998275660) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076770979996205891734) (lf 6125039689778361270292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083)) (node (node (lf 11879587985) (lf 927840484519739436) (lf 11879587985) (lf 11879587985)) (node (lf 846777897163456660) (lf 124807187529760) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1044961022799544484) (lf 6789149499130388987926) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391851)) (node (node (lf 10671579283) (lf 7896044228741662457902) (lf 10671579283) (lf 10671579283)) (node (lf 13490495683) (lf 6493920523659648335884) (lf 13490495683) (lf 13490495683)) (node (lf 7584211047) (lf 6789194540624220913696) (lf 7584211047) (lf 7584211047)) (lf 139647037456428)) (node (node (lf 11208532131) (lf 112157702848566) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 7305586271203111387150) (lf 1695823) (lf 1695823)) (node (lf 1024123) (lf 1044926379995136038) (lf 1024123) (lf 1024123)) (lf 112159112429644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026940570734198874) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 138546787516470) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583932489) (lf 999887087736193038) (lf 7583932489) (lf 7583932489)) (node (lf 141304358953183) (lf 972874282710007856) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10403045515) (lf 8412553054010376405022) (lf 10403045515) (lf 10403045515)) (node (lf 1071952929991475342) (lf 1035947768579670106) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6241869901) (lf 792714904452071444) (lf 6241869901) (lf 6241869901)) (lf 3408193)) (node (node (lf 10182836929063844724740) (lf 1035930175722176556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486385306) (lf 1044959919260631078) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 13282160193960348811304) (lf 999907978994302998) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3441021)) (node (node (lf 10805747853) (lf 1035923579323858990) (lf 10805747853) (lf 10805747853)) (node (lf 8486466157489704943750) (lf 7969714092754625363980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958547) (lf 882793494069411872) (lf 958547) (lf 958547)) (lf 1144009971790233646))) (node (node (node (lf 1089541) (lf 138547525812336) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 9371909862027747311674) (lf 7046766631) (lf 7046766631)) (node (lf 14698569923) (lf 1153018271159943182) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 140752388030520) (lf 3211529) (lf 3211529))) (node (node (lf 81604190059559036492267526) (lf 8486466131094915432478) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 124803965747212) (lf 3691421747) (lf 3691421747)) (node (lf 1144036915530088606) (lf 1153049057888632852) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 117655261069356) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1040431) (lf 127558584074344) (lf 1040431) (lf 1040431)) (node (lf 1958125) (lf 1153009475872096282) (lf 1958125) (lf 1958125)) (lf 86865042718725)) (node (node (lf 17044242358287) (lf 837768494254080052) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143177) (lf 1153018271025725452) (lf 15638143177) (lf 15638143177)) (node (lf 8389566517) (lf 846773497975144484) (lf 8389566517) (lf 8389566517)) (lf 119855827861558))) (node (node (node (lf 1368199) (lf 1144001175226777630) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 8412643151291691417676) (lf 15637881001) (lf 15637881001)) (node (lf 122610110881943) (lf 1153049057485979662) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227925) (lf 140750642446404) (lf 3227925) (lf 3227925))) (node (node (lf 2214731791) (lf 810743593928343596) (lf 2214731791) (lf 2214731791)) (node (lf 11363716797751741530132) (lf 124807187431444) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 57731139018789) (lf 7969714098252183502870) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 12416393367) (lf 810743597954924590) (lf 12416393367) (lf 12416393367)) (node (lf 4765294659) (lf 140753059471464) (lf 4765294659) (lf 4765294659)) (node (lf 8389533805) (lf 6493992592248802672672) (lf 8389533805) (lf 8389533805)) (lf 98965106622508)) (node (node (lf 999887088878043286) (lf 918836583665713206) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 6241755205) (lf 6493920524759159963662) (lf 6241755205) (lf 6241755205)) (node (lf 16577798361) (lf 6789194543922755797030) (lf 16577798361) (lf 16577798361)) (lf 102263507779642))) (node (node (node (lf 1253521) (lf 810734801861902366) (lf 1253521) (lf 1253521)) (node (lf 11068532859376786292748) (lf 8412697195586731589710) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5973401625) (lf 7231844334202947633172) (lf 5973401625) (lf 5973401625)) (lf 3162407)) (node (node (lf 1812111379) (lf 1144013269854748716) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 1022435873407041568) (lf 3691307031) (lf 3691307031)) (node (lf 61029808136231) (lf 1153012774138593302) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 12550627475) (lf 9297996778346138517550) (lf 12550627475) (lf 12550627475)) (node (lf 13758963909) (lf 5682272791614206427148) (lf 13758963909) (lf 13758963909)) (node (lf 8523735143) (lf 792721501521838112) (lf 8523735143) (lf 8523735143)) (lf 95666571755566)) (node (node (lf 12013854883) (lf 1035941170838618166) (lf 12013854883) (lf 12013854883)) (node (lf 122609439694991) (lf 1153003977508569102) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072827) (lf 828759094633889840) (lf 2072827) (lf 2072827)) (lf 1144026464464650316)))) (node (node (node (node (lf 1597573) (lf 119855828041818) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 8043699252721969889338) (lf 96218610196643) (lf 96218610196643)) (node (lf 12396716463577138528272) (lf 6789140487533087719438) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1153061709118619870) (lf 140749300269104) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 13624369291) (lf 9371783745845017919518) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 9372081016405773746266) (lf 7583703087) (lf 7583703087)) (node (lf 122610245099727) (lf 846777894947979284) (lf 122610245099727) (lf 122610245099727)) (lf 3195205)) (node (node (lf 1220755) (lf 981896874993221676) (lf 1220755) (lf 1220755)) (node (lf 139100906021045) (lf 1044959919931719728) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638241481) (lf 8560262110191096102934) (lf 15638241481) (lf 15638241481)) (lf 3359103)) (node (node (lf 87971266199692) (lf 927840484519755828) (lf 87971266199692) (lf 87971266199692)) (node (lf 5973286983) (lf 6493992581253686394892) (lf 5973286983) (lf 5973286983)) (node (lf 111830139851395718072385586) (lf 8560181050895361425440) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 918833289090400308))) (node (node (node (lf 565253) (lf 783713199668428830) (lf 565253) (lf 565253)) (node (lf 3825606697) (lf 9298140900131284402234) (lf 3825606697) (lf 3825606697)) (node (lf 14564237461) (lf 1153022669206519822) (lf 14564237461) (lf 14564237461)) (node (lf 3326217) (lf 140750777450566) (lf 3326217) (lf 3326217))) (node (node (lf 96216999387275) (lf 8412697169198452523038) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873587) (lf 1022399588314824718) (lf 3959873587) (lf 3959873587)) (node (lf 6241853473) (lf 6789095455934860443670) (lf 6241853473) (lf 6241853473)) (lf 3359067)) (node (node (lf 1677910037) (lf 1135026961187029036) (lf 1677910037) (lf 1677910037)) (node (lf 3959808031) (lf 140752723673156) (lf 3959808031) (lf 3959808031)) (node (lf 1941675) (lf 846773497304055834) (lf 1941675) (lf 1941675)) (lf 927828393717252126)) (node (node (lf 88521357615255) (lf 918833287546896436) (lf 88521357615255) (lf 88521357615255)) (node (lf 6107521091) (lf 140750105968652) (lf 6107521091) (lf 6107521091)) (node (lf 8523800631) (lf 846777896021721124) (lf 8523800631) (lf 8523800631)) (lf 8926396470))) (node (node (node (lf 335897) (lf 7527055295275178770462) (lf 335897) (lf 335897)) (node (lf 3154468899) (lf 963882477960216652) (lf 3154468899) (lf 3154468899)) (node (lf 122609976631495) (lf 6789077440436839301140) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 1044943972181180486) (lf 3162391) (lf 3162391))) (node (node (lf 139277) (lf 927837185984806956) (lf 139277) (lf 139277)) (node (lf 103915996995749) (lf 124804636835862) (lf 103915996995749) (lf 103915996995749)) (node (lf 107598678076771388835266596) (lf 1153009475603660822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359079)) (node (node (lf 14563877013) (lf 963865983540707374) (lf 14563877013) (lf 14563877013)) (node (lf 14161600707) (lf 6124958620587021942796) (lf 14161600707) (lf 14161600707)) (node (lf 8389501005) (lf 7305649331493499338784) (lf 8389501005) (lf 8389501005)) (lf 125353251864620)) (node (node (lf 270367) (lf 1026922976333217846) (lf 270367) (lf 270367)) (node (lf 100344827939107644646129676) (lf 8559955861018387841038) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248886969) (lf 846777896155938854) (lf 17248886969) (lf 17248886969)) (lf 1144016568860000314))) (node (node (node (lf 1646745) (lf 918821190502891550) (lf 1646745) (lf 1646745)) (node (lf 3288719375) (lf 1035941171509903438) (lf 3288719375) (lf 3288719375)) (node (lf 1777817) (lf 8560009907512451268628) (lf 1777817) (lf 1777817)) (lf 3375405)) (node (node (lf 10403094675) (lf 117653515976748) (lf 10403094675) (lf 10403094675)) (node (lf 3825639465) (lf 140752723378208) (lf 3825639465) (lf 3825639465)) (node (lf 131407277777095) (lf 7969786155846221561878) (lf 131407277777095) (lf 131407277777095)) (lf 3539313)) (node (node (lf 14698373275) (lf 8043699246124900122670) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 6789077436038792790028) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 846777895753285664) (lf 7449731119) (lf 7449731119)) (lf 927837189676056622)) (node (node (lf 55528894341157) (lf 1026938369496236086) (lf 55528894341157) (lf 55528894341157)) (node (lf 1071978770998051014) (lf 6789095451536813932558) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2072701) (lf 882808892869345328) (lf 2072701) (lf 2072701)) (lf 981897977524863054)))) (node (node (node (node (lf 1597575) (lf 125353251962980) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 8043708259921224646714) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107586579) (lf 1153012773601722382) (lf 6107586579) (lf 6107586579)) (node (lf 17249059068) (lf 1044938479991849016) (lf 17249059068) (lf 17249059068))) (node (node (lf 9887797105876965343236) (lf 918821192918990878) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 1144039658134306916) (lf 7583703081) (lf 7583703081)) (node (lf 122610245034143) (lf 103364025876500) (lf 122610245034143) (lf 122610245034143)) (lf 3162439)) (node (node (lf 1237015) (lf 1144026463994478636) (lf 1237015) (lf 1237015)) (node (lf 483383) (lf 1022424879901212728) (lf 483383) (lf 483383)) (node (lf 893003) (lf 140752387751958) (lf 893003) (lf 893003)) (lf 3473791)) (node (node (lf 103364831641740) (lf 98963563135028) (lf 103364831641740) (lf 103364831641740)) (node (lf 729161) (lf 6494001588452941152268) (lf 729161) (lf 729161)) (node (lf 2056419) (lf 8560262115688654241824) (lf 2056419) (lf 2056419)) (lf 1144013270325116980))) (node (node (node (lf 1613957) (lf 918821190502809630) (lf 1613957) (lf 1613957)) (node (lf 11879653543) (lf 9371972912422530613306) (lf 11879653543) (lf 11879653543)) (node (lf 14094467220) (lf 1153029266276384782) (lf 14094467220) (lf 14094467220)) (node (lf 3260685) (lf 140751985410136) (lf 3260685) (lf 3260685))) (node (node (lf 113811198697611) (lf 9371927861033094037534) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550824099) (lf 1022425976594284558) (lf 12550824099) (lf 12550824099)) (node (lf 1859683) (lf 1153006177068728342) (lf 1859683) (lf 1859683)) (lf 3490139)) (node (node (lf 2214797333) (lf 1144039658134208556) (lf 2214797333) (lf 2214797333)) (node (lf 8523276319) (lf 124809066020952) (lf 8523276319) (lf 8523276319)) (node (lf 1958059) (lf 828747000005984282) (lf 1958059) (lf 1958059)) (lf 981871589245796382)) (node (node (lf 122606352326807) (lf 9298086853637220974644) (lf 122606352326807) (lf 122606352326807)) (node (lf 14698520779) (lf 140746884349964) (lf 14698520779) (lf 14698520779)) (node (lf 2089207) (lf 122058408493092) (lf 2089207) (lf 2089207)) (lf 918836587625283642))) (node (node (node (lf 1187975) (lf 8412499010814847860766) (lf 1187975) (lf 1187975)) (node (lf 11745452171) (lf 9371927886321861476428) (lf 11745452171) (lf 11745452171)) (node (lf 135804653068439) (lf 6789095454835348815892) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293463) (lf 1044953867785830488) (lf 3293463) (lf 3293463))) (node (node (lf 10805715087) (lf 1135002771930857516) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 1022407286104293408) (lf 103915996881045) (lf 103915996881045)) (node (lf 130307497435301) (lf 738672808435154966) (lf 130307497435301) (lf 130307497435301)) (lf 3506535)) (node (node (lf 1269787) (lf 1135002771930923054) (lf 1269787) (lf 1269787)) (node (lf 11953832472922519257092) (lf 5682263784414951669772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 6494001599448057430048) (lf 15906676941) (lf 15906676941)) (lf 9060614188)) (node (node (lf 10805829777) (lf 1144016568389681206) (lf 10805829777) (lf 10805829777)) (node (lf 112713499443340) (lf 6051207674188580175886) (lf 112713499443340) (lf 112713499443340)) (node (lf 140753999036600) (lf 8560181054193896308774) (lf 140753999036600) (lf 140753999036600)) (lf 963882479369502796))) (node (node (node (lf 1006739467) (lf 1026907583170396190) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1144027563506401358) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696388745191309338) (lf 738671708923527188) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3375413)) (node (node (lf 12013723795) (lf 7516635180) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 124807187562532) (lf 12416622745) (lf 12416622745)) (node (lf 135805189808295) (lf 1153018271696814102) (lf 135805189808295) (lf 135805189808295)) (lf 3539315)) (node (node (lf 120409073868939) (lf 7896134300734210031662) (lf 120409073868939) (lf 120409073868939)) (node (lf 98531217821735768226848774) (lf 6789095450437302304780) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718415) (lf 1153022670414479392) (lf 17114718415) (lf 17114718415)) (lf 981880385338818606)) (node (node (lf 125906229436579) (lf 119854284357686) (lf 125906229436579) (lf 125906229436579)) (node (lf 1071978770998018190) (lf 6125039686479826386958) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1711436586065756252) (lf 122058408591408) (lf 1711436586065756252) (lf 1711436586065756252)) (lf 113258624057422))))))
set_option maxRecDepth 524288 in
private def p24468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d662e184730bc13d5e2ce815d8bba177c0ae83009eab108c2d54f539a5633440d78c0c8d1339cc366462b8c561a227a8c5ad0aa617f62f385fc9e9f16fc78146838d0619ee37a867a9e9b2b3c57f82c916393d2e0fb87649e9300ec01e88c69e8f19840b14f45807600e40cb45ff8bce17fa7a1c41b08f93ce60fb8f389e830b0c2d54f3f8b5210fa79ec03b007a0ae418a82e49e770b34369c6d30dea1a0a79cc5b109821554149825309a609ac79bc6d10e0619e279ac1f715fd3cce2678b4e9e6308a45874f179e2e0172797c27d06253cb602e8f1701413cae01d803f087d3ca6211843e9e4f019c03582a29e4b11cc2314f238dea1b4a790c56f09e518c6380863100b93c562d6855309820b8c0fa8f1509a53c7e36887030e1d195e38286569e3b1b7435e46fb8e1a1bec2cb4f1b892217ea319c63300b91936383864c9e33017404e8f178c7618ba78ac6d10e061c3c2fe4f1381da049a788c5b10dfb1c0c37e85968c831c1432046b18b72111c35884f28c771c1c31d4f0f82b6039c03d481188ee1782407c811101e01ea786c6dd0d0518ce319810d0dd61942785c15d00f507e611881f89e1317cc2bf83c50c36166c2424f0786ae0d4421c4f0585820afc1de4f038be2160430a4f018be217142bc86148c0b17bc3024eff81ce0782357c7030d5d3bf621184848d531b2c35446dd8dea1b7277dc41b08f513d626184f49df316cc2b7860c9def03840624ef58a8216942454ef386f213ca778c2bf08723bbe1b4802c9ddb0eec1ee4eeb875a01ea769c5f51cd60c4473682bf05823b4a743c3190bea3a1a330c7050cc13abe757805c9cd717d42a3826104c639aa343c6c30d0d18ae31586768dd315a4306452d8dd214b2774c5c70c253b462fa85a9057e0b04768848c9dcf10bc016470b8bea121c2d483128c4b18943854ec18bd60ecc2ab8ec09dcb09742a44ee38bea09742c0861b0b3a0c4a770c37307b92a162fa825d0b020c2c2ce861a8d6f1c6435b46c98bea2a12313c6270d913b7e07e81348b6f15a42db860c9dbb1094213802c854f17d430d42a5854e01c41524edb842e0a3a76cc3c7078600b276bc243047a138a746c4c70996087a372c62b0dca14b235fc6270d7d18262fa86088bf717a476a85fb0e2f1c2431586b70e2e3a3276ac3b50ae617a42c5858f0c1a2a8423d46b98e1a1ae2769c3cb1da30f2401643bd87820ef40164aa195421ae21acc09706b204140164ecf853a162236dc6db0e393b3626484cb00593b2e2da860c8d4f1bd43534ec98b123b1e385870d0ddd3b1673986ec9d871084233460986321822760c71b0c4a1ae438b862b0e12124c2fd858f08f53afe262855d09c53af60608ebb84ba0a2a75aceb50e2d1b6e38186da8dcf1b9c29644f586f213d2358c6dd0dea1ac275cc0e5055118362f4860c9d6f1adc75ac7190e113ace10e857d04413ac6027821d0afa39fa757c6eb0c653ab61a8838881f710a424340f981f603e42d54eab85720c2a754c59d0b52118a753cea71ace08ec6b94ea7846e08e46be4ea5873e0e846cf4ea38076055403d4ea189fa0ea422d4e9f83ce08121aac05106aa0eec1c34e9d87420e6c6c84e9b8abe146a74cc3ed06aa0e1a22dc04f08b53a5e11c82351a9d3a56027824100f53a4e0c4818d18d9116e110802b0715115e22d84570b553a4602883a900f536ae2c38daa9d1f131c2f885c50b553a2e0c1818705c919ae383866a9ceb013c73a4e7f847a39fa742c15903c139fe02781e7044139f607180e7174139e602782411ceb088400a807a8d3f1c1434f4e698b0610025a6c7190d112a86312871a953339a42464a8f898216c42aa8e78918f0ae417246918bde1822270c4c509c10cf65518941067a2a8454c85ef1cfe231c3488a4102d62a1618785370c11299e32d87010c891a461928aa2867b0cf431587091cfe231c55185e90d221ae4312871b1ce2124424a8a8f14ce17cc0b68e8b077e1222348c55915460cf431587091cfe231c2f485fd0c02163c24884950d222a3c533857588460ec62f983bf09150cf635b871707622a8c73f88c715422a142f4857514ee15cc30685910d22187c192832f169a29044c7833d1ce915d673e85748d23057c0b68a8f092211f22baca850aea2a3c2f9816d078a12222bac4910aea1a42542c5e91d162a3c2488e8d14ee129454285b508363a12746c5e90ae60ed4306859108f53a2e2f4849b093e2a1453b85b51d150ec655183b115330c64348c32514810ec655185ef0dca39fc4638691151e05b43048e8914ce156c2f785e90a6a14dc2ae84891cda2a6424f8a41098229dc12a8573076214b2745c5730c193a262f78e868d2317bc73f88c715461a445338e878ac21822742c60d0a4611ea348c7170d6e17a424783b308f6164420d8a850c1a15cc53b84a51c8118a631486909cf717cc73d4e83898a0dcc2744e818b5e15642fe4e7f86622a8a73ec5b7141539ee21483c5091539e60fb84d69cef17a435b86b90c561894384871b0bf6147430645758bea17a4306833d0a4615d423f898f02be39d612e83128dcf1c343734e738e321c5a738c5590c0139be08e82e0867b282c2db82bf104e183419f833d0aca15cc463898f14ee0974060828f051608fc1104e6d891616a41884e6b891639a621784310059399e03780750555) (q (ReplayFast.packedGroup 6 0x18747c946b38dbe3e4c44085f70d66187a4f3c2b90b551ace24e89f10d6612544f3857502ee0c8c4ed46b383ae1acc2118627097a101423589e70aea10ec0c1818b1b0d1b7e36f8f7a9f3b046c7ce4f7b9f8e2842505c5530b5a180a36fcf930dbe187450746df91023e4c4ff84910c1e17c47e984a313f21b7c20d81d709221ee43db8fd71ef61c4438487131e461adc313847b08fa12f428f852702be05842358fd513b616e450588ff098e3f445028fb30b520c4c7edc2611fb3098c76e4fb38b5610e415c835d1f653f5e2d785ad133e281477983730baa04742204fd58bd61ee43db8f7b0e1e1c2437e86b7055a11f40af816113b60c4c2a1826104c63b742d546df93ce1b7c7be4fd393fe12444f884ad076a1b7c210847308f6163c47f85590dc61c44791840513ce10e421d835d06e604747d98a049f7b17047de4efd877e3bf27e8c5131de53ad62ac85fc9cef39dc23d851f0a46180c75a860c9f9f144c2ef4283850615227e6ce7308f6148c3064fcb8a1217727dec5130a021414297857d1dae3ef410e4fc9884610e27e3c33111013f1675a85fc9f8707ac1014fc182ee122a7dfc5630a913ef60f384e29f770d441c34fb9880a279a777c11d05763bbc21f4fb7832211027dac5790b8a0e9c1d785009f67135c0fb899e9f63108421c4d999b320fa46094faf884216aa7d6c24304393eae0aa83009f531a4c1b24fa78d7211ea7d2c35f0d1601726d0cda11b32111466b4fa384ba0a3a7d0c55d09c13e7e04780c29f3b03d40964f9b849e146a7c9c8811f263e661988a109f2f16fc7c54f939f2622027cac31506213e4e7a7832d12b91b7e35f86b38e263dea354ce670903092c18043eb876a106c36c86df0d721aa4359848107d606bc2254f9185160a3412d82209f1f111c35786ba9f1b09741854f8b8afe18527c4c4950aae18027c3c3730871188631086429f0b157c7704f83811e031230cc5810c313e0623585e49eff15743024f7d88363d0e2478f429ef71b8c47f4f79892a155c3014ef38abe3bca7bbc55f077e3b827baceb70bfd3dce75b86029dd315fc7744f718ac218127aac41b09263d0e1d9847a9e5f15841f04f2d982606ac5f74f21848a082a78ac24d0a353c4e1da847a9df703f40964ef386e61382778c5bf1db715fc30943f98a7a0fe2749c351071539c637386d89cdb14bc3024a9985823bc238cc0311e591c362f38f148123012c04846b189861ac2383c5f315311c162dc8ef28e0717d473647018be63d5237fc5f51e5d1be60228f128deb130c79046f38bd23d0a375c5eb1df507e601a81f88dc7179c73846e184b63b6a36bc1851d251b4607282aa89a3130426844f3898613ca0fdc03503f50d8601b836086bf00dc1af4363806e0d8a04ec0310139027e018809e814300c40504129808a04a2093c045024d04960228124821f00cc08740af808602ba059c043016502c602180b0816b010c05a4213808e084a10ac047042908460238210822700cc0894365806e0d92088c03302210436019810c86fb01241be437b80920dea1bfc04906fd1b3e38686ce8c6b1c6431a46cb8e321b5a007c6eb001d1a6e375869a8cdb1bac336463f8dd618fa323c6eb0c8d1a8e37586a28d331c0437046938e021a6232dc7010cb5193e380864e8d0b1a4c342467d8d2619f2359c6cb0d6514b637a852c8d871bd437946818e061a0234ec7030da11a2e345869c8d4b1a2c35246978d861b8a339c6c30ce5188638386208cdf1c1c34b46638e0e198a31bc7050cdd165e37f85968c6b1be42cb405d8c6e0172317c63500b918b6317805c8c4718b402e400f8c46003a310c621001d0c162f683048c07179c30146018bce180223fc5eb08fd12062f5848088f717ac23d447d8bd611f2269c4c109a5135626084d489af130426b4ef780963bda784c49d1e113ba62f88ee89d6308f47584eb3809e3aca76bc4c51dad3ab60288eac9d7b160c75e4edf809a3b7a2b9c5731d9503ee2f980fa9d5717d47554e9980a23a6274fc23d1d3d3a861218ea0843b013c10e421f809e087a110c04f044108960278224871701441c5438f80a20e3a1c4c05107110e1e0288386871b01441c646178be2185a30ac5f10c2918662f886188c2717c4309461b8be2186a111c04f0445081601e8204891317cc24444878be6121a189c5f5062512362f9848c890b17cc242448b8be6122a77ec5f31df9181e2f7860683e7132c0f9435b89920d6a063c04b018d141e2638506825f01340974131809a04c209ac04d026904ce02681328193012c06440c38096030a062c04b018902a601c80a8825b013409644e3898a138a273c4c509cd141626385048a07131c2814501898e1402101c03d0405082e01e820a840f00f41034209807a08221bac03f06e90c2e2fa830a861b17d4186430f8bea0c3a188c5f506213a062f38e8089cb131427244e9898a13a251bc5e7146d3bd62f98ef49d1b013c746409181860244049c0930a91042e02e810b0c9a18ba7b7cf6f052e0a7446f4f6f93220a4c4a14f6d871613241ab85aa9ed716ac0838f68885710ac216802c9ed3150c2a080991d993d9e6e88deb05da33ca7b2cd8d1c420d247014f63833e066404480a89ec316642ee4f5f8096013c1444a378bd617b451b4f5d898a138c2ef824702b93d6e2aa81f704d5) (ReplayFast.packedGroup 6 0x7ac16151258022006403d42d585aa16aa0e2c1c5224944d61ea809ea267011409b8632a2630d4c1ba512f8b8617041c5512d80920d3c7d2512b86a23a4c1c391298af6140a893c13f20890236045808d0a9144962279116a24713741ba512184f202ba88fc23d21a544761f480b0a23706bc80f4633806618ca88cc03302860e7c319511782a2400288ac03901c601ea889c6670c7e027a888c57f0c35443e2518ffa9dd3128c774428184fa0a042a4510d81de41fa885c445024d442607782718592043a134c2690a4209c2883c047073213b431786730429441601a813d008a0e8c8055103871a0e3c0398025018d44061f98386a1ff08a40f281faa1fb0fcc7c1443d884211cc21e50fb810602ba87ccb1106922c7287bc08f1d99408e22280cf20453cc609b8b0581da049257ccaf91e622c1287ac651021943ce06e8087018543c6040809ca05313142659028a1df07041474acf959e0b2457f4af9846a08bc57c50ed8c5a193408950eb85ba435a58bc087018d2c265848b1704562c3a584c239045e2c2286fc3a721bd43a60668eaea1af131426590d6a1cf2d3433f50e5899e2baa59fc4bb09722cfa871c4c50996092410350e1883611f234bc6970c5d437e26384c9089a0e2a86ec3fb0955436e26284c700ca018c28d4b25964a0d2458b50d995e22c841a48b14a1af091c103508995ca2b7c1648aca9f0301dc03a851a82eb05d40b8802c88b3011422c8bee959314bc29b828a88b32b245638049008e310460f845909fa13fc2ee85df08a6422222dc1ef058511660238c1f009231045648ac71f02088401381ef08b2116c0984f818092310403c80751f02311c229838b005204c27c0c047183e09041218f8088c31084213813088b3116423085aa88b701dc03a845aa1ab090411050d383ce080a868c2bf04c20c2a7d6c5071f5a1402867c4e904921382866c411081625ca865c0e307c13e7e06f8f9e9da3013402581d28e0f05f4768817d0e0e0c4a768c5a91da11c1e2a3826104c61c1a864c1231a35082e123820aa18f131c2e48faea18b191c33350c38b6a106c8614fc59f8a18322cbc1f70b2d42f620d90bca187124473b470589861c12860c14d025d42fe2d484831cd60c4a85ec4911d6f180c75b8f12a17715fc25482a69d8f3ad47638ecea1730abc2de8634a16f18747b850b5829e04ca365c6cb0e113b4624683cb1da1118e1c285c908c542ce28585671d9d42c614e826a9d9f154476750af8dca19da2cbd025055e165a856c249041542ae2cd84250bba0eb41ba50a98a26178a853c4911e261afc3898600a14b079c10e4fd98b5242047ec8310a1470efc1e48374a1430dcc2af84e905be10fa84fc2df0881427626e843ca1371b3c37750998cfa1bda84bc4231fb9425628584d0a127166c2f1509182ee15d2847c373087d0ec621483b0a11b03fc080908b8b9e16aa808c1af20690d561c5838706aa4042844c14f0ba6421e0989085820203fc2d5400b801600141f480b106f619263528648a10713e43114fef81da043a1f2cfef0a350f7e1f2853507bd420615f8261062141fe1c9834f021a19541af421389da084a83ec023015119d6276821306fe1a9433a44f98cae18dc0928211034209cc061445189f211441c5507b81a600c402280ed0c6541e629b854707c10ffe0ac80df1dd50fe61fc83fea0ef15e430d5075865e0c8419389dea0e716fc2ee500580ea4012838c2971c2d41be12685dea0db108c0b68486a0d70ea41c650698b3610ea833c52f0a7a0f8232ac68b0ca941960a19044a0c714f429783e2a0c312e4732505f80f20aa282ec54f0b5e17f282dc233006a011409d8eaea0b31a1c17d50578b8216aa82ac4330b55408606e9020a0a70434828c64f0c89413e08185aaa09b03b4086504b80e2146a824d0070219411e0f48204a08b03bc08650438df2410632c903f8c9a043281ec2ed03ca085281ac07f206940ee31d8642a073043c8098126a06f01fc0595035816240bc321503381e2059409390318cb61992817c63b013d40b63308638a057021c06e80c4a05309141035027823a0b8417282470409409615782f30599408e0d48139203e03c4322865b024d3bae01f8eeaa043021c0544f1f9e3e134280fc0830161407606c80d11801406e31786970a2140666b784bb1c1d3a4e1d28e92a02f05340995015821e404e3268658a02315ec2a4500f8d020b3a52bc40514ad40361648b869ff309747fc500b846a3aba804c30d061e167429f8614a00f18fc328500580de0aa2801c25d0625400607e812e9fff288c2028a1a9f9711ac7e544d383ee16c42694ffd83ee0b327f5c5571fd524ee2a9855912753fee2c0861a9ff30c5475549b7936e10144de4fe9862a3fa2293c52708f53fde2d78ff09feb16fc30b4ff3810e00b27f8c5590c053fbe2e085069ee7155c7b94fed829604b27f5c55912353fa615c830c9fcf098c1874fe5826a3b7c07f830c9fc718c43224fe182a204ca2cbc6850b2d3e661dd84ac9103090411146b391021acc7cc4fdf80e60dd27eec11d08753f5e210843a9fab346c2228e549f8f0da421c46b38d6622042df8fc69a2b0ae41704c459a2a06a46224fd3829a04b27e3c32d0c3616044ae4fb38c9a18b27c9c1771da53dee0bb83b08d671acc7bd46df8b061522359c6b3141e))) (q (ReplayFast.packedGroup 6 0x6bc80f86450cb618c409280351b5e091c11e8f668c47157c74144fb819a027a138c271026e04ec09e8c871bd637ec5898b1122d909c61388117190d09c68a48d6909f609c406b80d11746308c81581c11bfd09c60198045004e015c07582710c46090411e82431bd636bc70082c90742042a138c6590cba193413846238066011408f802700ae03ac09486231ece18f4127863107423802138c03300ae09c4757462389f645246b4802700e2008437c81a1018a308c0d791651a6e06145d1915f1bf909c601380eb074209c227dc033008a009c02b80eb0c461a7c27d8eaf0cb20e8432682719c0209241278daf04e237aa34fd1491ad2035c5d19163036203ac821462381d643d227dc0eb02521be41f3803309f634dc08281030c4513ee022802700e2015c01091411bf20e5427d8e788c4703ac0948109006645246b48045023e015c014810708a218c4311863d0d3e4274611917d9bfa06145d183d300fe027a84ec3e7004e39e484e8df89cf3047c1bf84eb1cf237447b384ed049e380273cc07500e201e473c805aa2f700dc1cd8eaea2f312dc6fe5177869e0e4c1af4027822e009a8bac3a700f545ce041911c88a30e441d083951c0237e45888b13073e37ec22885aaa2df0f4c808516d8ba603e28a0c1a1035e45b2899c1b32239009e0139040a11b35a40df81e0a08341046fd4fe39bfe37de06c80d701a235a45d18c2307e6070481544fb8d4a0172013c0271c020e8427d8d6901b237dc6fc83a7211a321c0198057005244cc1c383e7228233cc07e8d37213a308c021916b1fc6407a8a0c0d900ae03ac0228632a26711346ff509d87e637fa747c10101fe42726fbc0271c020e6402484fb1ad24234643805701d6036431944fba11a009c7008c8700ae006c009815b074213ec6798e8f1bf237dc03d80cb01d644ca6fbc0eb075645cc6fb4e8f89f633cc02280271c020e840ad908d190e00cc02b801b002600a45888b13074e01ec0658eaf0ca2411469b8105020637fc1d3844d1d1d13ee0148b111626040407f84fb1bf20e9c84e44fb804e38041d0815b211a321c02b80eb0036004c02491411bee0eac27d807aa28303f469b916f221942366438137028605046798dfb1bd62c445898f658ba64212013c027003641046fd91751ec9009e6438b111626009c09b8143211a33ca013cba301ae321c5d19141004e03ac08686510c7e2c44589809f010234dc082810322ee422c6fd517781d6015c88c5175875e08328b9d07f22df0f3c6fe508da11a37ea013c0270092011c6fc91711ba145b6611916f1bfd431e61180430c6542762298e8fa0ae0e2a27dc0cb0c65016e1758dea80af015c6f5823b1c0208b46e88227004e2c44589805b09f603e216aca67024908360ad911480b7015c02d82bd05c1016e01380571bd608cc6d7822d1ba2089c103822100ae37ac11d85131c01015e84e8e01046a36bc01382270406089c013909d1c0208bc6e88221046a36bc00d801300423b7402b80eb16222c4c16282bd02320b548638e8f190e13fc0878df90c96016c02cc0591bf5016e32b916d19e6016c02b80eb041a442c1f381a1096637fa84ec01b0026009c0108edd044e2c445898117190e45cc6fc91711ba208a46d7909d0ba20b5284ec5db213a081a8b9d16d19e6176c6fd84450bb637ec02d80570d6b03ac238c471207e1ad227dc4fb044145c627e8220a2df0fcc062516d844e45bc6f5814f22da0c028b7c227004e2c44589822d047637447009173044145b68b6810116222c4c8b88dd1045245bc6d75171a2e238048b68b11162645ce27d9084a2e345b40808b11162608d411d8daf1bd645be2e082d4a2db089c013916f1c0208bc8b6516f96222c4c84280f501fe1744170420d844e195c34f80eb004e1114094837f09d608348b6c2211ba145ae0d481a519e603f469b516982b6037c8b3c1c103c1459603f80831746458e0c28d36a2c3035c1e8809e836f06dc096515f87a6027a8aec0d7229f0f4c8a1c081013d410625a8dfc825f171c251911080b3450c0ad914f1a6e04bc6798059208206bc8ab8c22a2b7108c245515982b6455e06f81e0a08301648a78d37025e33cc07891432082032c06f80e318462e8c0419141013e40d431c83e70cc237fc0b2915188f212b28a0c3d31bf9410602c91430ccb056c0f0465f8d0e197a02cc12f19e6453c69b91430342077c6ff81c11846020c02c847505d637ac1778dd1048203c40ad831f02c6176c2e985d91d2a199401d815d0c9e321c162811080b3453c69b91431bfe07046118083034204bc67980f1160a321c0c78437174637f46fb80cd07aa44d481a863d07ce196c349914100b20492582c13720822c12097d14302b6454408b9155025d45468a1815b22a22e8c07181e122ab06fc6ff515384820c028a8d14f013606728a7d14302b606140c18ba3229e33cc800c1b72001453e6438dfd02b601140768137021a194431f80d707a6027c03f8c230096037c0dc8dff21fa37e41ca907f0c6637dc113803f075601ea8a6c1bb03c1452e03f80cd0161452625c8dfca28f421409751458b9a42128a1cd691c0617641a28dea9ecb176c2ea8f64a2830d7c1a6834f1bf20e9c1c3513f879e0d7a88bc1c3222d44f61248e90a27318ec3379138a277108c243513987aa0d7c004809ea26f) (q (ReplayFast.packedGroup 6 0x3bd4217848aa3af02ec04c42a3847e0a8a772c5f10b023b9282fc07320bd475624e8edaa3a7129c30b51d182d612b28e7c1771cd54646250817d232146962e384a7054d10c6250816d208510be2178431234a15228d3c0ed026e469a8e6c4a92221472e2bc8500a3930a5c8c551c78b8e16048e151c5895241da8e1c4a70c3513a601f803d09d1024606f8090a3830efc1f051bf8bfe1a1634287149fd305ac7f451bd962616aa6b7cd6f1bdd0d8626783609f2b0ae47ca51bb874218c2279c5bb09e546e62ce85e2a36f14248dac55f09c546ce2bb852c859f0bcc16751b1809e014428351af929e0a4c47651ad926a0a4c4c451ab8572400a8d4ce9307ed469e80a812489cb157c2724f41853a37f2014c02900563d028d2c25f04b600b26b7c3451add468e1ae809b07bd468636e870486d700ac1b590cea33f1584887519d8692362a5d8c3cf1761140e2bc85c50a050fae1bc83eb0e09466e12d821b03e546661dd83e0a05f40bc3165197820606028cac24b0545464e12e830ea3230c4c29f85470c3612362cd848c87b30f641ed8548a31f14bc29e83dca31b1a84188518b8ada1622773c5c10a0530e661c8d87035234224c9c9931dce251207bc3a101ed4626120821ea30f14f424651859d3e0a1c1479183848a45c284dc54d0a1642cc84d84d29f070a1c14285831f05460612682aa93270a741498992a15b15f410d81f3215a140a04bc09701120f820e8c04d00960742385c70b0a8e1222773c29711c105fe2fa83130b56040c0bf8ee69def0a1c77b828e818b0094062517f82d60c3a431d17f064e0ca4431517f91060cb44af517d8aa209ba8b9c34518d145c607082aaa19f13a486782029f4f3b2c20d8fa70e351ad62b686b4a2df45b40ba8487091210c41e5802ca2db10bc1e48484a2d70a4c1298f5aa2cb07dc12a90b0a2c70ea41c350af852a094c857826ea2ab094c14a8e811eb6450633e8714953316a454c4471828611c2896c393225909c609d8270a20f08bc8835057898e415a855c43321553db60288f6c82930e8c0a446b58a9e1ad2146c1af051944ce0689132a27303448b7512f81a644e2808c0cd2021002e068800aa0f704e483d4df7828237da895c0d122e54476068911ca2530e94895510b827a442a891c13f021940d6066903487ff093c1ff4213845e084a7f1c0e51fc5443e18d8690a2130eb489150fd848645c287ac5c7221d431e0e390fc8e0b15c43825037819a40da852c2450409407606d901c9fd7153c7f5493b8a9e24ea37cc1370df11bd62d986f4a13b092c368508d847a429222cc04308b12c5e06e8b16a0ef171483b4fbb874a3eea758c1e71d613ab61d28eac9d3f00f474f504f8b0603041474b13857a2c4a826c1df03ba01ea821c3bf09113c2e1258f0aa07f0dd401280a89fc709141554f65848a080a747d07d04093a0e022813d0c6139e6270820481670024059435f8b060fea0a4c23b029218c2001c0370d2618c4001835e9bef0b240894dd1834a43ea04ac097012a1522589c2bb00592c46015820493cf17d44f34b0585760af476c416f82e605bc76646b5852e162216ac59b0bc10a3688d80f105a90a16146853f05091ac62ae86908d4314dc34846759e02146a32fcecd06a216ac15f802c8a1b153484a445186f2142c3584397891606ec242421183ee36ba080c4a10c2d01660768b0480af04dc82640278202143402c8cf301ea321c013807500e2015c07582111bf201246ff863301b24232108c50d00b233cc07a8c8700ae03ac7f190c70052009c03c8211088644046ff437f8c76450a108c05919e608446fd80f5190e040428686b4842308446fc805919e6009c03c802916222c4c747410180520164679810101fe1142108c05919e603fc0808b11162608441cb83991bf6422c70042119bfe016467980f5190e143401382111ba208f46d782411bd603f469b910900b233cc07a8c870066015c024850d0ca23abc06c8d69037e1a82108c6751bd6143402c8cf301ea321c07e8d37004e0dfc1248daf2212009c1bf82491b5e079433a8deb1bee308c03880211cf2030c13980570c9618dc174821086ff37dc611802700e2008473c80c507ce3804276865f06fd19d66fb8c230042009c0388e79018609cc06283e700ae091c1278daf1c02079433a4e7980b233cc0e48dfe9bef01646798df71cf2033c8aa8d689cf3068402c8cf301fa34dc04180490a1a03d4643803300ae18c432291209bef016467980fd1a6e012428680f5190e00cc02b86a11ad245ac06786310c8a45ca350c0270d3f01d403881e08cbf0164679850d01ea321c075903f0d41143602c8cf301ea321c5888b13028605046fd8f651bd501665888b1300b204dc09d813d190e37ac8b68dfa84e30bec32f812481ef1a5c286405984e2110c07b8058820b0e1c894838a8207041482740f784e2110c022802700f2015c01484451bf237fc1c383f1071637dc8808c23073e1a7c69b80f7190e00cc318863d1cf2040c120824f225e140a73cd16b22fa35a227fc3d309f701fc27d410384e237fc2228df90052009c03c8443073e015c0228df70d3e34dc07b8c8700663abc32e8103020a0e2c08f80eb16222c4c0928f6709fe16aa34fc2711bfe11146fc8029004e01e42218387073e440461183e71bee011408f805701d6) (ReplayFast.packedGroup 6 0x435e16c90d6a36705548d9524b8b4a10e2924cb4f166e133c58350e5a1ca2bd2341ca9f0d0627320b7c5430b4e05ba5a0cb450a621a442d284b9096a2bd45a08191163210fc923c3ab0a82131429884c907c20dd2922c5a7098a132c18d9026a4872aac571826715bd4906121821ea47f169421f523989722ce2229c4c70992114c1c5416f82de0c42872d0e515bd3da60c781831ed129ee26584c9247115ae2b3856b14f548f606e807a963314c40c9869095672c1c58c82671565412e039904aa477159c763523982ea3bd2592cb2515e948de0c58117032a3da291ac587163143e687c8ae6a467131426590a4928b2bd42c38ae28d0707dc4a242cd856216c412a81f71eb61a0c16652318b4a448e1d5843a800b001489150f781fa43da917c599098a131c12185e124430ebc28d4b0f958a09e458751ed84a647b22fdc54f0bf5487e065809ea43b0a4c14e8786a39311cc2ee51b385b60c0272acc4907d239528c8ce5907d23132367c5c708524642200c3c50801125e24b8051009646cc1fc87c089a3171c2109190892f46cc3e086cf0faa125c3e284d123913b862ab84910c011346028804b07760fec1dd84910a5e15fc2bd87d901e63be438d862514163b843e344978d9e1f548d987c1092e0f1424e87c30fb216d48e487d30dd21c6c90e852f0af60f7407983730f8e142c268521d80a2012c1fd51c98f7e10443e946cf8fa611cc36784110f7d1b3e3e186cf0f8e1f4c2a691b30f820144027804b07763dc42e6861d0baa1f6428291d901e61c7c28586c323920d7c3b946cf8aba18142e685d51d7e3e8434884c50bde0074031905505ae080a268c5530b5a1b3c31284d114160d7424883dd077e1f128d9c40b0fa517162bc85c523611b9e2ac86e6a27b00f489e5191809a01442344a4590021ffc016417d82fa46442ce85a9148945d6028917489eb0ed43758f1d09e91a962f590a70b2646ca059c05d0c621a9432280b306f946f61b6835a880315fc20044f58b7213d2309c5f30a820f2c8de44838b36120c309521b878e02f4200462b8c560c128efc54f0bf946861248204a32f0afc13083129fdb009c7f68f66a30f0db421f44f58ae213d273bc41b0b6a39da80ac08900593f3601e803b05c53d1e0b58f949de30a7441b4edb981606d46674a45a30e186a151c0e104fe0a8a137c0db01ae09ba521c6b71f9929060bb91df1f29099629582648dcf094c3734a3b89423fea519c07300ee0782515c0ed026e405237ac50b0de92886285870487d716e41f54a19a3421af24eccf470c951a5e38886c30d690f5e03b80750a361792132c26507ad143e34b850e935b0e9c1c5490f878a1274242489188e612b23e5c095232d03ce0798891065227623e4c0e705551c860c8843a8ddb401c02b468d811e0602223c5691f4d03ce5208447144203cc8f98a3281e703cc2238a21148648845158f7d0d7e1c848ec8a45095216fc30e8eda8c1b12a47784447880a03ce9108a2b143203cc7398a4123b2291485b8a4281e7290c50c868d01e6467c25d89ad088e29041a5829d121d111e17989d881e7290c50c8f7101e6187452240f3948228643768a430ad2467c48789ad1d9e03cc28485b1243903ce9108a2b0b6a1ba438e86af143248b4519841b088e1c6c35c85690dda1a3436681a10f961f2451d86f30c1a1bac07982b3076e0ee40074a3b94321f244878551053a3b3c28484b9082a3bcc1a58a3b05f20bdc0fb912d09ad290e521922f243e29149108a2b0b6a486c520522f892a124450c8a33245b05b42ba521f948629042a7922d0b7e487a916d221145612a42508a21146648ae20d90a6a4434884522832b13b148a67568438a4371ba438d86252435489e2488a0aa44b07c416152238c4a1802910ca41094e171c90fd1110816288290ecef314751196210847308c9486e371890ea4330fdc1fd80c1095d485e2df861a815f01fc0575215826604b42e19084a4270eac01f804b01c23c2a8ebc25d23ad48460b59002a41f08fc14751cfa39e1c0a007c00f0cce058a8fdc25d22fd3fde7fb81f723f61c3a68ac315023a345236fc25d0dbd483620d8f12a13f188c1b9909ea41711042128374a41303b431952058636181a1b0c39d06c10dae2af836aa267020c899400b872a002a8e9c5c723a5134e2aa84d287ff012c1ff4703863205dc9028702a107011c841465f80a2197a79dc55509a607dc79d5207822e0b0a8e5c5c5239513a62ae84e89cd30304734503981da40e2902c5350d21480e1a88374922f124424a8916a403102c2088a4e936710444d951ff875610fa8eac0a507820f820a5c14b0261123624e83c5091a47528fec0ff026947ee34082cca3f30d441af46038a9e180a8fbc04d0096072a807d00f0e1d149e38787090dfa1adc29351f5a10a04d28f9c16d091147c612e91ef863245fa550c24304451c1e25087068de71bcc5508ecaa3b315a4765460d8bd6183438e91d90e3547b62a6829509a63cde79b8f5aa3d71b4c16850e7856209540fb830521ce0b428f4c547051546ce1da91b28c2f185430b857f0959479e0f585aa81f705b407d51e582fa03ea24dc5c70b5512261e2849f091103ee24d80faa3c70b5c2d551e183c23d128efc5470915477624e91109f5b0e142e4857b1f59476e0608284a3b31bf435c8526885f)))) (q (q (ReplayFast.packedGroup 6 0x14c420b83e08157045408780ab15a226ec10381c9159e059a103c5a51245059e0b38ab503c206841038063009a013c3a78ab71576491402c82ed06022af2103c16703c200fc2cc85a50b4e167c58782130326081c7b54213937e00fc2d285a7033a02947668107040f06fc56141c982ce00fc2a085a50996132477a839702ea01840f04167898a132403984be822b043c08a816721b624a20b3c16707ed045656883ad098a13241ba810f007e150429880df022a07240ad83e1082e07820e4cad10ed6043a08ac3ad086e081a087cad107ee02ac55c8115021e059e2d285d50875045626284c9021e0eb41ba804b007e150429884cb086e2bbc1f0839f01ba021c01680eb01ea045408c8ad51dd6438c09e8227049e090c1268adf15ca2b84571803505da079406d9082821f043c21b8ada821f2bd41d08acb021e2aac06b8167039205040a18ae524262bba0e4c50f15be3a3457081e5008e2bd411a8035007e18b432681c9208a2b620e4ce8d15c2038402584cb0992023c87b802d15aa03ac177908282cf043c55580d715962bd41d0850f15be08d4025803f128a490c3ae819721ee29d456a410f9596043c0a0814315ca1764577410f80961324265803f010e00b40758acb15ea143c56f85a5101e036c5718e8d15c207940b3827303921aac087864b0c6e084c3cd8aec8d57427484441c98b4a169c355810682cf012c26484cb007e021c01680dd0b4a169c58b80c30392059c08341c98a72150426381c9025646a2407caf50a1e2b7c11a83a1101e012c26484cb007e021c01680eb0c662b2a407c5a5009201145768ad50f370e94229843a8a1f2bd402585410a624934572823b0f362b2c91989bf006605041f080dd101e2bbc1d58ae301b6251457a83a1007e131c23984771d2601ec576823d0092493c287480f8b3211ac2f1479ba49a166492a43f781560fdc57b4783849e3a8a25fc3750a8214c48654417899613240258087082d0fde5688783097e0fda20bc02d0b4a169c0de81b9020d0fde2988437137e15041f080e302b614e4263847307ee105a25fc437137e056c29c85410a62131c25f83e108e6038c1fbce9307f6459c1fb478395a23d843c183ff158d1e0e2cc85e08ed70eb4103c5410b4a131429884c906ea081c21d474f898e012c0278abf158a2b0455d84ed15d5105e2988437137e15041f085990bbe2b1c0ad80e3075600fc74a85390a86484c20b44bf8a6210dc4df854107c20eac29c8543098a131c2ed8f15245e2b1c20bc287162d081e0c783e081572b4420b8a5115a202ac4dd85a50876131c1f38ead167600fc2a084c50a6213241d5837507c206142d285a707ce15042458b01020e14c41f080e30136056c0558543098a132c26491d503262c640169027062228dc33284cb00c61314103804f0a72150c25f90ef101e0ed41808f4d0ed61d3c3ce879b0aee1554857476f826e40e23b5c4c50e9a1e0c3b58afd0edd2c3e0b381e0960306fc5874a51898e0f9c75683e915d9105e568841714a22bb42638ead015614e42a083fd21be2b6e57784b515e1059e0b3926294a32b4405589bb01562b3c528819316512b3e29c85410b4a131c75683fd21be10ea4ddc18f137529e60a981e094eb04dc904492382b610ea408ce851022078220bc923082e2bc2491c41715a202ac49189ba94a302ac4dd492383262caa20bc0ab15a2105c49189bb030a064c56d4a4f846a18ca4dfc5a5098a1324891837493771504262853109920f841ba8065246224a608b8f6892472b643558541098a14c426483e106ea0eac25a8aee8d57063457344178a820ddc29c80ab07f600fc2d28531099613240af8083091612d420b8495092229343fb83e123aa00b407586ab03262d3c59a911c8d57248c2628a6f0b4e132c81389bb04123cd220bc4b50b4a15040af848b06ee14e405583fb098a14c4265841714de29cc9228691124626ec10481f715be2c040c99246882f12d42d2854102be0ddc29c80ab07f60e54068803f0b4e131429884c70996132424786ab082e293c1f091d514a229d453c88051252142c016811708762d040c99235204e26fc1048acf056216c479d4b4195ee175457a4a518b4a15040af848b01060ddc29c80ab07f6131429884cb248a18143488b19041206545778b4f15be2b2c88e86450c9e37dc2ec8ae4949f131426384c906ea29445278a53075a142c5a046ab8d56190489952358a86169c0c98b19062228925a7c1a124a62bbc5798b0f889e12b2409d235169d203e92e90db009e018c26284c7102e1dfc40788130a162c3a934c56f1f892cee1f48b3aa00305348005015809a03f480a4ff38b4a10ea59bd03b01392cd68628164966703c40934b27922e2472575c813092220aa568d26915a22bac0c88b26963f012c7f94aeb95d62cd425b8b33166e17641a28b1ea02b132c264803920293a3611f827f1d1949b626284cb041149ae04080d5013949a6084923ea4cf011c117862ca4cb04ec146410b81da042a931c1691d9949861958950a4bf16c42d7893c9ed300ec7b45237807648da929d2530346069455b525d8a72150c92dc04b009e0a3a92cc4730bc5495e194831f112d495621b85e2a4a72b540d78ab8a4a3090c1104afd85e607dc57e407780ee01e4180524f95da2b842768af4a49b091c26584c50409) (q (ReplayFast.packedGroup 6 0x2fc04c403b84ba0a1a01cc189031e3492017c01100f63c2c837401781a20fa405a401585d63cc2009c03707a20e6c7d24011802200e40098771063e1db2009c01106420c9c3d040119e7a01b401c801500d600ec03486b50a12004441687eb09ca20842858723105100460348011005e1f6c20587e6802300bc008875b08161d4a008c039005e0c5c2f386b50a1213943ab874b002200bc8aa840b0ff1004612986b50a12139401c806700d60aa401d8011005e031c3a58013002a005c01e8a45103e15dc90e81f70dca30541da80ad102a10c43a046b580d21d2c01e86b50e561f9c3ad8f390c46207a395c6b500d21d2c036803d0d2e1fac3b08f390c46208234bc69720b91ad601c802f062f1e1c205877680d300bc20284110ffd00fe2d78602805f00bc01dc317106201b441a80390f1e1d2c82e87110d861ad4284803d007e00ec273882480770c5c01c878f00da20d482e87110cf645ac3b2402f80761dd4017403b805e00e490e875a805f01b401c802f0f160c9c3dd402f8e961da482e87150c5216fc01c806700d60aa4034803b007a04bc8e691dd03c200bc6348d4f05920d2a017c74b20ba1c2435b87110d8619ec01c81d70e561ce439e856d08363d5424886eb08fa14ac04283b7005d1da62df80390f0e0c843e7832d21761d023a5c0390ed20c9c3c94723843a140a036c03900ce01ac15480390e964874391806d1c051d2e3ad806d00721d2c39182971c051c8e30e872280db0c6c03647758072487414b874a8ceb39b430a44e9852e35d20aec5b11ff901b639185bf0c3a13a4035806d0cea057225fc4bf1c3d1c8e18b84e9104a00e43c787650eea1c8c0fb879f1e9241d23bac31700721e3c18c83210fad1c8e18b80390f1e1d941498f27007a36ba18bc32f062d10f664784b719190c5e3918039087a1e2c3be83170ee91df601c8723007600f446387758eda0cd43b8472380721e1c01c8769087a1e2c27487810e4607dc3a547238072019c03582a900721d2c01c87230efa00f414e87f51b62123c3ba44e5807a00fc272443d887a10443db443d8f6e153c01d803f0fea10f421f87df084647643f0871b0922488a3dec5b51f891ede01c832f0f0d1eb615785568cff39cc33f47a98ad23b3a3d2c04514e90d862b48ecf1d8a16da01cc039007600fc21e83610f5210fc20c84230f5a1edc8ec871b0d723d0c3fa87a486c30cac01cc03b007e3ca41b08039007e1ef41ef87ee8f7b0d8440d836113761e7c24787bd00d200f40358301101a0bcc41a84e9104a3d2c6dc49bb86c200ec01f880d106a481422085d9137520361b0803f007610f440688039efa1afc3898ee08aaf130478843618b7e1c8c1b08f03239a18742ab8803105a1fd420387ea8feb00e401f83de8aaf155c3fa840b1029155e01f803b087a00e401f855707be1f6c3ef87e70e8b106c394c54f214d155e2ab84930766180438486b708f6106479543618e460d8439e803f007610f439c806900ce0784394874514a318747a7472986c2124452886e30e512946248841b0e121adc23e815f1e8928de2a78600937f06bc66949bb807600fc79f8fcc928b166c21f436180d2019c0d085bf06c23c0c0f08ffb04ba00fc01d8581007201ac0368441032e17541558f83051639d486391ca8e4700fc01d8f2886c300fc01d8f29002600440d0818100d2019c8f0402f8e46153c033802f007e01ac39482ab053a42c4767826f22fa08d41d0809f0c7a1a4c318836103b235aa3abc5530ab21d5a491c07f019a2cdc05746e589821b9433b8f5a901f3cdc269479b809e012c2a3853d051d1dae1d292028ebb05e416090028e9f00c402190e88b3f0cc419189708a1f10d42d544bf85923282229c0390996132458f43f781560d74925422981560d7491f4115869e0dea055c59f015503ae1138239046a0fda055c0ab15a2491c08a40ab815612e456881150a1e02ac0759015097e449c32882290c860eac229923900920544026813f006600fc1ca81671d5e2b04113923c81d702ac287813f006603ac08a874f0ca21d7458a8ad7008a2d0c5a490df24720e547578239046e2d142eb8b208ebb12e4055474f815612e4287805715ad08a656881150a1e02ac3269127086e26fc1e6800500ae08a425f901509722b5a25fc0ab09722b72114c11515522a9c0e28ab0800b18ec3268004821f06a481a40eb95a204542988437137e15041f08ad1022a10dc05584bf021e063408a80ab01d612e45608add1686449c86f864b247219040b340eb815604fc087818d01ca2b4408a83ab086e00fc2d285a70096021c7468ecd01d6041c0a8845300f6054c91c82270b3e0e54319410f81ca132c26290a515a204541d5803f0a1e043c7858051009e010402680ab01b248e405584b9072a2c0c56b8b0d045229d2087c0ab0a1e04fc5688115086e132c26290a5021e3d3408986510b3e12e45818b21168608cc86f8b3900920e5475746ab87323aba2cfc1db0155143e0558ad1022a10dc25fc4b915a5105e26284cb1612429457c43f7898a132c1028afa86ff299c798421386fe18b2002c005013d081e07786328393093c7754167834a44aa0a9c049008e2c2a08acb3f0155043e0198035159902ae568810f015604540c8815301be07840e08b2c822b3fcc06f815b03c200fc21b89bf0a82) (ReplayFast.packedGroup 6 0x7ac10446d382ba1b4c54744658b86119247dcfff0822102c50948eb9a7a161c6a548dd88222922423c5370a5e496a415c037006a00c45cd4759899e0e7480d45f98a3e163c2fc847a85730ae43ac8f948fab0f241e5802c8e0f24fc520861d0e0d1d6618a8261204d1c1e41588dd14ea1c1c499893d0faa28ec4868fe911d6497c2ff87090d6e299c25384a9125a48344924707947624343ac87068fab28ec486891912661f5449e849513751f5651d890d0eb224643ea8932905728ec4868759105624cc383c70714f520ae51d890d1232299c47d882b125a129c194884692331244247893d1d0e2462415c8fb148218742de841b1476243449e8ff911d60abc92f882a9477299c54c8933094228ea54cca99125a290430e893d1276299c20d90a7124a12a451d4a9994ce129c51d4a4194823d3c46e493f953224fa554c53502da456a553c4a120d92a6619588fa94f7211c19488fa94eb0cb44234a678b7e3fec46e8a41864e23ea51dc323108d26ee848891892f316fc51d48c780de0c0218bc2b1062d20d628584d282f30b040bc830c9063325c1748c82905b092412782e29057125c2ff4829a3fe10ea412c0d72285208e07881af02c9208614e829312f1207e26285aa903b062c3a4481b883613d41bc82ef089520562e08fce901f04743a4480d811a02a2404c345068e0b323ffce9307f50a5614a918a86d7157c2fa854904c60dac01647f98b7e17823fac24706011fbe8b686128db71c1436d85728fd7187430347e7a3d62a3a26bc035006e16c426b47e58b1e0b423f0c02b03d20f641ba47df81e206c40b1416f85da469a008c01102dd1f6e0088a7a8c27004430947d9802241323ebc01122e91f5600891ce8e0f0044383442f802210ba0bfc01102fd1f3e008916e8f8f004458247bf80222c4a32fc0110cbd1eee0088f9282eb00440ba47b7802242fa3d0c0111fb51e7e0088fd88f2f0044777479380223d8a3c8c0111ed50d6600883588f1f0044782478b802239aa3c3c01115311e060088ed28efb004476c43bd80220ef23bbc0111db91dd60088e948ee30044748402d802200b203dc01100f51db63b683d307a238123b6cbab079e2e923b4c13b00111d965db82671b85126e2f8849a8ec7088c44082430bc91b9e79681b5035a335a092c13b0249001606980048a43179c37342658a4209923a5c5af1fed15562aa9164873301241cc412b894a04aa36fc5f50dbd1b3e19592568af705ec8eb43eb8ae20faa1e3c1371fdd04561c98114807b0f1c01e40cf819e3742200c49d080102be06680ae8aa306e47cf452789321b3a24bc5eb0a4d10a612d90ac868316c487340138aa242c2004c0372259000e00883af049a3c3a000c3d1000618f404f80010012004a19ccda9035a313219bcd8d068a3882136c04b00a210a41fc83370eb612bc1e2835f0eca09b41a0878884db012c02884290e720cdc1fc875b095e0f143b2826d06723be438f8f230e3618942bd915b084605dc19d87d5092e1a440c5843a8af73de42bd915b02ee0c943df457b8a9e0f741ae90951eee15d40bb876886730cdc13684290eb6014402583f9095e1d941e283fb0af620248ec871b0c4a0ce44158f790fca15d40bb833b01e50ce6214805100960fe43ad84af078a0fec2bd84110e961f92136c429066e1d6c028804b07f212bc1e283fb0af614fc1af826d0f0a1d8c41583390e0603ca3b1c5ad082220747bb87e484db0144025842907f20cdc3ad84af0eca0f141fd853f06be09b43b185af08221e5c2118a4106761efa3b1c32f0f1a1c0c19d877284db162c028804b08520fe419b86e90e3e1b0c33d875b095e1d941e283fb0aca0d7c39c83e101361d2c3b6878d0ec61544129829504da16240fa85090a16138c411476d8b5a456c0bb8f850ed30cec3e3474b8852014402583f90eb612bc19b87651d0e1d2a3b2c05100960f141af832f0e591d8618c86b08e931084239843a866f1d6c3b0804b00a210a43b287f10b061e443a483f9095e424419b87d88ecb104441947618096014421483f907f60f14257875b80a201342e184731d851ce6297853507f510a639c880708521d223abc051009601345ee83e919991d2e19f833b0f451cf6030805f0ead1ce63ad873908161d0a39cc75b08531cf4030805f03c2075c39c84b308521d2a3adc3310e6d1d5e1fa84b903c21ce23a9c55d221d1d2e028804d08e6170c23347479efe17547d0473d89621cf23a0c06100be078239ec06100be1d040f0873d0e6e1fdc40281d70922368a39fc73f09221d1a3a0c06100be07843a087f70e7e075c39c474180360064025804d0e7a1cdc0eb8c0f1b4626fc2478d2d0fba3a1c0c0473d87ea12e439cc0510096303c1f48d9487eb01440258e5487df0fd41f785488e57113c7f046a3829e04b4099845f21090e661cc806c842700c410941278346049a1bdc6470d4602c4004837a8e4703b4885454d8a9a153c5034363869e0e4c1b145c9873600dc06c81450c5911a61a7913e885710842e18f24870b03042c18fa2825700442c185c9070a141c734921b04363b64215812b08d11b9606991428d6b0e6c1d08e4a89cb00cc0188b608863170c8e443178b62095440783431e7506de1a383431afd02b60a7921480db00d4805406b829a01a607e81b680cf04f4093403d84be))) (q (ReplayFast.packedGroup 6 0xe22238ce59195a347c73182d5872a11c214fc5a9233614ea049c1f90142047416a83af0a6616842d4859b0b4a10942138421084610cc1718e6f105a11dc5a1819301262b1c1ef882081270a44309881114ce017c06580df053e160457e82890126411a14fc4af178232b468f829f0ec9184e14881df0fb224645a0453b8b4a166c2d0857d09b61ddc0468095032d14ce0fc92050142142408e870d087e0d742998f6f0a9e2e7459b90a10e3114ce16a80a10b9e07e47ac811d0e1a2d0c21f8187032614ec408807101be0f8415d85328a8b1bb425683530c2514ce14882851d6643f4145854720f2456c1af84ad23220a74208891487c30b8c5bc8a750a6615141f0453b85aa02842e781f9023a1c345a1843f06ba061c0ad8193075e4814284829103be3c0c448853b057a2c1414e8767082224723b3c54f173a1c1c28b875106561d9a5cecf510b5a3c7a29dc3af12320b8c4168b7909ba44f429d83e49123097c0ef80bb1232224414448d7853a0a5c46b482190420a5c46a4b9b82d2065a05cc0b901d12de62e783af105a415c40f851a968707e40db4b4180960a12582d0a1160a1e5a59cc80d011a2c7e02f87be960b018c26d851a8e471184810470d9cde0b54050811d05ce092415d83af0e1a146c26e843e8e1b0924289820489b715f48d842d583f2047416a843a83f302842eb80a10baa07e2143c5471ebd08ae26c856283f307e418d80a10a12047439182d7050e08ac26e8440850f1c8c38680a1023a0a1a049c4db03fe024c0164afd9d3e144c73f42878b020924148844109ba3a7c10281e9050d1c8e08e82e30b523f7238cc29d052e104446a409384be024c144470d83f20c6c30f4461857a16a4052879684573dbc3868b3683f3028473785a90baa3f72050c291023a2bf4050822b11d607e42c382c5178632bc06a80ef0222194431f90f104ce373416c8e4883f3161c11581f903263922115c58704550a6e8cf86b11d1d08ae11581f915fa028408e82c5033a0b6428084610bb2036c38c8b390ca218fc3918b050f4a08c414d8d3124d62e72582c39f081e2ef44128d488e472c145bc826719c11c6606d8b6d195231646408ca707a601141188267027a0e7c38c45018bb23f72230c15908c108ae57e85d915fa07e40508b431682038c0c980db02b204741628fdd20d2110459c85a90c960b9432b8247174a2c7c5dc822b0a022e6c6f145019d0a06843918ddf1d62140473f4bb981da01143d29119072a394a58fcba501b632f468b80ef1a22012458f4ba580a20e9403d4b418bb22d025cdc77503ce0dc48134b4182b211847ee40a183f2061c5a0858715fa17640504b4f88261e92050cafd03f2036c5a18b4f030a061c08e82c51fba2ce421284270ca218fc685804501da2e6c0508bbd163f0a7c88c40a181b60274050807d07a6103c58f87a50456379a5cdc0db0536446471e4b4f823a1d248004b438bb2047465484b5194d07e65a183471b55001e00381f8968b091c1724b43967e176457e4b418b0e392259fc587167e367c25a8da4967f12e425d8e5e8d1b071c3464b1f809e2c7a59dc113078e050c68c4b3982260f1c0a18d16966f0a74383412981da04a259ac27712452cb67dd838706ae10fa594c07f01392c7e3df802d03ce0b9258cc143026e333a3a6c29d052e1d32584c5f116112bf62c38afc8d5701243554b15895216fc8884b13a28a20a2588c11d20d2178a587c0fd02612c36114861f0b7e178c23b87490be2451a585c59d10512bf657e8343068e35f2584d145026120a62f1847708e604c2106c11d10520832582cb7924d632f2106c20d1fb92c0e17682fa95fb047457e834319352bf6162834315f92c06828811095fb0a741508e1f0326061c5da8d4121e203bc57dc63d0c9e044257ccc770f4a335257acadb0c792bbe37c901300ad2bb60c88748947317c42f7861e8c9328e418f8a0082970f3c88640f581ea052a08ac3e92256192408a4aeb808e010c5ff4ae595ca2bac11c822b1bb12bae5728dcf045e37ca572c22d047608dc6e94ae1845e08ec6b04adf9aca08b46be4655822619541b140b380860fa41ca80b295b708ec8dd4ad982f206ec56bcfe700592b566f885871c592b4e1b6802c95a306cc0d381b117b926fe69689bf181d2b3e09c813718d1224629e80988ddb456c448409d8dda0272566c1410c652b2e0d78058958f2b1c5df83cf17712b1e1e883d31c9d2b1661783e91c192b0e30e8ac18b7e19d255ec233046e36d255dc3d307d2404255cc39b00011d963d28057073619447278c3f0c7e13fa2c9c7651c0516361b4802c8aef156412985e7076a15dc2c6852d0d7a1c44789858f1fe116362c9858d1d6d2ade1b684e68a2f16742ef85170a3201ea55ac41b1f1e4832555c1e904052a662d4843894f7150429c83fa86fb0fa4899864906f929d626e8b112211031606f81c122020fcc0624a67a10a4302238c44501da11c24dfc1a5137d29065fa8d23035232d251dc583243103062c180c0924b008c4924a1383de088208fc11f1ea6068c0d48bf893771014493427185da09c249fc0e100f524f606b80db16cd24ce6a68bfd19823484176828c925b338c60d8d5d1a6637148118dc683a7035c06c8b60839f3b440e981cf01be01ea492c02105852466027824300f503060608f90921b) (q (ReplayFast.packedGroup 6 0x102c621903717750d8e1b18c75096a31ca1b1c4bb097232921b0c441213a0d841b180330732011456783c70ca20eb47528c011ae63a5c0688eae875b12ec25c8e0e873333dc25a8cf886c710f4634436180960374810836f00f50d565a9915f17d50ce60d681ab17890bee6cd8c0b09fe2e3a14fc29f1b690a56122824b05c507a608e8b451cdd05a67ee85a9023a11040cf819905ca07a40448168850f2f7c5f6839917cd09ee08983990ca1090e8b98c8483f32b44520416982d201cc1b7879283d3047400e805f204e3bcc3c94169884a01ec3bb80a703fe0dd204ecc9519fe2ebc04e807f185d02de08e8093016e175c12782ff0ba2176c220816907fe1f2408e87491fba109c0988441075a16a484b82c5185e384464a8cff167603b432586510cae18fc0f48d3d035e442c7068e1900a23eec3ec8f8b095d07a60c28e8b175e29d41e684fa82d302dc2ed85d7012607e415280b70126175c2ed81f90ba23c0c08e80b70bae176c84b8749052a047405b85db1fba16a42d084410452184c84e8197049e0aac02f83ad062a0b6428481690eee466c78a909f082207a4192822b863e27aa0f4ca1d139e0d8448240b7823a1d2404982c504560a1c2ea84770b9e02dc0f482bd05ae04c413d8071048609344088dd51bea325467f81a102dd09ee3e48df5192a36d467f8abd028237dc32982158d0e0bac17d41e9845602dc0c38193050e173c23b85d5023a08a404982c5105a1f2458d8df5192a385c5d78d3d20aa05040408e0902260f5488686511c1a18fc90f87d6816f0a1c23b85d5023a1d2404982c5016e089c121882d049a0af46fa8d75192a37540988145022633fc32982ed20b102de05b828708ee17541d7811d0e92024c162851b09d609ec21f85a9084e0b8c8d08e9f03c607a41528df51aea32546ea8145022608b43258637042a0bb40988cfe83d30a1c1d780b7023a09ec21f85a905c646840f4851b0afa461213dc287075e02dc28d84eb08ee1754115811d0e9208a404982c508660ce415e82bb05ae04c413d821d054a37546fa8d75192a36d467f822d207a0514089864d0ce109ee08e8749012608a4143847708660ce415e813104560aec2d183af016e146c2e785d506360b1426d807b04f63c040e480e101ca065c14a90a30f9e05d48fc84b2852b12bc8308da884f7146c2be81a1052a0da41a883530ac60f942a4827b1bea325467f82eb234d0ce62ea908b05c62c6c7f183e0816f0a1c2e785d5023a1d2404985130a3202dc15284cd075e08a41628b1b1bea32540a081130ca219b434d8339087e38242d483631eda383219ccb1b099a0b1426e90551b6a284c14fd0ff1ba902de28c8513099a0a1c2e784770baa0ebc08e874901260b1405b843f0b4216a4212842708463db417181ff1e060a542578e2f195a396472881410ca90a560d0829f005a0a5403d429f809a013c02f82ab1bea32546ea816f19fd02de28c828708ee175408e87490452024c1b684d906e6137417185a3016e160459c8197012a0d543df40b789ba0b8c289851914260aec74983550f7e145c14f825f014602dc0cb828f02ea160c2578e6523222f0419c83d311310d5602f82ab01710a7e3df8517052b028c5cd428784560c6c68a811d0e92142411480931fba110483485e10b4216a4212835d075a20b417181f509ba44248d08e9f0a3600740f482870fb2187c2bc850706aa152c8c28295053e0f6c26a86d50d3a19f437885890a4a15b413588de852b2e74383847104aa09ac33e86f7052a0c8c42f447192d60cb444743db863e281a14fc89506522772143c11d1fba16a4171844109ba46840f48023075a20b428d8e9f084a442421385a120d2178484b822b063634543a482290c3e15e428383d91f76065c8e28180845704741738e6f0b520aec21f84dd234107e66ba8e17096e38420e4cdf5068a35d205ccd75014312e470b40938172024c05085db212e0bfc12781f9240a04741628fdd08821d2421383ad07fe04c40e48f6f0e9a445420881fb09222efc6258cab09f6401c59d41fb853a0a5c46d41c9812602842ed8fdd084e0bfc08e8749026202e422083ff075a425c2e8824f03f20a440e490ab0a263c0c74981fb095e0fe41ed41fb9d26077c73a91db07b5072608e8441075a3f7421385a906e6146c2be84db222a41e41448e9f04363a2c1de80990eed02e604980a10bb60474220835d03f2481428481c901723dbc2a7822a817307e405c80a10126174478141c9812602842ed811d088214ec2d285a90b420bfc127861303f61d340e440b983f2481404980a10bb6047429d8441075a0d742d482ff049e142405c8f6f0e9a153c03d81fb04572e7459b909f0e3107ee0cf82e5014e29d205cc1f9012602842ed811d0a76110421382ff084204c42d285a90b42425c2e8824f0522184c16c81fb04563a4c1ed85830172486414381c884570eb42d484db233601ec3bb80b701d107ee2d085a90b4a176c08e84410c260b64139842705fe10840989097240a0b140c6829f215608ac81084cd0a263a4c1ed83e707f2160c49684af101a023411881a100be032c3bb81e303f619a433686410ca202d459d8bd887b712ac238429f875a0dcc1ed829f1f35184e1d6811d033e0b9426e8f9b204e15f43f0453b812602842ed8fdc8a670eb41a8876b0a26) (ReplayFast.packedGroup 6 0x23c05b811d058a0a94122823f052a09cc7fd91cd0b0206fc8778b2d04be1efc1a680a9016605a420a820103d22f12100c0f103d22f441388bcc83d343ec81d841109f505a65a88b6516da2da427683a106f902ce5af8c5118be2f1c6318c6118b600c406b813b09da02ca054c415015203bc088864b0ca2190431f90fb02d2450c040840f0f4a0d520b4cb5716b605bc5a940a9815205a465e8cb7196632e40a0827a82d30f1c3258641015e2fcc0b78bf681532dbc5bd816f16fd023e00b80e303260474045808f233e0a6c05482e5003216a4106408f802e022c3e480e3030a064c05b8093023a0b1404788eb192a03bc088864b0c8207147ee84410b5239bc0ac8e85185e2e940d08168838b056c3eb81e1034230bc0b4d12b1c19023e0718193023a187c2df808f1fba11042f185a902b205a41b8836f20fa409a0b4c07b224a00740548ef3204d023e071815b0bb211d488a82e7224a00740548ef30409022e00b80e3030a064c05b8093023a0b1403c806303d216a4230843f207e133410082e70482092c28088eb192a03bc08886510cda0a7a044c0d901ae2e1200bc0b701120474045819f0636005c0cb808f01fa05a40e2809307c20a0618d80fd00c60474114861f0bb228e41f285a9057a0aec16b87970f7e10fc1288ab706a60d442b191cb044a160414140fd80c6047411482a5048a0a542d185a9057a1e5c3df843f156e0d4c2b18280802f022c0b48017011203f408e819f032e024c1ff828681fb022c08e8197002e03f404480b704962c2c14a4017823a02240b48093002e0bfa083c0d9020d0bfe03a807100c601e405c81fd852a16740174017823a02241138169016e024c2ec83db023a022c0cf831b0c3e05a42e687490bb2022405b82a5047e0a5413985810b5210fc894828f0a8e41e41fd801703a60ce200bc08b011201e405b811d058a07f40d0801701b211c200bc107002e07e20fec08b016e0b140fe80d905c7075c23841fd83fa090e208840b113107f6083848503f1041e06b80d116a9022e083811d0112022c17f829502d2024c05c83ff0485041e08e808901160bfc810808704860634031810703fa0bf417141078eee10fc083858c87cb047403185d91472173417185ab03fa1dda045c1690112090c04583e5012602e41ffc31b00ea0474114861f0e922c221f2c093011602e4049808b0112089c0b480b7023a17641edc361203a0f6c26c43639a5e304c0d78cd68117022411f807100c6047414a84610152022c15280b7048a01e42d4843f207e138c297828e848701c4031811d03d211843c9408982d202dc08e80930112067c0cb824306c607148b883e1992a0b146ba8cff01b20f941e341c5811e012c18a80fd222e07140e1845507c10d8e025811d032e02dc04985d90e9211dc23a911700f6032c070836106c635cc6628ea709a90d8e049847508ee012c03d80e107b5090e08e80890126090c1ff80b9058a0a941b184db06c609cc162813f0226192c32084b908162efc81b8c4a89b72e5466b8da718260f1c80384fe87ff090c0448169023a065c0e28da9038a4182143c1c51c31090e08e8089032e05a405b80930bb21d2423b8b0f050e11d423b80e900f6013c572901d058a090c1ff84d99ae6331426ac3a10f490a1e08e80b70112065c0cf831b02d217643a484770c3e17345878475062a0a9415580cb04e61d241628339050e07e400b8485836a02d6021803316e233546688cc709fe050457a4017890a0f1c3258641016a02bc00b83e7165a2e32242c04300662dc466a8cc7015e050456d8644850f0b1409f81130ca218fc23881ad090a068411485f102061d2403e818108463c248f18b2d03560a1a242c1ab06a911c609f81130c96195c3208471097230c400a8bea88e3102c05a4339867210f62728b6118a631ac5e48c7718ea13fc1d08045027608ec78b4339867210f425c8bd4887b104425c840b206a2daa1ffc1d7027e044c32586570c820ffc798834518422e8419380ae87ff0d1467843e58ca204fc70d8baf19fe0e84022907b00da08ec6da82d91be90f860c084230fde12121ccc3e716590bee07683a1149d07e60198c0317ba30440a08045078e08ec1d08fb28147051409c8c568113024c05b816901121b4405c40898da2022418d85d90c3e028c6b880dd8972384a051c47708ea03740c6811d04521d2417d81cb0be2173418d861103f20e6402f80a701460f842d482d70f7e10fc55b83530ed60fec2a243e186c2407411482e30b5641543bb81e715ca0f6c6628e9d0f490f6e25c8d6e87334494054807b0aea1cfc6b742fb88ee2c22044c5d90111037602580dd00f5022608e819901120bea1b1cc79097232aa1b0cc8f097231a217fc04b0e450bee08e82e71cde16a415d843f040a3bcc1b68b1f0f2505a605b8093023a0b1484b8fdd20d216a421384210bc6177417e82ff026205a418d831505b2187c1b0819705f6012c047868d0eee3fec90b9077044614fc0f942fb823a0b1404980b71fba109c83485e305fa0bfc210813102d20b641b082fb075a35b46008b8518d233146b98e97074603343d242fb858a047404980b71fba109c83485e305fa0bfc210813102d20b641b082a504e60d8c1cc8b190226194431f82fb0c7e12d42088b9109f630321ccc13f0226192c32084bb0972))))) (q (q (q (ReplayFast.packedGroup 6 0x369460884ff172502d608380b517b905be30e80e51fc60a1c0b781f90da2089c14d83a1053f12fc6e0429b8f4a083414ac4b91a0508361648cdc83f302f466487a5074212fc6ad416f81a2036460240b38bb211dc23a85d502de041c05982a504e60b8a059c1070282044c328863f03f20a54106841109f602ca14ac40f074213ec5c9416f8282044c32880e5082a05bc20984b9052a089c368429580663abc3d2804317d505be0a080bd0826083205ec227017a05ba143c2a50da20c742c0823f1f4506be6178d3d035e33fa02ac05501ae05a2141c1a900b10a06208840b0fb909ee271913084e314dc12d8e78841b1e940f4820580862f720f4c03321d907762ce85e0837b31a46af8d73045e13620bac279124505060a0813f026e331a0b7cae115bd01fe0ad81e100f60684025804f04e201fa088c13b000103f6025893e818f00cc1d087a524ce339205ec04f00f502de11d85c881672e4c11d8b86813f3a746358c5316c231dc637813b0505024e2ce85de81172b440d681ab17b501a60eb89be802b024c059808b002a385c00bc4b51c21005608e808b20d211040598017002a037c02580b701260b1458881591d0a06e40e081bd05fa01ec1b79021033a0c6c30f91cd1ff6031c03e806901ae027c32882951921027e31f8411013d022e00b801501be012c0ad808b08ea01ea045c08b044e005c0ad80b3002a037c05b8093023a07840dc81c1037a067405e8c95175e386c67f80d709a902f618d81a1044e01e408e8229058a0a0451c85d90c3e0094011807d017602f42e6907707120894128807f05ae41543b680fd18aa24f46428c8b0ed2322207ec20d0ca218fc06b809e8167005c00a80df016e04741528e67055609ec18d80fd01763bfa054c3a1072a396a047c0d7041a194431f808f044213fc20787a519f1023e61684d517c101fe5b38baf16ea2e7c2ec816f1741005600b80a90f92023c049811d00fe067400a8fdd0b5239bc172806905360b140498fdd0842400414a86510c7e07a404981591fba108480082c5052a044405981e1034207f2088cc29096a30aa059c05f00e60b1404982950ca218fc7ee84250b420474220822909f60f341ba875303fe137c30f877702220252034cbab096a2ea200ac01702b60474047807f033a01a4049801701521f2408e80b7011e01fc0ce80b3058a05d40d081bb192200542ec81dc802b0834102864b17c2308432b8014840b07f41064175823a024c05b8017011e02a43e4807f033a02cc0ba8c9503bb07a431e864f00ae33fa0bac01702b60784065805f023a024c05b808f01521f2403f819d01660b1451c85d902ea323c1438bce82eb01fc00b80a90f92023c05b809302ea30b45f08c21038b0e8411d87a482eb04740ce80170f9202dc1148093058a34541738e6f041a08842ce82bb0ca21db4102863f0ea60db426f861f02ea1f2c088c61109fe384a059c15b175a2ebc0348169047617645d0407f802e061c05487c9011e024c08e82c501663f742208427084201fc0d081dd03be2e940888131023a024c14d8093058a07146148be105aa309a0e2c1fd052901fe00b808f01521f240598fdd0842168408e9069030e02dc1148093058a299c0e28b111d0a032c03f829b991a12d4647407f852a194403f863f17ea453c615429580ae044c0a18cf680ff01fc328863f013e192c32084ff080e33e488d8d38838b02dc049811d175a05a4588823505b22e5a059c187016e024c08e82c502b602cc0d081df0fae04440e2829508ea013403d41c5830e024c08e82c511d632540778b0103890a5605b8093023a0b142ec847500f6013c1388c8f179e24f4143c3d3044104465be8b5916ce2e9c077808316024472059c15b030e0c6c05b8093023a0b140f0807300be032c11e80b30222176458640b3863602dc049811d058a044416285d90c3e28e405984330eda08845e78c2d17c2308461283a1026e0a0e11d8000844300c402184fb0c7a193c1068c551926321409d8ada8167173411482c50f22478c0598bcf185a2f846108c15041a0e8482d8650816710fc2e687490166317462a8c8f192244e41f3854481670aec21f85cd0e920b14106864b0c8208845729129016618442a287c707f5088610e822104e6472c1cc9036816702cc0fe81af19f508f60ad81e1175a2ebc2ec8b0d1cfa08ec0b440a980ea023c00b80b7023a024c054819d00d208f213dc24504960b9a11ec19d044e01d403882c503c206840dd82fd05ce091411e8169192209c610681fd183a2f840b78c20841b015c0898201828233c20fec64b0ca2190431f914b080e13ea054c0a903f904464758c9501de0444328863f03d105a60b48b6683fb02dc17e8b1083d330bc27f8e168153005c0c3808f016e024c08e82c5015207a44758c95185e2ebc70b80ef15f613fa0f4c07500e2018c03c811d03f902a603a8071002e07840d081870636089c04780b70126047430f85d90e92173405483ff03d231546498c8f16ce2f3c49e8c85008a0e8427f803102763c5a0f4c5f1044e01e411482c5016603bc088864b0ca2190431f8169104a1db4219905523c60aec12881e907a630aa0f4c0cd21f6452c13983e7044a2cb48e5416996b22eb45ba80d109a902ce5fa8d3b196a2df406684d4815301d4038801703c20684113806300f2) (q (ReplayFast.packedGroup 6 0x541ae84370071011e00285d90baa011c0ca805d013e047c0b1409f8baa17640028047032a01741a4809e816b243410484cb0b55027e2ea85d9000a011c0ca914900b9021e11390d315c901b6119823b1b6501766bb80871ad1011e02380050c3a17342ec847508e6175400a805d0166033c06c814102c6161c6828e25008a03b41cd8633044e08c457290d31b75017602e806d06920d82036c14501b2005421f809f0b521094211818d00da447c18e8ae5020a400c05a858703f63dbc24884111c9a002472b40b5816a34ec70a8e0b0296381a05ac0d90742031c3d2864d224e32d202ecea71d3a05bc05a80db00b905be634858718ed02d657c858709b1011e00285cd0bb211cc2ea85f106ba02ac82a80470169058e25c8dee816b02d40f5835d015617c400a820904063bcc26f8071101a184456a40b5819e050405980d9016a0634083811f8b0e387a083ccf11b5a37cc02282fa819f32142c38c9a816b02cc0a080b50b0e12e471540b581b233c46d68df31a6a011411a83a1040d02ce6b385871af9011e03681eb016a011a04fc0b301b2161c1d0823b013d02d60f5835d015617c400a820904063bcc26f8071101a18441a480dc808f0054753911f041205bc7799021008d02ce8ce8e00813f1e9467940878b0e4672036c06d01b2021c0598587074208ec63d87a519b1021e043809f069233f204fc09f0692324a04fc23301b22d3a043c0d90b0e0e8404384b919f1021e11987a506c101b6753806d01b6161c2098af880db31a402ec41509b1011e80e81bd0b0e2be201cc0ab033e0b540cb400d8be216ac77292250a91001630e84770b9a176423a84730baa001421a8437001a011c07e822700720d1404382950736036409c8001057900e60ca80390972387201cc06d028a03f411380e100a603640228039006e0e6c25c841100123e941a681051c69011e00680150be2027c023805d016a12e405ecdb9046a38aa05ac233047602ce25c8dc880bb0d1414a882b01b2011409c80870736000402e8b9917662ed434584cf17620d92023c00d002a17c404f8117031203941438053008e089c20b8eb900f616ac8c9801d0585011e02380b3097236e2059c295006a03640228139010e0e6c8bd86310cce191425c8c31023e34fc06780f101060c840b140a38ace1142043c4b91c45011e00a828701ca011c036c4b91a11011e0a2805301b2011401c917b0cba12e46a18ddb187203c41768124807312e4718400d802a17c404f84e7008e038405e8053001a0f7c01c8d7b170e35f46a88d7907a6133c531920109223c2452d403989ce005401c813b05f2028a01cc82b1d3a01b420a803916e20004665406d9702355406b80008073011474e8415016a18bc02e86310ce61a2c31e806d1b02062c01c406d80020f3c5c183651726142c81e40399716453c693400d81c206546bb8cc90276021c0c48e9d1992011401c8d591aaa35346908037079e0bb40788415210600347d24039810e3a7401c8d8b1ac6361c6c080f105da079426783cf09f21a541b24047802a17c404f8047016601b4119823b1ab5027e814824523ce080a036c10709ce02cc03682f9013d041e022820481673a746bd8b871afa0a6c6a88d7907a618f42678fa880db20ac0838e9d00ba18c4345863d03f202d4059806d00022e0205acb910002363a036c06d01672e2c27f8c06813f20ac0838e9d0146027c022813b042a18ba04fc3df1af62e1c6be8d51013e35e2051c3df19a22dc466a8cc11996027e1e984cf1369011e00a818901ca3f8c14380bd00a6140c6648d7715d63a7409d8c0501a2011c01a805d1b16361c6c0868b00db133c1e7836480a7013c11f807a808f24cc5fe83e707d20e346ab40058c3a11dc2e685d908ea11cc2ea805301fa091411f8005008e0d14059404798a631ac63b8c6518ce04ec01a82ed03ca011c0e9809f220e44a46384047802a01b4636400581fa08fc1228227002a05040518047016a01b420980d90f4a0d1406c80331a0a2ddc6738d0324ce0f4c00240b581b22d3c1068d00808f036407e823f044e104c25c87a503d2011c67540a382de02d4051810f01ae1e94663811385923302087d00d1701028e0a080330226194c3268687021e035c051410f96e22e1c5818b82816b050400a806d021e02d20b7ce9d07420e548948d96821f35dc1648d52816b00cc089864d082a028e3d28af924ce330a036c2290be206341529021063a160413e900307b23cfa029c2290c3a17342ec85d50be20054029806d016a067c0cb82bb02de028c087828303fa00d40e28b5100022f4c16ad05506120c720e2c0430c6218f40e242838506326c11a8c7c850708cc11d8c80821f103c1d0840917ae31640878b6c83fb31fc5e58b63008600c478b84fe838b104425c84fb16d505be036843c816b005414381990dae12e464f40b389723262036c0d101b22f22029c4770bb211d42ea8015028202cc0b78107016a0aec20981c500a60a0c0368d05046a336a036c0570ca207f461a806d182d07f60d481fd057b12e45d94283846608ec17a8ce1050630620e2c0330f4a07141648d0317c62ddc27f80431e2d0aee1228203054a447c12d8581051d07163d2803316e62f7c66f83d30086001431640b5820e02d402b86510c7e07e40e2829b9af62e1c27f8c0283f3) (ReplayFast.packedGroup 6 0x1754014816f0be2005402a83df00460f9c2bf8f090112158c02e8435030624a42d5808f14263fb40b482e90b0e3772047c08f0b0e342c61d8d4524ca387a047cd371746308c6fe913919e5017621f819d04523cfc3e587a10615008e0ad81e101c6037c02f80711dfe17c41c68023086a060c49485ab142601748c98781095a0f7c86682971bfd017600a815b03c2045c06f8eff058607c40f285810511008e0ad81e101c601c477f8015087e06742138423095a008c082822315ca056c0f080e307be037c0658eff013e433414b823d192201743d2820080470f7c0c080230406048202ac00102b600340f080df00e2173423a85d50be200541ae84331d2602ac2d58fc300aa15fc1fd8739077609ea02ac00d0002056c77f85d50be21734219835d015616ac0f08071002a05bc01480e3086e06740818a1301be017c047817321a20a14016836900a9023e0ad8eff0be21734219835d015616ac0f0807114262b947e1810301c6037c56182c303e2031c1e690670512023a063c4370241023e21b815b03c2038c06f80cb1dfe031c029823d011e041a063c1c5018d048608f81bd018f36bc6f582c9190d00a6000815b001a078456185cd005215fc06f81910452061c0c985f1002a0c7406383bb20f20f7c1fd809908664154160865e818f056c0f085cd15860c742ea857f01be017c0388073045217c40638f3f087e033e3d08312818f415416082bf060e3f0c3be809902222adc016407f8822254a014c5d50051014e14e8297119d00a6239800102b600340f080df00e201cc77f8191030e064c0b7801500a6472c01c815b03c22b0c18e85cd01be017c77f8229232e00a425686ed0f1605fc1e483cb058200b2014d2170052419c08f81f90592031c64840299be2161c0f4400d800217c400a81cf0376183c25484a70baa00347da85c50a06472c3ec8e991f760e1c10c83570052014c187853707ba0156866832700fd014e0c88b2c804f02d489b881e801b00040b781cf0376070430786110952129c2ea847515860154006838d0be20054013911f050a033c029830d232e05e41878fc3121a14dc131806315a61382029c053223e02d421a8433013e2b947b388310542161c3d28d0a819f070488f82850376081c067830d232e0c3c56c879f121a151c8de40cf841a033c029cef302a1009e000816f039e06ec0e0860f0c2212a4253815b0baa11d45618055001a077c2f88015040a013c73a822700a6464c564828b0dc23b5c2a3825f0eee00a401681170242009c0fe4121802a033c090811f06ba0f72029c225099607bc8cb85ab086a014c0fe81c500b7016c679405380a608364ca83211291081600a828504a21f64140840b1de61d543fd87790f32455440241e5886e063c1ef815080a7014c0e2c2a10b0e104c0e24053984633cc69b8acb190d0036000816f039e184425484a702b61754561805508ea077c30781c10376005402982a505560a3c8c98063048a1b8429b85430a8e097c2718777001a045c00a843f06ba04840f281fd863e102c4d241e585e605a668082ef1bad04862a680cf1342266c0f2899c819f102c4f788f5213627b203fc40b0822278202ac475038206ec0ef815b002a064c0c8831d232e015412e820505150156112801500aa3bcc08f841503fa0a9412887d90e9a033c1034055854a2b940ef8015041209443ec874d00aa05a414083cd040e033c03f810784422f3a067c2f3064e33c4067810702421dea103c40b0f4d081602990ee83d338a47158c351a0a350455d8bb4839f173488885cd08ea11cc2ea85f1002a073c2bc91cb054e0e1c1ab8028839f00040f485cd1ff62b0c2ea81cf040a061489d8dff03f63dbc2c384911c85081630d853f22fe186c7fd906702a1073e000847503d217347fd8ac30baa05bc0ad80150326061c18e9197054e073c112906704a207f60fa81f9823e4334193814104a6004c33d871120ba27cc20389e883d317347fd82a483cb142c5ce41c5897e32043d28ce0804f009c0dec587053d05be0b7800108e6405a0b7c5d5000206fc2f885cd242e14e458940018bb200020b1c02d0eee0d6a0a8c8fb06424332000c00102c6113c07a800102c6183c0b7844f02a204c4213843e82df17c41ae80ab210a17544144163800205442f884730b9a485c29c90868297069c0d58cb482831044479411f881626ca088c35d015644c47df4105950a3fec0c58944818f0a5c86640bda1ca490c38340b387760fea04fc3950d69022e05e823304763722044c4e109ce02cc39c4087a1e612a458b400581160012036c48f092a22f2014c4c90051011e14b8ef0807316047c8400595a22fc40da8cb0800300542ea85d9000a00e40368087008e036c0008088810f08e41188237010e36ea000c5d90baa00041cd809e8167080c01581e70209000604f80010692161c6824001827200041a485871769027e1a485871c49022601c85d51d3a17542ec8047007201b406d80050112027c059858719a902ce7538001027602ca04fc587172502262c38d9080db00e402380050bb2175400a808900da2e846b38ded19e237cc6f78031008a04e41ce912f013e18b2036c005008e022401c85d90baa00540368345170a35ac6628e9d0221027e11a80871b5901b6043806c80bb1e940008cf48073011c30e85cd0be2))) (q (ReplayFast.packedGroup 6 0x3b6a21ac6910c3d05fe0bf8d7688670d1c701442f819a0a0c862911a824b0bac09244178356347a1a6c7771f8e00b2100c34d0401103e16884098d0a17f21ffc4b51a510ff662184bb18190f6e88f8aab209d089648b8225164d0f062b091c0875b0eb480c84b51ad90efe2e585aa8727108c21d42e385c60d4a19fc6b3066a0cfa1c1c4bb17210dc629b90ce86b72e3c25c8bba867f0cfc4494341835606b45f4431184360a220e6c62b0aa903d61c98341077e03d41ad419986e20e0a07ac6910a6e14d42978e890d6205ac188819903362a6407a81cf0ed643740e643bf8f760d021c4ccd11b2611146cd434187260d041e086b11d120e241df83d991ba28721dfc3d9077e0f6c4848a2d142a28a44d3829d091e07dc6fe8f211b790f6e1df83db07cb123c1d98fa70ad20f8619589da87b70cac4e743bf946a104450b438987263a241a083c10d620f6419283db077e123c1c443bf94ca247c53583bf13710f6e49c8a95151a271c1dfc29d101207dc1df43d99fba047421284411fbe1e4a1e0caa90d210d8e1b1838886830d041adc4af06b50e6619189de86b70d6c720434187260d041cc8a2f064622d21ccc331064a222a1bec2671aa50d06358842306fa057c7e4843b0212425c1cc83c1112e23144398341109d0f060eb8323147e26c44898a4903ee0a741dfcd531e4235a21ccc35d0b6a0cc41cc86e9064a224a1ccc71f1e460c94433888f151e20f21c9c61f06ab0d5472243899c7212ec6c343838706368a1b1c4b906c50e1e11a8758870712ec72e437d884609f42434371897212d46ce4369a00a12021b2ced521850d8e25a8d8486b7362425b8e3a86af0cac4ea43559c7e12dc6c6435394d6101453f4351879e02aa074c1b3036a32ea072c0e901c90d360d581ad17d50d26055839d07262cf21a1c04b00a20fe219cc32306422182183c325065e215217fc6010bf217fa17ec4911daa1c5c2ff42fb913e101445342f589f640ec05742e782b63bfa172c58104ba031c14742e38822102c52a42db8a9e3b2451b42d99b46346c0d48c4885af09d413b8c1e85ab0e541be42bd8df20dec32e42bb8c761b92093c0f1024d0a5606b8ab8824f04e40934213872611a2082c105052904a609b812882fb12840be40d381a6084a153c5f3085d0a86193832110e90a7e196859e8537171c8e141c999fe0bac6fa41b7836e072214ac5410a720ff2089c11318a50a1e6878d1d09da33b2141c083104509f625784b304f70f148ad42518b0647a41af420b865e0c944b14205852e0a7446c41cf9d1240820c4c7d522b505461dd90670ffe0f7a043c0d101b630ba006c00d00023fd2006c00d010e062400080870b7e09ec2df800d000218542bf8581039e05420d2c2dd0415041e3b5913107f503a624a848f1315021e00680e9030a000404340e981d216fc00086170c2a09442c0800d093a05dc0a840e98b7e000400686150a5e18140dd81c71e0605ac15280e9002a0c740834087831a015201ccf01007100be1df8f98801b00bc0068575034901566c684b91c8900be00680010b7e00bc21b918f0c2900be23a800d0002021c2df8f0308ee3dc40ce8615005e14bc29e83dd1f0a0d74701858500a9021e23b85bf010e10dc0ca83de810f08a478185f10c2a419c0c98087040909ee21b90630c2909468338614847b038c833420d8cc60592006c001001a16fc10642338fda123c40c4225891e24da072c97b092225da017c0e51d72018c017400d8b7e0004306800d20123c0c0a842218262072a10ac0630551083630a86170a7a456a006c001001a16fc78182a481530b6c2ef400d800202a4246800d034b16fc0008616815300342df8001015100360068001032216fc30681a51e06433425c9070834b000430685bf1e0613a4866414186c606945fd81a9197d00362df8001001a05042468616840f09247e141a5834a068c5f7406d80da2284248889c8283000400685bf01531bb429e8614813b02a43d2400d800218342df8f03001a0704106400d800216fc30a8539002a11dc2f882050b7e185429786050a7a14fc3068f03032606fc04c831d232e0c4c16082ad1e7e0d74866811f013a1424103800d240247b41938140840f0c9c103409d8bbe3d7417882a5082a433408f9201052e1b4c04e420d962e065a102d0870395023e840808e840333440da8c0c83fb06c469141f987763e120f4cf6f092207ea0f2c3bb1e5d073e0bb91d0838b0f0404c41bd8a6215041ee417f868635a20b7c5310a820f8a0b1c3bd0b1a058a090d0d102f22b5a083c19f033a056c8a640fd849a03f2004c1d90011041686f8a7a818f08fc509400d8eee003204fc3a70719022626084c315350176126917080531b3c43a83251109008e2b4856a800317642398000801b461c01640018002056c2ea80230a0600340f08071005217c402e84350306415c0f78089011f464c10e40898baa008c28185f100ba10d482b81ef002a481a02ec0150002056c2ea80230a06447c8e58579001a0784071805f1586173423a80290be22cb4784808907be139c2b1805c8113008c000815b0baa472c23a8b2d0706173426385f1005200340f080e3033a040c00a850300be41540f7802d02e6249202ac5871ede2e7459b40238002056c00681e101c6037c065805f00e23bfc56185cd08ea) (q (ReplayFast.packedGroup 6 0x1e670c81c1010e053467f81bb185e0684706811502ea0e5415e807883930eac1d3811480e301c41238d3c819b18ec32681c9175e13ec06641c9831e419464a4071817201c4066c0cd185d01c6038814d19fe04ec11982f1044e068426f8baf0392049414686590cba18ec3a7840309f5091e123807105e206da123c1bb1c3106e626f8bae82eb2b14066c1c11c3101c66fa8071017101e621b8c9480e301c403c80750eea375412381a1019a06e40c28187185e2ebc2c98174819b01c403c80750eea375469e8e030322064c64a8baf010238640a68cff038230bc066837e8467053467f80f101da135469e414d89d2053458d812d202e386422f823289d306fc70c44df8326380a26ac1831929133e82484fe8997093c3b842139896084c61f44c998660fa471344c782ee0622246d25121aa178a1bfc1b505de0dfc89042ed983e0bb45f744838afe1234241890e898b156475a914104d507f60fe9042897f0dcc7d844a9853a0a5c46a84a9052212fc4828ebd0816245225fc29d063e23ca254c29d107e0ca4479449b89361c0a1edc32b064a0cbc19884a9139d09161ed911f048a476a254c31910ee47ec4a942e1826a03fc1704493898e296425f8493113605ac25484c512e912a677184a909bd131e19589e2898b16fc25f84df21760cb444d44bf93c60c7c50a44b3a3de126e18c86a089270ca44f1425b8b86096a22bc4911eea11ea22ac5bf0c3a185a1abd07506ad114e2d7900f1d0110d6198832b10750fde49a800d12710d5e274835686f703441f4837a87df0de455a42e19f3a42d4170435792c20c7c4b841fb864a0d5a048c1fb23590026004809087c7002425f43d1801247d21dfc009077d0f3e004880c86d700241b540ad801202b21d7c0090d450e5e00483ee870f002436f43658012126a1a8c0090a1d0d260049214812b002404a42e980123b9216fc00913cd0236004808c82070024081425b80123eba119c009210908a6004870081f3002407c420b8012115a0dec0090a9105be00485aa82af15a416d41538b16180a0a2ca19241904868688120820b16bc2d689b481fb048c76f8cd281b731146ce40d388aa1c2a05ec49106c902de2be825a815715f426a408b89263b04374858b076616447b9847a802316f440d400981560d742a085a50a62002400880b70d22022c1f18741072e2cac054c233092212543f1408b81a60022008c00907ee056c0458eff01560d740de80b7002214e426584c9165608a44948117038200b41a892170176082a045c7db016e0fdc05e80a90baa169c0458e6f24d9034e0c78228811714c421a80ab06ba06f42628b2b011600041e78a60815302ac1ae81bd0a621a4400480a90452063c5a483510b262c9a05ec3f70bb61764004822921d6063c25940b780120644114408b81562bfc2678b2e801308a408e808b205200241fb85070baa02dc05580bd15ce2c7459782e9155a051414a40bd8012022c11483f701560d740de90290a0e175405b8037098a131c2648473022e26b42298153020a2b9c58e8aff165e03640a284cf24020e1a05bc3f70bb2141a054c599098a131c28085de81170fdc28380090bb243e2004c0ab06ba08a406d8229098e13241fb8473135a00240a99233015615040ca80a90bb217541a4808b017a034c30e82a5147612ac5588b2316962bcc89780b681a70fdc0048229015248cc26384c908e626b40a981950bb217541a4808b06a21462045c18b01562bc4590808b155e2b740a283d101a502a6004822907ee055c2cc80fd0bbe02a424040fd87ee14c430280090452055c1d780fd16920d440c592371dea08cc24887e281d716e493440db832a05ba05ec18b1de9002628580db01560d7426384c907ee11cc4d684c50996140c2ec90d9164a08a428b835101d6002405e82df0411002605580092471146630f800d14d21fa424887db14b9145e0ca82288a07142c055835d037a166426285df10262d2486b83510a062982285c3f70baa141e5a484b915ed12ce055835d098a12ca281c0ab1e662c1a0a9c5031d1a054a06dc0d901b62b8a281c04900862afa280c249244112ce9248ab30e0d082e105897d064228721d8c65d00cd07f625883b10965052e0a581fd198913e601783fa89db391425a8e3e82f711cc0064121824205ec0164439845e1aaa16bc2d71baa09e461741159c1a30bc70481151a790bae233876b08710ba611d82351b6d05a60b482eb05d233a2171c5c324b1093627e9240828f23ec19282e28287427412686d0827f04fc63681431b0904fe0a3813f19390df65c4837d1ad113a6192848689cf0904759405380a646ba08fc11f136d139603888c689c30c9c4ff44df89ba292c2088a6c89bb102c52b4311813e0c4224bc41b092d136e149892e871700ac1c544d98b7a1eb2188cf07071d096e12d831089ab086428a8ee6897f053c8434487865e4982212c4251f8d0dc61b68370890b170485442b78b7a0adc37e426184c20afc0f940cf8b52033a146c0cd051910be04180d1085e0a0c20291128497092c8b844718542215418f885288d3046c08e830088c30cb4191832912a10266131809888ab1edc2454451a41610ea21fc83d063e20ea21ec2470405093612685e281d303a45fc81b117d50bee12182fa84bf02040418b5c838b097c0e243418682) (ReplayFast.packedGroup 6 0x14402584f9095901a6025804d04021d0a008c0650166129c008404186f216e4020849109ea483455a86bd0d7e11bc23686dd0e261c14505840b081a08bc393901a80232c5400887b90f561e9c3a287ae80232c542e2801110021fdc3fe87f30b7601a406dd05d0b5e0abc08a401181b60374008840b10150376205881681b7102c41340118922483435d86af002102ce059861d01b620cc00f801d0032006c06e80fd1489037602580510e72037441940fd880a1fa42b080dd8c120c943e940db8c3a104420580db100e0a042b08609064a1f0206dc0db07b61fc206dc04b00a21ce4744826d2332064c0c691f681670194417861f0c220144025840b0822201405987ec80d300543cc406581ba0194025805107f20134093880502521cdc3a0806901b61f040bb87f709220b6206dc04d009601441fc873700d217143fe804f0036006418181810a4e1fcc3d3812301fa0a1c25d85d501b504a6025805107f2049c032880501ba13443f9812900a201342488ed102be438435b86c503a207547ea84bc82532a9c3fb412781ba049c39e840b154e205a093c06508160fd4248882e81bb187c032c065009601441fc80dd0c3a201a06ec61d081620ca05bc80b0a4e205a032c06501ba049c205879c80cb007400f806506361d4c08e80b71e7e409a093c127064a007403182c504061d443d183190ec236fc0fb87b4824f0b1403080510096018c179830109910376025805107f21d54305826d0342017c026806310020aac14e80dd065635c467d80591bfe0644648406780be018c139829700cd04960bd85bf0c3a178208dc2a51326005a08bc4db130d045624884968183060c1c940b79d121ac41ba40b19f3a3f5a046c2370476162201ec08d00790286050855d0ac211cc7eb811b022e170c09680b6814310840608115014212c409284731fae1d6c2f785c301f2064412d819501620fc41c0845d07e60fb40de81f1000a00b401e82a5060e264c1d6412588e6028408a84b11f6204940cd8fd702363a24358876b0d2214d4297915707f5049674486b10ed61a440e78738822b171c06fc61d0ce90336194831f112503060608319231903062ce83191d121ac405cc7491f3a11cc05bc42105d50286210848b0bde14f405040b19f3a119a050c5751cf610842e1825b08e61d6c3a48fb11f3a03e423381891d5a14cc0f78ee6810f160490b4079817e01c605281c4806b018c01a8c37187a01e40438c1303ae021c60981db00e1021e01a8c37009e307c0268bef00be3a140d082ef187a01345f7819100b22f6203cd1b317b101c60268bef027200cc01a8c3700a231040278c1f009a2fbc030806306020b141e3876f0ca2111421c8c470bb6313a02bcf6f002d00d6027804d17de0bb402b807100f200d45ec4079823a01c4027804d05da1e52038c01d00c60b140388057009a2fbc09d82c917b230f40c881950316304c5ae8bfb0282312c12f81272066196424782ba80e3080c60d405780e219440268bef00f2015c5ec4079809a2fbc0288c41088a311c0278c1f045a04ec22c8437187e084c33782950b922d740c78c1280e301446208395009e0134176872517de307c116813b08b23abc20a87b880cf0aa400b4035945604a200bc017006a02846ba8071029a019c0d780df14f101c60508d75037232540508d75029a019c00b8d3d035e037c01a86651c2e384483286510c7e457200bce1700e202846ba814d19fe060c0c28c95175e04dc03c80a11aea00d470b9159002d01c605082331ae9019e70b80171c2e019c0508d75029a33fc0c88087026e3252033c0b1014235d401a80711c320f4c033844d016e30bc5629034816f02846ba803522b1019e0508d75016200d40338e8480e73c0404f406787a638640508d75029a33fc01a807301be019c617842f206a34f41f38ac503062cb2058c0b11c05019e23c84af0c0e003403340b1814235d40a68cff1bea04ec043c0a11aea00d40c8819322b232545d7823300f3133c6174071975e038c74240678922232201cc4f707e241aa01ac035017100de0aa87f4806b06840a68cff006a375417780370c8a196c7988c950322380a01bc1a11c3207040dd8d3d006a37546178279010e43ea01ac0670886053467f8e19037634f407881c1185e011403881a1009e01e401c80370056078c8cb80b703da079c14580c11b6a0e3c01a8e0d088a38440ad812500f608f40a34037809e01c43ec807904e6019c0a68cff1c3206ec69e81c1185e011403881a1072202c470884451c1a0ea41d28e1b1c12021c01b90fb0c8a05247418df5046a139c6da8271051502c670c81c100e201e401c8067088606ec69e8c2f0106053467f80f103420e9c7068251225612ac3218479041901e60278e19038230bc0dd8d3d00e201e470880b1043e13ac08a83ab074e0332058ce190376465c058412581060eac704912b069e1882058c0710162088a066ce0d1c120d3c16a40799c3206ec69e814d19fe03c403881a100f219740928df5043a22048cb80b080f3019c221814d19fe111470680791c3638640e08087220a42346da40b19e020d5a03cc3a9049a13f41c540679c3206ec69e81a1029a33fc07880791c22019c32c81c1185e19743238083010e02c420280cc822b01c43ec4079834238640dd81c1039201c403c80510fb1)))) (q (q (ReplayFast.packedGroup 6 0xa9402b40dd863a00e2039c15900e503662f682b6812b081408b401f962a007a01ec0950079010658a804081a3166c09540cb8bea0622062c47308c5028602f80dc80a311d423b8050810705cc016407382b60f5a035c06b00e5000e0ee859d0006177a039c30d05823f4a02ac12d026610b407f8364807313b472381db1a1a01cc65180ed026e00e404180550aa2061461e8bb7099e3912041c03908d6076c68680731946351c0418d8d0346449c57780590c9616f425c86410cc2028461e8d8d08660cdc07091948143068c06c816705062ad480f40839a8e00e40f18d4703b634340398ca301da04dc08680590c96190433080c5038230f404180a106661f7a062c1db1a1a01cc65180ed026e043432586610c822bbc2218d47033a43cc61e80d1203e0a0c1f391508143034487d403984e600e402a80a103b634340398ca301da04dc8b48c3d018a06840dd8d4720a643ea062c0731946076c68682e70cca005c071829916522eda050c0d90142363201cc0550142076c6868073194603b409b8045007218ca050c0cb01a219940e08c3c807311d4239815b072a07441d0839b1c6e392471980391f763a4c06285db0a2a205427e8289014241e40834081872a0dea039ce471c8a020461e80d103ce351c04184ed03b6343421b8e3300e607945db9135205a0a0a039c055010230f40f38d4703b6343423c807322720782039c4ed010230f40c183e707d212ac0398e36810313b40ed8d0d03ce351c07880551c8a391c0e0818f086e2edc71983df0102458431c866103c6059423c860700d9078e0ed81b11a19060e27681ed1c6601547228e47089a38dc0c1818f1a8e2edc04083d501ae078c89a41ed886e13b20f3c18300a907960c7805483b7076c72341e1831e2eda0edc1db037e1cac27641db9b1a07840ed8e3e83c3078459883370ba60f8a0f1c63d0d2645da0f0c44f06a9076e25b8e4483b30b747d541d187420e7c72480031c7d073e3658eb483930ed420d8456838b0c7c4f041bd86e61d1a0a9c7110e3e054c37441b9854a1f2411f90ee82f3157c0b1412182f204820d7c87303ee213a08dc61f023506a61e88fe11f3a41a20c9c4b50972302a0c4c427058205ba0bac4111371058e1dd8386829b0eec74d81bc82773d3c09d84110c3a291a09dc3cd11f604ec04384a3082228b209dc13b100605262088a3482773c24553840511120ca44e840df89220bfa04dc96d01be026c4b3814911a60a9414e8e13094a04ea06fc09b12ce170c0a480fb12d21244247896f12c617bc8cf8e8908421d2412d847311a60a944a58191055a2a6414e8f8706ba25ac05a81f70da60d146a7409b81be25c42da896d23b21c7c38d867b0d7218940a6896908363df44b1809b12de02f4913896503f225aa04dc0df12e225b42f48e89233e234c152894b053a102c4b281e50136064c0ca917d04d20d8429482cb058e1bea0a6c96d029205b4244813a828f0a7409440df81be1184553885481bf25a44b685bf01be259409791cd08aa25bc2488015063a0a947a088d281bf25b42df814712ce106c39480de828f051c253814988c2215206fc0df12dd051e4b685bf222204ee205896482730f6c535412b80f63fea094c2a5002d049e007847e82470a5c00b40118022131a090c0110241033e00880ce81a70044069411580220d3207ac01101e903f6008816281bb00441b540db802204aa001c011000502de00887828167004415340a180224452042c0110f7501ee00887b680d300443d0406780220d62032c0110f1d018e008878a80c300443c3405f80220ef2016c01100590146008807a809f12d41ad404da1c211fc1d98492809716f406d4041803e2b0c441401f8bee15fc90b88830946127443d887d003e200c43b401f893a21f4251887b0836220c00f854f0e5e1cc41e6883b053a1b8c38887090e2619ec35b862708fa1bac2958523010a09ac8be826f05b608d4209902f006b11bc0ec84bc803f124400f849d10f9007e24a849110ee3bf443e401d86420c7c4aa401b99de37842228de48033028413e40118022010400c804b00be013c03182ab002e0a143a64019806a20bc028804b00d200d4417801b0032007400f8a451ee210143f440359066006c00c801d003e0134522803505fa205c202922d0fd100d6030805f006a1d0a026c343009a1294136404d868620cc40585b504da127c40b84910836290c38486e30ebd0106008806700820c9c3dc404180820194026874d002d019e02080650f123e5c205877880cb1e6c42382e88083019c03280b3016e0104191872c808316fc30a857f0ef217143c291d302021dec020877e816f01940338321016717143b980f30b7e3fd430a857f0f820cb439984a123a61f1402087c280d31ce4302406780ca01a43b980670fa501a60328ac106421e32032c05f009e012c03182ab0509013602f8214806b078402580511b3200d402681a907d2344a008c0b30bee187c03280510096004423c84a108021264034800d00c2017c0f080b708161cda05bc04b009a0804025804d015312d41a0406980c2017c0f085c500a2006c00c801d003e012c4138a450e8602dc0eb83790eae06d4604401180ca1844059806100be00440f080a9102e124403440a980c2017c0f085f7009601343ad80dd01520804208873481bb) (q (ReplayFast.packedGroup 6 0x7e41b984ab1f6e066207ac0f504561d8450e40f588221d840e640cd863e2842051c0a3001e110c0c1846b02ce0c6c08e80cd0ea603d42288149034228ca0b3cac302cd060e0c181a10092110c00c8ac3095e059c18d801514d6123c50882e12191060e0248183091e2b0c0a489b88307110c0c180cd0c3a063c4378b15023d063e0068e60830705240b3c9b9082227320a4c015221e232c29b8a111e8e063a051d19f001e42dc74389b1063e268a024c04900323a1c7b8861d0359012600c80a30c3a0122095c41114bd03c654a8015138d028e00c80a314a20242051c0190093297c2088a94801f003c1928761014601241ed40a38ec23f4477981f901e6142477c86db0e3e241c36187a91445003e00780a31d0e0f6c07884110656267a078c015065e0cc47fc8fe910c1028e0078325014647641f040a380321c6c35c80a3233e0f6c7be80151469028e38d86b90e3e1b0c00c88e5135226ac20d8f4307b63a244d7832f2166059a007c325001e012418c80a30766123c223812a8147006420880a3065e2622051c31923f6009a024c01907ca0522007c3db03a215847438691030a0cac00784b513b6106c195856123b21c7c791804901e60cbc0c188f0809316c405181930a1a03c4483400f87b6074474381850656003c2b489da801f16d420d81db0092290c36685e91d963e9c379871d0a3e0edc1dc833109ae155c15a800e821b03bc4ec810c83b71ab435786b90e3a1bac2918eca83a3158400c8e870d22242c5188a35065e05fe84d8167830603ca07bc5bd01ed04966fd83471b0903de2d8859680930124022844a801f0acc007402982fe0d1407b401980521014092849b00320c9419589d080530494014922d07b5049600c81250936059c513831f13e9059e0b3849b024a101c0e6ca11031f0c7c5244167805248b424d81250456063a092caa70051023604689150816246a066c61d240900a60668ac30051033618c849b0fd600a2059c0cd0d6500a6367802906620e6200ccf09024a47cc24d80190166219c19889b0816704948f9849b002a02ca092cf0923e6126c00c8125002a059a092d1f30646232c19a86b2803300648f9849b024a073419f88ca839b049424d91f300320c8c059ca49004f0cac35940199e1247cc05981d1064a213c12a82b109360b1400c802702be073446241d1864602ca0ddc31f1205049630e84828167126c8f980b3090e126c04d8297054a005c30e829f112d02ce059849b024a244c30e849d0c3104968f9849b024a1b3c4ef40b38b060f1420883db0ac23a241e0818d0165059e0b38873064626c200ec01d01360c9c4e841ad83f619220d1cf590862093c234418386320c9404d832b064a0cc40c2829d03460c6c4ca818313a6036c0d3c40b13a1060e8ec871f1e4619ec2088183139d068e3058028833b008c7438a3e80470c7c561807304aa188c7e881f91de607d401185090026426476741258c3a0b1414e80171cce120409241938b6620d434486e882e3170c2f7851302e23afc105844d03d610f424241718a26141488f8ebe8173170c74380b8804f157434886050bde0064211817103160e4c2e685d5004e3afa054c0a90401063e1ed8a1c831312a400b4185865601ca048c2a50122005a091c2a50245060e0fb8a8f234609a20b3c32502cd04ae195812b0d9101c605d807082cf0cc443341658b720fba0adc4171b51056600a88e2827704ec04d41378b023aea095c16b0d6503de0bf83471bd503060d681a717e9023620889ba807b160c01e4073940a04ac504813700e627f424e815a80e7030443f812b141201cc27581370f621ecc0ac89ed094627dc0eb8165140e15342488707053a1b8c38887090e261c5420a86c30d6e189c31486eb006a0d2c291808d01ee0b6a0b2c12b1412104485b89e482b30f9c23c80c1026e059425640c18256030450440738256282403980c1962a056a039c87f025628242df80c100e6075c0ac8f812096056c77489f7001a04cc6d084cb0bc10566218812b141216fc00685dc80e703040398eff166e005a060c87f026e04ac504861d140e05944fb800d002a266c82e8159202e1c2434f86b70182102c4f6849d13fa1c1c3e490e1053a06c467c40c1892212544fe89e5018215d20acc87f0256282430e8a0703ae04dc0b289f7001a280c0ac8491092a27f44f2849d0aea0e4c4f6831103160de46c1416582562824097815b881627b20acc87f025628240eb861d140e04dc2df85f113ee00544cd83d120ba1c2420586b713da12744fe8cd10362438209bc12b14123fd409b861d140d04de0958a09026e27b40ac801e826f04ac50485bf026e27f42488ffb12b615dc38341598b7e056209bc12b141216fc09b887f02b30cb47fd895a826f04ac504897902fa256c19089d6825704ac19289d6825704ac50384111d0e2792096c469087504ae19289d7025604b44fe817704f504b6096832513ae05ac248812b1fd2465c383899b1d021c240718e7313ee3be450180db1f5904b6198887e825727b409589fd12763c6a095c9ed064a275c3058177080a279491681fc82170c4c0c6830a806704dc0228033021500de16e8036822f129421541078a12159c2794019803244ea07fc31f13e103c61ae8eec81db064c1fe40e38b6a106c52187090c02147428f8fa680af) (ReplayFast.packedGroup 6 0x294248920c820f031442180d7109e200c05240c5818a153c42540c59096035c42780a50922180438886dd018a102c42040c58842212c06b884f0be2128c23280c508e610ac12d80ad003e21248dc8377020d035e195801e814b029406b8059087e03e6194801e80b305dc02c40d7954e029600f8329108a0c9c46d91c7014a23a42d780d7003e1c3c19488450d020794084860b07ee03e418f890a81f305ac067843a81af477c49a40b183461d22052c0151269026606b810f03a5014e007815301220a9400b809503c2014a042c1f70d3a1a042698a8f02ba0b4411d839d159901f635c862501bd0196248885c809f485c02786b300ca229c202889f212202ca032c171095a22ec21084731fae12447ee810910de16bc8df81e4809f013c21185bf045205ec2f88015087603e40328085124a07a41614065884610ec0c5848b00b2151c1e5845b03cd013e0bd92170b7e17c4256844304b6108417d83cd03d60c0c16f80cb057e019421d8115016201f413180a502e602641878191009e0d1c1d686a900ba46e2027c1ed009e0ffc25a8ccf0fbe035c88941ed9a56366c668813d166640c43ef41eb802a10ec49280f9022a07a622d81f103cf3bdc23841ab802a21a2060c0c11a4603040d98c008257341c0d58d7e822f273c078832b143903c60788887162a23ea078c329139d02ae07889390c92045c0f3870f0d0216bc50082af05e640940ae81f5151a045c54a89390b5e0b145008327131a0ca445f816b200602ac548923b0a1246d409540ab8a2602ac0248f5683cf3a0408b41e5855e0b3a0f1c953065e27aa0f0c5af2185077649a84910179054e0de8128823704745118a2d146a16b42a990bc81bb0374202815280d301a4755400f801e046a0edc00f0449039600780e483a3003c0f44111801e0442036c00f00d907360078862837b003c7b741bb801e27720d6c00f116506760078a248333003c4544195801e220a0c9c00f1179063e00789ca830b003c4664183801e257a0bfc00f13e505d6007889482e3003c464416d801e26120b3c00f150d05860078a0e82b3003c54e4153801e29f20a4c00f132104e60078aa48247003c4a3411d801e291a08bc00f152d03ee0078a9281ef003c18e40f5801e21c2074c00f14a503760078a6881a7003c45040cd801e27a205fc00f109902f600789428147003c2b1408b801e230a040c0d51e31018e3fa915303e50166031919701a60c4c1e483cb00af0b040164049801e187a005c4450102002c1d8403f801e29cc7a88a6e803f00fc00f88ff00ae43d4024403f811623c4481803f067620ea01fc03f11ee016407d88f8811700fc47b805911f2022c8f2883a81170cc44814059920610d447f800f12062404248803f11ee022c0a985fb11e61b7447a84a5084207e408b80c500e60ddc37a88fc807f003c4818901007e23e424880bd1cee23d42d688ff0e0e022c0fc88f2807f00fc051883a807f23fc00789031202476438d8625007e125424888f311f20cec84888f0803f003c48088f711fe015c00f805911f216fc20d8491162a00342f8803f0e121adc8708f4302be058447988f107a2012480180e9017e018201fc00f120200fc0ac405980b223fa051c16d0146122447a40a3a45a028a05ac0150045028e20288f280b33c2402bc40b11e9012600788d11202012430f840b11ea0cb400f404991fe048c4684023801e037200cc00f0c3e015a007cac3001e0c9400c843500320cbc19588d123e223c2007c019001e24c402481bb1225006600780191586008c00a880f1511008e00780191586016405a80cd0e92008c0ba85611d12065420591991381008e2f7825b055a11cc7d8835d0e920424051831f004610444f540b98822228a05ac059063e27ea02cc059145e3a1c54484110925016640784210bde11cc3a4825b1f620424156835d009226c40518a3f1f0e0f62024c76100b10066024800f003204743a48089865627e200cc049001e182c00c8089150202d4516831909663a1c2578139091e390205ac33513f1022630580190bde1d2412d847302120ab47d8835d01120c640c880b506e603d419e8325146a26bc50d8ef90cfe02e207ac171033102e6247855b076617a4261856f1df21c7c38d86a70a5a1ae413287e51e8502d618c84731f620d742f7825b055a1d240848325135e0614051c1f70b621f9a044c5ef0b8610843588e89016a01641928019146a26bc0c28a1b03ee123c6de4059896602e2024c049001e0c94198832b10ea1d8405c887a8093003c00a8049064a12cc195899480930c94259832b13a60cac2f7825b08e62a6420889cf1d120dcc197817f0309003e0078ac301ea01640248411153d012600780591586028c02485eb1efa1aec20d84d90822284202cc00f01462b0c07a8049083617ac02c8a65123e03bc4f54059801e028c56180f50092106c2f58e87039a02242d880591226277c077c4c101ed02260ce870680b3003c56181bb001e01240518ac301ea106c74381cd01121704158819d053a07dc12a83230aaa0c5c166831f0cf219dc28482f105f21a7434086af169a178c54782d1060a11ac02c80ef20fe1122044c2b1083617ac0448149063e28320a4c5610b7218d437d86cd0db2052484d819c82931c1c2868a2106ba3bb449540f5888603d47448019037a))) (q (q (ReplayFast.packedGroup 6 0xac022831f144501160078027006a2c54015805101020c843e887cd008900ae253802a80a32c5425391c712ba0c7c04d802ba34a15e40154045808a02541da8491214e180420f841d0e221c2435286b704ae09640934035801e00d40248f58806b003c2398421009210c4127812c804f003c0228095004e03f417e88cb0d6601ec2c0832710c1009e09780271195003e007803511260c7c3594035801e22c404086b3008a0254248841b0bce200c300889f0e1e1c2402886b7118211f426c815f057221ba007c0450112003c2df8303012a2c5424880810c021c2435b805f02be033c16f803514da27e449789c3055e0bcc3a58a8300a2137201ac045012a124430087090d6e01f436380350dd648ac1dc89f1124e26f408682af05e6114a040c045010224ea044c089145a0c7c4fc4089801e2c5404a8479008a200c044811b01e2014451e4089801e2c5407f8045012a072491585ad0ab20204383400f801e0224544400f812a01144018095008a124400785ad01c629ac0288a9e801f012404a8479008a124473b8a6b00a200e473284ab013e292418a800f0d0609146e5409f808a025473b85ff0e1e01245a3841b01b2284204ac09f00b202cc04f809523e648b4553832b06a5027e05688bb015e28d47f480ad1176029c04f870f0d022c545388095138a0abc179893502ba2a2c028840514b902be18f8094815b0ca404a40a7952a0cac04ac09513fd027e0228f511f122a2c0288a5c812b1acc8f9922d1f7227c2040c0511fd501ee097804e80bf11fc87083b514d9014677986230492017c1b9844100a2029c1ef405f83f23bcc7bb8fd100f6142402f89351282249c49781dd0289017e040862300be3bcc1038f771fa201ec2848045012a270c4e289c9137a0ed41f584c30e0a15c443786d902d6400c290894e812b01142ac80810c463bcc02f911f040e3ddc7e8810900f607d42d7809505e210241694095a0d60424284809f015a12ac19e80450b5e15647408de91cb21c4438484f109de1b747398fc5012a2a22056c5f50b7e0d443fc409f808a16bc2ac85f5077e3a0420c870f0d020b4415789f1214e27fa04ac045012a29fc0758a76812b1c142b98aa281033f4402f807b1de61424022808101e626bc516891114461c142d781ce81033ddc7e8810900be01ec77985090c4607d402285e70102156412a8095138627144e489bd098615c438283b51ce102562ac81090c4607d42d782b1081d020602288ed1282249c49785af05620b44786870480bf188c0ff8081211e109c02f40818c4607fc08c805f80be3e1203dc473097d0116022817106520582022c04502c2020402491c700f50206022816123a60cac09c404582c2011403dc32702910116022832902e20cac09c817d01f617ac0b3841b017a3fa40c780ef02b205ac8cb8b150b021d7405080dc808b0c7c08e4043a3fa3b7c801402b884210ac2399228803716fc7818129003602c42df8f030129006e00d85bf008a040478080b10c2a15fc04f800d08d600ac0218f0300f602041bc8de109c2083c0b2849102c1020619389f080f72a8444085de808b01147fa80b10b7e185c03d86150a7a3f02022c0b1001a010c190832d112500ae78080b10036003402185bf1e060a9400b82931281006e01585bf0bc2010c0588f031e0217c43b183e3054a005c13a801a8057010c05885bf0c2a15fc7818f0122060e3c1c6906b005617948c4905f05ad010e022840b008501162df8f03008a18542bf801c808b02c4021800d0b7e18542bf85651e060164205816d1302153c02280810dde235c2c4408180fa05b2022c50920e5010e2df86150afe3c0c780898f130601140218059013501160a48989092205947e58144808716fc7818ff509420ce2010c021018500de0fb80728067104420580e88063043c00f4029862a1392003c19f0086034c0148037171235a4664837d1aa6007c118803905de175c2ec8d631b16049409e83a3008a0354018862d0cd60554120915303b20b140198d53000e0202019c2c501aa099c14c8d5300660b74636408b81160612021c02901a635a406b80391712175c2ec8d8b024a0e8c0568043180a070c0cd4043847203540188043166a09dc057829d04ce19146a986990c62144409f84cd034902b6069802915d202b206bcae9029e06841a440d3868e00e401485d922f20492045c1cd02e2022c20880d28117022c0d6817101ea03f477484a301ad03d62c083e7009d035e000842101ae1192045c08b0326108c04581930b02243c02740d181a23dea045c44308f2040c07a85bf1ff612b40458194820700540b8408b883617ac05f80ef063e022c0bc817481fb03f445381032122104444c40fd81fa21e4193810b10b103f645380fd0332229424886030e1239cc45585b710f103f645380fd0331042e2c0804e8207222418f887881fb16bc0d54097a42e16fc88885f1020641dc29e852f07ba3bf429f852f1d5a419c04b818101fa0afc085410f864e0cac47040df8d821c5406f410781f20312002ce670d520154171805d0009035e7ce843a818b041c41f80c51086035c7a887071de63f440fc8509109221043828f1d021d035e42587090d6e043c4208107107e07e438385ad0982035c42780a5018a210c20d85e7002a20e485c801e821f031442180d7109e) (ReplayFast.packedGroup 6 0x477c3de87091ce616dc058887a802700342a780450036219c2d78013112e01242b487bd0162222a009c01b0b7e0a8404d8581006a186c00d82a10276045c006804510ce417438486b70e2219ec2d7829d081603f424e84a3111a222c24886eb0a56148c0098f5b1d8e07d48db888e803700d400d8325063e221200dc00f002a0c0c0bd829d01ee4104733805e801b0654195808a8013012401c4007800a00c400780050092051a002c021054a097404385810042399c00281b9238e1d74003816b0441001e002825d010e0084007817b038e01747ca90030d5246e2002c0211cce160477f8007000a01ea003c021001e05ec2df800704960092003c00f00aa0034010829100b2001c0bd8e671dfe009c2df8143003614d404384ad04ba1604147823f00120aac01485e2803717d42d490030266021c256825d0b02182c1c3839700ce0a3c7fc821b00c6424c28480ed0152022c03682db0036159c17a88af100622e2013c059010e12b40108e67001a003c0bd85bf0bea0b7c2408025004e028c1c3803d078605bc016c2bf00ad009e2df85f5103e1214172402580ba178a010c059004a00b40078021053a03e2010c021004a021c02d8025000e003c0bd8087001a04dc2c0803b04ba16fc2fa839707e6009a016c007001e05ec0108087001a04dc2c0803b04ba16fc2fa804f006a0e5c1f9829d004f028c7de848d232e061c1d6402580aa0034010800f00fe104419488568043003402a800f162a433400681a1162a021c09b81c10059006e1c18bba801b006c006816b0eba465c007817b00e20452006c01b0b023fe4068800d0c16003c010808b009e01ec01a8a3702c6010438787090abe1a0435b8415004a057c01390e108fa1cec456886b0b1e165420f8084804f21b445b82f3004d009600d8581001e05ec010804f20060b040284021804a006c2c08ff9001e001c0bd808701a20974006802f00860ba42af91850042061c256820107e6075c1948d590712266401b801e8043006c80182c1010e0344256800f02f6014200dd09100aa003c00d8033001e006c02a804700420ca42058954808f003c02a8fe9004a102c4c0897f12aa012c4a64021812a003a00dc055162a006c42e8055162a214c305808b001e001c097831510b6012c428401b962a073458a82a500aa00342fa800f003628dc38486b706522564097895721c206c40d48cf8801b4244010804721ea15fc007800d000e16fc7fc80cb009a01468cb807902290136065825d02c6157c8c285f5001e061c184818b031a05cc220811506de10a41308151042e0a8c0a68b3f0759011e0108b1500aa182c02881cd09220ca44ac4021808e01340d0800f02f6001c01282a5095a025c06787210041011e043804700b70094256404d80aa182c026805180ca022a026c00f02f61094090804d02d6033c39040478b02021c12e80470372070409b4047809a003c0bd816b008e400c09b80bb00c1013600782a503a20132019c40b02d900b6007802d02fa090a016c0550bea00cc03680e50b0209743ae816b232e011c8018137017600b2019c033001e10440078a370e121adc028802500aa25cc2498a4d21c2057c8d5811f00962782019c033001d011e012800f02f60a94733875d2356400c3548131237200ae02e81ca804b003c09780470056009404a8005800e17d4002830904b5001615291ab00090096012812f001e016c14e808c80b7011c026c00f02f60eb2015c12f0055011e5768006804b001c5768007103a0094097829b009e001c18a8005232e16fc012812f0536013c007800702f600848018137007616a4815848d032e08647ce91b308ce13f48dc40218036052c01080c0804b160415285790a7e04bc007817b0b7e17d401283130b520b040238ea908ce129c30883af1fa606da023cead231d0096003818d20cd002613f8ea106bd001e0038f8d05820024868808321a2001c7c68581058209742fa8025005b00b4007817b15320db408a83670221001e1528009000e068400d81d71ad201ac2a88cf3036a308a004c00723260a940d081d70012006e00781bd053a041a004c30f0a7e14dc0d085f51a6e35a40d881b300d600245f24007a1a201540078007003601348c9830f061a0a9429f82630582028410480470536003408a404790a2011c41b821110bd01362df800721a2003c0bd84250196020a00dc5bf0035001e2df8007003701a416f400780aa17d4007804d0036464c18783690a6e14fc27283cf000e2c54866401b809a139400d85d902d63a141b140079d0a001a026c055001e013402d91932199016e007816b048501362df860b001e2c5488884a323ba0104045806d1fca28dc0b487090d6e016c03a808f02be0134208889c80b7003c0208b150b7e44442518fe5001a00d414e805b00bf3bfc1b14055801e0a5c196805e8043008409780c900de0152010c133026a01bc010405f80be020400780890afe025620580fc8113003c02783270081020658a800f1fd200ac2058081014a007c490804b11cd02060408327132d020612985af0d2e0c9c8aa84c50a1201cc20881f5236a278202fc60b01162c54028832702fd0146205800e808b00540074035818a02fa007c00f03420ca43594027855e0572007c00f004e00d458a80510056011419089da808b003c0138035162a)) (q (ReplayFast.packedGroup 5 0x2c54000804902a62c540248b15002a000400880b4800f001c004801b009200540008011a3f6000c00f832b0245002600080050022000418f8020800f00240008007063e060a008c40b033900261938273000200640008005064206ea000c40b0002005c00880490012004c2d78015000623a2009c0010092005c0088091002e000400880ab23be1c2473985b7000200240248017002202ac0fd8ff90006007a008c01d0a9e124430087091ce60004004804900220c549088003003e16dc477892b00963af41c2802712610046000801a800f001c04d400b8092008a000c015000a03dc000829d08162c540028907063e007a000c40b0b7e2c54002801700023fec00e8012800300042df8411162a129c2058011002e0684212836303aa077c0e081bf00163bcc2f182f106961a3c312807d007d002e8c091631bf6308c679800b1bf100060008038802f48b400b401d8052005407b8009004a2c54205801c804b0094014c01508f2001402480531eb210c4239842100ee139405b843a8043102c0bf401788220042006c00d06520082008c017002200a408b802b001a3fa44f5891f064e25f400791fb0092000a015c01700220ca44f54029802e0c0c00d800e802f003c0028117002e0c8c0064017800a045c58a840b03890046007860b0092005c305804900560044019854f0ad200bc7fc8fc5006216d473384810051005e1528016806700540824011802200b6198800c802300ac0178fe902d6465c3058033006a1d74024801100620a44016850902ae000c0ed402d82d6465c7f48f65200609742718ab70a5e14d4016857b0176483c36840358c160cac0f1403382d6465c7f4812106e20c3a018c60b0092062200bc821002d00be192811680570cac06640299eb2124a013c0db018d00860068021001e001419181a6804b118400640219e1200840078005025e0034012841109220c8c06f8a3713a6045c33e870908361adc23d852b003e07e400a829d00e63d6c4ca4025801a0c8c4ea4021801a001419181ba80070a7400b8e67004600140a38481000605ac0c6818b030e003477d83310652056c09586e713460d14070805d2306431c17b81130132027463c40039cce1204011825d00060c4c3ae80208007008c73384810bea000c37f800d004a179423981331dfe0502012c00d1cce460407381411eb204ca001c00d1cce024c001834900ba0502010ce671eb2024c00181310055006e02480b48027287c1908980801b003c00680450026001400d88730b5e41743878681110a40940fa81af118a188c05c401b801a011400d85af0656219200dc00d0026001402485690a9e) (ReplayFast.packedGroup 1 0xf000600040164003802a000c000800c8007002c0008005000e01240018106800f001402481230007000c01c4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24468 : (runProg 6 (evenMask 217) (s24468,get4 s24468 0) p24468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h40 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24468 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4540 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z905,(R Z5487 u91 91),Z905,Z905⟩,⟨Z2029,Z6934,Z2029,Z2029⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7650 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4962 u91 91) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R Z5792 u120 120),Z1165,Z1165⟩,⟨(R Z2321 u47 47),Z7093,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3566⟩,⟨⟨(R u65 Z428 65),(R (R Z5100 u86 86) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6382,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2660,(R Z7238 u30 30),Z2660,Z2660⟩,Z3854⟩,⟨⟨Z651,Z5260,Z651,Z651⟩,⟨Z1802,Z6779,Z1802,Z1802⟩,⟨(R u117 Z2847 117),(R Z7445 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z5537,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6971,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3319,(R (R Z7696 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z254 u14 14),Z5000,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5864 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2443,(R Z7135 u30 30),Z2443,Z2443⟩,Z3644⟩,⟨⟨Z503,(R Z5139 u86 86),Z503,Z503⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z6518 u110 110),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R u53 Z2725 53),Z7293,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3885⟩,⟨⟨Z705,(R Z5325 u91 91),Z705,Z705⟩,⟨(R u40 (R u4 Z1837 4) 40),Z6818,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u121 Z2940 121),(R Z7482 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨Z88,(R Z4910 u86 86),Z88,Z88⟩,⟨(R u68 Z1004 68),(R Z5577 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7021 u64 64),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3382,(R (R (R Z7763 u30 30) u47 47) u110 110),Z3382,Z3382⟩⟩,⟨⟨Z327,(R Z5043 u120 120),Z327,Z327⟩,⟨(R u121 Z1280 121),(R Z6086 u110 110),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7188,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3741⟩,⟨⟨(R u4 Z560 4),(R (R Z5183 u86 86) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u31 Z1573 31),Z6682,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u117 Z2747 117),Z7351,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4106 u120 120)⟩,⟨⟨Z740,Z5372,Z740,Z740⟩,⟨(R u117 Z1907 117),(R (R Z6882 u47 47) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7529 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4380⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4933 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5694 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2235,Z7061,Z2235,Z2235⟩,⟨Z3441,(R (R Z7845 u64 64) u110 110),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z366 68),(R Z5072 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1337 u122 122),Z6298,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2607 u122 122),Z7213,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3795⟩,⟨⟨Z615,(R Z5221 u91 91),Z615,Z615⟩,⟨Z1735,Z6733,Z1735,Z1735⟩,⟨(R u117 Z2787 117),Z7412,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4182 u86 86)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5443 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6905,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7617 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4604,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u86 86),(R Z5498 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z2036 40),Z6939,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7666 u64 64),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z206 65),Z4968,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R Z5813 u120 120),Z1178,Z1178⟩,⟨(R Z2345 u110 110),Z7110,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3589⟩,⟨⟨Z440,(R Z5106 u86 86),Z440,Z440⟩,⟨Z1479,Z6402,Z1479,Z1479⟩,⟨Z2666,(R (R Z7253 u30 30) u110 110),Z2666,Z2666⟩,Z3873⟩,⟨⟨(R u78 Z683 78),(R Z5288 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1814,(R Z6783 u30 30),Z1814,Z1814⟩,⟨(R Z2881 u64 64),(R (R Z7450 u30 30) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4702,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z5553,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2121 121),Z6977,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3339,Z7716,Z3339,Z3339⟩⟩,⟨⟨(R Z277 u86 86),Z5010,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5966,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2447,(R Z7168 u110 110),Z2447,Z2447⟩,Z3686⟩,⟨⟨Z517,(R Z5146 u86 86),Z517,Z517⟩,⟨(R u32 (R u31 Z1559 31) 32),(R Z6542 u30 30),(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨(R u53 Z2732 53),Z7302,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4050 u86 86)⟩,⟨⟨Z710,Z5332,Z710,Z710⟩,⟨(R u68 Z1854 68),Z6824,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2944 121),(R (R Z7487 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4916 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5583 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2211 u47 47),(R (R Z7031 u47 47) u110 110),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3390,(R (R Z7768 u30 30) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z332,(R Z5052 u120 120),Z332,Z332⟩,⟨Z1302,(R Z6100 u64 64),Z1302,Z1302⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7192 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩,⟨⟨(R u4 Z566 4),(R Z5193 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1623 32),(R (R Z6698 u64 64) u110 110),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2752 117),Z7390,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4120⟩,⟨⟨Z749,(R Z5408 u120 120),Z749,Z749⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3039 121),(R Z7562 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4401⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4941,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1097 u30 30),(R Z5703 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2241,Z7070,Z2241,Z2241⟩,Z3488⟩,⟨⟨(R Z384 u104 104),(R Z5080 u86 86),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u31 Z1346 31),(R Z6312 u30 30),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R Z2611 u122 122),(R Z7217 u30 30),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3806⟩,⟨⟨(R u78 Z627 78),Z5227,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u106 Z1743 106),Z6741,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2808 53),(R Z7424 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4190⟩,⟨⟨(R u65 Z843 65),(R Z5452 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1984 40),Z6912,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7631 u47 47) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4500 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4628,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R Z5505 u91 91) u120 120),Z938,Z938⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6944,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3245,(R Z7681 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z213 65),Z4974,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,Z5831,Z1182,Z1182⟩,⟨(R u48 Z2351 48),(R Z7115 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3619⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5111 u86 86) u120 120),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1498,(R Z6454 u30 30),Z1498,Z1498⟩,⟨(R Z2692 u60 60),Z7276,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3877⟩,⟨⟨(R u78 Z690 78),(R Z5308 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1818,(R Z6789 u110 110),Z1818,Z1818⟩,⟨(R u57 Z2921 57),Z7466,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4718 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z5560,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2128 121),(R Z6988 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R (R Z7744 u30 30) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z303,(R Z5025 u120 120),Z303,Z303⟩,⟨(R u57 Z1242 57),(R Z6018 u47 47),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2451 u112 112),Z7173,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3721⟩,⟨⟨(R Z543 u91 91),(R Z5164 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u31 Z1563 31) 32),(R (R Z6568 u30 30) u64 64),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨(R u117 Z2738 117),Z7318,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u31 Z717 31),Z5339,(R u31 Z717 31),(R u31 Z717 31)⟩,⟨(R u53 Z1874 53),Z6831,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2955 57),(R Z7508 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4345 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4921,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1018,Z5658,Z1018,Z1018⟩,⟨Z2223,Z7037,Z2223,Z2223⟩,⟨Z3417,(R (R Z7816 u47 47) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R Z5058 u86 86) u91 91),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R Z1313 u30 30),Z6138,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2581,(R Z7198 u110 110),Z2581,Z2581⟩,Z3778⟩,⟨⟨(R u68 Z581 68),(R Z5208 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),Z6713,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2757 53),Z7400,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4132 u86 86) u91 91)⟩,⟨⟨(R Z756 u95 95),(R Z5420 u91 91),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u40 Z1937 40),Z6890,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u124 Z3087 124),(R Z7568 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩,(R Z4407 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4950,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),(R Z5728 u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2266 u42 42) u60 60),Z7075,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R (R Z5088 u86 86) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,(R Z6334 u110 110),Z1394,Z1394⟩,⟨Z2633,Z7227,Z2633,Z2633⟩,Z3828⟩,⟨⟨(R u78 Z632 78),Z5234,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1752 106),Z6749,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2818 53),(R Z7431 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4198⟩,⟨⟨(R u65 Z854 65),(R (R Z5460 u91 91) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2020,Z6917,Z2020,Z2020⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7640 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z5527,Z950,Z950⟩,⟨Z2083,Z6957,Z2083,Z2083⟩,⟨(R Z3261 u95 95),(R (R Z7686 u47 47) u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z225,Z4991,Z225,Z225⟩,⟨(R u32 Z1193 32),(R Z5853 u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2439,(R Z7124 u110 110),Z2439,Z2439⟩,Z3635⟩,⟨⟨(R u106 Z476 106),(R Z5132 u86 86),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u78 Z1536 78),(R Z6490 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u124 Z2707 124),(R Z7286 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3881⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5318 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u4 Z1828 4),Z6795,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2936 121),(R Z7473 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4272⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4905 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),Z5565,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6997 u30 30) u110 110),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3372,(R (R Z7759 u30 30) u110 110),Z3372,Z3372⟩⟩,⟨⟨Z317,Z5031,Z317,Z317⟩,⟨(R u121 Z1268 121),Z6042,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z7181,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3735⟩,⟨⟨(R u4 Z551 4),(R Z5171 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u31 Z1568 31),(R Z6638 u110 110),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u117 Z2742 117),(R Z7339 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4086⟩,⟨⟨Z733,Z5362,Z733,Z733⟩,⟨(R u53 Z1891 53),(R Z6862 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z3013 57),(R Z7518 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4926,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1039 53),Z5679,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2230,Z7051,Z2230,Z2230⟩,⟨Z3424,(R (R Z7831 u47 47) u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R Z5064 u86 86),(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1325,Z6234,Z1325,Z1325⟩,⟨Z2598,Z7203,Z2598,Z2598⟩,Z3786⟩,⟨⟨(R u68 Z589 68),(R Z5214 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1703 65),Z6719,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2762 53),(R Z7407 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4168 u86 86)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5426 u91 91),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1957,(R Z6900 u64 64),Z1957,Z1957⟩,⟨(R u124 Z3097 124),Z7586,(R u124 Z3097 124),(R u124 Z3097 124)⟩,Z4420⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4955 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u31 Z1146 31),Z5745,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2295,(R Z7081 u64 64),Z2295,Z2295⟩,Z3530⟩,⟨⟨(R u65 Z421 65),(R (R Z5094 u86 86) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1406 32),Z6350,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2647,(R Z7234 u110 110),Z2647,Z2647⟩,Z3833⟩,⟨⟨Z637,(R Z5254 u120 120),Z637,Z637⟩,⟨Z1782,Z6762,Z1782,Z1782⟩,⟨(R u117 Z2843 117),Z7436,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4212⟩,⟨⟨Z885,(R (R Z5477 u91 91) u120 120),Z885,Z885⟩,⟨(R Z2025 u104 104),(R Z6928 u110 110),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3175,(R Z7645 u30 30),Z3175,Z3175⟩,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z911 u86 86),(R Z5494 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u40 Z2031 40),Z6935,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z3183 u30 30),(R (R Z7651 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4964 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1167,(R Z5803 u120 120),Z1167,Z1167⟩,⟨Z2334,(R Z7097 u30 30),Z2334,Z2334⟩,Z3568⟩,⟨⟨(R u65 Z430 65),(R (R Z5101 u86 86) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z6386 u110 110),Z1447,Z1447⟩,⟨Z2661,(R Z7244 u110 110),Z2661,Z2661⟩,Z3861⟩,⟨⟨(R u78 Z679 78),(R Z5264 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1803,Z6780,Z1803,Z1803⟩,⟨(R u117 Z2848 117),(R Z7446 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R Z5538 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6972 u30 30),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3323,(R Z7708 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z256 78),Z5001,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5865 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2444,(R (R Z7136 u30 30) u64 64),Z2444,Z2444⟩,Z3647⟩,⟨⟨Z512,(R Z5140 u86 86),Z512,Z512⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z6522 u47 47),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨(R u53 Z2728 53),Z7295,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3899⟩,⟨⟨Z706,(R Z5326 u91 91),Z706,Z706⟩,⟨(R u4 Z1838 4),(R Z6819 u30 30),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2941 121),(R (R Z7483 u47 47) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4912 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z5579,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2189,(R Z7027 u110 110),Z2189,Z2189⟩,⟨Z3384,(R (R Z7764 u30 30) u110 110),Z3384,Z3384⟩⟩,⟨⟨Z328,Z5045,Z328,Z328⟩,⟨(R Z1282 u91 91),(R Z6090 u47 47),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7189,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3756⟩,⟨⟨(R u4 Z561 4),(R (R Z5188 u86 86) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R (R Z6690 u47 47) u110 110),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R u117 Z2748 117),(R (R Z7358 u30 30) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4108 u120 120)⟩,⟨⟨Z742,(R Z5386 u120 120),Z742,Z742⟩,⟨(R u117 Z1909 117),(R Z6883 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7530 u30 30) u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,Z4388⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4935,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z5696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2236,Z7066,Z2236,Z2236⟩,⟨Z3443,(R (R Z7847 u47 47) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5073 u86 86) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1338 u122 122),Z6302,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2608 u122 122),(R Z7214 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3799⟩,⟨⟨(R Z620 u14 14),Z5223,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1736 u42 42),Z6734,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7413 u30 30),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R Z4184 u86 86)⟩,⟨⟨Z811,(R Z5445 u91 91),Z811,Z811⟩,⟨(R Z1975 u110 110),Z6906,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7625,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4608 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z916 u86 86),(R (R Z5499 u91 91) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6941,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3211,Z7671,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z207 65),Z4970,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),(R Z5824 u120 120),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2346 u110 110),Z7111,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3613⟩,⟨⟨(R Z461 u14 14),(R Z5107 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1495 u95 95),Z6422,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2667,(R Z7255 u30 30),Z2667,Z2667⟩,Z3874⟩,⟨⟨(R u78 Z684 78),Z5290,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1815,Z6785,Z1815,Z1815⟩,⟨(R u57 Z2914 57),(R Z7451 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4704,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z5554,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2123 121),(R Z6978 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3341,(R Z7728 u110 110),Z3341,Z3341⟩⟩,⟨⟨Z281,Z5011,Z281,Z281⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5970,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2448 u112 112),(R (R Z7169 u64 64) u110 110),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3689⟩,⟨⟨Z532,(R Z5147 u86 86),Z532,Z532⟩,⟨(R u32 (R u31 Z1560 31) 32),(R (R Z6554 u30 30) u110 110),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨(R u53 Z2735 53),(R Z7303 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4054⟩,⟨⟨(R u31 Z711 31),Z5334,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨(R u68 Z1859 68),(R Z6825 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7488 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4917 u86 86) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5654,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2215 u47 47),(R (R Z7033 u64 64) u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3412,Z7801,Z3412,Z3412⟩⟩,⟨⟨Z334,(R Z5053 u120 120),Z334,Z334⟩,⟨Z1308,Z6110,Z1308,Z1308⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7194,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩,⟨⟨(R u68 Z574 68),Z5194,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z6702 u47 47),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2753,(R Z7397 u64 64),Z2753,Z2753⟩,(R Z4122 u86 86)⟩,⟨⟨(R Z752 u95 95),(R Z5413 u120 120),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u117 Z1917 117),Z6887,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u124 Z3083 124),(R (R Z7563 u64 64) u110 110),(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4403⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4943,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R Z5704 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,Z7071,Z2242,Z2242⟩,Z3489⟩,⟨⟨Z387,(R Z5082 u86 86),Z387,Z387⟩,⟨(R u31 Z1347 31),Z6318,(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2613,(R Z7223 u110 110),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u78 Z628 78),Z5229,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1744,(R Z6744 u110 110),Z1744,Z1744⟩,⟨(R u53 Z2809 53),Z7426,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4192⟩,⟨⟨(R u65 Z845 65),(R Z5453 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2003 u47 47),(R Z6913 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7633 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z5521,Z940,Z940⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6945 u64 64),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3258,(R (R Z7682 u47 47) u110 110),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z214 65),(R Z4975 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1184 32),(R Z5833 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2356,Z7116,Z2356,Z2356⟩,Z3620⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5114 u86 86),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1499 u95 95),(R Z6456 u30 30),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u124 Z2694 124),(R Z7277 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3878⟩,⟨⟨(R u78 Z692 78),(R Z5309 u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u4 Z1822 4),Z6791,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2926 57),(R Z7470 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4720 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z5561,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2164 106),(R Z6989 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3355,(R (R Z7747 u30 30) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z304,Z5027,Z304,Z304⟩,⟨(R u57 Z1244 57),(R Z6026 u64 64),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2452 u112 112),Z7174,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3722⟩,⟨⟨(R Z544 u91 91),(R Z5166 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u31 Z1564 31),Z6610,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u117 Z2739 117),(R Z7319 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z4068⟩,⟨⟨(R u31 Z719 31),Z5352,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨(R u53 Z1879 53),(R Z6835 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z3010 57),Z7510,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4922 u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),Z5661,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2224,Z7038,Z2224,Z2224⟩,⟨Z3418,Z7825,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z345 4),(R Z5059 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1314 u30 30),(R Z6154 u110 110),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2582,(R Z7199 u47 47),Z2582,Z2582⟩,Z3780⟩,⟨⟨(R u68 Z583 68),(R Z5210 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),Z6714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2758 53),(R Z7401 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4146 u86 86)⟩,⟨⟨(R Z757 u95 95),(R Z5422 u91 91),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u40 Z1939 40),Z6893,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u124 Z3088 124),Z7576,(R u124 Z3088 124),(R u124 Z3088 124)⟩,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4951,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,Z5730,Z1129,Z1129⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7077,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3505⟩,⟨⟨(R u1 Z404 1),(R (R Z5090 u86 86) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u32 Z1395 32),(R Z6338 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2634,(R Z7228 u30 30),Z2634,Z2634⟩,Z3829⟩,⟨⟨(R u78 Z633 78),Z5247,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1755 106),Z6750,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2820 53),Z7432,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4200⟩,⟨⟨Z859,(R Z5462 u91 91),Z859,Z859⟩,⟨Z2021,Z6919,Z2021,Z2021⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7641,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4646,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R Z5528 u120 120),Z956,Z956⟩,⟨(R u57 Z2095 57),(R Z6958 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3263 u95 95),(R Z7687 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z228,Z4993,Z228,Z228⟩,⟨Z1195,Z5856,Z1195,Z1195⟩,⟨Z2440,Z7126,Z2440,Z2440⟩,Z3637⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5134 u86 86) u120 120),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u78 Z1545 78),(R Z6492 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2715 u120 120),(R (R Z7287 u47 47) u110 110),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3882⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5321 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z6798,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u121 Z2937 121),(R Z7479 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4292⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4906 u86 86) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z5572,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6999 u30 30),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3373,(R (R Z7760 u30 30) u47 47),Z3373,Z3373⟩⟩,⟨⟨Z321,(R Z5032 u120 120),Z321,Z321⟩,⟨(R u121 Z1270 121),Z6050,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z7184 u110 110),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3737⟩,⟨⟨(R u4 Z554 4),(R (R Z5179 u86 86) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u31 Z1569 31),(R Z6642 u47 47),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u117 Z2743 117),Z7341,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z4087⟩,⟨⟨Z735,Z5365,Z735,Z735⟩,⟨(R u117 Z1900 117),(R Z6874 u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3014 57),Z7520,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4928,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z5681,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2232,Z7055,Z2232,Z2232⟩,⟨Z3425,(R Z7832 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R Z5065 u86 86),(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1326,(R Z6254 u30 30),Z1326,Z1326⟩,⟨Z2599,Z7204,Z2599,Z2599⟩,Z3787⟩,⟨⟨(R u68 Z590 68),(R Z5216 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1706,Z6720,Z1706,Z1706⟩,⟨(R u53 Z2763 53),Z7409,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4174 u86 86) u120 120)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5427 u91 91) u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1969,Z6901,Z1969,Z1969⟩,⟨(R u124 Z3098 124),(R (R Z7593 u30 30) u110 110),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4470⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4957 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,Z5746,Z1156,Z1156⟩,⟨(R Z2316 u47 47),Z7083,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3531⟩,⟨⟨(R u65 Z422 65),(R (R Z5096 u86 86) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1418 u60 60),Z6354,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2648,(R Z7235 u47 47),Z2648,Z2648⟩,Z3835⟩,⟨⟨Z639,Z5256,Z639,Z639⟩,⟨Z1787,Z6766,Z1787,Z1787⟩,⟨(R u117 Z2844 117),(R Z7440 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4220⟩,⟨⟨Z888,(R Z5480 u91 91),Z888,Z888⟩,⟨(R Z2026 u104 104),(R Z6931 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z3179 u64 64),(R Z7647 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4548,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R (R Z5495 u91 91) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6936 u30 30),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7663 u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4965 u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1176 u95 95),(R Z5807 u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2342 u110 110),Z7107,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5103 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6394,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2663,Z7246,Z2663,Z2663⟩,Z3866⟩,⟨⟨(R u78 Z680 78),Z5266,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1808,Z6781,Z1808,Z1808⟩,⟨(R u40 Z2875 40),(R Z7448 u30 30),(R u40 Z2875 40),(R u40 Z2875 40)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),Z5540,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6974,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3331,Z7710,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z263 78),Z5004,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5871 u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2445,(R Z7163 u110 110),Z2445,Z2445⟩,Z3651⟩,⟨⟨Z514,(R Z5142 u86 86),Z514,Z514⟩,⟨(R u32 (R u31 Z1557 31) 32),Z6526,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨(R u53 Z2729 53),(R Z7297 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z3914 u91 91)⟩,⟨⟨Z707,Z5329,Z707,Z707⟩,⟨(R u68 Z1848 68),Z6821,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2942 121),(R Z7484 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4913 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z5580,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2198,(R Z7028 u47 47),Z2198,Z2198⟩,⟨Z3385,(R (R (R Z7765 u30 30) u64 64) u110 110),Z3385,Z3385⟩⟩,⟨⟨Z329,Z5046,Z329,Z329⟩,⟨Z1288,Z6094,Z1288,Z1288⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7190,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3758⟩,⟨⟨(R u4 Z563 4),(R (R Z5189 u86 86) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z6694 u110 110),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u117 Z2749 117),(R Z7360 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4114⟩,⟨⟨Z744,(R Z5393 u120 120),Z744,Z744⟩,⟨(R u117 Z1911 117),Z6884,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z3036 121),(R Z7551 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4392⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4937 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1082,Z5697,Z1082,Z1082⟩,⟨Z2238,Z7068,Z2238,Z2238⟩,⟨Z3445,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z372 68),(R Z5074 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1339 u122 122),Z6306,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2609,Z7215,Z2609,Z2609⟩,Z3801⟩,⟨⟨(R Z621 u14 14),Z5224,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1738 u42 42),Z6735,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2806,Z7421,Z2806,Z2806⟩,(R Z4186 u86 86)⟩,⟨⟨(R u1 Z814 1),(R Z5448 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6907 u30 30),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7626 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4618,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z5502 u91 91),Z926,Z926⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6942 u110 110),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7672 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4971,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),Z5827,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2347,Z7113,Z2347,Z2347⟩,Z3614⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5109 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1496 u95 95),(R Z6434 u110 110),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2690 u60 60),(R (R Z7256 u30 30) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3875⟩,⟨⟨(R u78 Z686 78),Z5291,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1816,Z6786,Z1816,Z1816⟩,⟨(R u57 Z2916 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4714 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z5555 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2125 121),Z6980,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3351,(R Z7730 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z301,Z5023,Z301,Z301⟩,⟨Z1235,(R Z5990 u30 30),Z1235,Z1235⟩,⟨(R Z2449 u112 112),(R (R Z7171 u47 47) u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3718⟩,⟨⟨(R Z540 u91 91),(R Z5159 u86 86),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 (R u31 Z1561 31) 32),(R (R Z6558 u30 30) u47 47),(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨(R u53 Z2736 53),(R Z7304 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4056⟩,⟨⟨(R u31 Z713 31),Z5335,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R u68 Z1860 68),Z6827,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2951 57),Z7501,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4919 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z5655,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2220,(R (R Z7035 u47 47) u64 64),Z2220,Z2220⟩,⟨Z3413,(R Z7813 u110 110),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z335 4),Z5056,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u30 30),Z6114,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2560,Z7195,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u68 Z577 68),Z5197,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R (R Z6708 u47 47) u64 64),Z1659,Z1659⟩,⟨(R u53 Z2754 53),Z7398,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4124 u86 86)⟩,⟨⟨Z753,(R Z5414 u120 120),Z753,Z753⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,⟨(R u124 Z3084 124),(R Z7566 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩,(R Z4405 u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4944,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,(R Z5721 u120 120),Z1099,Z1099⟩,⟨(R u48 Z2247 48),(R Z7072 u30 30),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3493⟩,⟨⟨(R u1 Z389 1),(R (R Z5084 u86 86) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z6322,Z1349,Z1349⟩,⟨Z2623,(R Z7224 u47 47),Z2623,Z2623⟩,Z3826⟩,⟨⟨(R u78 Z629 78),(R Z5231 u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u106 Z1746 106),Z6746,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2810 53),Z7429,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4194 u91 91)⟩,⟨⟨(R u65 Z849 65),(R Z5458 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2014,Z6915,Z2014,Z2014⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7635,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4634 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5523,Z941,Z941⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6947,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z3259 u95 95),(R Z7683 u110 110),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u65 Z218 65),Z4977,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,(R Z5834 u120 120),Z1186,Z1186⟩,⟨(R u48 Z2362 48),(R Z7117 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3632⟩,⟨⟨(R u106 Z470 106),(R Z5127 u86 86),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u78 Z1532 78),(R Z6478 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u124 Z2701 124),(R Z7284 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3879⟩,⟨⟨(R u78 Z695 78),(R Z5313 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R Z6792 u64 64),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u57 Z2928 57),(R Z7471 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4730,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z5562 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2166 106),Z6990,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3357,(R (R Z7750 u30 30) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z306,Z5028,Z306,Z306⟩,⟨(R u57 Z1245 57),Z6030,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z7176,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3726⟩,⟨⟨(R Z545 u91 91),(R (R Z5168 u86 86) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u31 Z1566 31),(R Z6614 u110 110),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u117 Z2740 117),Z7332,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z4076⟩,⟨⟨(R u31 Z722 31),Z5357,(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u53 Z1885 53),Z6837,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z3011 57),(R Z7511 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4923,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),Z5662,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2225,Z7041,Z2225,Z2225⟩,⟨Z3420,(R (R Z7827 u47 47) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z346 4),(R Z5061 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z6174,Z1316,Z1316⟩,⟨Z2583,Z7200,Z2583,Z2583⟩,Z3783⟩,⟨⟨(R u68 Z586 68),(R Z5211 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z6716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2760 53),Z7403,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4148 u86 86)⟩,⟨⟨Z758,(R Z5423 u91 91),Z758,Z758⟩,⟨Z1942,(R Z6897 u110 110),Z1942,Z1942⟩,⟨(R u124 Z3095 124),(R Z7577 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,Z4416⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4952 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u31 Z1134 31),Z5741,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7078 u110 110),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3506⟩,⟨⟨(R u65 Z415 65),(R (R Z5091 u86 86) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,Z6342,Z1396,Z1396⟩,⟨Z2639,Z7230,Z2639,Z2639⟩,Z3830⟩,⟨⟨(R u78 Z634 78),Z5249,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1761,Z6752,Z1761,Z1761⟩,⟨(R u53 Z2821 53),(R Z7433 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4206⟩,⟨⟨Z864,(R Z5463 u91 91),Z864,Z864⟩,⟨Z2023,Z6920,Z2023,Z2023⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4676,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),Z5531,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u57 Z2100 57),Z6959,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3291 124),(R (R Z7693 u30 30) u110 110),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z249 u14 14),Z4994,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5858 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2441,(R Z7132 u30 30),Z2441,Z2441⟩,Z3641⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5136 u86 86),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6494 u30 30),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7290 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3883⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5322 u91 91),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u4 Z1834 4),Z6804,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2938 121),(R Z7480 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4907 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z5573 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7000 u30 30) u64 64),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3375,(R Z7761 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z322,Z5034,Z322,Z322⟩,⟨(R u121 Z1271 121),Z6058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z7186,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3738⟩,⟨⟨(R u4 Z555 4),(R Z5181 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u31 Z1571 31),Z6646,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R u117 Z2744 117),(R Z7342 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z4090⟩,⟨⟨Z736,(R Z5369 u120 120),Z736,Z736⟩,⟨(R u117 Z1903 117),Z6876,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z3015 57),(R (R Z7527 u30 30) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4929,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5683 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2233,Z7056,Z2233,Z2233⟩,⟨Z3427,(R (R Z7843 u47 47) u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z361 68),(R Z5067 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R Z6278 u110 110),Z1328,Z1328⟩,⟨Z2602,(R Z7205 u30 30),Z2602,Z2602⟩,Z3789⟩,⟨⟨(R u68 Z592 68),(R (R Z5218 u91 91) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1712,(R Z6730 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2784 117),(R Z7410 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4175 u86 86) u120 120)⟩,⟨⟨(R u78 Z785 78),(R Z5429 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6902,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z7595 u30 30),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩,Z4472⟩⟩,⟨⟨⟨Z175,(R Z4958 u91 91),Z175,Z175⟩,⟨Z1158,(R Z5748 u120 120),Z1158,Z1158⟩,⟨(R Z2318 u47 47),Z7084,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3534⟩,⟨⟨(R u65 Z424 65),(R (R Z5097 u86 86) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u124 Z1435 124),Z6358,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2649,Z7236,Z2649,Z2649⟩,Z3837⟩,⟨⟨Z641,Z5257,Z641,Z641⟩,⟨Z1788,Z6767,Z1788,Z1788⟩,⟨(R u117 Z2845 117),Z7442,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4222⟩,⟨⟨Z892,(R Z5482 u91 91),Z892,Z892⟩,⟨(R Z2027 u104 104),Z6932,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7648 u30 30) u110 110),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4552,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z914,(R Z5497 u91 91),Z914,Z914⟩,⟨(R u40 Z2033 40),Z6938,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7665,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),Z4967,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),(R Z5812 u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2344 u110 110),(R Z7108 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3586⟩,⟨⟨Z436,(R Z5104 u86 86),Z436,Z436⟩,⟨Z1478,(R Z6398 u64 64),Z1478,Z1478⟩,⟨Z2665,(R Z7247 u64 64),Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u78 Z681 78),(R Z5281 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1813,Z6782,Z1813,Z1813⟩,⟨(R u40 Z2878 40),(R (R Z7449 u30 30) u110 110),(R u40 Z2878 40),(R u40 Z2878 40)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4696 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5541,Z970,Z970⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6975,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3337,(R Z7715 u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z269 78),(R Z5008 u120 120),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5962,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2446,Z7165,Z2446,Z2446⟩,Z3675⟩,⟨⟨Z515,(R (R Z5144 u86 86) u120 120),Z515,Z515⟩,⟨(R u32 (R u31 Z1558 31) 32),(R Z6538 u30 30),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨(R u53 Z2731 53),Z7299,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z3958 u120 120)⟩,⟨⟨(R u31 Z708 31),Z5331,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨(R u68 Z1853 68),Z6822,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2943 121),(R (R Z7485 u64 64) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4915 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5582 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2210 u47 47),(R Z7030 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3386,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3386,Z3386⟩⟩,⟨⟨Z330,(R Z5047 u120 120),Z330,Z330⟩,⟨Z1296,(R Z6098 u64 64),Z1296,Z1296⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7191,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3759⟩,⟨⟨(R u4 Z564 4),(R Z5192 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R Z6697 u64 64) u110 110),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R u117 Z2751 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4116⟩,⟨⟨Z746,Z5396,Z746,Z746⟩,⟨(R u117 Z1913 117),Z6885,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z3037 121),(R Z7560 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4400⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4938,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z5698 u120 120),Z1088,Z1088⟩,⟨Z2239,Z7069,Z2239,Z2239⟩,Z3446⟩,⟨⟨(R u68 Z377 68),(R Z5077 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1340 u122 122),(R Z6310 u30 30),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2610 u122 122),Z7216,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3803⟩,⟨⟨(R u78 Z626 78),Z5226,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u106 Z1740 106),Z6736,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2807 53),Z7423,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4188 u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R Z5450 u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z6910,Z1977,Z1977⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7628 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4626,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5504 u91 91) u120 120),Z935,Z935⟩,⟨(R u40 Z2042 40),(R Z6943 u47 47),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3243,(R Z7678 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z212 65),Z4973,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),(R Z5828 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u48 Z2350 48),(R Z7114 u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3615⟩,⟨⟨(R Z464 u42 42),(R Z5110 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1497 u95 95),Z6442,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2691 u60 60),(R Z7275 u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3876⟩,⟨⟨(R u78 Z689 78),(R Z5303 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1817,Z6788,Z1817,Z1817⟩,⟨(R u57 Z2917 57),(R Z7464 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4250⟩⟩,⟨⟨⟨Z35,(R Z4716 u120 120),Z35,Z35⟩,⟨(R u4 Z980 4),Z5558,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2126 121),(R Z6981 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,(R (R Z7731 u47 47) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z302,Z5024,Z302,Z302⟩,⟨(R u57 Z1239 57),(R Z6014 u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2450 u112 112),(R Z7172 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3719⟩,⟨⟨Z541,(R (R Z5161 u86 86) u120 120),Z541,Z541⟩,⟨(R u32 (R u31 Z1562 31) 32),(R Z6562 u30 30),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨(R u117 Z2737 117),(R Z7306 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4061 u91 91)⟩,⟨⟨Z716,(R Z5336 u120 120),Z716,Z716⟩,⟨(R u68 Z1864 68),(R Z6828 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2953 57),(R Z7502 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4920 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),Z5657,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2222,(R Z7036 u64 64),Z2222,Z2222⟩,⟨Z3415,(R (R Z7814 u64 64) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z339 4),(R Z5057 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u30 30),(R Z6130 u30 30),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2576,Z7197,Z2576,Z2576⟩,Z3776⟩,⟨⟨(R u68 Z580 68),(R Z5204 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z6710 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2755 53),Z7399,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4128 u86 86)⟩,⟨⟨(R Z754 u95 95),(R Z5419 u91 91),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u40 Z1935 40),Z6889,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u124 Z3086 124),Z7567,(R u124 Z3086 124),(R u124 Z3086 124)⟩,(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4948 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1100 u30 30),Z5726,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2249 48),Z7074,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R Z5087 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1358 31),Z6330,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2632,(R Z7226 u64 64),Z2632,Z2632⟩,Z3827⟩,⟨⟨(R u78 Z631 78),Z5233,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u106 Z1749 106),Z6748,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2817 53),(R Z7430 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u65 Z851 65),(R Z5459 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2018,(R Z6916 u64 64),Z2018,Z2018⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7639 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4636 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,Z5524,Z944,Z944⟩,⟨(R u40 Z2053 40),Z6948,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z3260 u95 95),(R (R Z7684 u64 64) u110 110),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u65 Z219 65),Z4978,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z5837,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2438,(R Z7118 u30 30),Z2438,Z2438⟩,Z3633⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5130 u86 86),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1533,Z6486,Z1533,Z1533⟩,⟨(R u124 Z2706 124),Z7285,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3880⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5316 u91 91),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u4 Z1827 4),Z6794,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2929 57),Z7472,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4268⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4904 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z5564,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2177 106),(R Z6991 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3359,(R (R Z7753 u30 30) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z310,Z5030,Z310,Z310⟩,⟨(R u57 Z1248 57),Z6034,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2467 48),Z7177,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3733⟩,⟨⟨(R u4 Z548 4),(R Z5170 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u31 Z1567 31),(R Z6626 u64 64),(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨(R u117 Z2741 117),(R Z7333 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z4080⟩,⟨⟨Z732,(R Z5359 u120 120),Z732,Z732⟩,⟨(R u53 Z1888 53),(R (R Z6847 u30 30) u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z3012 57),(R Z7512 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4925,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),(R Z5676 u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2226,Z7042,Z2226,Z2226⟩,⟨Z3422,(R Z7828 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z5062 u86 86),(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1319,(R Z6218 u110 110),Z1319,Z1319⟩,⟨Z2585,(R Z7201 u64 64),Z2585,Z2585⟩,Z3784⟩,⟨⟨(R u68 Z587 68),(R Z5213 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),Z6718,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2761 53),Z7404,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4166 u86 86)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5425 u91 91),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1949,Z6899,Z1949,Z1949⟩,⟨(R u124 Z3096 124),(R Z7578 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4954 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u31 Z1137 31),(R Z5743 u120 120),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z7080,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3527⟩,⟨⟨(R u65 Z418 65),(R (R Z5093 u86 86) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1405 32),(R Z6346 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2645,Z7233,Z2645,Z2645⟩,Z3832⟩,⟨⟨(R u78 Z635 78),Z5250,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1765,Z6753,Z1765,Z1765⟩,⟨(R u53 Z2822 53),(R Z7434 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4210⟩,⟨⟨Z882,(R Z5475 u91 91),Z882,Z882⟩,⟨(R Z2024 u104 104),Z6921,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3158,(R Z7644 u30 30),Z3158,Z3158⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4678 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,Z5534,Z966,Z966⟩,⟨(R u57 Z2102 57),(R Z6970 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7695 u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4998 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5859 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2442,(R (R Z7133 u30 30) u110 110),Z2442,Z2442⟩,Z3642⟩,⟨⟨Z493,(R Z5137 u86 86),Z493,Z493⟩,⟨(R u32 (R u31 Z1554 31) 32),Z6502,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨(R u53 Z2724 53),(R (R Z7291 u47 47) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3884⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5323 u91 91) u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u40 (R u4 Z1836 4) 40),Z6806,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4909 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z5576,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7015 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3376,(R (R Z7762 u30 30) u64 64),Z3376,Z3376⟩⟩,⟨⟨Z323,Z5035,Z323,Z323⟩,⟨(R u121 Z1279 121),Z6074,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2507,(R Z7187 u64 64),Z2507,Z2507⟩,Z3739⟩,⟨⟨(R u4 Z557 4),(R Z5182 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u31 Z1572 31),(R Z6674 u110 110),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u117 Z2745 117),(R Z7349 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4092⟩,⟨⟨Z738,Z5371,Z738,Z738⟩,⟨(R u117 Z1905 117),(R (R Z6880 u64 64) u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7528 u30 30) u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,Z4376⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4931,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),Z5686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2234,Z7057,Z2234,Z2234⟩,⟨Z3428,(R Z7844 u110 110),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z365 68),(R Z5071 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z6294,Z1331,Z1331⟩,⟨Z2605,(R Z7211 u110 110),Z2605,Z2605⟩,Z3791⟩,⟨⟨Z599,(R Z5220 u91 91),Z599,Z599⟩,⟨(R Z1734 u42 42),Z6732,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2785 117),Z7411,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R u78 Z786 78),(R Z5430 u91 91),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6903,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7616,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩,Z4478⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4960 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z5749 u120 120),Z1161,Z1161⟩,⟨(R Z2319 u47 47),(R Z7091 u110 110),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3563⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1436 124),(R Z6362 u30 30),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2659,(R Z7237 u64 64),Z2659,Z2659⟩,Z3841⟩,⟨⟨Z645,Z5259,Z645,Z645⟩,⟨Z1790,Z6768,Z1790,Z1790⟩,⟨(R u117 Z2846 117),(R Z7443 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4224⟩,⟨⟨Z899,(R (R Z5484 u91 91) u120 120),Z899,Z899⟩,⟨(R Z2028 u104 104),Z6933,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7649 u30 30) u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩,(R Z4538 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24468 ok24468)
