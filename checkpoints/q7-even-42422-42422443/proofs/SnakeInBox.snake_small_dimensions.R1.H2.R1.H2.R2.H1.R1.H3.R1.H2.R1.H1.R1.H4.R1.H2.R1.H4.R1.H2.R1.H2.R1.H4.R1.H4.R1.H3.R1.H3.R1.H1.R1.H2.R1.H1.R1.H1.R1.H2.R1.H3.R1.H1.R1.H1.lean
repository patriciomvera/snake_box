import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35597 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473751) (lf 747682204699901978) (lf 155653)) (node (lf 10625756950164884619280) (lf 1026922976333217820) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047028805) (lf 1026932871938015286) (lf 7047028805) (lf 7047028805)) (node (lf 13355938164704931299370) (lf 1044959920468590648) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1384601) (lf 3441023) (lf 990893084097576996) (lf 1384601)) (node (lf 8560118009301034123428) (lf 1134993975837900830) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609573945487) (lf 9298086866831360507980) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224480056518695862450) (lf 693631312589963276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 102263507337270) (lf 12348538936) (lf 11879456909)) (node (lf 29140480991253) (lf 12482723884) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 136354877866086) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9335178535360133824700) (lf 999887087736193038) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269787) (lf 1117018059967332359) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 123156980039726) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 15234940950) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 891794094777942036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3440993) (lf 1044919782925123610) (lf 1335431)) (node (lf 8338730055520019054755) (lf 138546787303452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 630859) (lf 1026943867054456886) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 1022435875957178438) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 123154362794012) (lf 6789194543922755797030) (lf 11476885643)) (node (lf 33538393350157) (lf 113260301500446) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 9372081008709192351820) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 990882087370522636) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 999907981544439868) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 138546787303468) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711884953) (lf 1022420478901846028) (lf 16711884953) (lf 16711884953)) (node (lf 3293443) (lf 103363622961166) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477275) (lf 17046683655) (lf 33537319477275) (lf 33537319477275)) (node (lf 12617908384) (lf 138546787041332) (lf 12617908384) (lf 12617908384)) (node (lf 1892455) (lf 1022418281220735008) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 84672461881366) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1613957) (lf 3309929) (lf 747685503234785312) (lf 1613957)) (node (lf 56628003266595) (lf 1144050653250650140) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 7600977394952135344186) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1859804) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 95666437472300) (lf 122056931262502) (lf 43433863667727)) (node (lf 97318524510375) (lf 95661135872044) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008921229322158224) (lf 9372081009808703979598) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543863466164312) (lf 122055186432012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 47830836371475) (lf 113258758062158) (lf 15570108478) (lf 47830836371475)) (node (lf 136351858360472) (lf 1026916379263402030) (lf 136351858360472) (lf 136351858360472)) (node (lf 140202833862815) (lf 1022435872199081998) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326221) (lf 5903651739295679725588) (lf 3326221) (lf 3326221))) (node (node (lf 34636831121431) (lf 112155286667292) (lf 34636831121431) (lf 34636831121431)) (node (lf 13490495683) (lf 1117004865827602484) (lf 13490495683) (lf 13490495683)) (node (lf 9076870067985174806694) (lf 124805576114212) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 999895884366217238) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3408249) (lf 7674737335355692335136) (lf 335897)) (node (lf 3288670245) (lf 783713202352799774) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1144016568389910586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 6789068428839538032652) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 11677319175) (lf 103365904662576) (lf 1187857)) (node (lf 11879702697) (lf 136347495333932) (lf 11879702697) (lf 11879702697)) (node (lf 16443449541) (lf 8486529217773582450784) (lf 16443449541) (lf 16443449541)) (node (lf 1121530463204868280) (lf 5682272792713718054926) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3825410069) (lf 1106006) (lf 122060556337232) (lf 3825410069)) (node (lf 1548349) (lf 837765193974366254) (lf 1548349) (lf 1548349)) (node (lf 123710025179345) (lf 1022435872601735188) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 738671706910261268) (lf 3293463) (lf 3293463))) (node (node (lf 122606218076303) (lf 112155286732828) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768226848774) (lf 16912449588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1117020816129425608) (lf 15235072038) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342663) (lf 14765178902) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 828746997992718362) (lf 155659)) (node (lf 123705863954577) (lf 13690830876) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512069) (lf 113255469662262) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 1130522266342981692) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 86870478536732) (lf 103365099356196) (lf 1138699)) (node (lf 3154468899) (lf 8264979101420431556638) (lf 3154468899) (lf 3154468899)) (node (lf 122609439694991) (lf 1144026463994560588) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 6051252709085342334988) (lf 8121131061) (lf 8121131061))) (node (node (lf 14027202705) (lf 442373) (lf 118759604551736) (lf 14027202705)) (node (lf 33538661720085) (lf 13690830892) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769431) (lf 139654620758136) (lf 66526963769431) (lf 66526963769431)) (node (lf 210015244697662) (lf 90169483231246) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 3959676955) (lf 1117019159478976517) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672815) (lf 126455514972206) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731139018789) (lf 1022420479841370138) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 122055723302932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3391845) (lf 108861986488346) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 15033171996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 15301640246) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 1022435876628267088) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957921293) (lf 1105948) (lf 96768163708966) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 1144001175227121694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396644407632502259728) (lf 123159127523406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800663) (lf 7674638245168773726220) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 14765490236) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 15301640236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 23220338762) (lf 1022431474018287628) (lf 23220338762) (lf 23220338762)) (node (lf 3383707) (lf 9529966606) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 86865042718748) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 102260353220660) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1022425977802244128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 6936714444521079078934) (lf 3408183) (lf 3408183)))) (node (node (node (lf 581639) (lf 3506539) (lf 96767761055776) (lf 581639)) (node (lf 88859811120682653817520134) (lf 86865042833438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323589) (lf 112162668904506) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 2056414) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590043142) (lf 3624239109) (lf 114360350015526) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 95663283355692) (lf 131403519221903) (lf 131403519221903)) (node (lf 680003) (lf 1144037459110920278) (lf 680003) (lf 680003)) (node (lf 136905775456473) (lf 999913475881435148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 84023517546404981246148614) (lf 13825515598) (lf 118760409858116) (lf 84023517546404981246148614)) (node (lf 11584834534455804051498) (lf 837765192095285294) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 139653010940062) (lf 16845488142) (lf 139653010940062) (lf 139653010940062)) (node (lf 3260687) (lf 990876590349172756) (lf 3260687) (lf 3260687))) (node (node (lf 34636696870927) (lf 360476) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758963909) (lf 1117005965339246644) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 1022435873675477028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3350935) (lf 101165136543766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 3187075) (lf 7969930276531855818784) (lf 1106053)) (node (lf 7046832169) (lf 9371729702649489375262) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 125356808634426) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 990873291277369356) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 113258623778868) (lf 999907980739133488) (lf 5435957263)) (node (lf 3691421747) (lf 112155286749228) (lf 3691421747) (lf 3691421747)) (node (lf 16443482261) (lf 9371981940512506298464) (lf 16443482261) (lf 16443482261)) (node (lf 2072701) (lf 82472901722126) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 1026943867054456837) (lf 122060556402776) (lf 5973155865)) (node (lf 33539064438813) (lf 9297996778346138517550) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 1022401787874983958) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 747678906165018644) (lf 3375389) (lf 3375389))) (node (node (lf 999887088878043278) (lf 102258474139676) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 927851487757353094) (lf 1144052852273938484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1117020816129196200) (lf 1022425978875985968) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490125) (lf 6789122479731647971354) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3391835) (lf 999902481704517658) (lf 548883)) (node (lf 1008894837821472912) (lf 1035941170838618140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027399365) (lf 1144027563506122806) (lf 14027399365) (lf 14027399365)) (node (lf 1958091) (lf 124808529051710) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 9060122652) (lf 108862657576996) (lf 1812062219)) (node (lf 12550791339) (lf 9371783745845017919518) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125297862) (lf 125358016593996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 720652910354235404) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 918836583665713157) (lf 14899675192) (lf 1812111379)) (node (lf 93091568025198314593222676) (lf 1035941170838618156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792317210438467608) (lf 1022398488668962828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1148555360443678942) (lf 6936768483318561112078) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 837756402512576650) (lf 16643981319) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732696719070832541726) (lf 9372080992216517935150) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 130307766132901) (lf 1022431474957811738) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 118757188632596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539301) (lf 14765211674) (lf 1089541)) (node (lf 92370051022980) (lf 15301640220) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893197963) (lf 15435874358) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1044959922079203408) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 86870344499230) (lf 7674674288259443916838) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 126454441230366) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573321) (lf 9371972923417646891086) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 101164465455116) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 1008918475643289676) (lf 13288128574) (lf 10182728842672787832836)) (node (lf 66524279136297) (lf 16912449580) (lf 66524279136297) (lf 66524279136297)) (node (lf 190221015138330) (lf 15234859020) (lf 190221015138330) (lf 190221015138330)) (node (lf 3260681) (lf 114358739402766) (lf 3260681) (lf 3260681))) (node (node (lf 10478020867438799962132) (lf 10603446300) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161584323) (lf 1135009369000722484) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 124809469231136) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522871) (lf 6789149499130388987926) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3359091) (lf 101165807632416) (lf 1630343)) (node (lf 1035920284480454790) (lf 10603560990) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 9150512904345811009594) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 6051171644292049518604) (lf 958563) (lf 958563))) (node (node (lf 113810124972175) (lf 112159112134700) (lf 14899527718) (lf 113810124972175)) (node (lf 8781442908838841073806) (lf 1144009971319816236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836819) (lf 1135033558256894038) (lf 14832836819) (lf 14832836819)) (node (lf 136905641238713) (lf 14765096972) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86871620378758) (lf 1135020364117164039) (lf 114362497499206) (lf 86871620378758)) (node (lf 11584834533905444192282) (lf 1008901980485500974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 1022407285298987028) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 6789122476433113088020) (lf 3227925) (lf 3227925))) (node (node (lf 10551816850382935736334) (lf 95661001654300) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8412634141899923931268) (lf 138546787303476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 1022418281623388198) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227973) (lf 122055857520662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646727) (lf 3416479) (lf 14765260832) (lf 1646727)) (node (lf 12416524455) (lf 10603626526) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 136351925076026) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023651) (lf 6936651388628737638412) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 126452763508788) (lf 118759067680816) (lf 3288604689)) (node (lf 3691405347) (lf 126450682740780) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269854691476) (lf 9372081019704308629600) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 208915598770236) (lf 693632412101591054) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14563877015) (lf 15033171975) (lf 127558248792168) (lf 14563877015)) (node (lf 68723570810925) (lf 112161863598126) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714764448) (lf 1130494776001740822) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 96766955749396) (lf 3522845) (lf 3522845))) (node (node (lf 18144022470681) (lf 123151745204252) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035941177349128326) (lf 1008908577555300406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893003) (lf 15235153968) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 7305631313796454940698) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 936833390257618970) (lf 1335429)) (node (lf 11476967587) (lf 123151745466396) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 704566) (lf 15638077641) (lf 15638077641)) (node (lf 2056395) (lf 1859646) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 112159246352412) (lf 122060555976740) (lf 13624254603)) (node (lf 837765199679471754) (lf 112160789856286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 136353133035596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072821) (lf 6789140486433576091660) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 102263507566650) (lf 122058407657532) (lf 10403094675)) (node (lf 31339772698647) (lf 1144027563506122796) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 1022407284762116108) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 828740400922951694) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102264984453258) (lf 16912449543) (lf 102264984453258) (lf 102264984453258)) (node (lf 12416589985) (lf 5771804724) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 15234973722) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522863) (lf 127553281785876) (lf 3522863) (lf 3522863)))) (node (node (node (lf 565253) (lf 3457383) (lf 990882088712699936) (lf 565253)) (node (lf 125355601207428) (lf 16643981340) (lf 125355601207428) (lf 125355601207428)) (node (lf 12249124497688531386380) (lf 16912449590) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927759) (lf 1044959922616074328) (lf 7449927759) (lf 7449927759))) (node (node (lf 112159649513604) (lf 10603446277) (lf 846767993571999782) (lf 112159649513604)) (node (lf 34637770711055) (lf 9298275992726942973982) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322191048) (lf 138552290541646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139654621749478) (lf 103363488743436) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1237015) (lf 13690830853) (lf 14496235582) (lf 1237015)) (node (lf 11511308765289750265880) (lf 95661135921198) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16980353229) (lf 1022405085873045518) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 127552879132686) (lf 3195149) (lf 3195149))) (node (node (lf 18144022454295) (lf 95660598984732) (lf 18144022454295) (lf 18144022454295)) (node (lf 1613893) (lf 1008918473160097844) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 1022408385884373028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359035) (lf 990883187553255446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 139269) (lf 3506547) (lf 120957016981536) (lf 139269)) (node (lf 2751782949) (lf 783713200071098398) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1026922976333447226) (lf 130306960629901) (lf 130306960629901)) (node (lf 974931) (lf 7674485122781442850828) (lf 974931) (lf 974931))) (node (node (lf 7600770206283894702214) (lf 95666571755566) (lf 101166881374256) (lf 7600770206283894702214)) (node (lf 1450033) (lf 113254932578348) (lf 1450033) (lf 1450033)) (node (lf 14832787605) (lf 17046683734) (lf 14832787605) (lf 14832787605)) (node (lf 1121531563521933496) (lf 6789068429939049660430) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214797335) (lf 126452897726550) (lf 14899789894) (lf 2214797335)) (node (lf 1126003273486450842) (lf 1135002771930923054) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 193520556703776) (lf 1022420479438716948) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162391) (lf 7305631310497920057364) (lf 3162391) (lf 3162391))) (node (node (lf 88521357582479) (lf 11677319196) (lf 88521357582479) (lf 88521357582479)) (node (lf 56630687948871) (lf 1144039658134208564) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 1022425978204897318) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211591) (lf 999913476552523798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1646725) (lf 3539325) (lf 91270471270436) (lf 1646725)) (node (lf 15637749925) (lf 918821190502891550) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 9372080998813587701818) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056403) (lf 5903651734897633214476) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 1105972) (lf 846777889176649784) (lf 10805715087)) (node (lf 102266595197074) (lf 918836583665713196) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106587159) (lf 136354743648356) (lf 48934106587159) (lf 48934106587159)) (node (lf 1139548161054703836) (lf 84671925010446) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416458905) (lf 15301910628) (lf 12416458905) (lf 12416458905)) (node (lf 16912982202) (lf 11677646894) (lf 16912982202) (lf 16912982202)) (node (lf 827491) (lf 1022435872735952918) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 846758097967349780) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777233) (lf 139646432886812) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286983) (lf 1144016568389681206) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 124806918291512) (lf 909355) (lf 909355)) (node (lf 3260753) (lf 738675005445144602) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 91269800181786) (lf 548869)) (node (lf 10625756950164750401552) (lf 12482723868) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973352521) (lf 13690830902) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 15235219512) (lf 1958125) (lf 1958125))) (node (node (lf 1646745) (lf 3473791) (lf 101166076067876) (lf 1646745)) (node (lf 1400875) (lf 1144001175226859550) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 9371873843126332932172) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 7674539165976971395084) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 8926183478) (lf 108863999754296) (lf 14026940557)) (node (lf 33538930286629) (lf 1135009369000722476) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713690646) (lf 138553901154406) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2089087) (lf 87970459942926) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 15435874309) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705583) (lf 9371954891426951331886) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 16845553686) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 936830091722735636) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3490145) (lf 10335272986) (lf 1204363)) (node (lf 1351717) (lf 139646433148956) (lf 1351717) (lf 1351717)) (node (lf 647243) (lf 1035951066443415606) (lf 647243) (lf 647243)) (node (lf 8389501029) (lf 124809469542470) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624369291) (lf 125353251864604) (lf 6936768496512700645414) (lf 13624369291)) (node (lf 33538124849165) (lf 10603905054) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396644407632502292552) (lf 13825130574) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8121147479) (lf 90169349013516) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 12482723845) (lf 108864268189756) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 139646433148972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930377) (lf 1130506869958737932) (lf 136904298930377) (lf 136904298930377)) (node (lf 3416479) (lf 972855590743687182) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 1135043454465704056) (lf 15944730714125) (lf 15944730714125)) (node (lf 12349472928) (lf 139646432886836) (lf 12349472928) (lf 12349472928)) (node (lf 57731273252903) (lf 1022420480244023328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 720658407912374294) (lf 3473717) (lf 3473717)))) (node (node (node (lf 122887) (lf 3359083) (lf 999890387479085088) (lf 122887)) (node (lf 56628540203047) (lf 1144052852273938460) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 918836584336949306) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 2056412) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 95666571690028) (lf 11140579366) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 837765192095219756) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229187940496) (lf 1035951066443415638) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496543863466164280) (lf 9395748876) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 47832447049751) (lf 1008919575154917454) (lf 7969930296323065118788) (lf 47832447049751)) (node (lf 1531963) (lf 11677368366) (lf 1531963) (lf 1531963)) (node (lf 140202699514015) (lf 124809334865934) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162383) (lf 6789095454835348815892) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121423) (lf 113254932512796) (lf 34636831121423) (lf 34636831121423)) (node (lf 13758931139) (lf 1144026463994478644) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 1022424878559035428) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 96767089967126) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598041) (lf 3424633) (lf 7969885240535582031904) (lf 598041)) (node (lf 3825541157) (lf 95668115193886) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 8412724206189379584058) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13651122103079349665842) (lf 6936642381429482881036) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1140973581) (lf 102263507337268) (lf 122057602351152) (lf 1140973581)) (node (lf 11879702673) (lf 138546787024940) (lf 11879702673) (lf 11879702673)) (node (lf 14564237461) (lf 125359358771296) (lf 14564237461) (lf 14564237461)) (node (lf 2072827) (lf 5903633721598635327502) (lf 2072827) (lf 2072827))) (node (node (lf 5972893717) (lf 136348368306262) (lf 14765654096) (lf 5972893717)) (node (lf 33539064504365) (lf 8264979110216524578862) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025179297) (lf 124809469132820) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326231) (lf 7231862348601457147924) (lf 3326231) (lf 3326231))) (node (node (lf 122606218043535) (lf 113254932578332) (lf 122606218043535) (lf 122606218043535)) (node (lf 127007083520195) (lf 17046683700) (lf 127007083520195) (lf 127007083520195)) (node (lf 1117020816129425576) (lf 16845684774) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375437) (lf 14899396630) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 999900282681229338) (lf 286731)) (node (lf 15100813471) (lf 1144026463994478620) (lf 15100813471) (lf 15100813471)) (node (lf 14027399367) (lf 1008919572671742006) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 15235252284) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 2953019397) (lf 122056797044772) (lf 1006739467)) (node (lf 3959808043) (lf 8412553054010376405022) (lf 3959808043) (lf 3959808043)) (node (lf 131406606491847) (lf 8412724216084984234060) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 6493974566855176880140) (lf 8389566565) (lf 8389566565))) (node (node (lf 7674638256168252850316) (lf 1089590) (lf 122060556140600) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 1117004865827602476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882073) (lf 139654889193596) (lf 66526426882073) (lf 66526426882073)) (node (lf 210015244632126) (lf 747675607630135310) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 85231410240267290920763402) (lf 1117019159478976519) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 136351119769646) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280644) (lf 1130506870898262042) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309863) (lf 9932619796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3424613) (lf 114359544709146) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1117015860944044060) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1117018059967332406) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 124809335406672) (lf 8389500973) (lf 8389500973))) (node (node (lf 42334217805837) (lf 136348368306204) (lf 6936804525309719674918) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 123155906297886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396644407632368042000) (lf 9371954909019137376334) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800631) (lf 96766418878476) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 14899707964) (lf 1220629)) (node (lf 1515577) (lf 15435874348) (lf 1515577) (lf 1515577)) (node (lf 23220338714) (lf 1022435872064864268) (lf 23220338714) (lf 23220338714)) (node (lf 3178761) (lf 107761669537806) (lf 3178761) (lf 3178761))) (node (node (lf 33537319477269) (lf 837756396002066460) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033746499) (lf 1008908577555300404) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 1022431475360464928) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 999889287296352278) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1171591) (lf 3539307) (lf 828750296527601696) (lf 1171591)) (node (lf 127005338427555) (lf 837756396002181150) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 9298077849736501100602) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 15571116136) (lf 17114718383) (lf 17114718383))) (node (node (lf 81605370723245044522893318) (lf 8925921324) (lf 118758396592166) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 1008901980485435436) (lf 131403384938639) (lf 131403384938639)) (node (lf 679955) (lf 15301640278) (lf 679955) (lf 679955)) (node (lf 136905775456441) (lf 114358605185036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517546408279848181766) (lf 1117005966212005966) (lf 122060556238916) (lf 84023517546408279848181766)) (node (lf 11584834534455804051482) (lf 918829986595913774) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1144037465621381278) (lf 1022399588717477908) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326223) (lf 999883789603913748) (lf 3326223) (lf 3326223))) (node (node (lf 34636696838159) (lf 136347495268380) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840344261) (lf 1135020364117164084) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 1044959919126413348) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 846759197478977558) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3219847) (lf 114359947362336) (lf 1187975)) (node (lf 7046897705) (lf 86865042898974) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 9298185936127558189114) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007251) (lf 81373255860236) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 8926183476) (lf 108863462883376) (lf 2214731789)) (node (lf 3959857203) (lf 113254932594732) (lf 3959857203) (lf 3959857203)) (node (lf 16443285653) (lf 136354475212896) (lf 16443285653) (lf 16443285653)) (node (lf 208915598835820) (lf 5903651735997144842254) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10268893333) (lf 1026943869269082208) (lf 14765719640) (lf 10268893333)) (node (lf 68723570860077) (lf 9371783754641110941742) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 1022405086409916438) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440925) (lf 91269397528596) (lf 3440925) (lf 3440925))) (node (node (lf 999887088878010510) (lf 112155286749212) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8486430125394151096454) (lf 918836583665713206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020815994978472) (lf 1022431476434206768) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408207) (lf 6936696432321592819738) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 103364428267546) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 13825064988) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 123151745466422) (lf 14564270277) (lf 14564270277)) (node (lf 1958059) (lf 124809065988158) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 102263507337244) (lf 999913477492047908) (lf 9597722763)) (node (lf 11745452171) (lf 918821191174160414) (lf 11745452171) (lf 11745452171)) (node (lf 8191291231262545068174) (lf 9371972922318135263308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 7231844329804901122060) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812127763) (lf 918836587491065914) (lf 127555697705016) (lf 1812127763)) (node (lf 31339772796951) (lf 13825065004) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900403601495359512) (lf 1022399588180606988) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204511772910) (lf 7305703364793423233038) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 86871821664394) (lf 16644104312) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685090993) (lf 102258474139700) (lf 12685090993) (lf 12685090993)) (node (lf 134705812644005) (lf 1022435873004388378) (lf 134705812644005) (lf 134705812644005)) (node (lf 3506477) (lf 122060555845652) (lf 3506477) (lf 3506477)))) (node (node (node (lf 106501) (lf 3359079) (lf 14899429402) (lf 106501)) (node (lf 1026913085091496068) (lf 1144039658134208540) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 1117019159478976566) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 15235416144) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 86870478733342) (lf 990893084231794726) (lf 112709673787531)) (node (lf 34637904994343) (lf 136350046027806) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 126457662455886) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114800375) (lf 846753699920838668) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836929063844724740) (lf 1008918475777507404) (lf 122059749982270) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 17046683692) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305037) (lf 1022398488803180558) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 118756785979406) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962124) (lf 1116979577059786780) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 1144016568389681204) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1044959918857977888) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211577) (lf 6936723451720333836310) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204807) (lf 3391859) (lf 846764695037116448) (lf 204807)) (node (lf 1035923583082487942) (lf 1116979577059901470) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629957) (lf 9298086856935755857978) (lf 130306960629957) (lf 130306960629957)) (node (lf 958547) (lf 6493893502061884063756) (lf 958547) (lf 958547))) (node (node (lf 113811198713999) (lf 123154228576300) (lf 127554489745446) (lf 113811198713999)) (node (lf 1071953480082866318) (lf 3624304684) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352197) (lf 1144040757645852758) (lf 14564352197) (lf 14564352197)) (node (lf 136905641107641) (lf 14899314700) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 86871553228934) (lf 123154228576342) (lf 118760544075846) (lf 86871553228934)) (node (lf 103916399648923) (lf 1026916379263418414) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287299617) (lf 1022408384810631188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 6936696429023057936404) (lf 3277077) (lf 3277077))) (node (node (lf 88521357615255) (lf 95661135872028) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630279) (lf 15033172020) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 1130506871703568422) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260741) (lf 1044917583901868054) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 3441021) (lf 14899478560) (lf 1187973)) (node (lf 15637749927) (lf 1134993975837884446) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 138550948364346) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023635) (lf 675616914080448524) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 425989) (lf 14765391920) (lf 5436088337)) (node (lf 3691405331) (lf 442412) (lf 3691405331) (lf 3691405331)) (node (lf 1098997070428668052) (lf 126459138850916) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1711436585663037500) (lf 7305604285601620901902) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805780629) (lf 1135030260326170720) (lf 1818844) (lf 10805780629)) (node (lf 68723570810909) (lf 9371864819434403758126) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714698912) (lf 1022413882503069718) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359007) (lf 828743699457835028) (lf 3359007) (lf 3359007))) (node (node (lf 18144022470673) (lf 126450682740764) (lf 18144022470673) (lf 18144022470673)) (node (lf 1646665) (lf 1026922976333217846) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 16845766704) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 7969714100451206758426) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 972862187813453850) (lf 1597573)) (node (lf 12013838499) (lf 126450683002908) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 136347495612470) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 1022425980218163268) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 113258757996572) (lf 1044956070835716132) (lf 10403045515)) (node (lf 33538124898341) (lf 9298077834343338311710) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 138552156323916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007269) (lf 6936714439023520940044) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 1008908580038639674) (lf 1044938474622795836) (lf 12013707411)) (node (lf 65424767508503) (lf 123151745466412) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711950553) (lf 1022408384273760268) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7305739393590442262542) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 16912539772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103366442483872) (lf 123151745204276) (lf 103366442483872) (lf 103366442483872)) (node (lf 8707908163813707907236) (lf 1022407286104293408) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178801) (lf 5903651740395191353366) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3506535) (lf 999889287967440928) (lf 1155205)) (node (lf 1368103) (lf 16912449564) (lf 1368103) (lf 1368103)) (node (lf 12249124496039062568972) (lf 17046683702) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 15235481688) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159850864772) (lf 10604290078) (lf 990895283255083046) (lf 112159850864772)) (node (lf 91277957943850287122169894) (lf 9372062969021915398174) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 139651802185806) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 891789696731430924) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 13691297868) (lf 14899970110) (lf 30238650343447)) (node (lf 11511308765289616048152) (lf 837765192095268910) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295948) (lf 1022413881966198798) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244301) (lf 5903633724897170210836) (lf 3244301) (lf 3244301))) (node (node (lf 18144022454287) (lf 3490021404) (lf 18144022454287) (lf 18144022454287)) (node (lf 11953832472922519257092) (lf 1026932871938015284) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 1022413883442593828) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 8560036930209727168534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 204817) (lf 3539315) (lf 122056528609312) (lf 204817)) (node (lf 3288670247) (lf 783713200205316126) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 12482953274) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899))) (node (node (lf 7600842263877932630150) (lf 837765197128482862) (lf 846773491130138672) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 5771788332) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832836805) (lf 1135043453861691478) (lf 14832836805) (lf 14832836805)) (node (lf 1121531563521802424) (lf 7305577264003856629774) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825410071) (lf 704517) (lf 127556637229126) (lf 3825410071)) (node (lf 1126003273486385306) (lf 1144009971319881774) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025212121) (lf 124804502372372) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211543) (lf 7674566191972782178324) (lf 3211543) (lf 3211543))) (node (node (lf 122606352326807) (lf 1144009971319816220) (lf 122606352326807) (lf 122606352326807)) (node (lf 98530627489893313900199942) (lf 15435874356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 1022431475763118118) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227975) (lf 114359276273686) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253521) (lf 3359103) (lf 7674638258362913259556) (lf 1253521)) (node (lf 12416589993) (lf 86867190399006) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967751) (lf 927853679196356684) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 6051225687487578062860) (lf 1859795) (lf 1859795))) (node (node (lf 11879456911) (lf 136347495333895) (lf 7969840217733447778360) (lf 11879456911)) (node (lf 33538930286643) (lf 927843783054671916) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 138553766936676) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548161054703804) (lf 6125039686479826386958) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14563942553) (lf 15301927012) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 1135002771931185198) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 124809334931478) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 7969840197942238478356) (lf 3211553) (lf 3211553))) (node (node (lf 10625473221738958618640) (lf 918836583665713180) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047028807) (lf 927853678659469366) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 1022425979412856888) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 999889287564787738) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155655) (lf 3178841) (lf 792718200973688858) (lf 155655)) (node (lf 10805829785) (lf 1135009369000722460) (lf 10805829785) (lf 10805829785)) (node (lf 7047094345) (lf 1135019264605519926) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 16845832248) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 3506559) (lf 846766894060372004) (lf 1646761)) (node (lf 3154485291) (lf 7527109338470707314718) (lf 3154485291) (lf 3154485291)) (node (lf 122609439695047) (lf 13690912844) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599349) (lf 990876589812301836) (lf 8389599349) (lf 8389599349))) (node (node (lf 11879587985) (lf 123154228576310) (lf 999913478834225208) (lf 11879587985)) (node (lf 33538930286613) (lf 1144016568389681196) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419007622332438) (lf 139653412798566) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 210015244697710) (lf 6936714440123032567822) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 2080612379) (lf 15436128358) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 125356003328046) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1022405086678351898) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 972858889278570516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3514795) (lf 107762474844186) (lf 1335435)) (node (lf 29140078338083) (lf 1026943867054456860) (lf 29140078338083) (lf 29140078338083)) (node (lf 614467) (lf 15033172022) (lf 614467) (lf 614467)) (node (lf 7315693645) (lf 1044959921408114758) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 229381) (lf 999895885439959078) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1116979577060245534) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 101553310987325458780586000) (lf 1135020364117229646) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 12483338298) (lf 114361826410556) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 15033172012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136904298930329) (lf 124803965501452) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 120955809021966) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 86864371630108) (lf 33537051025429) (lf 33537051025429)) (node (lf 103366442483872) (lf 918836583665713204) (lf 103366442483872) (lf 103366442483872)) (node (lf 61029808136231) (lf 1130506871300915232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506485) (lf 999887088273063958) (lf 3506485) (lf 3506485)))) (node (node (node (lf 188423) (lf 3391851) (lf 91270202834976) (lf 188423)) (node (lf 88858040197222780681601030) (lf 783713199668428830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 8265060181606887161914) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 127558584352872) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370651179753903570950) (lf 3490021381) (lf 108862791794726) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 918829986595848236) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 15033172054) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 107761535320076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84022336846697872777953286) (lf 1026933973664432206) (lf 8560226106682844512324) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 1135002771930906670) (lf 34638710399003) (lf 34638710399003)) (node (lf 139653010940110) (lf 1044959917650018318) (lf 139653010940110) (lf 139653010940110)) (node (lf 3211535) (lf 6936669407425293664276) (lf 3211535) (lf 3211535))) (node (node (lf 17044242358287) (lf 5771722780) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840311491) (lf 113255469662260) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022425978070679588) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277119) (lf 6936804516513626652694) (lf 3277119) (lf 3277119)))) (node (node (node (lf 598057) (lf 3449251) (lf 999907979665391648) (lf 598057)) (node (lf 7046766629) (lf 9150368773764572102686) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 123157785346106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 666609714825691148) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 112155286732805) (lf 11811668016) (lf 2214731791)) (node (lf 97318457376912) (lf 139646432870444) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443449493) (lf 9371972933313251541088) (lf 16443449493) (lf 16443449493)) (node (lf 2089211) (lf 675618013592076302) (lf 2089211) (lf 2089211))) (node (node (lf 3825475609) (lf 136348502523990) (lf 14899871824) (lf 3825475609)) (node (lf 33539064504349) (lf 8412553062806469427246) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025113761) (lf 1044959918052671508) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 90169885884436) (lf 3162395) (lf 3162395))) (node (node (lf 720663361889681550) (lf 426012) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127007486189767) (lf 1135043453861691444) (lf 127007486189767) (lf 127007486189767)) (node (lf 1049465172316979368) (lf 1022418282294476848) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391821) (lf 127553416003606) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 101165404979226) (lf 548875)) (node (lf 15100813465) (lf 113255469662236) (lf 15100813465) (lf 15100813465)) (node (lf 14564270279) (lf 13825065014) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 16845865020) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 95666571690012) (lf 1044925280483262500) (lf 1812045835)) (node (lf 3154468875) (lf 102265185058846) (lf 3154468875) (lf 3154468875)) (node (lf 122609439662223) (lf 123158993305676) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566517) (lf 6789122472035066576908) (lf 8389566517) (lf 8389566517))) (node (node (lf 1204243) (lf 442375) (lf 1044956072177893432) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1144026463994478636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769417) (lf 9372081032898448162936) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640382) (lf 999890386271125518) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102815008776339) (lf 16643981317) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216607263) (lf 138550143057966) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 137999044558874) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 107762072190996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3457381) (lf 118757591285786) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1144037459110920220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758980235) (lf 1135032458745249846) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 122059750137936) (lf 7315497005) (lf 7315497005))) (node (node (lf 80999653353768227677749252) (lf 136347495137287) (lf 828753595062485030) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 8486529181489698734110) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085573325) (lf 125358150811726) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 828739301411323916) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 927853682350473292) (lf 127555966140476) (lf 29139004465171)) (node (lf 31339772813353) (lf 1144040757645852716) (lf 31339772813353) (lf 31339772813353)) (node (lf 23220273178) (lf 124809469067276) (lf 23220273178) (lf 23220273178)) (node (lf 3211529) (lf 999907978457432078) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477261) (lf 86867190202396) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 1026922976333217844) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 1022435873407041568) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 90170020102166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7969822190140798730272) (lf 1237127)) (node (lf 783718705347707014) (lf 918821190502809630) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960662733) (lf 9371864826031473524794) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040714415) (lf 16846225512) (lf 16040714415) (lf 16040714415))) (node (node (lf 96216999387275) (lf 102258474057733) (lf 122060555993126) (lf 96216999387275)) (node (lf 792729753094504590) (lf 1035923578652311596) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728707) (lf 1144039658134208598) (lf 1728707) (lf 1728707)) (node (lf 136905775325369) (lf 118756651761676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 711652314142883974) (lf 1135020364117164037) (lf 14765555780) (lf 711652314142883974)) (node (lf 11584834534455803985946) (lf 927837185984872494) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1144037465621381278) (lf 1022401787740766228) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178773) (lf 84672327663636) (lf 3178773) (lf 3178773))) (node (node (lf 10551681742394114621454) (lf 138546786959388) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 15369576645) (lf 1144027563506122804) (lf 15369576645) (lf 15369576645)) (node (lf 66527500738633) (lf 15235055652) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 103364159832086) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253511) (lf 3375485) (lf 118757993938976) (lf 1253511)) (node (lf 11342766245) (lf 837756396002246686) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 9371972912422530613306) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2007219) (lf 5903633720499123699724) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 123154362794036) (lf 999913478297354288) (lf 3288473613)) (node (lf 3557187603) (lf 5771804716) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269854691524) (lf 138553498501216) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1711436585663037500) (lf 6051225688587089690638) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805780631) (lf 15033171973) (lf 14899937368) (lf 10805780631)) (node (lf 68723570860061) (lf 8265060175009817395246) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 1022407285433204758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473693) (lf 792714902438805524) (lf 3473693) (lf 3473693))) (node (node (lf 999886538786652302) (lf 113254932594716) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035937878814244998) (lf 927843783054671926) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909421) (lf 124809335144496) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 720660606935629850) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 882790193923866650) (lf 1138821)) (node (lf 2617548835) (lf 1135020364117164060) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 125351037157430) (lf 15638012101) (lf 15638012101)) (node (lf 1859787) (lf 16846127166) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 112155286536197) (lf 114360215797796) (lf 10403029131)) (node (lf 12550758563) (lf 8412634118803669221406) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 126457528238156) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2040053) (lf 7674566187574735667212) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 927843786745823290) (lf 882808885621538876) (lf 3422740499)) (node (lf 34638441930791) (lf 1117005965339246636) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 1022401787203895308) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140204511772894) (lf 999895883829346318) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 102265185853586) (lf 16912449541) (lf 102265185853586) (lf 102265185853586)) (node (lf 12685090977) (lf 112155286749236) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 124809469181978) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 14765162516) (lf 3522861) (lf 3522861)))) (node (node (node (lf 172037) (lf 3408231) (lf 127553684439066) (lf 172037)) (node (lf 1026913085091496068) (lf 15435874332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 1144040757645852726) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 124809335472216) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 837756401035460638) (lf 8560118003799113007142) (lf 79174300680324)) (node (lf 26941189316623) (lf 138549069316126) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 9371981930616901648462) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130791) (lf 990895281510252556) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331460) (lf 1026932871938015237) (lf 13959299134) (lf 10182836931263069331460)) (node (lf 66524279119913) (lf 1144050653250650156) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 1022399588314824718) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 14765113358) (lf 3326217) (lf 3326217))) (node (node (lf 10478020865789331144716) (lf 1134993975837704220) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161600707) (lf 927853678659469364) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 10738229280) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277113) (lf 747680005676646422) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335879) (lf 3424627) (lf 103364830920736) (lf 335879)) (node (lf 1035923583015338118) (lf 1134993975837818910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 9371873833230728282170) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 6789041407241773760524) (lf 958515) (lf 958515))) (node (node (lf 113811198828687) (lf 125353251864620) (lf 7674674293757002055728) (lf 113811198828687)) (node (lf 1071953480082833550) (lf 102258474123308) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14564352149) (lf 16643981398) (lf 14564352149) (lf 14564352149)) (node (lf 136904835801273) (lf 127552744914956) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1253401) (lf 125353251864662) (lf 122060556255302) (lf 1253401)) (node (lf 103916399583387) (lf 1035923578652377134) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556769360) (lf 1022413882368851988) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293461) (lf 720657308400746516) (lf 3293461) (lf 3293461))) (node (node (lf 88521357615247) (lf 927837185984806940) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687899719) (lf 1144037459110920244) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757233557544) (lf 124805710331942) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3342661) (lf 10066837526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253509) (lf 3473789) (lf 127554087092256) (lf 1253509)) (node (lf 11879653541) (lf 1144001175226843166) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945547) (lf 139650460008506) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023603) (lf 999881590043754508) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1089588) (lf 14899609648) (lf 5436219409)) (node (lf 12550824099) (lf 138546787041324) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269451923604) (lf 9298194966416557129828) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664395965) (lf 7969687072256372719630) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416393365) (lf 1144037459715145824) (lf 15571058792) (lf 12416393365)) (node (lf 68723570745373) (lf 113261375242286) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976446263456) (lf 1022418280549646358) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490079) (lf 7969822183543728963604) (lf 3490079) (lf 3490079))) (node (node (lf 53328528793629) (lf 442396) (lf 53328528793629) (lf 53328528793629)) (node (lf 4899528773) (lf 12482723894) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022420481854636088) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 999887088541499418) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 120956614328346) (lf 1138823)) (node (lf 11476983971) (lf 704540) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 138546787303478) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 15235317828) (lf 1663147) (lf 1663147))) (node (node (lf 11476787339) (lf 8926183452) (lf 14765293604) (lf 11476787339)) (node (lf 33538393350181) (lf 9371864810638310735902) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 738667308863750156) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1008908580172857402) (lf 12616974396) (lf 14161191059)) (node (lf 34638307680279) (lf 126450683002924) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272217) (lf 1022413881831981068) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 101164599672846) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 17046683653) (lf 18143888236565) (lf 18143888236565)) (node (lf 12617973936) (lf 126450682740788) (lf 12617973936) (lf 12617973936)) (node (lf 9003056068993060733092) (lf 1022408385615937568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 693636810148102166) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3539303) (lf 90170691190816) (lf 1220741)) (node (lf 30239724216359) (lf 17046683676) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 1144050653250650166) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 16846094424) (lf 8523735119) (lf 8523735119))) (node (node (lf 1171471) (lf 10604306462) (lf 999902482509824038) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9372080983420424912926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 941365585509941392) (lf 9298276019115222040654) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528305946681) (lf 936825693676224524) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 47830836387863) (lf 13690830855) (lf 1802302) (lf 47830836387863)) (node (lf 16711622825) (lf 918829986595897390) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862863) (lf 1022425976594284558) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260685) (lf 675621312126959636) (lf 3260685) (lf 3260685))) (node (node (lf 34636831121435) (lf 3624239132) (lf 34636831121435) (lf 34636831121435)) (node (lf 11953940559313576148996) (lf 1035940071326974004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1022418281489170468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 91269531746326) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335889) (lf 3252619) (lf 10737926176) (lf 335889)) (node (lf 3825541159) (lf 6862972508620426952734) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 1116994970223034426) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581174406) (lf 11677319173) (lf 990895283926171696) (lf 7600842271574581174406)) (node (lf 11215841098488869093392) (lf 126450682724396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443482329) (lf 1144050653250650198) (lf 16443482329) (lf 16443482329)) (node (lf 9187586568371679461560) (lf 7674512145478718750734) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5972893719) (lf 1089622) (lf 8560262142076933308496) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 7527109347266800336942) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212113) (lf 1022425976996937748) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227927) (lf 7969714097152671875092) (lf 3227927) (lf 3227927))) (node (node (lf 122606352326799) (lf 3624304668) (lf 122606352326799) (lf 122606352326799)) (node (lf 98531217785703672605851654) (lf 1144040757645852724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899593) (lf 1022435873809694758) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260743) (lf 118757322850326) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384593) (lf 3383707) (lf 96768029491236) (lf 1384593)) (node (lf 15637815465) (lf 10603642910) (lf 15637815465) (lf 15637815465)) (node (lf 114912858267791) (lf 113263388508236) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 6789095450437302304780) (lf 1859763) (lf 1859763))) (node (node (lf 14026940559) (lf 139646432870405) (lf 103366441533496) (lf 14026940559)) (node (lf 31339638579221) (lf 102260353220652) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 139653278580836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1139548161054572732) (lf 720654009865863182) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14564139161) (lf 1117018059967332357) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148511) (lf 1144009971320143918) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 124809469149206) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 999902481301864468) (lf 3244321) (lf 3244321))) (node (node (lf 87046200935750735069642768) (lf 102260353220636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436416069) (lf 112155958018102) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 1022431476971077688) (lf 811051) (lf 811051)) (node (lf 3408215) (lf 90170288537626) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548871) (lf 3211609) (lf 96767358402586) (lf 548871)) (node (lf 10805829777) (lf 1144016568389681180) (lf 10805829777) (lf 10805829777)) (node (lf 7047159881) (lf 1144026463994478646) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 1130511271226540092) (lf 2056429) (lf 2056429))) (node (node (lf 7379454317793767374980) (lf 3539327) (lf 999902482375606308) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 837756397881344030) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 1135019264605601868) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131109) (lf 84671790792716) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027071633) (lf 123154362794038) (lf 114361557975096) (lf 14027071633)) (node (lf 31339638464533) (lf 927853678659469356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 138555109113976) (lf 1777753) (lf 1777753)) (node (lf 1720444884563640382) (lf 738668408375377934) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3959660571) (lf 15436144742) (lf 3959660571) (lf 3959660571)) (node (lf 34638307647519) (lf 9371972905825460846638) (lf 34638307647519) (lf 34638307647519)) (node (lf 64328477483077) (lf 1022418280818081818) (lf 64328477483077) (lf 64328477483077)) (node (lf 3227943) (lf 120956211675156) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3375461) (lf 999907979262738458) (lf 1597579)) (node (lf 55528894341157) (lf 1035951066443415580) (lf 55528894341157) (lf 55528894341157)) (node (lf 614411) (lf 1144037459110920246) (lf 614411) (lf 614411)) (node (lf 7315693613) (lf 15235334214) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 1089564) (lf 8560081975002093977638) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 1134993975838162974) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396576851988690042896) (lf 1144027563506188366) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 792710504392294412) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 12482723847) (lf 118759872987196) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 1144037459110920236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117015867454455960) (lf 1022425976460066828) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3547567) (lf 122055320649742) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025421) (lf 86864908501020) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 927843783054671924) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 124805307678752) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522869) (lf 87970996813846) (lf 3522869) (lf 3522869)))) (node (node (node (lf 319495) (lf 3457387) (lf 7674638256163890004000) (lf 319495)) (node (lf 88859811084653856798556166) (lf 86864908615710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 8412634134196832010298) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1859806) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 8925904940) (lf 999913477626265638) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 927837185984806956) (lf 131403519221927) (lf 131403519221927)) (node (lf 712787) (lf 1135030259721961558) (lf 712787) (lf 712787)) (node (lf 113643491687329514818043960) (lf 108861046964236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 84023517438318590189256710) (lf 1035941172919189582) (lf 8560262135479863541828) (lf 84023517438318590189256710)) (node (lf 33539064422427) (lf 1144009971319865390) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269275294) (lf 15234875406) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244303) (lf 693635710636474388) (lf 3244303) (lf 3244303))) (node (node (lf 34636696870935) (lf 126450682658844) (lf 34636696870935) (lf 34636696870935)) (node (lf 15369543875) (lf 13825065012) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498665) (lf 1022431475628900388) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309887) (lf 990893083158052886) (lf 3309887) (lf 3309887)))) (node (node (node (lf 79791760605869320014184452) (lf 3473785) (lf 108862389141536) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 9297942726354516951070) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 9371954898024021098554) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 7674512144379207122956) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 112159112134708) (lf 107763951239216) (lf 3288473615)) (node (lf 1466419) (lf 102258474139692) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 126458870415456) (lf 14832672917) (lf 14832672917)) (node (lf 2056379) (lf 999881590177972238) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 138547391594582) (lf 127557308317776) (lf 5972959257)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 15234924564) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 6789149498030877360148) (lf 3277083) (lf 3277083))) (node (node (lf 999887088878043286) (lf 139646432870428) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127007486173379) (lf 1144050653250650164) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150634525732254580904) (lf 124806381420592) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457357) (lf 6051252716781923729434) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 846761396502233114) (lf 286739)) (node (lf 15100813457) (lf 1026933971449659420) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 1135020364117164086) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 114355853721662) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 8925904924) (lf 11006361636) (lf 5033271307)) (node (lf 11745452195) (lf 9297996769550045495326) (lf 11745452195) (lf 11745452195)) (node (lf 131406606491791) (lf 9371954907919625748556) (lf 131406606491791) (lf 131406606491791)) (node (lf 7852564533) (lf 6936696424625011425292) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 1105974) (lf 14765457464) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 113255469662252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769369) (lf 1022395190134030348) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204310388959) (lf 91268994875406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 102815008776331) (lf 16644087928) (lf 102815008776331) (lf 102815008776331)) (node (lf 11732412989545260630046) (lf 139649654702126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307766132933) (lf 1022425977399590938) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 114359142055956) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 122060555894810) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 1035953265466703900) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13893198019) (lf 1144039658134208566) (lf 13893198019) (lf 13893198019)) (node (lf 16980484325) (lf 124809469624400) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000833945388945089052676) (lf 138547391594524) (lf 7305739406784581795878) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 125354929586206) (lf 1433647) (lf 1433647)) (node (lf 114912858316945) (lf 9298185947122674466894) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798647) (lf 7674674273965792755724) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 112159112216652) (lf 122059078811710) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 16643981356) (lf 66524279136309) (lf 66524279136309)) (node (lf 190221015138330) (lf 1044959917515800588) (lf 190221015138330) (lf 190221015138330)) (node (lf 3227913) (lf 108861181181966) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1008893184392282140) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713411) (lf 12482723892) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 124809335013408) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506487) (lf 6494001593950499291158) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1368199) (lf 3482023) (lf 999900283083882528) (lf 1368199)) (node (lf 8486285992611741450374) (lf 86867190317086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 113262180548666) (lf 121510062301325) (lf 121510062301325)) (node (lf 974965) (lf 5903597691702104670220) (lf 974965) (lf 974965))) (node (node (lf 96217938927759) (lf 102263507337260) (lf 14765309990) (lf 96217938927759)) (node (lf 1071953480082866342) (lf 11677319212) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728659) (lf 15435874390) (lf 1728659) (lf 1728659)) (node (lf 136905641238745) (lf 122060555780108) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 83573018345606) (lf 1135020364721520718) (lf 14899773508) (lf 83573018345606)) (node (lf 11584825526706189451290) (lf 95663283421230) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139652943691934) (lf 1022405086275698708) (lf 139652943691934) (lf 139652943691934)) (node (lf 3195157) (lf 6051252713483388846100) (lf 3195157) (lf 3195157))) (node (node (lf 10551816850933027127318) (lf 139646432804892) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 15369609413) (lf 704564) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 1022413883576811558) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 120956345892886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384583) (lf 3391869) (lf 122060555943968) (lf 1384583)) (node (lf 11879653543) (lf 918821190502875166) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758518798) (lf 126456320278586) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 2056439) (lf 6051207673089068548108) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 125351036878855) (lf 114361021104176) (lf 5435957261)) (node (lf 3959873587) (lf 123151745204268) (lf 3959873587) (lf 3959873587)) (node (lf 990910679371776148) (lf 139653010145376) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 208915598835772) (lf 6125012664882062114830) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 12416393367) (lf 15033475168) (lf 127557845188696) (lf 12416393367)) (node (lf 33538661785629) (lf 8412634127599762243630) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714764496) (lf 1022408384944848918) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3490077) (lf 7674638249566820237332) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 5771804700) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 102260353220662) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893027) (lf 124809469362224) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 7231844337501482516506) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 891797393312825370) (lf 1204357)) (node (lf 11208532131) (lf 1144027563506122780) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 126450683002934) (lf 14564335817) (lf 14564335817)) (node (lf 1859755) (lf 14898978878) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 112159112134684) (lf 118758262374436) (lf 11476770955)) (node (lf 12550758539) (lf 8486421095098641645598) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297806) (lf 9371981929517390020684) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549861) (lf 87970325725196) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 102260353220613) (lf 936852081955291196) (lf 10134659219)) (node (lf 34638441930775) (lf 1135020364117164076) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987383320) (lf 1022405085738827788) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 140204511707358) (lf 96766553096206) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 102265185853578) (lf 16912523388) (lf 102265185853578) (lf 102265185853578)) (node (lf 12685025441) (lf 113254932594740) (lf 12685025441) (lf 12685025441)) (node (lf 9003074085041039229124) (lf 1044959918455324698) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 14899380244) (lf 3457327) (lf 3457327)))) (node (node (node (lf 303109) (lf 3424615) (lf 7969732118148251156512) (lf 303109)) (node (lf 125355399856260) (lf 1144040757645852700) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124497688531386436) (lf 16643981366) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735143) (lf 124809469689944) (lf 8523735143) (lf 8523735143))) (node (node (lf 918813498284261508) (lf 1035914784640122910) (lf 101166210285606) (lf 918813498284261508)) (node (lf 34637904994319) (lf 139648580960286) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 136353267253326) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783975) (lf 999902480764993548) (lf 17114783975) (lf 17114783975))) (node (node (lf 83572884127876) (lf 1026932874152804428) (lf 122060286918718) (lf 83572884127876)) (node (lf 11511025036863824265240) (lf 1144052852273938476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103322218701) (lf 1022401787338113038) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178765) (lf 14899331086) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1144001175226662940) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 112155958018100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608413863) (lf 15235022880) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309881) (lf 7305658333195195957270) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598023) (lf 3473779) (lf 972865486348337184) (lf 598023)) (node (lf 1384489) (lf 1144001175226777630) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1008908577555529786) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 6936615359831718608908) (lf 974947) (lf 974947))) (node (node (lf 6420178585566483398790) (lf 1089580) (lf 8560118009296671146032) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 112155286732844) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832787653) (lf 16912449622) (lf 14832787653) (lf 14832787653)) (node (lf 1121531563521933528) (lf 5903624714399380570126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1677910037) (lf 125353386082390) (lf 14765572166) (lf 1677910037)) (node (lf 1126003273486450858) (lf 11677384750) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769312) (lf 1022418280415428628) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326229) (lf 7231844334202947633172) (lf 3326229) (lf 3326229))) (node (node (lf 122606352326811) (lf 1035923578652311580) (lf 122606352326811) (lf 122606352326811)) (node (lf 56630687883331) (lf 15301640244) (lf 56630687883331) (lf 56630687883331)) (node (lf 136904835916005) (lf 1022424878693253158) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162439) (lf 108861718052886) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384581) (lf 3506557) (lf 6936723459416915230756) (lf 1384581)) (node (lf 12416524453) (lf 837756396002263070) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 9372062984415078187066) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056419) (lf 82472767504396) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 425991) (lf 127555160834096) (lf 9731956877)) (node (lf 12550824083) (lf 139646432886828) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854576788) (lf 9371981942711529554020) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 139104127525053) (lf 999883789201260558) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 15571075176) (lf 14563877013)) (node (lf 16980091067) (lf 1008901980485763118) (lf 16980091067) (lf 16980091067)) (node (lf 1013430876934635680) (lf 1022431474689376278) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522847) (lf 101165002326036) (lf 3522847) (lf 3522847))) (node (node (lf 53328528777241) (lf 138546787041308) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 1135009369000722486) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 1130506872911527992) (lf 909387) (lf 909387)) (node (lf 3244369) (lf 87971265249306) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 122056125956122) (lf 1204359)) (node (lf 12013854883) (lf 136347495612444) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 139646433148982) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 1022431477910601798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624270987) (lf 123151744991239) (lf 14899511332) (lf 13624270987)) (node (lf 26941055082509) (lf 927828390428917790) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 9372062994310682837068) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 7231862344203410636812) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 107764756545596) (lf 10403111059)) (node (lf 34638307581975) (lf 704556) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 1022418279878557708) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 990895281644470286) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 17046741118) (lf 18143888236557) (lf 18143888236557)) (node (lf 12617973920) (lf 442420) (lf 12617973920) (lf 12617973920)) (node (lf 9003074083391570215076) (lf 1022413883174158368) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 999883789738131478) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1351813) (lf 3260777) (lf 6789149504627947126816) (lf 1351813)) (node (lf 56628003282983) (lf 1135043453861691420) (lf 56628003282983) (lf 56628003282983)) (node (lf 121510062301387) (lf 1144052852273938486) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 15235530972) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603766799) (lf 1134993976442454046) (lf 103365233573926) (lf 25840603766799)) (node (lf 91277957943849737030778894) (lf 95661001654316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229322190992) (lf 9372062995410194464846) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66527500640313) (lf 972854491232059404) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 47832447000599) (lf 113258623844430) (lf 1818686) (lf 47832447000599)) (node (lf 16711622809) (lf 95663283404846) (lf 16711622809) (lf 16711622809)) (node (lf 123710025097375) (lf 1022431474152505358) (lf 123710025097375) (lf 123710025097375)) (node (lf 3293453) (lf 82473304375316) (lf 3293453) (lf 3293453))) (node (node (lf 18144022421519) (lf 102258474057756) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953940561512800755716) (lf 13690830900) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076843046387410583718) (lf 1022420480512458788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473723) (lf 6936768487716607623190) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598033) (lf 3375481) (lf 999906880153747488) (lf 598033)) (node (lf 7046766631) (lf 7527055295275178770462) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1135009369000951866) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 6493920523659648335884) (lf 811059) (lf 811059))) (node (node (lf 7600842271574514024582) (lf 11678031918) (lf 999902483180912688) (lf 7600842271574514024582)) (node (lf 1369121227842846736) (lf 426028) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14832836757) (lf 1144052852273938518) (lf 14832836757) (lf 14832836757)) (node (lf 1121531562716496056) (lf 81373390077966) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 2214797333) (lf 704519) (lf 118761215164496) (lf 2214797333)) (node (lf 1126002723126591642) (lf 7600896323561772761134) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025212065) (lf 1022431474555158548) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277079) (lf 87970862596116) (lf 3277079) (lf 3277079))) (node (node (lf 122606218076311) (lf 102258474123292) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217821732469624815622) (lf 16643981364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899561) (lf 1044959919260631078) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 122060555862038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646737) (lf 3408255) (lf 828752495550857252) (lf 1646737)) (node (lf 15637881001) (lf 1116979577059983390) (lf 15637881001) (lf 15637881001)) (node (lf 131406606508239) (lf 9150512914241415659596) (lf 131406606508239) (lf 131406606508239)) (node (lf 1728691) (lf 6936669403027247153164) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 139646432870407) (lf 122058139222072) (lf 10805715085)) (node (lf 33538661834773) (lf 1008908577555300396) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788950) (lf 9372081021903331885156) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1139548160517701820) (lf 7969714093854136991758) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7969822190145161576596) (lf 1117018060839911524) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705591) (lf 8412724199592309817390) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1044959918186889238) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 103364025614356) (lf 3277089) (lf 3277089))) (node (node (lf 10625756950164884652056) (lf 1008908577555300380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5973286981) (lf 1008918473160097846) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 1022435875017654328) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 6789149501329412243482) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p35597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x61c8e952bd8f961f0a3d6c7ad2577213c41c52b98a82462a909c37f24254ade177837d06914ad643d87b925671c1c32d8348a563469c43652af831214b23f2c7e510e2207a90bc57b242d4ab635386370e094aae07d80d8a553050c19452a787b216a291cc82324714a960f0809b03254a8e31680ab222d4a86214845aa53f1054043529d88464a6e26385288ecb21a43b252998efe4a5e8fd8066a52b09e42f452938836021a422c84510e21faa3dbc81b0f6d4a4626384fe8e531ca43c6528fa42a1c12946c67506ad4a2e4238600a51302ac769528787b24562391c72310dd485643d887f0e521c8c4368811242a4a162f886f0a50710843149230a5031b9c148835a86bf1b9c148864b0e3219d41af527f904621dc9269238a4fb035424b527b879e116a925c823249648e293cc66d0cfe13c2925c80f0e0a1ca4327924aa4ef21f440752398a5a14ac2fb9238a4eb07d4839527380fe020c10847018dce1c02938c0c11e4d49be3558708904721ec43f87290e4621b4408926e8e4b1c94411526f8a5a14ac2f886530dd549b608f81528e2f1b9c38b52298c5648a2935c4cd099e00ba934c6e70e31499e373835e9f6b050c1c382431f69499631f86ab07121c1a931c431085e00ba930c6eb0f32497e35386370e0d49762bd85aca4b73b040d79118a4b309cc1368598a45f1854139826d245d495e2bf8583049d493e92786009087203c42185290cba180292ac72910861802929c6f30c0221b443e88428fd31fa44128792a4a3205c8bf91cea49f2124294924d8e4a205a925c86d0dd54926373837706b5491e92286eb238b21b4394880f10f64712922c4230c7a193c3298705248712fc294524190e2204291fc42d085600ba25fc4bf102148f60158192a327108c8c9523ba432220291cc6590e0948de2c08583005d48d635487048fcf213c3f352338d161baa918c87f0e46204443d872910da1bac3298528a45f182434d8598a45b18c430f522b8afa1a5c3178598a4531bc4913c86d244b1ca443d8704a4474174910cf8b03523b0a90fc21f04a9487606a921b85220b4a3ccd20710f51c9e3938798a433219441b42bb85160aea8c6d18d0c01485e1ec85ac900320e44278800a4071c3490182baa303460438652158a52194c377521385de0d22908c28b241f0bbc1a8520d8a6a1a6437c520b8a5210e4407887d0fc54826407920790fa21b2902c84f0f2d480e3cb884f11054806126864704a147fe027824d0c8e478a8fec33900ce1ed48fdc84d0e6143ee1d683ea8b67013c2d982c7049d08ce01f826d046507fe0af8111025e07fc834c74f20c721ac3bd4f7b81d607ea7bac11d02361a0217fcf7505fa0bfc87d4f759ef60bec7ba5061a0c2418c1fb9068a0c30fe42019060a3f300f40ba8086a3ef16dc20791ee8467085c1194485890a0ecc1f45179890a45e28f7c04f23dd47d60278271010d47ce08c8136a3e304640ba8136a3df094401683eca3db102c23c84c0a3d701442078086a3d30d042eb8234a3cf15fc37286b70d0102d601d80b4a3cb0e64872478190d61e028f0c04f23c1478e136804f042e09428f0c2510032021a8efc04f04de094a3ebc8690fad477637286b323a9476e25a8086a3b31ca443686f2a3af1ee43e087290e4a21b440b852b0a5a194c2f886f2a3ab192c38951d3869e198429746fb8dc618bc34b86faa3a30cf419f8086a39f1aac1c5870ca39b106404351cba37a1bcc43687290f7221441a485fd0cc546f62f785f30cc60d248dbc85510ca1ef28d6c7e90c021c944244ec981563b228d3c87d0f71468617786ab06a2460e8d98706a2f721f440e44bf8e4621fa25cc4b900fe12fa88bc49f083e10e288ad1151d6610d488b4c95946a34148d0872910da32540c0818718de1b9c59591831a061a641bb86fb0c160d6a64acd05146a325463791bd146a4684394886d16560a1c8c18d0322f6340434f87bb231230c23ddc7bb0f821c8c392887f102e1c142fb852ca33b18b48d65181a3660d3264acd05146a4684394886d233a341434c8c9510221c8c43f9181233f1b9c1bb91a70df545ee3488a35030e325440b87250f8246f48bd834b06fe30c264ac6e30a5a10848cf8c94a34321ec40791b70e0a17dc8d0852d030e31ba8e4c57d0b2d1c061ac835b0cda182c38051c78eba21743a351c58c7a108c38286590a51465e0c29196a387104c36b51c183120d4237ec6e30df946fe0a181cea37b0da459551bb8afa0f3c2cf51b98d1a18ac1b886eca36f1aac61851b58e120d2c8d9c87f236321c43dd51af8696196c38451ad81560aaa8d5c2eb069146a637186faa34f182c1ab51a5901e2044394872310da21fc8d1c6eb0bda1c128d0c6e70e0a46042fb863f0a5a2e240c0829106bd46768ce8d02a3370624145919b0a551bfe31986e30a721bfa8cfc6330a721be28ced1831655466e3308350a3331d0c43487f2a32f108429651958e1221fc3918811084218b48c891938cba14a28c8c63f050a1c1c8c7c60110fe46364388844a3171b9438b518985de0d3a8c3c2f504a1461643e887aa30718ac37883751469460661886ab05ea261c384870507160e2431a863d15622e24659829101aa0b5c169826f04a145fe3928884a2fb02ac0d9517b85de30c28bcc3b307e1178e20f83d908d517862f080850bc5) (ReplayFast.packedGroup 6 0x29f4485890d1212054461b83330b8a172c614857d0b2e0f1c34d872e8b2f30c42e28c290afa1e4435f859721951e462be90b70b2f1a6c92c43c78afa149c34d85510b2e49643c883c721923ef40ad83ed01ea4d2c862472fa4b21cba3c8c57d0d36165c92c83c721623ec41f680f5027a4d2c857408f98622434484815104be168c04786bb0b9243d486c90ef1f8643ac0ad840507de12349768f168b93170c36f85071862168c60c86ad16ae0acc1588c3b265e220443287ff098e13f216dc1f513e90ac635982818d2a1b62047cc3116ae09042d1825f0476170c31d857b1872306453e890b121a24240a88c3706661cbc2e4807d05020ad415882b304462e7c57983710c560b6c6c189832372056c0a0887500ce213c3958791108e21a415586010e36023c00983a707da44c2398c731268d360e7748d811b064d124c1cf1d220622e606b802707d90cce2f4825302a2021c1998983117243da4c1cd01186e2acc5c58faf19a922e60a882530bd23e64397473184864d22397cc310b8a30a42be90a90b463eec875433382a2094c1998d01186e2acc5c58fb519a90cce0ff826901c2054412985e9066624244868a7d186230645ab85c50b9230a42be87311f7a432485b813d0d7e019c865872f0a4e217434d85510fee165c25483c707b20fb486247319862168c15a87310d7e0e8c07c8f2f1e660fbc293856326751cc678e910307de1234888433383fe09a40a882530e6222e41218333156122e69a38fc9065e2d0a199c04704d2038412182b51306333c0a18fc91fb63ba419986bf080a03dc0338fdd1cee1cbc2938b2b146a21742a880ab0fee12aa398c0e11f7a432485b8045080a0cbc19986bf2196149c2a8931d1172083c033873120894c760a18bce9f771a6c1f683ad0b2d1cc698e873083ff054412985e903fe340461b8ab3171633540a18fba83ff094c2f481ff16ae434c1599140a6970f6498bc3f7262d07fe12985e903fd4d265588143199d4d1e5bc814314c54d1606b9343813a027e04f861e90df21c443786eca6831b04430887110de1baa7ccd0a921b20c647e141ffa1a6459c889832f06323f94936815102e205b40b58153206a01ec8b790751f32008c2a98035033a035c0ff8f39037640d299fc1431fc93ebe0a182431f5d3eee1218fbaa67b43dc87886bf21b14cee24c849707660fb279dc3ed0b020ed43404e6d9cda3cec0d18f9aa6731a0409487f0a60f41548928553224d1fc630b87f0a2ff058c01c93068fe31854052923688eb11d42ae84ba8e1b18dc2d5446d8c7a11b4386917f0fe111ce23983b307d54cde33486710dad4cd604f80d8a667012c02782d0a663189c11382a6a65f18ec353870c99eb15e42bd8cf4a65b107c24f846ca5c31a549704cd18d4e1aa466851719e520ad4861514ba2e242642c4914aa3871a4c8e18596a63f401c0cf8eaaa5fb3ddc0ce900c8863009c21892fc8dc31a5498f46df8dbe1994370530b8a464c2a742c19d03523a12775c17102de1b6a26bc69509ae1a0276bc06f004208d2727ceeb1c9e068c76b5207803a007c0c951ab8d2a147c36b48cb919623041bd88ce9de715ec31d86af1de542b610583a29de7090c2d548b182c247f23dcc03d008222c2394c7290f711bce3d387cb10f21bca3cfc579104e1e7c2c6830b0b860cac36c48f18d16188c37648eb909e1e42474d0891efe0c1c87e48b18a3613ba421c1a31b09066e903884280d323c445888e3002e0054034801b00f214f40cd83ed11d623a40c480c107b23bca81fc24321593ffe14591aa9ecf3ffc7b3819d207d4cae7af8e9703463fda95ac22720f93fae263852a9eaf1bb490392b48fdf213c3f74e8f9cfe3a3c0d18fea9cff06740d48e7e9d2700f401d80411eae3a4c0d18feea3b347643dc532984760b3a8c1d21306fe460a993c2f90d0120b6145837b069120ae18587a3905a213c3d1478f905621943c751b7a36e198a992c2591bbd4c8e41b88650fd94c86427882ca63f146c279531d909a1dfc100531b8c6e16a298cc85d0e5e019a98bc4a925af4b5c033531587a61252989c82b10ca21ca988c16f010d4c3e97592e90db54c36402875990d21d62985c525010d4c2695d8814a5d305e4974485390e2214c331494189f6250297ad2f50eb94c1e9808131260b201c3a7c86b0e9d4c0e572836716094c061ff8516a5ff1df41015063821e051a39cd0630e714bf61f6849aa5f70bac1778ba08f5721943d552f98d1e215643288550cc5202642e8808a5ef1de43a1c8690e854bd642e877ca5e71a9c31b849507a61c3491d85a8a5e34aec3df48018d5a13f440085a8a5df21ac39c52ed81d247f2975c17b25d3041404352e7882e1b5a972c107010d4b8e31b86a7251d4b8629086daa5bf4aec3d152dd87f24b6e28b91fb80ce47ec40552d7a5ae1cba96cc80925af21743fb52d580960b5a969c0fd010d4b460be8086902f1aa4263852b102e20943e08885069a065e2fc870c832b065c0118194a59f056c0b484fe8a6317c437544f7869a1f0c29844ef89de19ac27b52cd83ea15628eac6e523a94b2e177818923824b2629587c38f861f2c40c52c78dca1adc3218712a2f70dfc937480fa2f6203a954c6b125514836371920ca58b182c3038603251b4a3438952c390261414960c8650ffd4afe41287f0a3a7)) (q (ReplayFast.packedGroup 6 0x21343fc47db909a1f723e8c85d0fa11e1e42e87868ebb21743ae475190ba1d423e5c85d0fb51ec63e587b08f4f1f2c3d347958f961e523bbc7cb0eed1dc63e58770900720944014775904a1dd23b7c8250edd2106427928a8fab219443147a190ca1e823e4c7c90fa920363e4880c8ff71f243fd47e18f921f8240dc81b10811f1e40d87c68f3b206c3ce478b90361e2a3c2c81b0f091c76435871c8f9f21ac3e7471b90d21c6a331c85b0cc5212e42c86629093215c331473590a2198a300c84b0c011cce424860080cf1cd4033472d8e66019a395c72d00cd1c7e395806680271c7c009471d8e3a004a702c3830c7e061c145918090230e140c4834b0cc20d342ff865b0bf21c1c43f8871102214ba2c6c5790b1911ce02884729bc7012c99a48b980964aaa38bc64b0e2d21ee027921e8b6709bc2d9484584da47fa41cc04f24011ffe08080b48f2f15f492c479180a243ea397c64d24391c86026926c8e3318f491a471580a245e2389c03d23e11c3613991f68df300f48f94607812a02d2126c04f0499093e027824e84a3013c1284255809e09521f6c05107d90fc602883f087d701441f543e980a20fa21f7c05107dd172637287148b831b9438945bf8dca1c62129c04f04a516f60279186817300ec05c42218b0608821dbc581076d04de01e813681b7012c06d40df8096037a2ddc57f0b81053e026814e82a701340a94151809a054206ec04b01b9035e02580d681b3012c06c40b7807602da05dc03b01750536026814c8b3315f42cc459d8afa16722d6c57f0b7d167e2bf85bc8b3715fc2dd4231807e08c211cc03f047108d601f8234846f00fc11b43d180820f421abc6e706ad0d66373835886b71b9c1ad435d8dce0d72285c57d0b3509062be859e83ff1b8c37c419b807e3b5a05fc04f24ad023e61c8c3116ae023c31080bf03fe170c1588c370b8a30a43188c0315e60a1461b868516ae30c431d842103361baa0ffc0bf0a0607fc4c1890b010e30dc304860316ae30641208527184a360c284916f04e6432c159913883ff01f40ff85e921ed140e30386030f2112164228600848314f499d88b9092107fe03e81fe817f18846188c1916ae29f40a88c3b071a121443d887d10da090428580bf186e1a1437540bf9862168c12f85c314fa30645ab8c3b090a220443287ff0d5a243448486bb0dbe141c2e4850321b243bc87a90eb027a10141f7848d017d142e441884f10721e5c31086090c061ab431d857b0b5a0f4c1ec8c0d092a02f415f85ff2461090653e8c3116ae30ec2428883109e20e443d887d10be1ab431d857b121a242495385a90e1a08fc1208c370d0a1b0428584fb0a121cba120c609186215ec5ab8a7d18760e3430186ad0c761214441884f10724a9c60692f3017a1c34120823f0b520f5c3cb890d12121aec6f190d91f860af409e8141051a004c39087b70671378e484890d14fa30c43568b570c7630ec2428883109e20e42bd85a907aa0e34386823f0d76378c3048603254e3034979887b10fa21b43108e0500fa03dc2f2859115e61bc478dc2a1053a3a8a702c90b010e177c9198c28811f30e4702808e9e270a1457940bf9e2e02fc8fe4e4d884611c2702c3331c091cbe7ed872f1f8538166188b5714fa30ec1c6925f10f621f44368f1286672d5c60c8c310c920fbc606898307b201f48758253218a0acc898408f986230e40478333106e0544484890d14fa306435d8b5718760e342bd86ad24be220c42788390e1a08fc31d85a907aa378c953890b1c9a30a42ef80871e36154407085491fc638148884f1b81c22d5c53e8c3b071a24344848fd5226a04f498b4f1395e646e45cf4e4d8c461a2c9304de3a2ce444c87b8f131fc920de37287918d661c4a2cbcb57183230c453e83ef181a03041ec8f2f1c4e4d0c06f4485871a4cba199c08f186230643568b570c7615ec61c8a7d1216054461b83330d0a01f412b89830b2e1784139857d090a1e442d58de31f7a20cc41b934510fa2194787885f1102072c360925f0a1230ec1e38c24890b260c2338c310af62d5c60c8a7d121a24240a890ef1be63f0c9a2813d1e2e4cec0e580bf1b0615441e39317187643ac24292f29b0730dc60c8527184a14248784791986e30c460c86ad16ae18ec2bd815105660ad46c1871118764cbc43d888310fa213c42f88390d8213ec2d44711930630dc60c86e5078e4d142938c250a123cca2cbc6ad0c7615ec7268e4b21ee3f949a28f39056a434c2d58255106600b443e83ed10be456c27d86c0878f1b9429e8711267619c49a2408f9872242c04783c70b2e42a46f98df104a6478c12a821d00fa41f4016861f0f2248bc2148c2907a2162487345978d76306453e890d12120544134859700fa038412990c9216e3ef42028e048b2f09a435d85c3186230643568b570c7615ec53e890d121205442cb8983056230ec1c6932f1106213c41c85ad07a60fec78d8255004a035c24a84292506300a78dd0c91f7a3c4e07a8e05827a47f24c1cb57183230c453e83ef181a0374060884787b23cba2cbcb57186229f470290b71c06165c12a821d0c3e0ac42148c3b18060e34941932e8f232d5c60c8c3114fa0fbc60680dd01820f64789471b8e36004a397c0f5262d165e5ab8c19186229f41f78c0d01ba03041ec8f1a878f023c2e18c191862) (q (ReplayFast.packedGroup 6 0x30a42f085c522ed47c634291e98c5243ec8e9d2090dd53c4e31d857b0a7a30ec1c6932f11064a0c61c8421241a18847898840a3870db4376834da5620d32423c08f16ae30c453e8c0d0182468460c83ef108d468607e80dca2271fbc40a446f88da023c53e846f222646428cdc633235146466128c371832149c284916ca22712742409112a30f18cc8bcc53903fd459e0838210a227309461b8a7d02a230642938509098e3ccc7ee8555038a207c920852a88df30dc5ab84c1181a01f407e80c10bd23c7479c86bf0a4e3cca236c08f093a2d5c618857b121e242c53e911308de30ec1c686a708da30342598087227e12b460185610dbe177c2108c290c4a46445795113811e30c453e911322ce0a345ab8a7d18760e3499788850e4a309424e9178a3031c942aa516794fa023c8898c25093a2d5c618916718760e3499788850e4a45e696689f4a2cf023c23f8836a22730945ab84c1181a041c07e80c105b63c0a87dc4c71f631084294446d871a1a9c060842308d911be0478b57186229f4359846f181a1fb6324853d0b7d11be60c86ad093a18ec06083d908de1fb490c8fb10b51434e145836d24a542be81981b91fc5418e78181c11dd13ed60f783a29daf099c8fe498384ea08e2486c6910db1219e13e85e49003108c29446bd823e05321eac1ff0a7227d48cb8c02847f1a6c0a0c3cf239104f63158af2811f30c45ab863b02a2023c0a08c39121a3ed461b83d5027a18bc61486870b8a219a09ec08f028230e44868fb507aa30dc8ef8c1902a230c45ab863b1306434c8898867047e194c35e813d100124360a08ed718710506047814107aa30dc3428c1902a230c45ab863b0af6243443385c51852260c310863120c53cb61b58bf4930730c461b85c518520f548ef8b57121e29f479690af21f60fbc6068983018203ec79750fb87aa30dc60c853d184a149c284915307da360c0169178a15f30dc60c83d30b460f6485b8c0d0d7e14f429390fa9e5b477c6188f2d21a219942d191c91b064562433cc37183230c48bb8fe510ce0f6427d8c0d22de14f4293486798623064356915b0b520fbc95d853d10ce30941e3c5090d8104f653e8c1902a23f9409e9167078e13ec2a8852722dd21f61458350878f309460c8c31121e24241ec8c0d10fa192407083c6921b1a148ef8c31183205445ab863b14fa30ec1c6932f1106220485792bb0faa0f5c2e285a3185224341f68d83005a45e43109260a2f3142c726c275046124365ab8a7d18760e3489843d78d5a16a436084fb1fc90f5613e85e8857b06fc839428d8d660a2632485be8283023c6188c190d5a2d5c31d857b121e2424486890b14fa0af43598e4d181a192415885c304fa17940438693098e038407d86db0a0e20041e983d507ae125420e84292536300c40a8813249a18a495d92c10e6616ac948828d051208fc0a04e4d986218ec0608e4d1f63170c1584f2d98322d5c6188a7d0b7e19241f78c0d07b20304796849381f6037215ec2bd1f62170c24950af871a430a7d8cb5714fa30ec1c6913e857b2d5c53e8c3b071a30c499788832576023c60c86ad0c7615ec487890b0b52216c1e98c0d057a3ec4043827d0927124c36f4fb1820a152428d87118aee4a0c2998c028927146c2a442bd96ae29f461d838d18624cbc44192050c76243c15e84928b2f06144fa4493a6760cce3088492857b0b6405e8f130579023e487808f183230c45ab863b0af642bc487808f1f623ed461b86e3183230c419987110b8617146148697239207fc2cc91e309b6360c86490fb0b2e14f42848c24a1f7432c2d19152a193444435f916c9b070eb41f6471198622d5c31d8a7d0e2230340608e4c8e23243c0478fb106663ed461b86e318322d5c864853d1b06309429385091c7645bc2f4807d04e61c4415a90caa19345dc99d8e470bd201f443450b190aa204c2954333921e0cca726cc3118320f642bd885b10764afc7264fb58d221acc36d86d90b8630c47da8b56a15f1884319906398062bcc14284c71f7710849274fb58a0e306431d84c710020f6460686490b813ec6487808f1daf30c45ab8a7d18760e3499788831dae30c431d857b0c4218cc6018af3050a3ebe21088409f3305948fe4141827a050438d871e9daf2d5c53e8c3b071a483473fc549227d1e7e347879e80d31504034487d80924c5a438c27723d121ae1c0919a90d3012c9a24431803a10c2400c57b1001219621091d290c70df4965485d8afa470a42dc6ad254d2166372928c90af0dfc8d045e38c72178a23ac43f08e921460d58e7e909f0114831484d8af64c6a41fc27b25d120ce1bd92108b1715e42c5412f806a04ba2d4c57b0b5108b601b822c845700dc1154229806e08a21ddc03907750ef601c83bc816300cc05840ad806602b2057c033015d05260228148828f01140a3414b808a052a0a2c045028904ce01a81328187010c06140c78086031a062c0430189032e02180ca8193010c0644247808e091a124c047049109160238244826b00d409a43bf80720efa117c037045d04c601a813087bb01241ee43df80920f7a1edc04907b50f8602483e08b5715ec2d5482990e220a239ac87d0e69209643e88328ee721f43b94013909a004a3e9c84d0fa51e2642687888f0721343c1473d909a1cf23fcc84d107d1d2642687488fbb) (ReplayFast.packedGroup 6 0x16b2881d24d0a551e5e88184fb1f9116b62cd85ad0c06191c3cb934904994d9e3cc86eca6cb191c2cd53638d221ad42eb862f121a166419e9361843608c29afc6b50bae1b5c36c8507067a13f41e9859b0b5a180c41c9349842e166298bc3ad07d146068e1849f230221da2a7c08f258e153a927c803109514de29b924ea5e7190c35b840d0836166a93ac855102614a28ffc5230bb21b5a8f9c1b91fa91c4613086b8819b0a4c06682d289470f4427643cb84e6093208ed18707a213cc0ba82da811f023c93a8711181a12c42a8811d186229f48b28c19269230dc8f991ff0b0a0fcc8f88c0309460f2c3fb914f0fa20efa388d275186229f498b8c3718321c449798c38a62f108c53e92751862306426393171876490c956534386e61bb293aca7d184a0474047808300fe27d41089274a4af0eec3e48066823b30c453e8c19250e047429e9256823b4a1c60c811d187230c453e8c0d26be30dc979c3d90c721ab42bd883b25e6216a953c62f0d2e07fa930c40d081e1b5a08ec08f010630c453e92871832054408e8c37254e303429e84b1187618dc95691f11106220460192bb0faa10a493083cb0c6214cc22d52a7986e30c4388c3d90c721ab42bd92a71076216a08ecc19250e023c0418c3114fa148c9a18c3b255a4d7c25887110abe4a0c60183c90d2a13bc276811d026d4d7e6188a7d18324a1c9a1854ea6bb209442f535b8a8e43242a4485d8bba21729acc631079647229abd24121f54d56429887ea6a7192c14882d6a6a349344254e3d8c5e38f290cc09b01ad4806348890d08361b6a8adc72310c1023e90c808f22b648029a7c41f21a54d3608f934b82de05328c8c4b30ae9023e8ad808f184a486461b8c19232214240be916ca43329f48ad9218a6930a3492bd25718754c6e24f9164a2b7023c1958c31250e4d2461b86a122b630ec956888110fe1f543919335185247dc98d8c38a2b730c461b8c19265e14f460683ef07b2456c2e28c2923fe4a9e8f892a6a6934a1c6188a7d18324d0c61d92ad268f21fc9208c190b2e29f29a2c20f23a14d0e29e931718194cee13f85e4a50f4a1c2a4531b8d0a470c98d53358d0e17143615287a63a4a1a997c27f0bd14c768648546a6374a9c36153178d6618e42bd86ad07b220ec42d85c30a361a5436b483b8846131c41a883b24824afc401852f08e2071428252f3a41a17143178c28a5db0b4c16a828f04a14ba627e92cba582204a3cec79d0e5945e60ba8136a2df0a441ab5153a55614b2864c649106d40a6113879e87ab026c06f41418c62050216dcf75026d023e1ea808f010229f416d8c370bd245dc864817b02e241cc7f181c1227d1ae6396879d05bd0b6e618808f05b60f5460c86ad0d72149414686df22da30ec2e18637255a220c95d85a909f63f8c0b6816b0e4241cc7cb9033033a27d235cc3d522dd0f5e864917687ab0b6c047808118620f5429e8c3b183218dc956888311024aec3ea9029186e17a435c83d718721b8c8fb8c2924c217140a98e4b0242048c34c868087af14f461d92ad11021f5444192bb0c6e30643429283180612b428e91790e2205b41eb502985b60f54618853d18764ab404780810a4a1b7c2f291f718724a0c60184ad041a1c421eac08f00f602046188a7d181a0f5461b85e918320fbc1ec910322b61afc8a9817b02e2419c7eb81bf037240a2408c36106ee2042955d2090dd94a2e31586ec87ab0b6c047852501021b7c2f286930db61acc2a742db811e29f46128c19251645bc1ea8c370a1245b40bd82db20e50f560408c31051a30ec956887f2482148436f83d50bc94a2e94592879832131c6128c370a124a1c53e52a7a2f2300a945d28b0a914a361e784eca517023c35992e0a50f27d4407c1f5030a203a93dc71d0e8948c60a487590e3d38f634b91c8811f30c40478e3d24623c4c61d8151183248047f192ad098e213427d851b22d920464088bf4a40345bc8f99201180649b625684290c6214cc93d5231986229f49188c3b24ae3062930cc37186230a42f086870b8a0f5a92cc63124f5495e956925390fe49042cbc5971fd5493e31981fea46338f40478c31121e242c53e853d181a0fbc0a88c1907b23f5c90891310746072c0e3820f20533cbc814922f8136036290fc6b30b7d487628d86de909b1ab4441884d1101484617182e1010d213695d92c1109a13f42e185070dbd38f671e921d23210f561ea921118710f5634d862f07a9487653e8e3d243330c48b7828d18764ab443f92411832484461c8691230e43ec60152118b2e208a8b7cc0d186230641f792869e27192c8c54e3d984a023c7898c19242230dc293850922de05442938c19184a30dc2848fdd14fa131c71e8c39108e300c210852924ee20742ab81c1227138f62848e3b1c7a193453e91f1180610a4318861f05222fd40ca8189205945be61b8c31185217842e2916ea4234844047517d83ea45f2407c52b101e155a908d1dd0a913cb67968af29e273c4c2a551c38c521baa8bcc5c30b8a30a411fc631047d3c4e6068c25186230641f783d91e2630dc293850922a53c4e8ee808e908f18cc34c91788bc74824377446f893e178a236c28b2385023e0478b57186229f4236846f108e12b46018f13240247ca902c3770df5480661b8c1923e247fe61c91f78c5e48328f9cc371862)))) (q (q (ReplayFast.packedGroup 6 0xf4c31a86371a062f84174939d25521a2411d8d070d6a16ea9d7d3b11fd506c60d981b1011e4ebc9d9535f8d264d7a9d7c6ab276a2a8c4d884c7275e29c29dcc37f06da205e0c38816a75f0ba43468373275e14a42f885fb25324d0a9dac38b0d564e449da53b78c7e18dc5c453b5943a279426382e90d1a4e7487d853314114ece55b935399b2131c3588a3d030a14ac409924d10ee4d4a9a1c68d26854ec60c28a3aa75f493443b86ed0c5214cc54c53ad8d561a946845353947a2f8c174868d06e64eb442a51898c7a473a0d9c1b1011e14f40d98ab519ae32e40a186b1098e108c2948813258214141ec887ba58e340a0d9c1b3011d1cc6177887a83674ea45518aa11362131c2118529102a204c40c924d0fde4aec96092bd10ee1cc4546818706da06cc8c48a630be64774376868515651cc655186b1258e2ac431c83d90a0a11c492e80bd04764d4c39853ab86e62f3a153c62b06ea0a9a9d4d3a90ca6131c50e8bcf0a6606141b98c85267e4aae31492aaa7534ea49d553ad8bde1bb29d4d2c727514eae294852b0846061450953a9a752204c92692c110ee4eac174868d10aa4e5c2f7934314694eae9d48bc7179e2f6c0a183d90a094ea635786b1199d06c60d88548a74f1a349d2d1a524714e8e0c3837f271d4e860b5814ca73f0dd4528539d8d56204c9268855110a17d48e7539b8c562c229ccd23b1de51eb635782431de61eb419053978af61abc42a539586e62f8a9c9c189030a280a9c8c185271f208c3845389852e0d6a99fc52d0a5610842638c84a63b108c2108c7ca59b0dcc34686ee8b57062417785aaa5331cd443641b1811e06c498e8ab3156a2aac34292c715621abc2bd8aa3098e1424528862b0dd621cc96087d510aa13fc18986c4a49f06cc4d851d7a53207ea0d9c18706da06ca858c2ef255141060a18509252140fe2bd86af21613f4e92784fe99eb1a148e1487b85d22eba407c143252116ae431852b0bfa4d42265c1430d624a420d8c53b0866023c0d8819509960d8498e85ab030a203c6768c6523ae0df43fa480f8b5606141b09023070e0df463980b118e11fd6177834a899714ec0d88195011e4c742d58185099633b4632837d06da403a265c185011e408c1be84ca8fe705c40a84773870e0df45b345ab94060df40c49022899731c462d84c70a12203a264c7771031089607f845e839b07345f0836518e507361b9836d175d06ce8eb8832836310cc04792c710f60d8498e81b30362199434d91d50bc24e2482081cd207e0e1c0588b8c839b28d451889d90b8a0e1c8a041b386c24b1c219808f0c06182c31885c10bc219d434e92670e4206049c49041036607d40e6838701622f845988cfb19ea335c1748689065e089c263830b0f4e198a0e6c5ab1a0633ec66b85c502863f4a0d9ca35146228742e2933e83630d8496384330dca023c9c19389208240fc1c380b1171a192c8ea82910ce24e3a058c1f5030a1a14377887310da21dc3d0877324ee1dbc392852b0a5a06c40d992cd0aae198426584c90846109c01a840301de143c25387f70fe61fd43a8874325de04cc06380b1065e07341858045044a1c6a820c6a519da339c5e98b250d0a15ec174862b0dda21cc42a84c7198940fe0c292c7011e07d42d58be1065e40fc1aa8fed072a402281fd2c70dca023c81f8da720964104325938f8c3e10a42a350419a062e341219041271b09c4129503f8dca023c1ca83971bf24e2c81f864b0c3e0b4c21480f91bc540fe6818b8d04a640fa9c5c07d010208422d5c6a506c21a1482e86ef072a21d4436887722024aec3b992770e4a0cbc0e7852d0aae2f6c18c85f70d7e16aa9c4cd071a022f7c597868d0af61abc174862b0dda21cc42a9385898e33529c1c9e5147628e451a89c905d21a2419786a5237221cc3d087d506164cd436182231462170c2cc487ba63a21ea9bfc6650cda17049bec61306ad21ee9c3808f10f60e1c5c089d917162e345a181f506e60cbc82a937b21f921ee9c392c7011e4df40c29389270a0d5c43d937f03ea4e0a9bfcced19ce2e045e9837326fd4e269c0900ea6fb023c51a89d926fa090c0f790c323be0e829c3c64b052221629c1d38326f94e16963808f052a0a5c148938104aa064c85c811f0e623f2a9c1d11d27034e041b9836f16614e065f0837515bd4dfe12190b8a6fb023c4f28a39065e440482e937b82f24de6108807d06814dde3248546a6eb01fc1e8537389f6455296bc07b09854a1e0b6814ca4a7193430f5233880a09ac96b84a6a44f1a7c91340df8c4648ca04ec09d01bd29f614a829724d5243e04b80b48b5b05e4043454f8d6a16b2047ca7d011e153c2cb8c3b18321aa426392530e120e145fa8b9f102230e41bb912b13ea0dbc57948118d1a47fa0a0c5d70281165e35b86430b7d153e2a78597250e14f461d8c191022131c354868323fd204634c8c388b2f153c53e92870a7a30ec60c890f26e630e42cb853510321bf495e8810a6e730dc9a3c4c70d52489e34291ffa34a14a42f885f7244e1baa487ca7d250e153c29e8c3b18321aa40478645121e242c35a91ff0a361b6c9a38709070a0e345fa8b5705220cfc8e8921101a60b4a8d1c81f103a1c8c8c291a2a6e3461429485f70e094dbe2e186d6a6db009417c536b830a45f29b4c6d72693136c8e445ad8bae) (ReplayFast.packedGroup 6 0x3c729f7c21704613a9626393ee9ce33a9418f8e70a91f0bd414a8356a91b05cc09b43cb8b760f2c2cd5077848209e48e44fa9a10a41dc18f8fa8a91705dc37c50df820e04241d050879d6e421c14f90de844b041c112548981f24862a43c04d009607b2a42c4c70a5d520e3558706a44b489442f51ff8d52131c8ff52aba55643eaa40d3670e0951fe263947a90b715ec42d547da41214baa3dc6eb24122002934c6490a8649a2a3cc53d23154d0635185092681456e8ad86c08e6b0ba43588734a8ef05bc0a84825904a21b2a3ac4b922c94c5698a8504a5ff4c6497f54738d3246a2a38c09506b5461e34a9186a3771a6c8dd45a98d824d742d4546f8e0e17e41a44849908221228c8c53d0b2d08261049190a8db09e411c546b85d21cd2a34c4ed09de19cc26791790db5519e33984cd0dae519620a83d0a8c71fbc23554619002517e92688770de15176143834893730a1c4dc545b8b8608faa2cc6990df946fe1c591be905320a443054578b4645d2091c12102461b3e36786c90d01515615c8244a8a705bc36986cd28a3053ca27c12302421a02a26c09301ee02d2a25c011001211a406283db28931f843a55447821e04ca232c6030c22117a22ec4650c121172a22c459088a187a3aac7b70ea9510e1fa83a9026250741dd529384fe4a4aa20c5a3048d50fe0b78271068150f601980ef0e3d163e2c7844907a150ee0758033008a043c395874f286950e6014802503314a4e010801902fa4a4aa1bc419098550d60d48130877f1f3c1df8585047150ce088819d02611d8e3f0876289330ea41dd433386661262a18c55322d91d061dd87c90e8150be0408526a85b0424261542b80f6149aa14c44f0985509e08184c0a84b05140078244a847103c1f754218cca19cc278541f8c061844230541d8f921d5aa0dc17b0a4d50661fd9318a82f1104228861ea82b098c01b804502b64a5aa09c27f08361b542f544e189a61384340541188fa036aa07d2bb10911e1609286808e7f043c098422984da0932031c06300be019411487850eaa1cfca06c12f001202b2a05c6d50681502608881a30261501e23c83e8a80b025405b54038142064aa00c08b018a02bc9778744a7ff022c06353fd814206629fdc09301ee0362959d185234e4aca9fcc8410f7e220c95953f78cae197c9fac707236746cc1a453f384ea08d29eed26327b94a7e020929ea7e34a5c033875f0fc2052400883da9ae3011c0228d70a7df1a8c28484fc8b174c4c2c553ed812203127b1c035007200dc7b153eb880638c29f4c72d103617526c1c4091b054f9e1ba93e58c561bc29f1c0ff01754f860b6815081bb03e406e53df8e9e1d6a9eec6450c3d4f6e04a8192a7b303dc05d53d78c7e1c1a77ec1c51df94f563d0830ca7a7127c64253d184ca4a5a9e7c29123aa19d493353cd8d0a1bba9e5c35906b619d430985c0a7931cf43a953c78522499a9e2c42108754efe94b93bea78749dc3b44ce397a6338c1138b24a7831a7c38453bf9016144a9dec6290de10c8e1748322a75f313c24f8c48a6df184c93341b18a0e4dba058c1b1275e02c299fc819249a4af4442933ea75f14d49d752038c7e480a9d9c0ab08754ebe0db8548a753089c347858ca73b0e2c937539b85d221529bec38d0e1102c60db80b0a67f0e1438587090bf2196c1a85041939246e44f241b1a6fa06dc0d892c520824e6c0c48539267d4e6e62d84c7273941060db81b11026206496092bd27360df41778189106647041438acf23ba4b1c9d8853520814e6e40992c1036e06c4962939b0a7a192462d81430d62131c27f8837275d4e6e0db81b10a6a06dc2a352c586ee4dfc96291a8a71f0414108538386da0d9c4f2537d836e023a96ed33119954aa6113830aa4e318a49cd524f8c562ca2264c4230c8211c21a9c3530d0102c605884c9011e06c455a8c7306fa4e0a264c08f01622ad40d8924f1a160e2c3558a3b030a13249388d070a66326c210852d102649343d58885239e18d431f8b8d05222f8419790ff25520ba4190839326514aa69c09118a4e302c404781b1249e342c2648551156a28ec0c2838b0d5626544cc86bb0a66335c99f8be10286131c0e7881305d207c40f987ab25820c8c2829291065a4b72264c0b1011e2ad451d818519da07d466b81cf8716050c7f584c9039d493e55a8f130b92462c5c686750c2619241c3926707aa49c465c503f84864aa215fc0c1083e0afc39386009023493c91340b1a07e02c404786ab14e22044927c4c7154540fe04780b107161aac81f868d2722279281fc38b0d564e3c8ff8185098e2872058c1b1011e02c455b8f1314c640fc9278a8ca07f165c55885c9231629c433a861305d21a345519267098e060481f53538b92462c33a937c816302c49a9808e8a9f1a4c2a753938bf614a25c0c5c31de502c60d880b117014e0e9c993bc97034e4c0ca9032816306c40d9808f0b2e3c4c2e4918b0cca19d430186130c92499c1ab83d50e420d849d993a9270614ec2198b8101620e1c89f4b81970232a41c39270a77b065480f53bb812600ba9dac62b0dd54ece66a8b8b02860e1c7e85041963e2c948208b2ea7631abc3528d00a75f31942848c70a73b4e4c29541b38d6617220d8c08f036606c455a8d0b19ae0e2c3558143098e4ebc409924d0f564b044428505239e)) (q (ReplayFast.packedGroup 6 0x1ce47bd4135860e04d2adbc103089e5012adac0fd01b5473613e91cc8147028c050861eab67042413e82e4ab63041c261447b8b6211ec1f54229842e08a2ad7c4812b5b03f425d52e582da4b92ab5d56b077510de20f8436a5334d0c1749298ab5719ac33986daaae7102c1f5542baa42044cab942d580fe50aa166c2d50c260b32ad4c68d2901569e325829105a60e5c42c51bfa37e1ddcad2c887239d568e07c922eab4313ec891559f86ca0d2aacec0ff0c0d566e342948090af0a2c42b5599816a1172a75c10f29d51cfe0ab873e8a2b4a5c4058514ab2f0fa4a9883ec8f0b049c3c25595811656528ddc6312375565607180aeab270854122559180720ff494b54c1a98202baac7c553040156362068086ab170244a92553b833e00cc0798f7582b254ea369c6cd0da63dd2ac4c0f92a7d561e0e49524ab0b012497f558383b60842a52c1e329495606205847d07d155fe24681dd27f555f609893050a2555ee94b877f03f9538608194e0aaf3120407e80d8aaef0524abac76307bd55ce8e38144aae31684128556f8b6a0942ab6c023016955aea4e8510aad305f4a0555678b6e0942ab2c1a32aa9558e20783ecaac3115405b54bfa97e07eaaafc0ff016d557683481faaab703fc05a55598c964b1ca4c82ceaaaf03bc21a80aeaaab0234057555384fe021aaa8c15b04d60514aa7c3392a031edc3b054eb82ae5404a75554d83a61af2aa5c08b01c60312aa4c40d07d1551e08f814eaa8b045ca5055438c92462aaa0c4170ada149aa0cc049283154fe00b801f010d54f600a801d010d54660ef95188eab1d5409a553b808a06e48eb43af875e0f42a9cc853106a4972a9bc1370d2a3dd2a9ac6b507d954ce02483a924ad54c6322859ea867057ca19552f824e0662a96c0970132187a002c03504061dec3be874f26320014098552b8b2a0f42a94c2b90185549e13693eeaa4b11a40625523838a0ad40615521838a4fb26c4c0351b11547e01a816308063622a8ec3a90b460f72a8dc53528b154660b886bc890700ec07f808688ef11dc241861eaa2f0fd41d483db05930eec3e787d885870b0c164861eaa2b077c35e551389f6051aa88c111060e04ba156c081010616dc2f442a5854a17cc156550f8abe08422c9c5930465543639687b7066d542e02383fb0b461cb4124c78b0491542601b815d008a101c9e8550782624c142885505891a0fa2a81c48d245d54069ef8130a9ff1f6c94b800307b547ee07891faa9fb07f48348130a9f710242469316a39b04248e654f9858a093c01280daa9ef00e41ff92969cb70244061485190a2396c0d08e629a4334840d681a11a2953d627d8d7ea9e7026c91b4df59b26154c6c84d519aa236f46fa83091aad53c60728d3ea9df0c140b0812ea9db055ca75c10f0289537e2be8bd6a64b537c9928dcaa9d3059c0af8d609b134a5c3a981309a4336240cf8d20a9cf15f42c193f2a9cb03d40738d3e9ab314e41e84d51a9ca35641818d50a9cb0c141838dbea9c703f404994e1889e02daa6fc26504be36e2a5dc0eb01e634a2515d4bb1455503698c872b0e761d3ca06406b803a01ac05b54dd9c62154c71c54db8126036aa4fc40d293d536671785531c6d535e6b085531abd53566d5819d1b21534e6ae84fb1a9553460ce811122fd533e42087bf069d5336a648e4aa9970ad46a2530d828e4c3428854c9a96228e2a63cbd70b8a2f6aa62c0e3252d530e3a180c2a9831ce40fe54bf8ef21d640a254bd8afa160c6be54bb8afa15fc51385c5144952e601180b6a96f05640a354b5804604daa59ce4b1c761afc70154b18afa15fca57ca350b8a28c2a56c34f295717fc29754a98afa160ca53c2790469529624093faa947061c7f5549f8afe16041f6549b911e224404354939c7638cc2a98db6a923111ca29c41107a1352601e8d48a8531044081844b09854b9e2be857f00e201bc2f25261820650a28fdd319293547be3ce82dc9e7319c4334841925cd3cbe338866924c13cae20686d69afb09dc11a42ed9c4638dc27d8d7c825b04b4176830c9a93046404a923691f715f42bf87f9810602042f245d190324af41a545b9884614b2275c41909c304242604053808a014c7744057a3f6144202ac6030c160b4a029cd491a8e01240238f2f1e1e47bc2db85b909c2014c36b94530db1014e6a38d49008e3c3c0248f2f23de16e4270944f00a65284799405389d616140238f0f287e3c746a38d4900923cbc8f785b909c2513c2db8f390b42015c02a86bf0ba21fe44058053029d13ae0238f0f287e3c746a38d4900923cbc8f785b909c2513c2db8f3904663c242758f330d7e23eca488307026e3b7a477c21f05f113ae0238f0f1a8e35240248f2f23de16e4270944f294113860248f2f008e3c3c8f785b71e7216e46a48d470cda1a5434d943f04663c7478484eb1e6613842728f2b11de3b7a8f7c0471e1e0124797949304a200a48f7814e89d71a6c34a949f0d7e3cac47d84eb060e3b7aa50c171029d524e0248f2f010a02041f6802b029d014e029805702da05c47818f332926145aa4fc6bf0b122602a4ec7d3101523be183858911dd526e3be8200a3df020c04091eea93309c41285497822e05ac0a754958b6e16e436b549380923cbc2a885531e623cdc20594070056053c03d91eca92305ac0b78edf060e) (q (ReplayFast.packedGroup 6 0xdfc2f982872bc6089c8c187bf146232442fb87e7276546d635282ef06fe5afc4dd818723695afeb5f95e2ad83061cb1156bfa57a221c8bd56bd8c7a2f1ab18c1872c615ac61bf8816ad5f0dfcb57536785de0dfc2f986ed2d624d9ab5dc3a52d7301f403d8340ad6f1ca4b1456b5834e3a5aa07c57b281e3bca42bc63f10ad186e30d82d2ad6703042644323865e0c8a9b3c5f326cd5ac643685f9234e484ab57c1870fe95ab60908152a5630dac95856ab8f420c2a15fc3870af60afab54c27b23f15a9e03d82e4ad4b21cc96656a3853e3b42b50c63d19515a7e0bc8210ad3b013402581e4a7ab4f54439569b84861ef43d58320ad3300a40c840cf80fa033c976484b8c72212ab4bd44f02a54bc641992f11de55a561b89366ad27106425d52558516495215fc243057d52aea558350a72721cc436885524ee4e4a965c143030a4a44965852aac4f0a1c20f9626ad2309cc129568f865e4402b46c6490a86462ab45cfeb097f12fc91a568981460662b43c57f0bc2392a3c7c78f26615a1604a955e8f47089c9d487a3061d5a0e175869f27eb0e0c31f828b27e95a0630e82d2a4ab190420f9254ac93108cb2453778b824ddc2e4567f81aa07aab3ed2f50295566e315959aacf721fc39191b8acf318f4382563d8af658f292ec63724b959de1c193d6aceb21dc966434d869a1bbaa7cc26f29f1533e2bd94ceace703e406c567184de0b92b37d127225a1afc87e566d8d2e1662958c2872561463e31b918eacd7127493e5669a0da3f740dc902ca7ef1ef4b344663a7ee198c42a92bd2cd32204a3753f78bfa4fdab33c1eb03ce026c06d550baa164562b32c57b084658f2b31c697048159868388f9503523b42b2fc3550c3d5976214845eacb7150c1445659814658e273cc1af1cf151ae352946aacaf190c2cd4437a35a10dab2ac62f0481594e2a18596aca3010401f8240ac9f15ec31c842310811e9e3d38878ac3f14fcb0f564d8d265802b0fc4ad2c3d592e35a859aa69f18a4320934eac9319044205647809e01442dd5645848a1e243af522fa45e0b4ab21c0c52c834bdc0fe54c1811a03ac0cf94c0ac5f15ecb1754b980f652e2993c02b005a4c9a085c0cf021558fe2bd8639108158f631c9254878b00b41e29600ac7717fc1a754ada4ee469ca5656398f0a066275ad0dd2c3a3ad2b1bc7c70ec158d613882ccac6749dc29756318a5e17ec42a562f8d5a2152b16c6430d6e167a41dc3d91076216a22bc42908ad58ae256842908c14e6e352939aac5302ac31682a8ac4f18b44205625884614ba22bc4ad092d110e22184570c3d588e210852eac4354b405b561f885249f2b0ec1010175586e301861108b5586620a85eaac2f175c35a859ea47b009c91e5615aa5a1ffab09c2cf059a193491742218c8e092c110946d0b3d5846026804b03d522e616788b905ad583e01380d8ac1b0bd4af79266ac1741dc2f491c8ac1301fc03e85e904621662b03c6392c0b0f6441d925c90971ac42bd83d92a72212c18f88030a09580e29f80d503d158061209077046149f6326927cabff10843008841257a20544325243a46a131c92155fd9d72404cafdc095017157e684782a31d854ade1778189098e46dc3fa458d8c461a2c2c651db896e476a958c6ed25624adaafbc1852471533e145863b299d57d63128579044e0a141b792550f1a4672af9c5c51de557c620783e8abdf00940148192a2a710848a955ed88425782af5c3632bd551c6055836f1d35025e05c809728e14d9e9b38706a8bb0bac1b1945cabd70bac14383490f7e1ef447587a10d1e089c998830b05b257a6195839cabcf0cbc35286c2857f190415f55398af654e2002c15f00094f762bf93dc80030fe4000556b87fe55aaa7ec15f29f955f60b1957caa670fd4a99550b84be542aa7fc04929fd519e26994669e77014479d520b8842482a438c03f10e1460e3559182a93b0fe4a4e53f182d24fc2adfc4072b7d50ae0e2942aab0f03a4ac3559b8d3e566aa91c0912a45512e074944aa8770564a1d53a1822e4e829fbc5f527ed578e17795e2ab8f05bc0a755bb880e56ea09ac16102694b9602692e4aa230584a88558b81d2562aa92c0e92a495476200951caa270574a89556983ae543aa7cc0fb29f150d60af9434a803038ca00449987f21262a20c15d288d4cd612f9440841314fc10446a18d424cd2ab3c40f2b8d163e20c858e88f7103c23d554182f65502a95c27f2ad1540e20a952aa98709ccab3540783c2540a42dc63910b54ffe2059406909f038c9ff41418d2605023cdc157109d0b7e07382df29861e6a029c04300a5536e07b94daa62f102498b4473881611ca422c21710891e462048790abcb193406a82d6abc70a1c1bf8348a31f15ec8c7925eaa0f058ca8355e1830e14b227bc4c709ed577e926852cabbb1f0c1a755db8a5a576625f87068be717b42f993f4a5a309ec96855d784fa17aaa4ec15d075213ec1de949d0a25575608180baaba71a6c2ce55d1881611e41f753f18d7e0ce2000c04909f64fc4a7f80010ebe0522ae7c08501060934ae6c029029d572e022815d26310b2e14982cb013d5726299854aab8f16dc1f555c581fa12040f0922eab87182424b55c18c9a1252adfc26b2b7b05a498c55bb82d21afc28b55b98202181a8ccc0fb24313dee8cc84a48e73) (ReplayFast.packedGroup 6 0xbbc9618cb70a7a46447898cd51a022e2c263824329561ea485852c399aa33e45598423107a31c461b82ef06fa0624263852f10324af48e08287165d20f66848ceb19f22acc41e92c7186e14f468093b119aa32dc31c81432c0a4b0c1218b8aa587131c38b93cf258e14f40c08d01196e108c1ec92c30a5d5d6667c971d156533e66758cf914713d5e1b58287070618fc7ab4cf9aeca2cbcbac8c71030e5d7c683862b2e8e49342dc8cb72ed23264b0f8b8b070611b4345926d19f15da6af69746aebf2f7c4238c99050e0da40c382eb069e1efc4758535233a4a9c1138cf8a32749dc8c95759aeca30dcbaf97631a0e1aac1488993131e28e4bb4928122de523c0c6818f2eb200bc65b842f0e5e14fc32680d52bca126c17083e70b795da6bb18d07186e5d7c5ef86ab165e46e443691852ed259e465b576997be28e459791b910ea23ac1b9820b0e5e14fcb0f80d505b20e4cb0e8c9903d602aca4b82a51d620c1c735576386ee546abafd7652ebe341c1058377073e5d8c1d0576784f60b92bb2cd090a8220f2bb1c27b2d720b92bafd75f0d1a2f7abafcb8b2ebe30dabb0c62b06ea1bb2bafd26510fe1c8c9da8b2eaebb02ac75b574fae9e1bc2858c37d21615d6e211929d222611c2bacc63d17be5d5e1b9928eaeab06a4759575381ae48649c4575183763c9aba7c62b165d59b69378c36832f131cb3694ab06a221fc0cb562390da49dcb11483d8b2e3404789918b0b922e2c31a86490d3a30dc65b8cd50486485c41a883d23621c8c39387b1057631c49628d072bd32f7c8dc8b2e85770dec17782bb105a0c8416c83612bd14e169c2852aac4b131cb12574d88160fb290bc6ad242d5a6e357969aae9721b437851d9a3b20d3ab91c57f0afa179a8d9d72310d93d5e7ab974b0caa46caba5c7070c9e3d5aba4c8850f820bbca37c6ab28dd5d1e1b5862b050e1f0443b81872e8b1bb432a834e876716ec2cf83b32be15d0e13f8340852b0bd414a9266ae833ab40cf904aae7f3f340df8f20ae7b0ddc37f573ba4ee4614296852b0bee5ce632c8706a7ef461493b84c727ee48d290bc639242d5cde8dc868d2e6b0ba49c957338c524d0ab98c095005d5cbe0f3809b03d55cb627e929107ba0c4c3b18144ae570f4c7525729898e06242975727ae4e14ba242c5790c4a121499645a98d460f6431c85a8ae4f20643bb81d0878f1a8c1e3572583060d3a2c5c6230b16037aad1c1d52b45595e2e183d32cad16a62e285a8ae47461493242a9ae46156407880eb05515c8e07a80ef05514dc693b9370ae43473c9be8b58ae3f0e3454053f9871a0e244d4523986d22bd286ec30d13ed42ee0c39238943f1aa450f4f1fa1ba3c7c15a90ba890f187424382d6a42718f420f93f88edb1f9c3b651b785de46dc909571d830a28e27e9c2ef02861ac47e9483b8d5a20eab8dc62328f54d9e355936690d749dc8d3886aae3319948ea4bf387122fcab8bc5570aaa0594079950cad670f64b5955d9abb23faab8ac5410b915c4e28d97118d2a1b6ab87c1c31e695c363248490ae1710341f657098d72099c13486c2a3a718a432c864f23a63ec2aa9c4192aa5490e2109242ae0f483430192b8ae0b192495c57038c5a02ac905428d8a860a32b80c4230c7a490ab7fc69f0e095bf620c933aadf7507c26d8464adf3124424a80d50a915bde137821d05820932a12c75d0f0e5092b7ac08b01855bce34881feade3108431680ab08720ff49e256ef82e61be2b76c75302655bae05c95fb052e0d72b55c02300f604da9a8d0fb098e4d428c0c50923014c4e8dc8371044e5aac43952538522494a2c6c58d2626037ab74c7c12bdb4934af656e7821e3622b43d22b2a4e167ab06c57d2d0d0f1631883c4ab0f0a54b0653f184d64fc2a91c0912b0d512e0739522a7530fdca25525d8d4e497294cc627275135f610d8d7c823b19d408e482b8d1a4a62414c6272752089c41546a18c4e17149d488290d415b962e28cfcadc7599c07d81eaadc30d941b48ae4ad370bbcb4d882cadbf0df453449b9851626e2b2bc6b72cad17f6409881910aa4af42fe834ea56318ac95856dd82863f52b68c0832da15b6e0558eccadb3087412a56d78c964ae2b6ad2412535140602480450a015b4e1bd8a62aca318bcb2847e58fca1552394c729233910de20f8436ada301ec25e56cf86f62d1a242c41f090920b6177882cad9b0a2c1a456cb875a0f42a55d1b1248252aab64c49f097244d2aedc65d1f614c360ae930cab3f1f841ee51b5830e567a186c30d236a0db4b6489c8861b0c341bf86a505de28ec0c3917b10fe46c4aed56c986d646d2b63c61108c55b1634382ef065e089ca2e83632d561ef2af3c6892bcd0c3618686ff2d8a28248bd887f248243ec50e56c586fe1a9417781870f76576e1a885f90bfe576a9d9c4232bc1445e88b8adf06ca272288bc36306d227923fac49f0fe90c361b091b5061a4ecc8bd47f58fea445ab57c4072631580e1059602a76721fc8d893b2acdb4af444387c1249a131c38393f78bee14ba9d9c3612bc65abc4e651b58d4a1a149b347f5833e1562186c361061a1a248da430d86c20dfc17786a527ee1f543d08663098a1a648da832f2bce0c3418586c50b8604ac111850709e213cc37b8539077259b49d9917b10fe46c43fa96c3830e27229d9c6a505de))))) (q (q (q (ReplayFast.packedGroup 6 0x3e410854d18b06160401d9730817f09bc16280bea7d7024c3ff424584ba0c6412253858c6e2caa70cc5c503a134d6a6881b9037634d26dfc19d23ad2d6e025804f05ad23ee47d8e0316b6386418a857f0b0636fc47d93851c96326630686170afa15fc9f582cf18e2178261ec31f1ae92d6e64c857f0b0630f412a8bdd16b530f647d86710c1a185c33482cf27d61b6461e4c9991f631c461ec57f186a15f46178c99187931c6338857d0afe19a463886d8a5ab15fc2c1826f04a133de67b804f0c1a185c96a8cf78cfa33daa68cd6b038a34e2a65c62319f952a60c48187136d4e1647d86710cd2170c36c9384a92306743d953eb8afe160c9eec27304a14f563bc81faa59f4b3c1b9836518f14b3e5218367140d36fe12a8de09b734b3c4e748fb91f6392c93f857d0afe36fc6828c3b048652f467c8db89b7f19a430293d5235249fc2be8583270a342c5c7833d27ba08d45f18c7506ce33e46df53d5a4fe4f541c98b8f17bb37845ee8e18a7ab183430b93d4a7bb183430b867d22de4f561c982cea763146c99b53ada612387a973d2e71b514e162be857f03a25b94682537da6fa101c2028e28a6fb4fac71c53158afa1604a4853099c62168c6ed52e79b3a168c6d95237a46e392a93fc57f0b06526270dc4fb0a29371670d85891b8948de6f085a31c4d33de67b93c6a17b392c70e85891b9933de0c6818f246d2e1e6b394d11b3123ee9818b8719ee4b9c683827f11f64a7c33d86170cfa42f41bc92670e261b8285ecb870c0a483267bd30329524b9c683827f11f64a7c5c386050cd246a467b90bd1c1533e667e8cf917c542f62be90bc99ef19ec30b867d06ba1be43704cd5ad9e2eca5c3c60d170e185c2bf858304fe09441678cd5184e15f467285c3065619f4302866907262f548d48357164e0ba43478cf124fe20a266ac57f0afa5bf498a4bdd856637c25c3d4a917ba52a42bf858304fe09442be8cd51bc237341219309170d33562be8c2f29522e8c6e6822715ed2f762be857f19ee2f7466a8b2ca64715f42bf933aa62b4c0ca5486d50c2e19f42be86050cd2524c1ca91a906ae382c85ed0bd1b994c265a3822715a14c0e2bf857d0bc14b4e9679303166d4b3e9678c7906ea281a967c36b06d2290a421c843258706a40cf8d4c9b8f09f4b914dc39b8e346421a8dc29ab318542be86050b02356423083d0a17b49fc85e8be8a4ff4c0c1b8836b176549766b48d37037e361291dc273049d210e4218d4ea37f19c433486daa36b112c1e84dd79b7216246eb51958a660f428c8c6ad26a142f667f8227166d42ee6e68df1053e34c2858cdcd1c060c1c6b34d0984e602fa683c57d0afe340603f807d0bc933e61138b3299ab089c6e64cb7801250d264cc5c52c1931c636d841b10cd30de08f94f29717106c2f24b2fa996377a559c417098128e6075815f035207ea4c9c41725a52646956923b24b9263e81e8e97053e41224c6c1d722e521a6838916b0aa6458a41ed0ef212a0a7c765481f8c06570a407c03b007e4274b5190f28f674f5437647a788de4c8c42d410b840e042a3ccd16522b211a479b47818aaa207c3bbd24125391dd631e96fe8e370dcc96687a7061d08ae138824c8267058419d87b30e9e1e04099800f04551096161886886bf13ec7f142f18352022cb21423d80a256320e8ca3903a208f49628c71030e4e1440c92bd0ee908f6683823d249a21dcaf4423d83a21c6c6388a39270a06040c2829515662cbc178837506be165c5c58c371a02095412190bd047a2f7c439886d0d1a109238dca39030e4e120e8ca391a12074463887772176341c51c81d118e2061c68487990a561c6c32c87ba8eef07446388d09249a22148bd8c368e370d8438d8b2e8eeb28e40c38b2f06d21c6e143834f05d62f7a179c2eb236907460e88d092cda21fc9208723047a0bcc683879905e6341c0e88d092cda21fc391823d0e362e2c61b8b2f275a46543bb42f383a228e41798375165d074668481d117160e2461b41d19a12264c4c782910e361dd48b7948f06b619d417b8c3707162acc0c7802f1a121dd461b93ad17be4e9c68381d110fe49043ccc52d08421dde37f8c9883a30a4437381d11a1215444c9898f2cf24ab43828cb71a0218d4397926307ce4f7417196f90b3618cca1b477586ee08f493f8d068e372f7c0c0928106ee341c34691ff19a9150e211929b2612485a213c16f2a29109693b82f10b2e340466a8327186d0ca6174962e864f0ba4263962e85e73424b3687992e9d0bc62a18cd5253a32da0e8cc37107a33e455981d1196e462443f92412e3a16e20e8c1d119a908f61b083772e9e341a0e8ccf915665c7467c8ab30286131c41e838b047a0744b9387770bee569211eccf91566131c41e838b017a08f4297924d110a59b211ec23d1716193467c8ab3028633ac263883d0d5610742fb8421239e326444084ad25824c5211eccf91566050c2638467107a1aac1c58991131a18fc9be888110fe221496092410eea203c28283f905e2090c11e9759237e14bc0e880e502ce1094acf806685e320f467c8ab313222634bac838b02861aac9be88810f560ca417982f1098e4b0419392cf0a0a203c1fc88850eea21fc920863f237e14bc0e880e50bfe109421392030e36099c38f483d99f22acc6758d09107a31c40c48c3706fa) (ReplayFast.packedGroup 6 0x179e208810708ce15b426040619c3a46d405e804100c2013408b93750fe1018670e857d0b0210441e88433236a041c23380610e7656542f38d2c80c33874271857f08ce1e4420891b500821cdc0304745a46e2562030ce231a5a018471b47378822041c2f3c5650981162e2b2964280c3038c019880902e6041c02180bd0c1a185c1fc80612b9635546ba94bd23ea35b46b782150b16368413f82d11ae6021c14f82b51185162e6b787871afe4cd415a82b9128101860b981070afa160c12b8087009e018411a932480c3018412b83f90afa15fc2f386bb2e3a144a136c57f08ce1e44020857d0b0236a42348dab1b62104498a91b507a2345c219803301c6565439d880904da138c6d683f90b1635ac27d95cb02ba286c12b85130b961aecb918db28b1702f402681170fe2077c9d0426d8ce2183433d866909e21584b7f40c788c23874063826d1b2a36a2136ce1d0afa18142bf858104da104498a8107236a0f442198d951a4e50040db8dcf2c56371c5088a0f27623864712426d9c3a15fc6c180bd0c1a18542be8495141e185430680bd092a15f470e826d082a19c42bf87370bce4c8c9708e1d082a226c2e184831ab2162a39bc0bd0c1a185c13e82731bd2376416882b513a909b605e860d0c2a09b4ba746bd8e7a02b2136d49f266e5332063c4611c3a5d6450a80c71c6615f42c0841107a210cc3a2959528021cec39b87510e86213c13686bd141a25046f38d5b1bf2539c09a8dc0941b19c4306838d0b8223ea35ec7450afa160420883d10866565439b8743109e50040db8107262a19c430686bd071a23ec2df85651b9d1af613686bd1bf225061cc8de68d7b138c3a2857d0b0210441e884332b2a50040db873b01c600cc1e980410d7a4b9450646bd8086095c6aa8e1284db1d142be858108220f4421995950e6e1d0c42782af0e761d44a0081b725de038c0198043017a15fc2c182b50d7a2cbc127827104da095c7008dcb1aaa04d471c84e31ac91af6083931507a619ec33483fb04d21cac35e812b09e215b46e746bda36a01042bf85830d7a250402687f1022e09546a949419282138c506c4110afa16041e891b5020e4c543028dcf2c56159450646bd82aa15f42c0841107a246d408393150c0a1af44a084e31b9e58ac2b2974c928315fc2c18d531a96093c138815b1aad0f260ab96e6818f0f4c20a80c701c6039c1e491b51b423472063c57d0b0210541e8843307a6031c39d87472b2a0f2498a8107236a36846e38d1d128203240db8dce92830abc15a8d091a350f262be8581082a0f4405e860d0c2a0f22063c57d0b0210541e8843307a602f43068615018e06dca0087450793125469484550792226c241827d04e625046f582b51bb51d168da8d30818f10541e980bd1a9e36ec063808b12824c540838dc71b9d031e05e83d31b76353c2be8581082a0f442198043018e1d1497780af128246d43a8857d082a15fc2f2933b04ae09e468f8d19006e04d46aa8d1109c634aa6e7c3c90421371e338857d0afe19a42b685e126761b6a4a0c57d0b0210541e8860d0c2a185c24a8d2908aa226c1e489d51282120a6ddc4150082371a6a7c4151a9e36862be857f10cd353e6a782af1a12373c15b8dd49a9f1d4415a8d4e9aab0fe4ade4d4f8afa1054338857f0cd217942f0933b10ce09e46f28dbb026a355427186da942b15f42bf85811b56104498a91b507a2345c21980330116038c05794010e761cdc0db8743018e0abc50a8d091b3a0ad44338d9e942b1d440218db307f628546d684e31a9e1cfc6b594771b4205841359318942b0fec021867b0cd2141cadf84f11b4252f46cd82652b964e846b5458b8b162852bacc4610c2a0f4c30680bd093a5d3e24a8a12ae9b4dd4506c2ed14195bf61b586ec928309cc16844619c3a11844a096fd1b5e15f42c0845507a201fc05d56fd9a2e210c2738dae9283118470e96fd1c82139c4a05339a96607424a0ce1d017a39046ca89410c2a4c5430684950ce24ce42af96fea673358c0d18d2c9b2b15fc6c149419c3a390498a8d9109b6364c05e80410ce2183430a867b0cfa19dc2be85810cd212546c7846909ce5d341e88d95267225046b44d958a66185470e93150c1a12546ca81db0a8d5d3670e80410ce219ec33e86770cd201c403f808326723654b98c55f2b050f262be85810106020403d817b07920f42b7ece1d01fe5bf472057278c6e5202b8ec4fb1b015bfe2e08544879319ec33483c909e205cca9f8136adfb115405d53038db64c0ab72c57f0bc146d62be8581082246d2230c4611c8d553671784691c45162e345858aa6eb05b4aa640958afa160404a845526ea5582a68c04d023e5342230d60d1c3a19ec3348461262a13c46d796cf8ac2075c08396a382f60842230d60d1c3a15fc6db8d83017a183430a849508c159b62af856309e111860eb867b0afa1604334966d07a21184278855f0a8d118630a860509b6158c0bd84612cf303fc1084dc7820a19c4334827d1b8e4c3c036821107325c4ab36c67b0cd201fc04184132ad213c2b21c17303ae459ab06ce1d09ce3902b02d33b2e25236618f88d8a777012c9dd55e9872a46faae1c2b705bd569620b85268f6b1814ad24789816a117a122c15b0632091419c87890f69569633481feab3f040c22780baab1b15fc2c0974ca9e7)) (q (ReplayFast.packedGroup 6 0x4a5a001ce1d000610542be857f2676000c3388669260500168e394ec8007000c12b80050afa160c11a927f2649000e70e8e4109ce000c6b0806129d2001425281351c3a390498a8e2901e64df44be8d930952025469544a98006018470e8e41262a4df4a748d611c5203cc00284a5026a00d4395874f1c723884a0c877d095206a4a1d943503fa35e408685e7836e4d2a252c4a900c238747209315000638a4079800506564df42be857f0b021e44204846707a2139c299843308aa53a46b084a51a561f2c0d487f7113e4c62254ce1d1c824c5403081ef2925000e70e8e41262a01842f380610006154c0028e1d1c824c549be8d7f026a059c2be8581095200d4395806725de1d3c3f0880d0e960f4403f898112fa144c6fa86bb126a501469449359c3e50d4a1d80111aee0f7ca1f93ac8e973874720931500c2154c21984551a5206a4255ccb7015d12a603080031c3a390498a84e729ad031e39592ef1159000e0028e1d1c824c549be8d7f026a031c0308167065615f42c0800308660f442738083095612a43e5931900ae1df43a58d1129a6358ca8a92c303fa1fee0db94768e9704d40b3832b0f964b6c02b808312fa3664a5881a91a4e13ec68995151a5912a67208e1d262a4df40028d7f0b0215f4001843309ce12ac49a83d1010601fc09a806102ce02549ec80b700460224254803512fa4c6402b8d8f1a6e1d1c27d95251ad206dc0a644a99aba353469984691ab21d2c3fd84a8926b04d403081671c3a4c544c08d5f006a015a255ce1d262a018461e93d92975000e70e8e41262a01842f38e411c3a4c549be8005018e35fc001813500c2059c195893512d21f2c03387fb262a139c2558d5e92d3387498a84e708aa357c6ae846927b234ca49ace411c3a4c549be80051afe04d40308167006a019c3fd805709562602456c19f2aa91f2e01b80331ad904d693f8d1c800701840b38e1d262a15f409a88ad130212943fb88090a2e389c3e5941900060f742e289690a6624d24c0c06102ce387498a8e1f009213ec7178d7702de54546c8897d09ce357a4bec19d131122b670e931500c2179e0708c3d2976024cab0413582ce144440287d7026a03cc0788c3d1c3e37ac1f080bf261104d6288880b1ab653fc70f40c79c3a15fc6c1806102ce3874720931529ba031c69781351c6203cc9be8e25009200cc98c877d03fa06dc395874f000a139c02b8d65165e50d40b7810d0299031e712804900c2387472093151c6203cca6e816726fa139c6b280351159001670e8e41262a4df4030857d0b02342406380050bce38e47188d2f29ba03cc27384551aca0f4401a84091c4a0124456c0570e562cbc3a794d12866365a2f3ce1d1c82031c00280611a124c549be857d0b02139c2f38dff1bfa347c6ab855301e6115401a83d1081237ec02480570e5613ec3a78d75286653446c345e79c3a390498a84e712fa031c00286710cd21b740308d0926fa179c7208e1d09ce4c5403089811c52358469580f3012a22b43958df50e9e50ca4c0ce411c3a139c98a806103de1afc4c0855329ae34a422a809527b253546fa8c3d131304446c449819c823874273931500c222b467580f3187a14cc9ec8d2892fb19c433486dd0afa15fc01a8d610d7e25f22f3ce1d1c82031c00286710cd21b742be857f0086179c35f89811c32262a2f3cd2b0bce3502456ce4100c2387439580670e9e2034add8d611a5650cc04a8d92818f15f42c18257018e09ac13282351b79031e12b857f0b06380412e82511bbd00164c4806101d63874720931526fa031c09a84e7000a359209ac0611c3a06a42738d64818f39040308e1d018e04d40d484e71aad04d670e8e41262a031c4c4806101d600cc33886690dba34249be8a2b2b0a37ea063c98900c219c433486dd1a123874720931526fa04d406384e71ac1031e03080eb006638742be85810d7e33ac06384e725b601246ae41359312018407580330ce219a436e8d091c3a390498a937d035228ac09a86bf115a4bfa09ac1351c4128ae2be858108120f442998a2a931301846848e1d1c824c549be857f29ba5834a6b89891bfe04d46c18e20826b09ac03081a901d600cc2be858300921cac3a78135046e37224c4c0611c3a390498a94dd2c1a535c0d494d90aa203ac0198d0926fa01042a98dfd04d626246bf8e1f00921cac3a7860d0c2a1cfc6bb804d03be30dc24a85469aff365470e498980c206a470e8e41262a03ac6fa89891b2a387a4c4c111009236224bec9891c3225f26b9c27f253d35b668c94bd1a3d1e8e34787a29ab7100c25292d90a2135660dd958a9aa706e45064d4f82ce05646bc4d4b89f6015a68ec049008e3762684c16702ca37fa61ec0f329e12cbe71c94f51c49286e6e88c3d1bf128562bf94df1c322f6a507c31729d52836089930c92830da45c945e788aa4f62030c0610bce36da461c27f23f1179e2f386710c1a351c72381dd0ea317042a445e79c8211862af8e4684db160c2c0804b012600bc33d867d03b2075409440c788124652030ce1d08c2031c136857f1c3a119c3c886710c1a0184aa696ff0bce15fc23387910afa1d44338857d0afe58149d845e78afe119c3c884150bce532433891aa8fe30d5c0ca47518bc253242f3ce3108d23892030ce1d00c219ec98a86690bce13c239bcd511121) (q (ReplayFast.packedGroup 6 0x22de03a807300ee01e48f083ab0d561c1495688b70c7a251a45bc3ab22f64e7495688b71242240e14895e492031aac8db403183a200c44a183aa8063265c46b8031120214d434b897911ea229c11380ab125900c60188901927e24ea42ac32f05d20c2a17fc045246100c64b782ff12320eac4a281d10d0e1a7c2bc803112623ec49b88813103a217c9608855120614249488ea5078e1b142aa8501063a0fdc2e7890105d65c5a498c4c712b924661d581d10d3e1c2443f924121f62572481c3ab12320c3448142ff92620eac4a281d1132e01dc03c86870d3e15e403a803d0a4e25741bb93510a120d0417f88f492631ba449f853b126125160e883ab128a24fc4bc86970d3624ec4cb869f007a01043428cf510e621b43ea92770d82141c27984c51f61251601f80410b86574c4bc493f908e265c1d5893f12874d1c4ae493f908e00fc8dd897f13461a2c8ff8962926301d401e804100f224c21d5c3ab133d24c629384ee925b00ec01f8ea091ab15e497c48d3844e51c21d5cd1911a60eac8ee86832cb622ea341c075007a010403c86651a110eae68c91dd00ea00f401f804100f2343c4cb852709de0eac4b1894b253a493443b80df12fe46ec29d43ab9a1e265c34288d3007e1a0c4a1893f23e224b48dd83aa8d07343c4cb8685007e1a0c4a988d523e246ec49846839a1e265c3418945098a010434288d3007e0eac120862128f5251634191dd00ea00f40208079196d1a0e687899723ba234c341869b11aa0eac4b1894b0b9a25fa46ac953128625ac2e6c4c72e350eae1d5894512aa2354a3f43ab8af2037c439886d10ee4b043ea92770e4a25cc49f85090d46131c1e38ea5253613fc2ab86c510aa17342e283ab02b20454b9649738c4651fc4ae491b898e5182469c017002a06dc0c991dd11a625cc01e804100ea154403c852709de01cc0db82110dd214ec21988a7002e01d40db814d007600f40fa8e6d1d26154400d8079030a3fb47f98ff50396151c72784672a0a3fc4482c4fb2a2d234e46993cf036e005c00a819291a7346448d88d312e634648ee8ceb0d0a4ac448249739a26346468789729a3300f402091d51e2619943398c2b0ab613ca689c551132e343e8ee8075007a010403c869923aa34263398cb78a4e13ca61ec62922a530de0e28fa4986719fc27a4c2b807a0104559c6650ce613d2556cfed1dfa3e8a497c52b0a5a131c210892e8ba3174429548b5830e061445a4a1b8156061c7434a159cc63d4c0cf8f44923f247c34b892891ab188c31588d493171a149a0498985ae4b1c128478fa5320d8c3c746978d2e59424bbc0fb2ce124d620496ca8fef063417b93c68fe300cc02194c485bb0ad416e47df880a1ae236ec07d010252d405a44d581d25642254c1b902b252fa136d2f503f5092626a84e50d01017e357940e801f017c007944d2baa113c124800f00be5754227826d1312000c1dc867b0cd213b43c886710cd21b64aa0426d801e017caea844f289a26241cc82499bda039c6a1405f9312003c36e87df049212a401d867b0c2e19f402f826d02520e543f847df80060ee430a860508b64f6471580e91a85092636e8989001e00ec0708003077219ec2be85830cd213cc0bd8569042209b412493f3072e3544124857d0afe31c42f08a151a8a03a471846dd9312003c070956d291912a61cc8249a9ca34ec0748dea80bf00ec2c185812775003e69887f71316003c07680e31a7612a46cf80e100b605cc10881dd1bdd016e00183b90cf619a4279400f89521b7400792d5073235ac6ce831f1b4d003e36e8d3101c612a400780bf073234e2007c6dd12ee1e444c5958d0952016c02f805d000624d41cc8dad1b3a4b9c6d483a909f60f7cabb87df001e092249ac6dd09520e646b546dd92ee262c50d92d50ce21e4433486dd2b1a539ca59857d0afe30ac6198c1b126a2cba50dd2d51436360418c8de094374b5450d497792ee34c24c5cd3101de38cc3fb80e1082e262c2604a2b83ba08424c5c98b1a6203b40718d3b090237ba4c5c9890fee0e643c884170ce219a436c941a931312a46db47f79a6212a43fb89770ada159c6d7497781de38ca3fbcd3109521fdc4bb898b131235ac2b58d7a931736b42b58e349313154407680e30952016c02f8003131234e46cf8da90f2202fc1d484fb25ce0f7c3eb88050a2126262b58e4092ef34c407784a91b5638ac2af8e2e8fef34c407180ef0afe1604ac683f11a7e123471747cb82e608422b0c1732a1d12a602f80e1000603ac07284a90f9652ec6878791017e34bc68d87f71a4e0ea42d189771a26262468a8113037215841ef8763296d15863fb8d2709f634b469584810ac22aca4c4d5c51a592606aba879a92ef03ac3e584a929761e4469780e51a1e02fc68d87f71a4e168c4bb804b186e26024bbc0030afa15fc01f89770b1234624c0c0eb0f96345425494e70f9603ac25480e51a1e02fc68d8d19000652ec3c88d2f0b121fdc69385a30afa15fc69281bd155a078c6964969868a27a23e5c0e50f96351a3fbc47d0fed24d600183b91b8a168c6eb489f8d560bbc0cb47f78afe1604ab947cba7d612a23c8c4191b411d2e1d483da895759140a244a981e237c2001ce1d0006136c72044a5a5de1d3c255423581d650cc9e488ac826b04440dd94fc812b0fdc94b406187f6) (ReplayFast.packedGroup 6 0x19ec33986790cd65a5a68cd0630396070c7d34d1382b6051204ac0490129343e1c3903e91cf18ac47343db82f60f6a09ac19d0269129607584a48953044c2544729850e1ca2684c0491aa9091612e8244832f1aa40cb45a98d0e16a267ac6a92bb132de346931292cf1ac44b347a38c4e1e8a615c6e724a5135602184d48f1f0a1c3c74bad8c565bf250dc16d2b05268e0b69730933f0dfcba443b38c220eca085c2e30215121e3268486907718e441d499786f65a6a097c157025d237e08888de915b03f4456474b87ea1d2a4c2c2732add0106206804092ef0b144bb497f84b2564a4bcc6b32e2925ce07196f492df01147f1496b83aa522208ec6990239259e26392ca84430a3c11048298d1e20a24b1c68928d52576344939a800305740004955807254ca4a9c66b28cd253e00a841b04fa4baa097c10f025d252608c92a4812b03cc04a4943886a203a49dc93b223a1bec49f8949108e250a4a4c227211e08e413b894784ea0e724a1cba513be02ac01e8ec2927f2eb41b78a009277447437d948f046e423cafc829d21ca56e41ac835b0cda182c8d44937a0e644fc0e18f36925f0dd41b889e6869b0db41a6492da366470a494c23b1205247e7f08f35037e41c248acfe1038a3cd2489c189267e4aba3cec6030c12125216ec25b0f3a0b72485c16702ca1b1215ecf37057a3f8a47ad0fb222611ba473c28706d65d12471c48f0912187a46fc1a529dd236e01a80f1037a36fa46bc0f92b0523460018d25086a3842467c0932abd232e00a91d0918f0054aa943dba4e6149a063c033018d00363a487db018a00341ed48c184e205bc93f88c104a21ad4a2848c182de573245dc161060e0cda1dec3a907ea0ef245bc03301de1cb245ac3fd007203cc0b2872a915b11f406c48ab828a58dc1c748a3891a4fea44ec6f7260d225e1ec8ea4911f01fc03e85e88b5b005433986d72b5609fc2d648798d2a13c2407c0eb1159052e12e8319067254040a547ed85d20cbc34b479f9efe06a475c4683804e00ac0cc458d81fa5042232c3ff0775051e01b93d08033067c00c407982ba051a03bc7c1257a493443c92850a5d01d600a8109239a4b4436c4073802a01349884041a94200ac1f6403f862e53b201ed3e3007758741d04019806603ac7ba40178c8620da00ac015007e25e43f685c30032223c0e8803d1276005c039803b008201e40d988370c06184423284630aba130200ac03f002a25e201fc03d127600fc8dd4015802a265c47a858d044e235a01ec8f5002a265c46b868d06e24aac4ae40318c3a117a00bc80f133e1924a3c80170d661a0a00bd65b1176257403a8017029e00c446f890b070e5b7200dd45d044e469c3cf401591ea005403a803f00ee006c01e889721120c1c1a090fc912f006c4a1403d8036005403a803d00ee24fc7bf4893a1c23aac151907c803300c400c8077049a58b234bc68f2551005600a801b8fda1acc34892c50d2e1b8c00b801900ee01e496385c10bca180c30686d703fe0be42688680802b0d843f692c500ea01cc01d8017002a01dc03c88470332006ca4d88e3118e286c473401b802e1fb496280150332006c34188471126225c3f686e9006200ec01f88db123e244c4678421044e02acafa8e7b0c8222d4b2d8914912f1a5c175889d1146225c49b48a3913a0bac01f8187112e23441138ffc913b00c414582871181225e0c396e9069d224e3f68847258a1a5c45188ab112e224c2bc868f05d62274453c6a326a11fb6407899e80d3090c90b401b8d2e25e4497880f114e211c4cf893b11ae4b140188073002a006400d80790156483429a8c2b0c061fb42df80db07d20f2c496822700d1223e2e289848e530da4113872928b9203e46b892f101e23d449488b7050a189c11389471291203e4948073006201dc172803b007e232c463907d1d560a8c8708377111e239c29c880e919701cc018807705ca24a401e803f129e41f47b8830921c20ddc46590e4929f24a445b8073006201dc172803f256924a649489969297068c8034949807e42241bb8697125e18fc4a588a3112625241c182eb256624c4348869d0f3d252e1bb803b007e3a8c01e8f65002e00540d181991ff9252649788932d0622aa4a3c03b007e3c6a4a2c2a11d45250e03a8077127f250c1a0893e928700f401f8303060a3d9249fc03d007e420c1848f7692630bac9fa488f925e0a1431f888f11c658a41c192b30f1924be01888de9253235c315803112161aac46f88f5071218fc346969492330ba446a48bf8d1e4d421d5c3171cdd00c61d5890b006222de34b8978915f0b64397403191ae0eac457887f008200c401f88b712f2175cae948af8e4624c21e4c04507911ee61b895a8875724641d580310f7214d406f899687572464485896f00ea005c0a783ab10fe2214920872501be22bc42388bf112e43ec44e48bf808200c401e892f03021a5401d8187117e13cc2838557124b067c0ce8e6a917f131433f8fb1278e244a457c9672482131c94e852b115e253c0c08187030a24a445f82910e5e0d6c06a839703c90eae1d5917b11ae2494498c997237223d2492c031007600fc8c38925114e0ddc47a822728e224ea490d37110d9246648588d707561aac436918510ea23ac4ae8719129245ec9ce8705124a22ec2fc872f05b223d4998836f114d)))) (q (q (ReplayFast.packedGroup 6 0x24ee624837712762c226f2cc7d16123794a2e87c1249a4ecc5044de78bae5a1a6f2cc7d1bca23346244de58c7a1c1c3558c02978b2c348ee8ac493c73ebc44144f793c62f140c3842109ed0be6015802d05f13786241801d2ab5377e44396769bb70a1c31695fe98b318b47d74ba9884214a42638afd18b22ea44fe95f516c137665f582e91749375e5fc82e91765375684590c121fe3f446e8c2150489373e1748ae69b972b9c3d68ac29b8f2bdc1bd8ad09b8b0e0c1bf8ac09ab746c492081872bc214ac2ff8d5a9b83421487c83071ef136fe1bb87a49b7b5d547bc48318486150a413c68109da0ee40014795a8c62052155cce50b8623346338b27050e0bac1b18627044e4a643d188271062469c3ca834f0556068c5164dbb86de2c126d9c1f92a1936c617b818d06b123369628be306ee1bec4664dafa85a01c46d5cd9f1a9650b41e68e3c9b533d540d68e649b4f0cbc35286c4919b4b144668b329b1f0f2c2cf8935282613ca466cda9044e369c1bb869123364b14a478097046e28f4a388c9c8f4b363c1ce43c186ee1a448d4860b06ae0bdc33f867506b6523c3018daf031e1e9416782d7009600bc6c78d9522f20f0428f84f28f4b0ddc34891a90c160d5c33a804f0f4a36ac2de47a586ee1a448d4860b06ae19d46c887a51b2a23344654daf8d2246a43058603240e064c04d82d305ae0b846ca8d9104a136ae13882730db1369e6d38da9a58a33f26d3cda91b4e4b141bb82270dfe36ac64f8a41291e025c11b94709b571a3c2bc82e9193a229c66c4da9a58a30ea6d3d2c5166522e645c809b05ad36867a18f51033e39826cfc08325ad35fe314945f21f5335617588d4967733541bf8389167535ee075819f095135e607c94068f77061c17583652bc21eecb1d490b81e61b14360890b246517de2fb85f524e91d06aab84350e8135de2be86930d0134968818696922f1a448cf49118c9e196469247df84d21f7a255c25b284a1d1c0618009001612aa464cd4d2c6920be0ed93a08f5f038cb2089728f4b1ad48b7866d0db20e7c1ce85db0bb234fa3c9c6b50bae1a4c36c447d881611f4ad6435185de061c1a8470b830e245a34bc88506431c2493786a91831047638588471af235dc488888524be1c0c3858c950d6a15fc34886e30f26047446283770dee312450183210bae4d8c26b91c886432c046348227233a17e4a418bf4823b35dc488888524be1c0c3858c950d6a15fc34886e3105e1bec08e868109a21b5c2e1919f1b2d04761738d7f0cfe0b9c3858911110a497c3818c950afe1ad434891a90c06591c30586fb1b2235e43d787a506560cfc4658d7b11921a5c5cf86ab06421c1c11d863f0b3e2d0c36a811c919330a446486ab064235149944d7b96522b7c5848af30af21a3c6bd4d7f8e162444442925f0e06325435a86912352180cb2386fb1b2220bc48692e10b8635fc46485791b3e1a3c94c8b09163e1aa49a84d9f979e2d0c35493d691932e144648c289b2f2ebc580929918d135fe6a2839c9af32444385888524be1c0c64a869106c246a43198d770c16364435a86032c8e188437d8d791afe364c8b7928105ee0bd404b8d95046e0b4c9528d869b2b0b8c4658d8e9b272ebc1b78a02823b46a431986fb0dc61a0408e8027005600b405c82f92502437c085923c9b231ad42ec91aa9b1f1a4448686db129e0e7a6c3cec10546422a6bfcb0116522b7c584916f0af21a3c57982e71af71aac9a88b1e9af322146bc8acf0c7e520c5794d79910a35e431f82850e0e195c35587330842300a6bcc9d906de2d0a6bbd1170f82245c0c396c328ba279248bc8850f8246ba488c88527820742484c18706951c2e442887712121c24385864f0bda1bac61c4909910a49ba472c2070745233610383a0919318fca4148c586ee2eba1a6c18706992296210947d2385225634c84f28b6b16d48f1488ba1f6061caee47e9840e0814043442b821213ac9ac84c0876f10ac1db476d826e1dae01482308ed300b469983b68e371da41b08995006e00d43b5862b1116231434688c905d21c6a3b5c8a511e600d401b868d268621cc3d0830f05d224223b4c377230e0d8401c80330ed2244446684210c5a4f143f192772536245a3b4c033007200d43b5876911ca23140c3862d036a1db49e2476b806600dc01c889511161084316828705561fa421d4769806600d43b4876b030e06d23b4c2eb006e00d43d08769061d35d634a851b1adb1acc36d4d699cee3b3427d8ec69acb104425e4939806600e449c862d2789358e17b8d389abf04041724209841614fc1048d5f0ae9358642d87771069357e25888ca9abb1a349554d43867e0cf46a18d550aed356e330834e8ed319543298033006a061c0da94ad0ed13566904929c9aaf044c0e3818a932703c425443eb84a60954042802d07d5005600a899299ef005467b423d802a08f26aac01523b5354600a92e49a9b00549684d4b802a473253ec01514f9351600a92109a8700549a24d41802a4c2a69fc015261d34ee00a92ea907f005441f4d39802a498a69bc015247d34ce00a926a9a5f00548fa4d2d802a47aa017c015005d021e00a80869a5705746a542a18c7e33d214ec2a1053a39424e1cafb162e0db44e14d299d720a7c8444d2784a64e3413986de9a4b178c2954d1f8af21a3c17488529a37) (ReplayFast.packedGroup 6 0xd5c33a867f05ee36546df91792356504c469c41509e5182614e899105c61a448d48b5b128e466c01e8b3b0732232c30494370822234c8448ea3207a06b450148d38df6234c75c8ec51daa162449f8b2891a71a4437d919b16020a8c88f912d0b1228040558c468c130a7459d8399128e1a448cd803d0c123b2c84a912520d606b415189be8c130a744c882e30d2246a459d833f05c2466c30188370c12376c469823d2df1234e34891a9053a2cec1cc8947233600f437d86fd1682280c5808baf11a631225a0cb2918c624fc44e4b3b853a264417182e10d2246a45ad8947233600f430188370c121bec1cf87a50d6a2cec36f8867286e103c5a096f91bb52d067659095224a441c151830315a92cee28f8d3a93231a448cd8947007a46a430188370c161bec4c883570cea2cec037833d1b7d2cee348919b0df646a43018837007a251c4c888cd16ca2cec5a0838918512d064ec8b6f168202ac1b78eb896cb1a448cd86fb2352180c41b803d128e26444668af307122b3a5a4cad307122afa59dc29d05ca01ec34891a90c160d6c37c948f049a04141cf80fb03020d5c33f8675119a251c30186fb23362cec6c793b72d162f3a59dc22721123c2483c836f057227624c8c991167631346368df516092cee5c18af9044e364c8444af997e62d924c8cb3b1725156603f8558928b437ca168559810a0b9214ec6912352180c41b860b23361bf41ce83a1067e07bc14e8945093a437c2b594371816084425c841718461b5c33a86b506ae2d446378559103a46149568c74928b0a741ce833f067a0e8434891a90c06251437c8b49040e07540eb81d300aa2be44c84b49873a0cfc4a286f9053a0cf41d086912352182c37e8151032a523c1ab867505ee2d242b4855f041e064c36b809b2a7a176402a824f13212d2634891a90c0620dc1d0839d067e0a744a28195291e054437c833d042203e402a824d0a92264679b90f521a23f8c7cb82b7063e043c0ab81cb1155251614e839d067e0e844a38691233646a430188370c161bec1ad8991128a546c10880f900aa2d247fe49918c160d6c01e8603106e2c044c88bb3189a31b46fac8d3140d37965b38cd387122fd24c8c3a1040e082c305835b073a0cfc19e8603107a376c6118af91bca31bc6fa879d07a6334c4c88dfb85722d9a6fac1dd1bcf421c78d90f49bb74ebc6324945853a1a448d48603106e25145258b0507162b9a4a2c69123520e7419f8151053a0e844a3919b007a180c41b86fb0dfa376c10880f900aa2d2483e89452111376e2af90871bb629b41b789aa9bb7071c7e08fab053e39d260aca4b030a26fa14ed51b0539302e86f84c2853b1a448cd839d0742251c01e91a90c0620dc37d8c0b182a0e7419f833d0742180c41b854903b60774103805516c62be4645829d1e223efc85182b9063e2d5a14ec29d056e2d5c7d4829f1ce1322e5b183431915334e78b829d853a3c1414f8e56982b3054669969f1847035402a4c0b86860e7419e83a1007a180c41b860b0a8a3054b4f8c231b22334c167805504a202f4ad18c0b005a0fc46fd4cd386862d8c8438c8b99160da459d89dc98470cfc19e88cb2a7e54f40cc9486982b0d0c10380f91bce01545b18df5210d251e37d8239067a251a605cc0b090a285c1ec8c94942f30246088a1719062c64177828706d2222a604c37f18192ff61b48dda890b1214604837f194d1216242863d0c72334a242cbfd06fe3334644848516452ff65fe8c1515da121614384849817308c60583d918260dfc6644c0b98160dfc6554c2398460dfc6744dfba2420d148134df987b25d6a5f7cbef17da2fc43d38bea9bd727ac6264dd1919a31d26e3d0c7220a424c6e88fd896b7182c3018b5a9b8b371459c838d14d537161c4838b14b1322e1b18b6297072b0c1c48ae696c737146e34b53807200dc0198e9e96a32d446338c2706f62e0a5a8cb5116c60e245f84b5187060dfc5a8478f8df61a448cd8ac5177231143c78c8a96932d246f38deb1bce2fe41c68a76969329746f78b391582089c5a94a5d96d629741c58b489beb37d46f78b6b071629726facb3915820d8c5a44def86fe5b7a6f5c389070e2a426f3c38306f60e045414de58d6a591c2dd859f081e232a57cc2531a5e1ad42ec8f2b0b3527ae4f589fb86960dfc60149eb869627ec1c48af913d52f162be8dec93d72fac37d834b158a523c600823713d6089c1b7908893f727ec5b84af986ee2faa4fdc9fb06ee31224fdc34b158a1a448d486fb0c06182c57483c1188e089c844836f13f52ba6a93823905c20b3a562c93b15f22ba4466838907822b1249dcae906fe0dec5e2434b927621fc8d88de528ba0bac6f383610696061c4e04de7a36251744e08365223937966f282e918053796584893b18920ddc6f28675122d379637d8c91230a1a446f4836f1411343e35a857f0dc64a9c2eb936309ae38f249dcb091bca24ec4668d0f189219146f386b50d220bac1b1945d234e37aa687c93b1bca37bc1758d0e9bdf23348648c4c9a1f24ec6f28d0f2192325a687cb0928ba1ef43d5893b1bca32748ee828d16e22a646428d0f180537b6953862f0d221b8c36d890d09a2136c367964d0436090249dcde5161224eca2e91a706c60bac381869124be325435a86451bce37ae6488de98c4e40a26f3c6b51bcd)) (q (ReplayFast.packedGroup 6 0x343c8fb85df09b6360c38d8917074637b46d5961d0d66151423380c9029e4a7c6a2810d01c2349c1788d9516a2402478c8f73026a412a178c20116a21ebc09981611b423c1c1788e9c8f5f3e147b08f691f020fe40b48263008e4b6a100cda902663a8c81e8a3920d250d2064c46700f6055417282af0f5e08047518f65207a03ac51c87790ef61d0c3a780c928123bb26d0cfe720c23d3c81b8da11d111ebe6ca87af209a3fa48308e8d1ea2368628b930528111ebe6de8da11cc21ebc76c4dbd9b7a3abc73e8e5501e604d26dec1a91451365682891090aa6441a100c263026636541008da99f1e3d7c2a98f909b2b365473380f31cb9365607780eb1eb508061008f5d20c23d6402492da840308043bc877f0e86032476e80951db5363e00d8c0b0772000c42383770d221b8c48b8d93292e363a6c9d46512a600ac477814f0d6a1fe26c7c6bb0b0a35f6888909f1a7f04cc7cb4c239e96402c7fd813384c60c1c0994c0b8b2a51b25dbc4b906c227946058bb7174a376c7648ad498172f0c9448ae4976f5af45cf890985de0dfc355870710fe46c44844b419d9e40bc0d18f9296770d2c5df49f1850e222a4f0c9c9128b10840c381970a062b6a48bc33f0d965142477c3b928ca000c99341eda90e07b40f380f9010d23963168551097232b424f92a30c7a107c71691ac91a70ba45f848c1809e09cc043479d9f2e0674839470b81aa4bb237ecd45074518866a288e5010d162616688c103c9086e562834a807b108431f82851f5e205444197390a51006e3ce86912352180c37d8589003600f441b8c6c807b006c2c4821b0dfa1084469803d0d2246a430186fb28ba1f0492695e1106e28ca00dc5890436234c37e803d0d2246a4310870b05d65174394801b0f7a1a7435988d5098e288a385c5890d2246a430188371ba1162610d85890dfa00f434b924d21f6316a2c4c8d30dfa00f434891a90c421bec8cd82eb06c60a1ca2e87bf0b1215e4394801b1f5e1ad431b8a348b1328c405581872bf9086e01e88d30dfa108410d8b011392140e0c383652bbe1c2a10dc6912352180c10d88371609086e10d803d0a0616244e78187201d234e10d879d175e279488b818720251e7610d86912352182c1ad46fd843600f434891a90c16466c1a58c230dfa0d6c5d246fd93c2061c1b490128437086c0c0803d0d22466c5db821b17c6140e348850323510f0626397028437546c10d83c10d22466cafd803d0df6363c1a5421b8df608dc0128029043627c21e0c8d3007a1a448d486050df6466c37e86e307821e7426f95fb09a21a04304821b046d1e761e0803d0d22466c37e88d309be57ec37d86cd0c12260c1ce401b86c6006a1e0cb3b0e0600f4348919b0aa20d2c3ce85490aa21a4437e88d309be1bec8cd84db2bf6060401e891703ae0f041cf83a11afa2d044ec89450c7e4454afc8cf513891e7659d87030aa2234c34891a90c0a1bec8cd86fd0dc6147c26881950d0615140f081d7073e302ca0986cd0f3a1e1434088ef2b2d2cee466803d0d22466c1a586fd11a6137cafd81812352180c37d81951676487c69f4d87a6da066269fcd3f1b0e2c8c5828af7098e162417785d09b0f0dbcbae4d3f944627e44e78a07098e0ba41b185d09677075c41b8b41139e281caf58a3291a71a448cd95fb030200f48d4860311a61c4c59d8d87069610842968819249a4af434b88cd032a075c41b8b4113f2273c69f8c749b1f2c945148ce328e1361e3488181007a466c6c38bb78d2e349492684c70a5a10845db4d8796761a444698713233657ec01e91a90c0623340ca81d7106e2d044f34d3f850e483a645c34b1769308e01e869123362fce1a58ad68c133e2488c8ec1035e18225b2c4b30962021a304cf892232422c6c3860896b7496c7c44b4196823a4482981af1ea92d066de81ab1b512cee01e913e940350c48b248d38df61b7c34886db0d6a1fe4ad586f911a61bec36f86910db61ad4433839c93e3245c0cc414b89f6052a4c8c49f1425251e31b8bfc848b3e948218245209d24ee177828723811e965cf87a507120f045a1489d93e23084577857917f9213e1c489d88fc31ac49a847a5975e0dfc5cf403daa3600f23c7cae50716291a304c30913751626b7089ce807b182488b803c853b0a8c2c48b28807b1e3c14e89470d22466c01e90891d7244b401b82650f4a50b425c8945082e102c20883f308ce0abc36f91272246447c1cc804920aa03ac0b3941900ce1d1c3f0884f2a3a3c8416290be8f4b1e3c8968691233600f475c89472112182414e91a90c0620dc37d86fd224a227488f84db0f4a338a44ec4350b12324c1bf8c008f4b1a448d486fd0dbe0e6444e478f8c120d0c14e86912352180c41b86fb233609f43c7942d0bca1ad4b238d951a7e1e94a098c8b260e2d423c7c9470d22466c01e83f308361064207841516a61e3c365893b21fa42248928eb9223e448c893826301de10d402483a902d2495a49dd1170c111e3e14e8559082a176420c841b00e209f42e1860906861a448d4860b0c0a180c37187a507321e3c49d9639004a026c49fc25105ad24ee1a289470d22466c01e893f1d0e409481582a3086a24ea3c7c60906860a7416c8691233600f498391251d72447c21a878e927f42241a28ffc8c130a7434891a90c161bec4c88b5b0c12) (q (ReplayFast.packedGroup 6 0x23be3f08afc91a72bc48c88aec8297052c59689c706fe25120a5c6af272e204c9a896c11389017e262832b0036170c423837706c2052c5948579099a086c34783af0c4a234c6378ac300be2b9a469c42111a626f45608af1030e533a469c7e1163a265c56444cd957e2b74569899715a90ebe1758dce8297131400d80c90266170c423837706c2052c41b86350c920ebc26688d305d60ba45f78c6e91a7219c3d382ef11dd219e5ca82ef17491336195801b06ee0d8443384cd0af2189c4698b95174a2ef44cb8b3c91a71e9c477828711a657fc4e848ef9bb65c0c4ef47a7972e2e743d38b9891a7265c5ed44cd899a2eea433c32b00360ddc1b08829099a0d2c6238c0106f62dba266ccf3195a1e9c66543af865613345e983af105113366108ce116fe265c63143af85d6234a0a5c84700360cf42f2807f017610641f984cd2ac61b54064833f0d961b8c33d9537072a0e4c195813306ee0a640a5865b075e20f610082ab85562f521d7c01b06ee0324099832b07260e5436a86e30cf60cf419f86cb2a6e1334ab185e507e61064423807f01760a640a5946d05f2280c05583af1d990be632d836105d60bbc4f28b391c0a2e8a0a5d46d1ec6170c0a596db06c220f20a5d46d0b86052c0db886716a20be40558e651d763a9c7488e9d02be012413091fa90cf0d841d780ab107b27944148a30875f20f42a98e9685f30d844f2882914490bc680a9019086a3a020a5c1950a92052c5a882f1203d052e500898e82671a4429a851b28d10326423801b06ee1a44371810b28ca254c0158133019214d428d971309e21ad43fc813682671b2c47740c98266006c423810b28ca009c05c802d005610541d78953126a032460583b900060ddc34886bb0dc60be447786cf0d3a1ad42f288670ff201f41398137098650841d1938b02962cec5628299059a077406a8d7d213e089c5db429996760a644bac97516e627ac59e497586f60e0c603429980360ddc4ba8b5c82970e8c00d86f70172170c1bb83610d761b8c0a587af090a0a6430f8635110626bc4ec8b61158602ac6b449af96c60a1c5ab837f05de276c4458b7c910725d41bd8383110615ec61a497580360ddc6698dd092132e0c582488386f60e0c5b18bfd13f1121615782cd017a077406a8dc71bb6121424f8a168f5f1aec5a882af059a077406a8dc7176e376c155837f1849052e1d186bb0296135e15782cd03ba37520a5c01b0dee0ddc37182990c3e18d408e814b02ff1c1c441887f264246c40bf8d96829728f40a58819257a0bcc63a414b884257845d4411d9676006c1bb836113ca2f8c383811d10fe49346ad8ba88267211c085895300360ddc34886e30d6623ba085d2a709b6211c6878d8309ce47dc064801b18160ee4001837706c21a44371810b02960e5436584d705ce1ebc09991dd106e17249c686350c924d6c0f293d9121224cc6228ddb13fe2bfc1e08c569267061c514491d8346067c7aa49099212236c7fc901b1f3a3fb47a38e812002405c12c83f92875242625c8c451bb627fc57f80ab1d05236e47688db120f2ffc1bd8b6c91db2bbc1bd8aca91b70a1c1a785df8f7e1f0492695db03db0a1c62c41338dc61a4400d83770772000c953814b0d96135c3d78395067e042c2ef91f70192105442381331ae61bf4068c1ed03ca03442a246fd8a920bc4819414b82164a9c26d84e70bbe47dc4238d0f0b0a032400d8c0b0772000c1bb86bb1bda1a74359813302c61e5c100814b032a15241788c22829710540a5929f040e1bf2100cb51276e08023cbd1f719dd08061008a2d164e33a463385038af62ff2100cc650e0e21fc8d8836102fe27944848b9a82ff0baca2e89e082c7006c1bb8bb9191e27ec622414b840a05fa099c8ed126625d44508907123a10841bf850282174a9c26d86bb0036211c6878d8309ce18bc2ef91f70b0a032460583b9000610541bb86910dc6058c0858ded0d6615242a281b708ce04ccafd81d7074650b46ca8201021a236c0cc9689004a20e40a58f5f0aa63e3a099c133072e07940bf969d01f6021a099c6bb0f2e038405d84c3135e04cc07980ef01d203d474581dd1ca504ce544907b02664352544c0ed01e2039c74a81dd1cb126be4d78e6701da3dba4d7c0ef01ea397a3cbc1b70d760e8c9f18205040e07748f089af0296420c7589109201a43643cb81a3053e27120a5c13302c23eb483c90910296425a4d7cf771f163d347b58f911dbe3cfc18a81692855236e7ee810f1f21042e6c184e709b6302c1dc8003082a0cfc1c983950d96135c3d7935b03ca5a749ec95af1ae6042c070938d03ca56bc46d8fdd205a44e4766906d21960c7c6bd48db91b64124830903d1d2e3fdc7af8fa704c2245e0d183c891b7154c0b390ef1fb640ac84a91511f1e098402283f912f91ebe3c28d8682c71aec6be8393072a1b2c0b18785032a5cbc0cc416392de45b47cb909f22b240cc89f907321ea058c1fc826111b5048e0558a4e8193006c60583b90006211c1bb86910d761b8ca4b80c902464f8439089171b2605446f6858523ee367c359854918460bc45008d951a7e40ea178c135135e061c5444135831206144ff41238a42048c0a640c9908e006c1bb86910dc6364c6c781e303b6077c0db801b292e013460583b90006105442383770d221aec3718585254e) (ReplayFast.packedGroup 6 0x108434b924d21f614b44e2818715f900f659d814b0c5a108434b924d0a5243ec32e803d16f1052e59d801b1ba20d8417c828706921f0492695ed21f6288a08ec05f0192211c10d811d0402340414c80c900be086c1008133108e50dc0a542018d2218bcb268bc5005219cc364948d09e5052e10d80c902661fe40a5821082c700a409b414b803651b41578847019204cc08e8b3b158a086c9f1839706ee274402f83610d221aec0a582ab0d92147c2f28273059a07640ee80d51b8e2edc6ed89eb050e324c6418c970c4e59946f4414b8ff2211c00d80c90266047459d8ac504364f8c1cb83770b8627441b0812b026e00a49ee82cd03ba03545db89eb0f46324a08ec14b0036086c1cb805f019204cc42383770d221aec0b195ab09da0aac37b948d292e05cc01493dd2c9a51b408e82cd01f250dc1858210823b170c00d8377108e03244e8869100be058cad584ed0dee0aac10d948d005259341008361023a37441788b8e82c7052c423801b04364f8c1cb8377019204cc4e8805f0d761b24290851f178a1794a36807d04e64e2ca1b81630616080400d83770d76088400d837706c232542bd82f118d23744580862700790bc614596cd02fe4af41228dde844337540eb82f113b2061c5b3420180360d8410082211ba10c2e15782cd03ba12146ea422196c60a1c0bfca3d1116336208ec01b06ee09149db820102fe0472100d3b700360ddc1b08883135e2d9a0b1c01b27c60e5c1bb83610d221b8c0a781db03b20104a2782cd066623ec4688dc3276e2edc44189af15f2089c5c1414b908e006c10d93e3072e017c064813306ee1a44371816304420aac36485210a3e08045e285e5029e01f4a27943702950aaead584f2840304cc42386c9178a147c2f2807d286e4e2c13982ab28da4f8c35d82010f5e135a100c201048b1aac35386a9182d052e64c814a8443211c00d80c90266058c10d805f06ee1a44a4b8173026e1be4014811b099e4f7411082450ce21ed426f86da848b04cc09b84cf023600a434886e32a6e1b3c34e84ed0dee593441e4221908e006c9f1839700be032409983770d221aec37182af19321b3c27686f72c9a51b437e8207286e0b340ee87af1ba9086e02f801b019204cc42383770d221aec1d1827d043619cc36484f309da525c37b84c5048259346d785b50eda0094014821300f60664172830b055e15241108244898b525c13e86bb28da17943fc8559083204dc37c82af0052094418585490dfa427c5009043042a0912185c1e503ce03542a2421b84fa31c46f692010bc9017e00d80c90266211c1bb86910dc60cfc1c983950d961b5402f84f322f254dc00f80230c2e183493f8d07017220dc16788c729260a640a5cb5111a1017e36a86cb00360e541c9833f067a032409983770d221aec371867f0cf6133cae3953709de1bdc02f858510ba343c120964d1e76549c0108025119654bc0a591dd059a034407e854922da086c110ca010df9086e832905f293a3e920a5c01b06ee032436a833f0d961b8c33d953709de1bdc02f964d004a54bc4238d0f099e571c26283950266170c0a589d1106e172431a864926b6079405e821b05d60bbc43387a71735086e6378dd917de08841748baa8297006c1bb80c90daa0cfc36586e30cf654dc27786f700be5934012952f0d2219fc42e88471a1e3cec2c284cf2b8e13141ca832b0266170c0a588370b9218d4324935b03ca02f410d8c6f1bb62fbc1858aff13fe5c0c622430b8442310c6fc8c4084433ec440a87ef25764cb47798b5e8437211c00d813309720d8435d821b1266061c1108801102a1fbc9968a08844328444ea899713d9086e10d88db0ba1086e816821b1fde3e6ca4e8ff08437154c815414b80360ddc06486d5067e1b2c371867b2a6e13bc37b805f2c9a0094a97885d0042232c34882410446211c68784cf067a571c26283950266170c0a588d3043608840688549295240ca110c2870656006c1b089fb276e0884a2e87bd257a1e84443830b0c9e1c1a110c37f0706263c4e9421b8036211c1bb821b167631345ae838917d5086e00d8377019204cc36a833f0d961b8c33d953709de1bdc02f88470b86343c0a58c6f2c9a009405c84c5072a0cac10d822116d61eb45fc422198de280c35380ab2e06080475f85531d21086e00d80c902660ddc42386d5067e1b2c371867b2a6e13bc37b805f2c9a009405c84c5072a2d4450180ab2e063a5c2a98ecc82970cac00d837706c2133410d814b18de24246e5414b96c627845688af7132e2cb202fc01b0d9613141c9884706ee017c6c892c7029608844148b2911de279456b8ad515ca2d244a248ef8af2006c1bb836104361a3c48088ef15cd24064dc8b63120126e657b87e1164524064a289bd13722402414c5c304420cac00d837706c220a2110c01b06ee271c17c88c4829719fc32382212c8e34cc06688ca80bf006c262884706ee017c8ee814b13a327441d78ad305de2b524e8c65f138e279443388c505de2e744a38ba2938f0bac1748bf482970cac2e1801b06ee0d840a5882991a620a4634828700360d844e38c931466222c66649c7850e006c1b089fb1462263e0c395dd2d81234e1b089e5118a0a1c0c392c9069d052e00d83771652052c4f28ad315aa2b940c3837f1a49052e2bc801b06ee086c34788d30296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c19781d085e306ec61b429981025a9a146c64d2df1065e0c3819684430a1c1758187069e1f0492687ba843714946a290ac84032c7caf18cd883db1934385417f830e0d3c3e18fea82973d1c7f681a91d0104ce82c8f87033a407208ecb631211032610f825080430dec4fc401b8036211c01091f70a6a146c09980c912a61b7c43c839522f215dc015945282171acc9ad85c8807b06747cb4021804200f49ad40218366008202ac18715190086010803d1cfd008601e854900360ddc0ca8055067a0cfc1c9839502a2008411c8fe3206643d4839909f038e042c08e837f030e264a08eca6d1516089c60a410b838e017ea548a90804300f402a833f02a2017c00d833d0a921a4431792a71a1e042c8e495270462360c26d83cd0e360084109916d1196038408e8fe3063e434208ecfe302ba45dca8590d080ab1a4402a862f254e343c08e93490dbd015601e854900360ddc35d80550dbe1fcc0a58fe322ee15240ca91112066071c089955082971b7c3f980ce81a30a7c5284055807a152400d83770dc60474a36857f0d6a4b840a895371f2e0154067cfe3062e444202ac549032a427c7f191112066071c1838a6a807b211c00d837706c200f48ee814b01a2086c14680550a8a0bc4067817f1bb645920bfc37f181218f498d889c819f033c32c864f0cae196c0bf8287131e27e43f08a2282ff376cb818a06819f15140678ddb176631846368dd71c5a22fa067c28702fd0156146821b007a4774068814b108e006c1bb864d01aa08840f686b5023a08049768055019e0b3419e96f30176549c1d189a305320bc664e801b06ee27ac5d2837f17290a6600d8377053230ec614857917ea30c44a389f48533006c1bb829919fa0dfc634429980360ddc2bc82f1044e1a3c17482990fc202ac4fe837f14450bc64f280ab05321e9467c429987563a62146c03d23ba211c00d83770972193406a82210d6a0a3210dc14b0036211c562803d23ba0ddc0688b290af20a645728af704362c8a14cc2990af20dfc5768ad30d520ebc45f42998af22b545738afd04370ebc34787e08297211c0a58bf3043612e489a8b25093e2c4a10dc84702962fcc01e91dd00360ddc32680d50442034434e86b5165204742bc862504020b4c1418b33270a278c383414b807a4774423801b06ee052c32680d504421ad410d828d823a080497680cf04830214261422181aa193400d83770d221b8c110857f1b22591c120890d25c2176c310424187260e542c480552cb1088606a864d23ba006c1bb811d0402243419e92ec843700f40a591dd01aa193400d83770d6a047410082d325da0a0c30e833d2df20f4c423801b06ee325410d8c7518b6497c263884c84372cec00d8361043605fe0bf82eb17c5086e2bd8b3b0c5a497c31b89e284030e4c1cb82e105c61b7c290851f2a7e3514a9e81992d3907b606a864d00360ccc93e861d085e121c169870d0726243436f851f2a69052e0a5803d23ba211c00d837706c212e489a8ddb0a8a2cec06882871c2e13dc175945d0f7e07b44c8817f0e5223920f6ccab2d4207b20a5c03d23ba211c00d836108ce12e41008287226a151459d8e17093e18b4909814a8403211c23384b900360ddc100403d908e006c1bb821b051a12e401e82019bb644d201ec201043600f4423828d044209046458bc714265ba4a2e42418972090414c82f106962cf2178c6390af60a1c316841f2c4e1ccc3df92bf28ba11bc59f4299897209045c4403da58e00f2120c28700360d843208b3b0c5a107c24f8e0f108249543df87e328ba20b495189dc8443211c10d820100360d845f9822115be090414c8fff0f7e1fbc2378b1e853323d45644241851a0904563428d84360a3401e424195e6006c1b0821b108e2fcc1108adf1ffe1efc95d89971de60cac2e1890d0d6600f2110c221043600f4963828d1621088610d8201108e119cb64421b8402211c00d837704362b141108b63258e0a34120829911ea2b341bd8af085332b241bd8aec84832b1c1bd8aea8443242457e92c7051a31bc47a8afa8437086c423801b06ee08845ae8ba518862fac6f592c7051a31bc4188c408443086c423801b06ee08843598837051a180c31a824116ce31a44628a03263a57d2120d6f30d222f1402f93688443086c00d83771bca3742068c01b06ee1a4431792a71a1e042c08e91c909b60f3436f833d067e0e541188021004a00a446581992b8e034210dc84704360a344ba801b06c226bc1c1837b1875086e1008847043618b4143801b06c20884120829905de2de421090fb111620544eb963f13a90a665a68b5511ea2d3a120c62d050e0e0c1bd8241106e18d414c8c170a0627ba14cd0fb102a3ebc2bd865f111627ca120cc35183e23d4608422180360d8496382f9135e0e0c1bd89f91116307a10dcb7106f6300a100c84700360ddc1b0820116a220dc963828d0c6a086c11082990482241a14ccc1306f62dda120c2870842131c294881503da15ec32f898f144d08864ff8c57188a376c1e0421b91da2bfa100c8470402052c592801b06ee086c632414b908e052c647421b906e18d45e9834b0bbe5172100c7030079042e348862f0482042c915414b80360ddc3cb8ce517aa319c5168729164d00f6423801b06ee0d8459d803d02962c1456889cf16460be4145888a8297) (ReplayFast.packedGroup 6 0x26ae89e8fe103963cd24d4c9b3136e26ac18689a8831b06345624aeb8a822baa26bc37f09ad2dc61bd8dee92770df449d48d782da235a45dc263117512960d484a496df1ab4b034b6d82ae511a27ac15709e92dae0b9967896c709dc11842dd808e0b7203ac41700e92d863469490818f03ac06347df81ea1f7a3d9c68d0f652d7e743829f1ff90d4e1a9819496bb5ae43034b5583d6584408f802e96a3211c05d49bf939626fc18689bc969f041c2604b4da1ca3f0c18b90d887d716dc1f543538dce0d4a5a4c317062a3ee244fc0ef113d2cee79b94011da5283e7c79135220e283c7ed4b398c9a5a04ae04b2d82be04c258ed02f1f2606748374a47921e499a16bc2d712064ff2458c0351161241e028953107ce241a243ca75148e29cc536848714b12c466d8813695ff009405a4afd921e0d6a57dd0af20e52be607e921895ef41c4768819f20612bc607480f51e2d2bbe299857295bb03b407790ee944b2b742e4479f8f3e4152492d32b124a28947a64aebae2a2b768c5867526dd2b5e0d681ab1cd50bc6178903295ab40c47ca81a31da12b46b9f9054959b086430f4acb9f8607048724ac783523aaa562c18f15870bd40174abfab720e8a47dd2c711f52ab60ce81ab202505860ab81611f912a465398a4706d629b250bca1721ed2a2e32b87a495130a641d24a2d9a6a49724d2c6511349289e0d181a51d71110e3389445088528960d48e86942f42a42d190ea942b180cb6342258c22180c08380ff04492836183833693ff0c7c18c91008c3b3f547de83151f91089630e822493fb05dc43c4915922a40c24fdd0712252068481849f393da3fdc7d381c720b927b64f6902303823e824f6c1bd23e52626038806d0a4d12263258988884b122421249eb83763ca2261c4170985278e933837893c309e49b048d391a6401a4ebc9d1209126d64da907093ab3e54838819d206127467b8819d200d271e4879444921b57bc90381931a722432255c42924b110b60ad84aa8063182c01840a5885a02921d9d1bb0766496237ec9930df90ecea9383b288b7181430a845a8c3b136ca0f45239a6e1874291471ba91e36c438d49c5852e00ba4dcc68528fd12ae18c84aa936b3a147a4819f1cd11bf60be83408d9326ac4d3836713691a9e37e86a70d9239e47a049af86ca0dcc5fb4993810a50ba421c8431a2e4b0c688819d1a2911bea4f846e816f566405b498f881a0fba4a3c19d128d25f60bb82da8887110c5594975aa8e07aa4a9cfc521f20c7c855494b94960d9c52a494790ba41a4a19494582e2551a4a1c0252d3124ce20d9294912724cc07888929267224c07a80ed1d29244e18b830715a5243604d849691cb2394131826b2135221e18b831f2165197e32f8886921319b46194907843e00ba480c5e90bc209e4b2a442f892e0ccc21783ec91db011447648fb8c964bb2477c1592cfa07ea456c09b11591e9e12b93ef0f4d23b602480471f6d239684082652219236e027826f010d234e82481b91f85234668c8f2920ba06fc7ea48c381de038c79848bf838e00fa45acdf31be21a0244fc7530e7a559244ed0071d56250c8734691809e021a32fc65f0d22070c0e08ee09127224c07580f31d51224e74580ef208d221e7fb8f03038a3e9a441c6b1256d21e620d85268677099c19d4755a05641ac0dc8fda867705843aa833a813f0a4c04f82d090cf112ca81485d82be07ea27ac10f02910ed61da84f490a30114695484d82de551a41ec0c50e864f52030c04900c1176e07e85da9053040c26147e18e9e22d21ddc6932391001e0af943312fa1d4c00387d307751f0e0af819d286606e4aae47bb8f364f7c39f47b58072495a08ecde702391d061fe83a90e811ebe302861508bd1eb6234958b0e7751243a540af81de1c7c98c87430e76552c24f80ae8f4f1e9c3d6826904b642d23d6c7a72142097c86b47a784ba09ac13390a68f4b42dc12d90d88f470c14184907e818707ec97b80c28f2f50741de4783ac3a02d4318952c8f0308f420d93648ed315742268d9e8e670b14394c26f04990cde0ab8317007e540419b471ba71200ba265c50909951c2e0a183228dfb1a9c0d688508d9f45bc615948f1ac51b260d281a71cb91a9e7478a148d233e747f681bf1de1197e32f81c9037a071c771465f955a06ec0dc8ee489570ad425542f18cbe0bc40dc8ee68cbf3fd41788f0080230adc18f84aa801345fc00480110e81196e8b18ed1086a453232ccf1708d243aa32bc26304ce41f2328c8930c9f3c6c694462f92963aaa313c30d1479188628487808c3b0f0c01745df8c560a1421186410bbe210440a88751002194c9da45df8cba1944a3d45db8822130a2e8c14f03c9148e3b4802e8437148c10d45ab86fa27e22cac4c725d24a722c4c1012ecd14f629e95428a53131c2d545259a3e21fa281c421122513de67b8c2a89af062444f44cd82f2041c46344c5a34e4614177837f28dd121e3158f56845f0a1c1b59182845b4e6493240ad82324f6a00ac04b0029017609787530e7a1e0c117822d00ba002c0564219843208c2242c403141911be30a860d09290f76234952328920f72050c09b01420b4a1e9c03528190f3607c81dd2a0a1234b0743af80a2103c46143ab889657521a5c59504650d2627d810f2af90cfe323961686171554485855685f3)) (q (ReplayFast.packedGroup 6 0x31bc31b923510fe490494e9235242a0dd44e1452586da149494e8817249a0dfcba38af28a4b0db4b588c0c85e7149466c899f194a18f462f8c1d06fe1aac383887f23620bcc5e8499f98b6328c1b68bc48a4b14944b649718caa05fa2f9c1a120e51496292899f0be6342c3588ba718a618f44b887048be717cc63a836d05de1ac40e88685279a21b493b8873098e58c22f9c6b127464d1cb808c50898b13142f9974a974f0bbc593c37f032d2b8e26381871ac64a724cfc99f15c630fa2fec4c7030e17f2571cae317ed17f62fe8d7a95c7303c38c887f248235ea4cfc5250d1e30ea2f1c6850bc64a724b8c77710fd1a3e9a381d08cc701ec6b2452f982230bc699929c8a4b131c34786b10d6a1a5428d86d70bae25c433184230a4a061c4cf852f06d22b8c40945258d6231e463585251761267e0c3852f102649344cf8cff19aa2fa2331ccc118a62f2c657837f05de0d94331497192e24a749268877110a037c966871917b125c64b88cbb0e6205fc627497186e60db45d345258a4a1c62347c6b50d2a146c36b85d712e22fdc6078c3f17424bec616818708461aa41b2868f17a925c64b88c3b181a1aa431e928e92e30db44d7496d9452005e5938017258a2c9cb468c65002e25b46548ce7108e15ec31c8c8d17fa2c924b6d2c7164d005e593801719d6331467684c712da339c5e9857b098e30944ae96a49003131c6de880092db33b4b298ca9100236f45e9413f8c62364a00bcd3f164e1acc93486bb12e225b46628ca9098e108c94e881510261fbc95d92c1184a1ac400b8ce70c720f6490b885b0b2a5d6c235850504be101c074813f25b517fe376886d24ee061c296852b0bfe19848ec4bf38cea1b6a5eac5fd0a5d2c9e5148bf319c623346718cf1164e18ac5ea9343184e33242638cf117aa1a34358973490571ac44154dbda49a59d26d7c68d06e61bb4415886d0bf658ca6d5c57b105536a63468c3c9b4318fc9214d93879e364a6cfc32f196d364e34d96009b1f03a47bd93ec99c72fcc6c78b2517a60ddc902948f0dfe025c671823728e232326c7ccc50d5233b4592862b06ea131c9b8974a9b0f1a348ff4d7d898e17f47f5417f830e05fc2fc968a9ac70bac34485fc97e7358c5f94d7b830e58926b9c4c72d81358e00d8d62992f19c464b4d6991e2493c3764d6399de31946768c2506da4d9c3468bd29a7f31940c38cc519da3194263852b249a5d1c5924d378d0a34d68ad93cc8bef17dcb454d33a49a21dc4784d2b9efe41540ce90129a53009441c82d2923b4c7c82446f18bda1bc20a5c14b123a3a440ce8e648f3b1e748194c35986a44a2692c4df2251347e85f82292111346626f917292eb25d40f44d158a42147c6a2484d83d221340f54d11932605ec1a0442d81ce10b2687c2b705724292066c839019933e61c48cf499ef19d41404cf38c1e186424b4ce9a01e3de40d18eb299cb271c05d43b5ae16360c1da4ce18d5a334e1ec8594995b038ca154cab83765002115c22b073d319e7ee906d205a44e4884831718cd326612e826721510ab620782ad11811ebe00183b90f5d325e334867d0cf6209a649c08300f61302647d2812ea5322e6458c71038e3b9a500ca0120e53186630905718c23fcc0e48efe991707246384a9181220724ae1494b92962a42605d527181531c6793901f038a3f42368c6d1037a5d42368d01f03863bda365c6d10d961a02636cff71e06072482e4c679fba35ec7664c63862e344a630cc61203606ec7914c61837a070c77a494b92960d8c1b88a8e837f3c9c7e881bf20b52fce5f98cea98b31bcc1874001862e00021d8c3b128a512a607984a898af19cc2764c4d87160e144f44c4581060d02621d129186f41c40d68ed0986b41c40d58f949867445c5014c23a22e2c041b78bae936f27649fc89b69843290c49789ce885710ac25c4b93a59e2ecc1b68be8935f26bc5c94c17839a279451d83671405304e5808371175d302e10c82d0907b039441e4bf99fbe0c7c86642419b3e5ae41208340936f26dc1c389f88497092c1684a3f86d626fa502ca0517f228fa361c69f244a1b0a604c7d51b4e30fa331c68f0cc5301e92291fe95c72ca466a8ae29807407c7c481a31d813006a2680b92baa026424b46278c4e0742236c68508d9189e501862713e92ffe8198ed303463e5a5fcd0dd148526464c88a0897e733bc632830d184928b664e849f19750ad615a82b3056e3bba15acef1056a40024e2cedf056a3daa094c129052a2714933493181fa1302472cfd71fca168c7de47a78f4e2392444c32f132d210e6398be112622e3200ec01f003a012c0268193108628b44444befa2ae515c8674bc5a48a47143774bb9a7c63b425c7cc75156e0e045c74bb79bc60b0a0d4c1a920e52dc618b8f76807b00f499541a99f2e06a47694a5d96e20e2452e4bab974a43d25d4c30720f92e968b882b3056e3c3a19bd0d91f863dc419b90e487bb0fdc1ee4ba39f163b0c0d190228c5f18bc7b84b9da0323af40d18f8297372e6c5ce81c703923ba25cecef903963e825cdcf291faa0714811403d807a40ca261c0fd09852e661d483f507bd2b1e1fb91d68f372b1c7b8400d8f3600343af4b978ef628e25c1c4292e192dfe9d0966096fb3a1c73b81c71d852dce7c58f4d038e3cfa562d09f060e3e5a4d9c11f27b5) (q (ReplayFast.packedGroup 6 0x357458645dd8d2617749ac45e3975243622a7cb9318ea342c5f194cb0d1a17fa292c3510e0912d605c96ab01750f06012813e864b25b4192976300ed0c964b6816f2e0a04b2122c57b0c763eba096c16f12da04b4105853f048a587c25a8575093a0c92194c3d703a10c9666b8b310782326a122cd0b0a7e09141928ba1168a0e2489f4325971a0d4431f81d11872335c34482e90712131c3838e1726a9091628d853f0416584412242d7805a0fb2122c20905ad04b603b816f065206dc122835103a21a143478bcf18320dcc174832f0dde21cc43687a10f561f548c2812d2bce369c9328407261a2de44948324896b082c29f9603128a59fa122c96d02de178c12284b5199e2f3c31b9756896b25b40b785e3048a14fc10591ff0d1a2f6c31b85f3251d0ca666c8be3098e0ca44b6820b06e64b3443681d118760cbc35182e912c617bc2a7432999b22f8c263896d02de178c34692cd10e630ec1948d0486a31aa41a842a5ac465cca0b7c2a512da5b5c4b68077054a15044bc8a252e2a063c3328673096a1504512818f04162bbc1058541096e56d4b338975053205bc1d144b58a82082c29284b5128a5b8cb338663ad720e8a25ac5752b6a13cc3318974854b0a9468582a519ae0a94b808cb8867f096496d42a5854a25b425a833f10ae33622eccae510ca2f9a19fc20b179a329c2ec8b190d1a131c8dc8873067e32fc3518bcd163246e4439862b098e3044174832f12ba153e6d78b611b690cfe5e68c110d620ba49cb88d5196a32c42a7833f0d26146ca4a44b5896a5c049d58bc4896b25b415284b51945205e09586e0896b4d1c25a8d87179112d625a93e7259a2b6225ac6a9098e082c43692771fd643ec0c0969d096a205a432c6852ec10a961528864918b18ac8dc828510ea21b48c9964890cb336465d8857a53a49345f1884d90ee46e459942a5909a328c1528b3f0bbe2b6a426d70123fe1a345e34817976a2fecb9b8b06896b14cc28d8695102e15dc25b84b511960e8c36f95ab05c24a342f248339ce23aca416c2e90c521eca40bc6b50a66146c6c88d432e251dd69f293cd277a2c2a341cbe906de2cda2e8c0b901765134011807b0ba119565e8836f16411766660892f1631165632382d28a4b525c37c807b2ccd11ae5f3868d1a190a961b98bc480ef0a9403b846b12d9132614396290f1a49dc8d3886488d714fc29a8847241a180c600853f041615c41a7d66129162bda152c96d069e0a942a096d70b2e31bc627846b18b5107eb7183a2854b0d3c03b896d0a6a082c00d951b108e47dc90683610c06182c4628c4f18ea312462d892712462c04634863d0b2a107c26380ab2e06089cafa929d093a2d9c40a88130aee2ba499088eb2582141c81c8d97054a13fc0ac87de869f01dc4b69707069d12fe0c38d7c87cb0bac1b2817e869f25b403b83e519b232ec5f1801b06ca0d3c0e843e58036074434f88472a360d841f284bf0ee90f966518bc718fa061c2638d631ae50d4634f86ab18350d3e3518ae2827b31f45718bbe81431a8c6418ae3178501de4b6813d2e0a01dc050813d12da0d3cb0f8c4b18be14fc1059603160659fc08f892b2872131c69c966b2e050d3e03b80a112da04f463c8b690a7e082c1a784c918950d3e6d08c5e814304f44b6970501410a3e82a8eb9033e404a125c28f04950a867689129035e3e52050c96d027a01dc05041978c8a0f942ec964a81ab19cc27940a1832e1934b0f80d50a7e082cb01967f18025844a1c8683023e2d5469c80a124fa0b845b2816b0351065e0cb853f041613220cbc2a105de0d3c145837b030e0d443e0924d032e215c66f4197832e35cc650434f85de2e445938b7a8543307461f8b5903330e0c0c382a080ef25b409e9705033231d461d8cd906da061c263807705de0d3c1438b32886305bca2842d78aea1b7c100d5b30745066609e896d0a7e082c0cc8bf504022d9c06a960303d62514aa3853f041603540f5816f2c06047c326852528720b5c36f898525c1080662d86b1041614fc31f838918b61c1c264887f26ae31220ccc20b0a7e0db40cc8c19061a07442188b7901aa587c4268c8507462c7c10082d9050e5ada218c36d105a1efc95d89610a36178c10486df1702333a0ccc20b0a7e47fc34281d10a3619542f1857501aa1934b0184b103d6047c21881988cab1aa41b691ff0caa4fd49dc8b568bfb350436b45f38be65a2a2f1c51b0d6a1914b8996470411165634f86a918b914960e8934718b513262568aee869b0ae426442f38d3e4f5a09ec96d05e604f46398cb919ae35ec40c92bd069a5b5c5c6434d830e20cc61c413d92da0bcc09e8c5b12f207441a696d716f10d36342828b18320dec1a6413d92da0bcc2a0813d2dae165c6378c4f08d72d9c4188bf4827b25b4179897906da4ae4b8a86350c86192c34e81d10d0a04f417785fd05de0db45ba84c706f6472a09ec68516ae30c460684230af604f486942f388d60bcc66c44bf90fe49049d942f388d60bcc62d8ca3199e4ecc926888524be0dfc60c446b897e342c25f82f3197631d41b6846b0bc60742235cc7506da32ec68283d90c721ab44ce89a10d76131c211929d2eb6165440a8813249a1fbc95d92c110ee11ac42d92170a0a23c420280e904be05749f444bf8a4a32e431e8c73097e35ea292c2f30a4a) (ReplayFast.packedGroup 6 0x21cc3d08373047e333460f87ed16450bee96688770e4a21d43f383730c521fd46d442a981520bec15481f92e0205bc3548cbd12a225343448509061610cc263937105f90c2e0b7855119022c5c2de80ab0a8a14ec76742fb83f20aa468680a902de33042848689253a302440942e7893e1f9495142a98d1a47fc054816f03f2200434692cd10e61f5465f85091b4e3042146d4a318a907e605481f9051a335c05481f9051a0dcc5e28ca2851b5c046c38cb883f333640fc80a91a164b34439886d24ee4a743468cb5064e30420fcccd91a1602a4966886d24ee4a74966886d24ee0dcc34684c725564a6c64185f10bf60504415852e83ef0d9425f4199898e4e4a054d68d015106363448da6822b23342958b3509ee2c12054c18d015204545e78cd903322c7cb9e81f68333336458f819903ef07dc0e84199963e48141bb85bd291e08dc6429471044e332a08ac0a9179e06340548cd9163e10ec08a819903ef1a7c1108c5a8333336c62e868d0c5617fa08ac325031a02a466c81150866119c0e8819919ae1a2434f92cd23461554439895f12b60b9c2ab4199864a02a40c68cd9022a2c7c0e8843b0a1a143c66b86890d3e4b34315922923464e9c43a887312be256c2fc863f030223ac3ea82a9052a5c2409f92dc822b154429d85bd1da22c7c0558c84815306340548115064a06641b086a90aa2131c0e893710a1220742ab855503421274b458feb184623e431f8813291e36c45a192c11a725cac146419983a205fe35484c726e2217c40e85090d120bea08ac17f064a063405481150d52119c2639371103a217c0e885090aae15540cc84332e7a2ebc47b88f312e2242a0ccc32501521aa40c6811502fe131c9b8881d03a214242ab81f703f21f8c3c6830b03320abc56f8baf11ee23cc5df828709925bc4388919c86171aa42639371103a14242ab81f703f21f8c3c6920506ee523c2de823715be23dc4798bbf248602ac32a96f10c7e1c4474d417f864a063405481150616074434485090d52119c19a8433098e05fc9b8892712460bf219ac325031a02a408a830b03a21a2428486a903320abc263817f26e21e3440e885f0aae155436086c503f207dc202826b124e248c5808c490d721952185c37703a21bfc34485090d52119c26393710f1a1f8c40e885f0aae15543628da703de0cac1cd82d915e624e432a893d121504569c0818d01520454185934717c10c2e3548be5060317442638920822b063405483250d5207442848689022a131c9b8881d10be0bee2ab86c503420bec2fb42fd903a217c1854115831a02a40e88689064a1424354855108ce045421984c7268e4dc440e885f0aae15544cc899512150b9e3ea890a822b14ec2de912922e645ac89e834f040a0e540eb839703ba21e481890f31e6a1e9c54840a98a46211c0c6832501522fa42ec8be711fe23f4572868510e621dc3518509098e18ac96087d50e4a4e4c4c58ea525221b142ab83fb0626056c1358db281530c940c6852301520f942e1823f0a9d02a6192818d036e0b9c01981d10d46142434484c7166602a417e92c10faa3a9427f8501078e1b141fd815b066a369c94b875f1a160514966811527250bf640988210d1d0b9e192818d0be6148c2a881d10d46142434484c716660e444c982d505fa181c52382e70bdd0bf62f98ed109be39ac253830105fa3a8c758823904624a4c11f44a7898e1a2435185ee87231a241a1843308ce06dc766916b2272513422a844f1e6645248af80e907fa17bc17483910f8a1f7425345efa7264f946854523831a17bc5f188cd0a461a2429586a318ea12fe17584be8a47327c5f38c77166a14ac29145ef864a15440c685f30b7a1a0c284853b1da217bc0558ca10eea21b443b92770e4a1a3e3788fea8d07327c6bf8d0c8a575b846dd422186de0882235c1871ac50f965c983e517d22f9c9e686a30a121a148ad43e597260f94175846b0d46142434486c11ab62182235cd0d08d6131c0c386ef12224e4a1f2cc7718f21a8c28486891a69066629583e503322d0a295cc491b422d9a27bc4c7030e1a8c6b1852a87cf24449d3418d87ce1a3c192855109ee006c21d8b1f12c22f3c66b868d0c5648542ff8c5b183249940c68b7889ef0f9c347801b064a1aa42a887052702131c9b8886d0ba22f844cd818d02fe31ca0c6c42909ee1cbc4818631031a0e4c341470580361aa49c084c726e221b438285d117c11c1635484c726e221b400d9381259a210c5c6863f0e0a5a2c4408181052a30e409f891919f51fde31f92288e0f037c59446f1833e155a32ad6290bf2490a2e8c6f1251d16f6afd93e30ba105fe175817e88774eac32a43e780360f9c21d8c1719ae321462d8bcf030e36a221dc3e70d1e305c21d8d871662326c639852385d627c21f3c68f07ce4e0458f8cd7190a2f3c8dc928310ea474c47587050bf218fcb1488af16f10f9e192868f27020f9c21dcbe11afe2efa1f3d3810aa214ec6c38b311936266c87d84210c5a02ac40a924d0fce1a5c21d83b90d2a30e41c48b8d0e5e0b6468a8eb509da0e4cad5418da91e4a043fb872f120645bc0c782e1031a16f41f385228d1f336400d84c71a162f8c599862b109a493494d85fb105630ea341c04f0d2a345436d86df0d6a1c343fc8d4b051917be2f78ae48be74e5434145ef966e)))) (q (q (ReplayFast.packedGroup 6 0x40404c839301420e640ca854b016a02ec011917913f6116406f86e3233619a42e8864d0b11037e05081950de1026604c8283014204ec1cb8241032a037a04cc13b05060414050938b01324b1ca2680b5121e0b94012864b127d026605082830276041450d8397271609040ca854b016a243c05d82e5004a02643268e4d039a1b8c8cd86330cd2187a141c24101420654492839f0276040442f42418276028412081050f9509061cf8241109a0e7c1bc86f70dea137ca4b881d258e0904050819509ce221c3d18c6710863b5483a819f206909062ec8378827704ec3338801014206549bd89248277199cb5c86670e360e541b09179099e008c014802b02ea525c19588010142065440e86e5258e14341a09499010a095c13b87a72456211c34c824107a2224c5a9854726ee149c1f6808f0ce213b425388ed0e621bdc44b80d711c60abc141888b11a627b435c813b1f4d222e5518a8d11162a6244bc65f167222ba40ec0a10a911e9e1bc871b8cce05d40509379100202840ca828f8f4e0a3a333c8010cce02840ca871a8ccf225c03d807d00fe02840ca9497026e00a4267811b073a0de434c881d23ce223c12883a301f223eca0d8666915f298c55889971519199e5cd81d10cce298a40ec897292e02840ca83a301f22e6c40e48a7922a17ba44bc8010142065444b871b814205fc38d8ba2912f02843e583a2910f1784480966320ee2206041876c90f7292c52b8a49061a294a426c0a1032a2bda06ac66501a9200640096b9109a217e5a88378900321341bc88010745215e5cd8ba5066d2136050839d0742121e07f969e839b51340508379039a1a0c7068e0b1e42404c7e688e908b254b40e2864d090d21160ba86dd068108e610c922d0471210e35f81d0906305d41a04821950a0c3453c481d83a2023c55b830d15191c6e17c808f175e0df4538450f804645e4287418f8e36063c0174801908e4f8a030c25f00c11fd638986ee8fcb5ae405d401181ce00422f5c27f188a17aa3f1c03500723e323eed1010f8b0c7c85b47a78f4e5ad47fb47a7834206b474347a3a0a240340cf8eb08f1b5bbc150472fa5fa4142388d5b70ddd175e2eb89531f960c6485c4705955a06947fb46ef8dde1e7a378c1cd1a551bbe56b8e97035e3d7a363d0892a4e42fa360c1a11e99037e61180de8d1f0f3c34d84f286170c2c5a146839f2a40c40d291288993056c26445f78bee43ba333cba5267919565d290e521520ae478b45ff93fe430a2fbd0eb1e2e439c3d690068bc744f4867910f21e63b4484e831505660a7c560442da17e10b48704337866e178c7b845ef9fc2433c88790f3085a3cd22ecc8470969174608085d08baf254c18b83151f6517460fb96208b7b16dc91d454f80f655b2297c88716923f1a295cf93035e3b3a164c3a907ea0b241ef4525862e1afcaa84523a89a0b32287c05b09e6199ca96450d82ea5d0a27bc26709ed1406373965e89ff0adc35c439b8ffe0e6a22bc45d2c36513422b44c9862e0bfa253c4c9094e45742009142855b0ab42db888e89ef096c7b344c98806132206dc25504a6009403e80da89930ff42029146897f08a4422921a894f0ffc20391448777175c1dd448586ca0dbc573446b9a42368a1f2c7a31ec20c0c7b9439184e220e219ac55309090c9616680ff2ab6243c694430b971a2d5c5c28acf05d2367a17dd48f28710b9e20584c085bb039c16e428da0223df40d18eb683f3531c0e841f78202271a0bfcf77201a068c75840df81be404a08ad46d04f218c456640df944e3dfa054c5452255028619280df108e028406f80a9022a4b149638c851946316c6678b1f0af618e45fe4115822a15442a2855128e904569e98ca28143037c192817f01420454263801b108e2f040fb8ae0827b0a1cb1e41158d460c9428480a102fe04549638cd317b50456192817f01520454b808a2d0c41045642380de8143037c0b78325014202a406f817f258a211c61186210d46154424f813d1bb5028606f801b064a05fc054884703a2006c2849701119a31d408a852b05ce02820fbc49f2e0505fe0548bc701be05fc42392c7258a006c05481f90d461a240fb868918de31042bd88a705d22fb20fccc5118fe2c54175836513e105fe0548bc701520c942a8854501be05bc351868903f20a340bf84bf189d0a3635184c718aa0a341b2846a83f30ddc37f85bd1da631f40558b1282df006c0e840df85f62f3c17d8be105f607e4054816f0616037c94e881510264aec960833503a2225c5ed4335a3ba2d0c5ed8069173d037e3218837253a204c92687d510ee037c0e88bd70d0a47c41e3945b177d0c2e05482fb178d0bf61e3898b10c217c4b6a42fb85f6335c0fc80a905f6328c966886d24ee16e40c093b305fa316c9e78b7885fb177c58f42fb83f202a417d82fd06150c9e351885b26ba1b1a185c16f06164a7440992c10faa0c9c681889703a10c9e0e886891d4a595c1e3430ba3ba21ec5c6883118710bf640082fb815232e405492cd10da49dc263929b0be217ec4158c0c83f307e45e781f905f602a45e5970117d10bee0fc80a9178e301c05481f9178e2b942f9862b12350aa6342918083f30aa466b80a903f20aa40b792cd10da461417d8ca30c7a149217dcca7259a337443987d505f6170caf38c1e85f70bec64492cd19ba) (ReplayFast.packedGroup 6 0x48dc85e8a2e817f156c7234009801246fa007c633017e3472004c00f0012524c2228a28801346fc004800f8ce215f42bf86690dae3ce499d40098cd219c436d80090a961544a5e86bb000600e42bf8583292e003c2539499089a080c6d68d9b067e3672101c4450d76000c01c820325fe1df440493011b9209646ee40098aa2002499b857d0afe195ca6883492675195e35d85511b6e000c5c38e3a894f353c25346338092010c69e454b80060ff41ff8e288013000c71d83ff088a1aec0018e3b1c66359c0048d308a5f02c44d843499e5e0fcc22286bb1c76389c6b383491b01148e36c87910739143e07f850d81420842285c7910db111162228e468a0309e45c5444581421114338860d0ea1132627d87ac88d719c433486d700060ee4306867b0c0a143c2354445888a391a253cdad02ba35aa226c047008a35ba222c4450ab61132222c6710cd21b6c25381750df21112253c003077219ec37044458c2e111433e9266888b19c433484451c82156c36b85331a0e02ea235cd0701691116222845908d61814906837888d734842358d17034e361222cc1950aa201da226c6770a36325a222c6710cf619f433b86690abe158c413439b86ea29120fbc10103ee02ea1aed0bd21762ca2192c07100de5c8a14bc52f2279067630e83170f8902ce18b8fe0813302643b9808e8133023cb698a8c812f12044984001812e000430b867d0132499cadc959d0cc6181a04bc099000205fc05980970e020674336919b0649067637396eb06ba184c14b890f03ee556cb5d40b3812e0ddc04c4097833a05fc000809915fa02cc04b436f99321e92192d3e301765874b5d42b586de29ca0cec17f0132067414a80010a1a0284963850108aa116415a9273271608c42f48324856b0264000819d02fe1404286845908aa4b1c14a80a1056a0e8c5b18589265e0c96285844c856b0264000819d02fe14042868455279e0a5405081011c9a0b94523827d0cda1674226419d81320004286836102fe1b9c050944d052a06745b5938b090e03fc1cb8a1b046233945cd863510720c945458857094d067604c850d00020e6c22c844506c2028415a83930202067436e854b18560b920cec0a10132143400086e703ee18d422c844502fe5134397819d0bc6132461595c8899318cc26484a6856b00041d18845074605fc04c8295000214341b086e7014251340ce89d70bc65ae467286350722148c15a84a68bc731b40e181bd1df10e6e29d850c816702cc07f96b907351436050817f0a1a00043418b6b13f5143604c881d02fe00049e7850d0ffe0e5c14c8023026e2752286c099000220740bf93cf052a4b1c12a80a1289a143424380ff1436229a286c3a32d7202d4011917913a914069f180bb2c3a198a0bfc0012b3a05fa244c0ad186910fe55f934d11a105fe0008b5d157d000621f800101320284286938b0cae0264244836106ee05fc095850082ff0284244850d072a0004141817e8a1b000404c86e70a1a4a0435383590cda19d417b82db22f22a22280c0a1156a023c5288a71050618ac280450d81421224000850d07260a0c3d1450d813200041bb80a115ee249414a83a316c6143427395d3089912262449497000202842f187cb01f22e6a2f1c489292e00044f94489814212249c580010132178c32bd28126f609041ce45e381320284244938b00020a541188395072e05fc3178ba30bc60a4493382f7250e2dcc5be81a31f422d7c4898ffc8bc70e54000809901424e2c14a8231072e093405885e28c6718cc35286ab157518ce53f869f150513262648633065e0e2453a463394b62a0c54087f7149113feba090088993299455d8a530fee2ae2244c9250003000421fc60d0ce202843a840018132028400092c50a91090608282e480030264000824109121324050938b24e65bbc903853b26f613fc0828d3b04220a64ad3916f0a9619b433f843f0d9d1326264896a89ff00041ce448980021fd424444c9a54a0bdc8b7448980020e7a21fc45309e50f9e08391ec848300043c68c4300030264050837706aa1224b77927327160e5c000853b2bde09041f392c704a2506c9bb85470c661c3c167896a85ff13243ee82fe8483090421f400189120e5c04c84ff2b46123c4b58355059e549c23380a101f25a8c46b8d792b8a0e5489e910f22d6195c7688fe122c6455c077800089ff12241ca839701424e2c93996ef01321b9c89e910f07b645ac333816900a63e5476890f31e6a458c01a88c304ce100c27f4667ab6209046a88b4f085208e432b8fe11f2a26ac506909c8913199c37c80a102324a9438995ef01320d54244450185d21eca244c08107460a64244881c889b02c45388aaf14a22ad4047828305d232da21fc44d087e1402333c0a12bde02641bb96610a7604fc1f392c703a202c45388aaf14a22ac414186a08c674b1c3248429092a17046c180d487cf0d840c080a1016229c455a83e7156d17be86189ff1fa9037e42380de8ba334ac38286c11ebd162604180850681129e5338a4514d2566c532419da0ba3e2c0ce9022856b0ad44e282b3056e067477d44a3889e12e2141c2f914e1090623f8b4e839b0094118413b935617ba06fc699254e128a04cc0a1032a04ec04c839907260a3c09d809904f60e4c1cc8101039a20c405d80df23365c642c441cd8276)) (q (ReplayFast.packedGroup 6 0xb6a2fac00319c917b600186ca86a7000c1a94425800610922d6c00328a116ae001897c894f000c3c1409f8006027a24ec0032c41092600182488927000cb0a40a38006028a165c003059511de00184768587000c161445b80061e12226c0030da5110e001944e8767000ca2243518006505a19dc0030c3d0a960018680836b048c222855d01420a9419d81b5156a0d4422d41b5956a0ecc20c84111b2246ac66885ab0cea19cc40b81b4876712f403d80fd02a20af219dc49d014212c4259833b156a0614249835190261eac1a88c3917c2335c0e8838b0e150cee34a88cb0db61ad42d5833b154e2a6c263970314a90cee0c28493249a22148e78c38836b0614249924d110a20643b891cf07665c840da916e854b342c091c5330142111409182a5067610e62218aa11ab22a8a19dc45b249a21dc442808f231231f4b998bc6854b127419d8aa9153a0a9453a84c70c52482c0d3868d08990cee302845a8247111424e84a70bda0cec5498aa50c52108434286eb10ea1f9c09184388677131c2d68a9d157618a421086850dd6229443a87e70872068c0d3833a8bdb12cc25888cb2e261a7435a8aa3098e2a640478a71156218a46d544a7896612c40c2860d094e023c0e8838b11965cecb89886d0d6a17b46429733179d17b62638cf50bda17d431b882b17b5183666c81851fd618169268877193a5ccc5f145bf86fe27da2dcc9cf2372279a1efc3a907bd16b640881d0888b14cc22245ab8c6e340a2c1d3930dd9160623085748aff491c509457d9446290c50589f913ce1ac426390fb0d1a0ba4409962f2582235451b935f146511860e88461147503362ba80cd13b226dc2ba8709104618fc5108cf913ed15d65118a43141647c4520454ba3862a6215ac54b056a29522a5c0a1273d14be55a877527ee21b2291c5510259142e1218b6e8a033c6478583191dc912ae31586291381063ea47818e894f1a7c34291a52bed0cee55e8a9d14ea0cec4168a8280bf2aa455e8abb153a131c342805f11490a965548abd098e0a92249c52d1fd61084643446f8e422342235d17902360d621c4ca7b07122982226d2ab089a30f2230d3471439116e0c28feb0b7214b42108c7a80bf061402f4457830a3faa226c185155111162228a091476287487d924d10ee4102222c0a10889110e2218a98888b11142978574888b15d40588ab501622a6455190fb249a21dc221d73314e106d61b081b501562bd21d9cc87180a0e2c67a435da3aa27621a4c493000603ec5db42a5953a0a9453a433f95265b0454340b98176587403e80b8867729d455d832f1505033634f8a1e81734f6405c80bb059a00940664325864a1b447fa81c91e010c96368905a84b34f6412c42ed8b56281a155c63d14250a763368bf284b3197c0a894b902a5092e256845683430604645406f810a01ba0cdc19f1955003e041800e8187191c12540af808602ba05fc4ab076501d607280c280df01bc46440718cd616b2036c3f910a101ae1be888280b719bc221401d8cea241a007c0850f01002634a82aa80073904001800900e2003c02d85692835003e004801d001e01aa02dc05b001101ae001832500a201342be857f13120bb44b2895712b21714722400f803a000c0048325001d007629a800300120c94028804f009a15fc036801d0ace0bb43a2401d8c1a0024025861500a201b424d86710aa216fc2ba84df0a66351c035954d003a04b444d406d8012156c02dc003064a0144026857d0afe25844bd89871c322cba004c0091c8d007e08484171a99002603a8009001f000c000806c801302fc29a846100b6007c00494e703350026001857d0afe00242f0800e833701d414e405b803e016c6a4800300ea53346db8e0b0342366203ac57d00065b92036c0032999007e02d86170cfa002438989e28013000c2be857f0bc24ce2001c003001219c4334801f0a45000e0cd80030772116c03a804b00da11bc22284a71142226c44c849f1c55066e004806d00ea137c222857d003e066a004c00900ea013c222860d0c2e0e5c9998bdd1119066e0cd873680db19a433886db003f01d4036801f001211141ca94bd112204dc1a4407584b200241ae817b067e0cec338866900ea0e721aed1bf067f002412c8107067e105c465433f801205e412c8107118e4cda12cc33f001219c4334825906ba253c36c435d86760cfc12c839c867f19a433886db1c820cfc334833b0c0a46a423587af0a750cfe004855f001219c433486d726463cbc222820b28ee0bb450e433b8ce219a419d835d0db10cee22680090daa253c19f833b1c81129e00485631c7d0cee26f833a889b57a4004435d872a002214ec0030afa382c7258d31053a37321a4ce0b1ace0c246e6433f8ce215f42bf86690a021b6212cc6d5297a111400183b90afa42f451842038d5a5c9a004c0091c81003ea5e82588013002426f86710cd2080c007850b04060e8a007c2030ce219a436c8009067e003c1a4835d0036000c1dc86150c0a56e422f853a86bb146c00443498012080c19d833f8afa15fc280400f888a080c004833f0afe1604b85800f000636dc7198dcd1ace366470182630fc2544219fc2030677111435d86710cf619f433488b51ace380c858833a84b3000c1dc857d06b9080e2bf858100125c2c36a94bd088a000c1dc857d24fe) (q (ReplayFast.packedGroup 6 0x91e87b80b7080a1004877942921cd010602090d8842b41243cd8713123901062ae90491d5609dc83e803700fa02140408d2f2152085413f8257036e43940208f17048e3f0c248c1e321e9091e0db825700fa02140408d2f04fe09dc83e90a9042a00dc2ae90491d5643940208f1701d643dc0ac824721e254243af84910aff401c2bec1e121e9091e0ac90e51d5603ac13f90f700fa02140408d2f215209dc12b82471ee21e6c2a581fa848f41f401b804709c6439c20092970ebe12443899006808303ac854804721ee022c15c95290e8e1e1ca2a8247063e168450b8fc3008243c40b396ae8abb07247e1827720fa01f404280811a5e42a41ca91e521c20c7c05089dd06123dc43899007162225a219bc3370aba3aaa19bc081016e459c2be81c91f86056c12b8081010a041c0db857f21ee09e4460907d21520c6419b9007022605143b087b711763dc427390f2866f06dc19581c92dde0cda2bfc1b7065607247e1857f200e2d34b778f71014253aa2bfc1b7014e07247e190e5022606042928c6321e21d6c271874f1ee218bc39f457da1ce15d487b857d014206dc0e48fc3065643cc5a6857f29d60434a468f708aff0cac7e190e5169a1494a7590f109be3dc22bec081016e459a2bac081016e459c0e48fc30aea044c08790072dde3dc22bac1b703923f0c0408085020e2304854831904f241f410a803302b601140a287610eb61e2c3db897f11760abc7b896ef026e401c011808d21ca1c7415c83a91e2e1634875455dab3e43ca0e4c0b70392286c87a41c98aba43949ba900701f203fc1038f170c5e07244d8455da742076c87a455b8832230205bd0f30ab602dc7e1804d0a0e15f409140b7a1e602dc877855d21e902de05b90f1080615fc78b85752092047c87985510246014487584fb27524c3205bc0b721e515fe2ba90f3009602dc091455ba1e202de2ad90f4804f009c05b457d8abe43d22bad0f50abe43ca2abc433086a5a14755455588f24c5a2a5c77b0e9e1cfa297c9bf139d137620090f6823f047c56544b3a89a3aaa0dec3f707fa43aca7d90e6823f3ed42f3811f200e06f487244b1a89a3c5a0e6c1cd016912ae0879415060e5bb2254c27f1a59126e1a28d568923044c18f8144815f022c02180eb006602bcabd41c383860adc03a400583960c7c002952888db52ac3fe4449800240ca222c143041110f6177828b10c6194c0c4886b10fa21b43e086eb249a17c49574439824615c21c4c55f0ab607da1a9c3530d6615221c1c44302a50d3624d85db09210aee35682ba827b108c315813d10da2eb2185c54922e50af617582872e4906a69638a35035227d215dc3d90af6131c21188532a7221243f5834d237907fe41a8423231906a64e486af0af606a414381ff13b218ec1218847141218b415d84210c010aee39387b1257a0aea0ffc1ff108e28220ffc1a90c5a0a1c2bd81ff06163ebc15e87bf098e24ec50c96d713590c2e31c8a130a7a28a215ec57b1f7507fe50e84c711ea218c509968d136106a69628a02819b493439288031fd6155c2aa84a9252102e605c85350aa25d8c03b819500aa40c205cc5350d3207fc30191f70a36141c05c8a1d03a228c426385790d0e5d8c95c8a0313623f4c4fa40b98a365d8c3134099889210f419d405f8ab6048a01dc05f0246156c191853309ba136c26f80cd007614f421c89b08077141c37482bd0b02026405c81a900761bba0d4c18106c257ec2978389244502e63748581017206a204cc6e901310af655d8a83153a1a148e188730faa063453a40cd8a3214743f986e9088a03343f98597144a14f48c5808f03a20f54301960b06160e1c0df40cd8fe61ba41c18181019a0af49ec81a8888b0a446a28afb07460d04b5c83d184e2584a02fc1230ab60c8c29984df00be0654374870301331e742c0405f832a1fcc57d86e900be3c4c4d88a9903a22a34531809900aa18a4236405f80be26a21c1c7f315f506d60da8afa80430e0c4ed8021140d0e0e42789e90706274a191c51b024508263528322824714d40914055830a01520a7c7110ba1048e222812304125b5c2ae853d095603f4ada966700460f440a744ab8aba25d41e8c5332da10ca604d95b4841308240fb8123088a15741e884ab0aba3c4c1e88329234226c429984b28653165c258947702a202042f48328895715742cb86e50d6612aa1e8cafb136108261048194867f050c4724209888a048c0fb855d0e2e2be439082bd136107de19f81f7088a048c104855d1e2646841e88195156a0bc49d084b3089e2492259d6d102a20bc21e8c55d0a660f42255cd1b28ee0544b5686df1aee1fe219fc1f7088a048c10485330aba3c4c8d096d107a2065419f43d1a316180c2e486730cca5b442cb8a252b0e48f437c84f308223594b0483d0867f05441788aa103a21a142a5886d24ee4a7419f8a8714c22a4c32e934e841311142ae81b3024507de222855d2a86048a0dad2190579048e0918a3b0a66048c0fb81b50b0212ac25982090afd12ce1cf8361141228746ae89e483ef048c22284ab03ee15fc51e41f7896612c40da84610d2a232c36d86b5146a282450e89b113ea18dc92890fa836b15f42ba41238a6602840da8123088a15740ca9033030a061c5474003800607da11cc0030471045600181148863000c21842db8006) (ReplayFast.packedGroup 6 0x1442488f1680a3030c0289007022e25147e141178186004c82490f309be3dc408780a101ca06dc0578b2c818701448038013209243cc06190ef2b6e3aac04590f102ce02840db883d21ea439405080bd000e02dc233854511f6276496382b904a642a2061c013209243c405b855312d901460288181017a004c0f280c3022e571a061c013074501460c08013209203940db8f7113ae0144057c74f0ef62172028cf71002650cc824404f814207ea009d0f503ba3c5c872801321520b3415c803781422762009c01303923f0c87a81d7200e044c0ee8f17008a001c0db804f00a2057c01682130186085c0f6907d07e200dc87584fb21e202bc3f4415f809e001c3f48051055e004c0e48fc321ea075c80381dd1e2e011400381b707e6057c87884fb21d6102c207840921de43dc8738af10072396c3a395bf2b9643641328391181641f20afd0f503ba001c0eb90071e2e439420b8413081a43bc87390eb075255c41ee40af8122105c20990ef21ce562c1d4927a80a30144878817b009e43d487281dd1e2e075c803800704a6168410387e9047a105c20990eb21de439c1d483dc80a343d40eb900703ba3c5c04881c91f86044c8728007036e01443af876718c643641268025040e0e5487080b5015e126a028c01303923f0c27d90eb00a243dc87a81dd000e059420590ef15e2057a0b2c04f0fd1014620785bd0b6e0b5a009d0f503ae401c0ee8f17012207247e1811321ca06dc02890f100f21d7c3a4801321de2bc4ac595291cb6031487590a9055e119c1f590f503ae401c0db81c91f86044c02890f100f21d7c3a481dd1e2e004c8778af121ca0244a9490a91cb60abc0b2419b814228f20b2d0f702bf5424114907c802706dc0e48fc321ea075c803811300a243c403c875f0fb6077478b8091008a001c0af83f30832104420590e721d600e41d483df0026168450b821304a1057e87a8107036e07247e181d7200e044c02890f102ba43940ee8f17000e08143f4869121520b3415c831f111a02ee0c388aa80a307247e190f503ae43940ee8f17000e06dc0bd815f00a2041c05d4051836e43d40eb81dd02be001c0b280510fd1059687a81dd21de2bc40e48fc303ae3c5c0db90eb0bee15741fb800d09c63dc20afc417082610342fb40bb8d22021c85482cd05722362057c1a71d55010610b94c2800f010419583a3000e176c8034007816e25b4003904903923f0c08980b700820cac12b81b7017643c487a8b4d015e1aec284800113dd02ee003904903923f0c08980b70082095c04281b728361aec057cfc302b60cac8728b4d2a9e318a003c0bb015e001c22790f2800f057c78b80e5017602bc05b896d21de10cc12b855321e643c422a90e707fa137c0038f7082bf513405dc0af0866060402081b71d5602ec824891d02ca1ce440740bb88023aac057815f0082095c0db8f17017641240e48fc302b6044c0cd87f10ebe179a0cdc1c91f86056c071808100fa02140cd90ef080a0ff487b90e7118242a418c942b08ce4c5a0cdc19b21ce111c879419b8aea137205dcf1700a63aac057843302be010412b807d036e02dc0b2819b2982031c23384a105ce43ba057c15f008201f404281b7016e06f478b8337015e12ec23c90f4815f41240b2818104ae01f4877824701764124755891d015d0cde0de8f1700a607247e18113066e4f8c755433780820fd419b90ee87eb038c019804103923f0c0ad8257036e091c38f87590bcd091e1fe8246837b057c0208257036e02dc9ec847d1d5643bc0198add037a41240e48fc321ca01140ad811318c61d7cac89297048f439c20190f309b643c20dec15f016e11f487793d91d56095c87a81e31f8606f4a9d415f836e43ac0af8247200e1604824804103923f0c08985f10ebe1d241fa8eab21e6233cacf8f172b1643ba1fad0f3048e401c019804121d6160482481c91f86044c2f8875f02b6057c03e8085016e0fd456e80e309763c5c300c48121e90fd60248257252e0fe41fa45f183923f0c0db85e68b03091c87580490082095c0db81650b023aac98f803301d617c456390ee8be306dc042807d04ae0104875815f048e401c2c08eab263e43cc2f88f17016e56bc87a45f181d600cc0b286010be243ba300c3f7015d17c602480b70976119c9f68747263234241fac3f521e2136c873458182be01f405d4247a1e6091c0af90eb00fa50142c085db209116067558fc300820cac0db80eb169a160427d90f109be3dc43cd94ea8b0301047e1832b036e2d3405088ee848f0724020832b1f6a41220afd0f321d601240208257036e091c75580330b0241240e48fc302b6057c8778add07ee4a5c2ed875f200e044c2f3cc6321c9057e0208581209207247e1815b048e3aac21990eb088e439c0af80e308023c5a2edc1d721e916061238eab086643ac020825702ca03ac2c090ef088e25548734581a1d601240db83f7018e50f480387430b02552c2c6c57d1e2d16062be8658848f10cc8758041089e115487790e70b02091c8244581a1d601040e48fc302b6057c2008af08abb1964200c1dd21e9091e0b280f302bf095c4aa4041a1b209fc020824704ee41f401b807d010a020469790a9008e1574824840121de03cc12b815f036e02848eb415f82b2059c0af8fc321e255147b844018082021405b926121e5))))) (q (q (q (ReplayFast.packedGroup 6 0x23c19192c5192a48142f083770dfe523c11b81d10d0e171431b808f0d860a0c17c838b177e2b7c88d908d0c4a108414d918e8647233490283770dfe2abc648838b0d2e1084926852d030a28c2115c3772ec61bfca39860b0c061a64902801b249208ac8b786750cfe0c8c1ce839f05c20b8cb7783a509e6003ca0d43a5926a58649b243238cfe19d437e85eb0e26225449a859a84570ddc34c9205291e51cc301801b064608ac33a919e864748141bb948f2ec61bfca3986030c16492434c801b2dde467c33a867f079624d4279840d283508ae1e5822b0b3e17ac20795d707490c4e1899290861b29b41868a6a84370c8c2b98571082e064c10d43dd8a820e4217ed28113b1049634282fc8097012c092417d809605f202fc04b00bd0e4602584388713012c1c4403b809600ea0fbc04b03ed048e02581228647012c191418f8096063a00fc04b003d0e3e02584cc86df012c2fe435f80965aa2094c04b0251086e025821a80e3012c03843538096253a1a6c04b118d0cde0258d54866b012c6a542e7809629f216bc04b1a890b3e0258d3a857f012c41f42bb809647e2017c04b005d021e02580868327012c46540a38146064a145c68d098e47a453c82e90d624e4c9da8a4c83231504291404b809622a405088bc829f053c61a404b8322012a136c1cb1f3d091e2b1856922e5005e00b8aaa848b3ef486284fb219508f68b6835f22b1085685f831921f9013614282be8097012c0268b9a83f70a1412241ed81820e1c28041e583ca43a20c8c1b7240d04960928ac30321079678a846921d907866c1834c839b02844fa41c98c62582a0decd83088e2e0a0d5c28b057505f62af805e82cb193490d415f800226c2093d05d13d6408a08fc0011e2502de2fd94848023072c008408b883201ec23a8c930ed211fc19d404fa2f209dc3b5403f8cca315a003c7970261001601f904903923f0c0028007200e071c8724007a1ea43cc01f904903923f0c08f8f7102ae001caf780b72716022c875804f020e56dcb6795c52d3e3aac8788f1721b2038c1fc84ab046241f2027c03f209207247e1811f1ee2055c00380b7032a022c87590ef07ee013c07c944d2b4625acb4f8eab091e0a4486c8add059e12aca93907c809f00fc82481c91f86013c002411f811643ac01f904903923f0c2c5894909ce137c87790e721e219642ab89048117001401f904903923f0c6bc804f9e2e072c8724005807e41240e48fc3009e43c40ae8007016e00147b8817316d61f2c8b38eab01f243bc78b8403011643841ca90d921ca2d34b778137200e00ac0868cad1a26149423386590ebe43dcab3836f0fe1022e05b8007007e41240028f7116d63aac1b0808b034e5bbc803408b816e001c01f9049000a3dc45b589a5007e412405b800702e64e2c3b64005807e412405b800703923f0c08f90e1024e3aac0d789a5134e0c1486c969f23ca038407c8f1701160014a9390a8824f047c003803f209202dc243839c823f00fc82481c91f86043c01a8007016e4e2c02790f1072a43648728b4d0a4a318c45990f70ec21d7c3db88bb20fa047c03d81cd000e00fc82480b7072a07245a68fc3021e43648728c630ec21edc45d907d24e63aac09390ef02be3c5c300893082bf00fc82481c91f86043c86c90e518c61d7c3a4808b01c600144b990a9055e08a2093c007007e41241ca81c9169a43647e1810f21ca318c3b087b7117641f43af87490eb61d3c3e3804f21e2149487b803502ba011420180ef252e0dbc10b81271e2e5024803896b055e0e3c1a18194824f022ca92897321d60abc2de411f8e92001c01f9049016e49cc9c581c91f86013c878815d008a459c108848321de038407c8eab08063c5c94b808b2a4a25cc1b790eb055e085c2de404f807e41240e48fc3000e02dc0bd90f3023e436410880f901fe3c5c75584df1ee2043c8728c630ebe1d24aa5804f21e9047e05b8007007e412487984df1ee205ec0e48fc3042249cc24391e5072a038407c8eab21c23c5c0d7808b134a149c002801b215212fc36441178a962172027c007016e119c2a3403f800e047c4d88117200e013c87890f309be1e6c01f90f4822f049c07580e5022d049e879804f21e2137c08f89471ee1045e2588eaa809f013c08f80071361013e87a850703de001c05b804f1d56247410a81ad21c20004061d5ab0025013e87990f5007e401c4e8959f009e43ba028c5b10916508a027c007289a3c5c87a811f016e154c201854708ce363c21984b4807f001c05b93db015a049c7b881ab21c2005600080138d2a0d4a003c0511e2e15fc0288f17009e43bc0099049002a3aac075803f25de001c87880c31f8605640db80b70226067c407843308fa43ac049c26d2a25013e00a803f25de001c87880c31f86014478b8013209206dc0279007113a0cd427d90f529f643aa027c0510b1900fe0288f17007e024c3bd800721e2004c82480c31f8605640db90f329c243bc079958e807f1dec009904900a23c5c75580eb007e15f448e403f802641240618fc302b206dc0fd40078026412400390ef01863f0c0db8159007e1dec079804e807f43cc26f874f00a23c5c009904921ea078480394331ee1005602884b0800f004c82480c31f86014478b8007036e00540bb817d1ee24364872803f0eb21de451c84b28187) (ReplayFast.packedGroup 6 0x7540dd901300e605b40ed81df224603b40a6882f005604347bf93ff224a022c21a911f00a606d46c441df838643f4893816907f200cc02481df252e1d4c0ea901300e6076ca0493a11efd077e0ea9013011a06ec0e190fd00e605b4133826b036a43848968075066a44920ead37500e5070e03981db28ed06ee03981db27423dfc8098683144e059e07f89a280eb1d0488f4073a0aa07540f981bb224e4c1c1cf8427202644743fd81fd0ff6059c79080910386438413d810900e601d415782b92b9e42fa0ddc1bb03c61fca0ddd5192026415479081bb2a32404c82a81df2252251c26f8f7e83fb078c4d841f383e607f40db87f283fb07cca8c9013292e3dfc088905503be0754a7e41f383aa07ca0dad0fd04c606d484441f3a252048c51441f1a60e567c89441df81e603ac07291251d72529479041d5a92e174437781df136506b635d800081db100c07b93ff2249019e0ae84fb223e44b41fd8033008a03b487081d5077a52743e687c90fae2e643a585a10b46172c23390bf035a019a0eac045225a447c27d815d01da438428383fb006607543eb88050a2659bc2e7871f01d60e6482a41d581da43841fd803317321d2c2d085a30b8a171c23390bf277e06b6a7c80e31e4103b61fd803301da09a4395871f277e1f3c3eb83bd0b8a2e620aac15502b6021c87e8277035906fe07980e522524494a718f20836b43f412e826b217e0d2c89640538092014ca7d9122835b09c485f8085057e001403e938b0326028488e82b313b20b340ea81dd289a4a0478986510a5d0456aa58f2082071644a5340f787f20ffc89183ad223d031e89685b5042e164c1398e0d021a116c22190131f9a133c15280c92a56530c2d08871224e448c0a3817903724152045c89f281101c611f80c70d360f3c038867909e6106c307863120ee10a42f48521022a021cb2e80f7092a0f14ab14071835a01ec04180c7020618c434d83cf20ee49b411f91bb0852119c2198219027e08e4012864d0bd202d4290965d0d1e022c23b81b5014257bc038803c836b01ec01280b5037e26c4339807b01063bac03881b4837f06dc59d41ad8c621a6c1e7907724da08fc8dd8429022a5974a2683c5027e549c0d68239004a19343ff95630666152405081a38caa27620b5c5b91485045620c84af010d031e08184df0a7218c434d83cf20ee08fc8dd843303461064257844f0576021c0aa816b02e604fca9381150dce35c41bc9439182e38246d28df71ba6381c6c58d2304ba0ffc0634115a37608fc20c86310d360f3c83b84af010e05cc15d8429022a193410041ad88521b94324811483470f3c8dd86310d3641dcb2e876d00f60f0405a41038c621a6c1e79077047e10a423192a1020602d420c80252c9a17a20cfc44b27c5051ea89876309f62e6209ac01703f904ce1d6847b0b1e530c2db821d08e60cea07ac5692d45030e13782ce81034e8404080c315564d6c0df944d1d81030e04093a100861aec5558a2901ea030c09984df20ba00cc0f981f1037e44dc38990ff028e04d4133825d21c643040a5c2c52331051e20183f9226622b48974135808a0fac7cc4133a276030e02193a101022aac0618119254a247a061c1192806065426f80c306ae1c4c14e40c389be1c4c06140f594523e8c0d68fcb1f9e1c4c26f80c31fa10206b77804395560f2c021935b078d010e04083cb1556010ca26935b18e1010e07a80811f3a3d1c0ab8035008a010c1e586bb14523a040d7900f203a0e541cb9009200a099c076813301f25a8c80d86df026a405c3869001063247f420183ff20324054223847c826b055c01a804507f2386a099c30701034f84021c0f507961aec555813514523fb40f981f1028e4e847a3814b026600d4a268ef100861fcc12c947702a2054c6308455010201ec0148023202a17d43ff83ff1072401427b92da828f28a45558fed03e207cc35d813515f6197c7ce944d1d02052c019901d028e13fc0d1819f07e6025c26f8755080659a20d1c26304ba3fe4a939000833f01148fe81430a2a137cb3441479f3a011435d84e902ea137c26c84e7034659a42f69015009e40841ff93011ff2051c40540f5955603d451483d302964e8482e81b9033e39ca0d1c67505b503d61e983cb27c249cc35d8aab14520c1c07c87cb04225a7cb5181551806025c5ce83df008a068c7328ead1d7e00d40d2840319d20e5c753826701ea0fac45841a3808a00cc0d381a301de33a47c28f73072e100c7b68ed704ce0fae0a1851487bf3cf40d18e7287a70f4c555944d271649cc6f0816d17350f4e555944d0cbe05442a78152879728a40008aab14520f1c1e583d3064a4e2c939816d1bc2300a09ac6e702690f4e55583c7145251340a5938b24e605b4ac49286879731c4a268c02878f4e8457d87cb01f231c2183cb9b155504d609a8d8c814b00c4052412f800228a2031c8252515000e001847f0945002e0228263060e0f4c09780630ea6002c35e43138d0a0f7c1e385c307961a8c28486c50dd621cc43b819925820c4c06643df8d0a218492087230a624a6a1e5c6290c46282c11f8a32870705f489e43239b62063a17cc56b02450a6e1c187f327425082141c4cf05ee0a9211bcf97035e3b4a115c23706ee08ac37f88cd258a3254956887f2482028450e90fb141108de115801b119a)) (q (ReplayFast.packedGroup 6 0xb4030879f014206542a485470c924ddc42c86b305aa243a030c039224a41540798060803f00e489280531f9a00b47bf9013003e415407987c2803f404c01c9125005a3dfc0bd801f018a143c51340c5a026014c7e6802d1efe043c0ab813129d61d343a1876513620774790911d012203941bd8d56803f014c00f8fcc8187014c7e680c302f6031c0db80c520260714a798f20818f030c06380eb03ae26c2075c0531f9a00b47bf810f02ae031c098874d0e86030c0bd82af0072449480980e51e4203e451540e581d2396a063c0c3005a3dfc06290130d06289c07f80a101e9031606181d70189030e01c912500a63f340168f7f021e055c82a80f30f86404c0618ad100b20284062c195270e1522061c0531f9a00b47bf905501e6043c0ab80a900b202be0e0911c815300b4049d44d0f3d01b60008d888073105c01c901300da41540bd852701264472036c039202644a4acf8eb9011a014c7e6802d1efe043c0ab81b9026208d43a684330e8601b2049c6bb082e041c0bd80870326095c0298fcd005a3dfc0ab90fd117e0c5caa7408da02600b47bf80ed0d0501b620b88290972130c75c8467022900e6016808d0072024c036912a8127105c00d941a811b053c0bd80a122cd01b6ae280531f9a00b47bf810f02ae415456880a900b100e689595c500a65b3c82a8ad1007244a2030c0531f9a00b408b8f7e80b302bc0984039805a3dfcadb853b1d7210cc2528b96805b004403690128023014c7e68011003f071c88e401180a63f340898011005a4494083803900b255042b6841702aa064c0a2801f07390166008802d224a014c7e691272a2644ac891856507cd007e01691250022014c7e68417003e030c10a40398ec21edc01c9127002200b4892810702e6105c043825700a63f342b681552a821aec0c990fd06720c5c88e4039802200b4892810700723c8404991288073014c7e68113002200b489280910072016407180e71d724384030819f223d01860169125002205cc19a912d0ec21edc3ad80531f9a018485f808d2246102c15f90fd06324fc2046c5a3028d0186008802d224a041c0b980531f9a011470688db04de102c89183a9028e1c742d08213049e0b1c16083512ba900e604880531f9a05743af87490eb6044c008802d224a041c0b980451cb60abc04690e1066a44b4a84908904ea021c208840b223e448c01c83a9028e018438e85a1217e084c127408d80a63f340ae8749002200b4892810702e60114a2590bf0ab644b4203826929ee1fc488f83ab1d7100b60369013011a03840088105000a03e479080ff1d7200cc692912708060314233807f08d2448c1f4802d00a63f340e2807d018e396ca2582af049a42fa063c011011a03fc75c806d20260384082800501f23c840198d25224e100c062846708d2448c98b911f086a01fc1f483a70e8e1f4423240c580a63f340e281132a421d1c3ae95cb2a2609a412d9123225a1c3485f408d9a4a0044894808d01e1024e075912a811b449c20180531f9a0114063815d01ca3ae4a1e87590e8622dc40d80ef00da404c0469129022600440e280c52b1601e40a28467224644ac27c93170202024c084911e81cb031c0089129224e100c0298fcd02ba01b48098113008a139c88f8039289a3c840e2809101d2039426a871f0e5a448c3af8743103601e40a280c5225613e40808093021344b4284911d0baa174c18e858710950406008817300a63f342078d2d075e230413e842d21f9031e894912700da404c008817300a63f3412b84e7223e031c8968d2d22460394078d12b1e4203ae0ee856081cb0714264409382fa25b42b0406dadde00460088d25224d0046008911f09ce44a200cc96d155500462839055225602a400880531f9a05641ff801921c20404036809321fa05d407284a9069a448c98384fb0752354cab5901308665012072d12d018f099412f86c6815303cc07291251e4212040dd409380220404706826b04c609748969089217e085c2d984a70465006682a80f100da099c00c90fc80db141c00881e3225607c40298fcd20aa056402294f70efe00e40368135224606dc4518ad0803309a4130825b211242fc0639178802344ac0298fcd20aa056475c80eb2252137c2739127223e0ffc0f993070022404c1478113037202a400c80932245006600295d1003209a412d912d0b6e42fa00cc05300323f32054d12909be07cc983912709ce447c1ff90551d7203ac0f1912b00a63f340ac8045021202a427d912308f2102c27583e906be12ec89683a721fa10cc13587b4815300441478a1c802344a426f81f3260e139c88f91271d72078c895805320aa25247908ad10152014c7e68159002102a60298fcd08f256840fe401180a63f34054911d05f64b1cae8912300ce13ac9ee8005002242fa0fec46708f2552c39d912283e7078c895805303e6078c1478a2883e725245148ad1002d078e895805f2251077e2aa911e838703cc0e19124837f03ac0df8eb883ab168c85f41c381d603940dd8eb91e4212b49ec41bb9c1a03c407580e521c23ae479093d929b6110422882c280a7014c8954169944e404a076d59f144d01ce2b4912880a701cc0ed87f300e6076c02980ed1d72038c0778f21224a059e24085650a8d014e0298eb901db01cc0b3912880a7070c87e912702d2) (q (ReplayFast.packedGroup 6 0xe5ca8d820b020a017c033804101ea001c02b82a10095015eace8afc80830e5c1cc820b006a546c137805f020a010493c835706b2243c9ba82a100ad01061cc827504fa4874020407380c22f7a036c35905ee4a1a033d35326fe59b2030c3e51b81017e60b800680bb408c0d28f8a80b33b0c0d78f8a80af27644d8808f0c3a0e1c2ff4053940a28fc6dc4035872e546c01a4051984630ca01ac02d020a0b8410680351a5a0d4c10583970732305ca47916f25024e1c7269375053a5674b77804b08760a840be823c806b0b8410682d704160e5c0828399005a305ca47916f25024e1c72693750cda19d4ace96ef06de00d402582a1008305f4020404b936230840258051137a26ec4e5838b2d1d01461b895f907162772025c9cd13ee0e2cafc4041a2220f5c5628bde806b041407a85630826442c84c914b1fbe3e4c767852b06060a8c02e402d872e001a013c3ad004d0046a269031002244f200bc1871829004656a8af71da2069c008817301f20284a4b81371fc2008c0868395038e035c88782af062e056c05d400d88362302003c007000606fc82a4003800e38340068f2101d2038c07391251d7243848958565000644a2006d44d000e3ae40779125225607740b34007802e15440298fcd005a3dfc0878157000e04c4050912b26b60002003c039224e014c7e6800d09f6448c00391252256100c0168f7f02ae00d40228e0d0ea64a5c02090fd09560974133826b211242fc870912d042e16dc2de805102061c54160833a8083014c7e68045005a3dfc01a81570072449c003912508061d4c94b800d09f6448c00b8041260d003601c912700963c840298fcd005a3dfc0878057001a1d3202bc0531f9a00b47bf8157021e00e489380170aa2001c89284032256012c790813100021aec2898805001b1d6404a8078800f44ac02580531f9a00b47bf810f02ae001c82a8ad1029e0162003c0170aa2001c1f39122800f003402580170aa200e489380531f9a00b47bf810f02ae01141fc84fb2256019c02f810700ae447c00384b9086612643e7880700d9001e01c912700a63f3427d83f9005a3dfc08781572afa510c00384330b9e5a4c896405f805a3dfc0298fcd15a2053c3dd400d8096014c01c91271f9a017c89184fb08ce3c840168f7f00c2003456881072256005c2a8810f02ae01140338057223e1d2c3ec87d70e9e2014098806d835a144a033c035277e1aec03640618072449c1fc912300bf11e4895404b809644aa02bc41100e5012e00b85510072449c02583f30806025c892404b802e00e402b912300c2449498381dd00be026c4b58195247a012c8b7405f81f200e489380531f9a13ec0168f7f02ae00d4022901300ea119ca268eb900be0224042841500ce44b406b802501161c7c3eb824d03aa0f82045c0c50369022602f802d1efe014c7e68073122d01d607c8039224e014c7e684fb005a3dfcb3980dd27f6022475c8a2700ea019c1e4807384ae06d40bc808680cf0abc0298fcd005a3dfc0878157006a011420a912d0fbe43841cc82c5036a0bfc88e40618072449c0298fcd09f61544ae28481202601840ee93fb012e3ae4208841900cd01860168f7f00a63f3482a814f00c1015e02b801680c306e43dd405f80a63f340168f7f02ae447c21a808a80af015c24685510072449c0298fcd005a3dfc087815729f6447c09887530e7a1f4c02f9125260e55fc0ee96731d720224aab405f81fa102cac084bb074e10cc23240578072017c0399306802f00e4893802d00a63f340308057225613ec8918017012601ce0168f7f2afe35e40b4405fab8a023200bc0531e423f3404a802d00c244ac02f801702fa1a0c032d59d0541017e016805315a230d402f801680af018401c912700a63f340168f7f021e019402b930d015e06dc01680a9289a44ac07c82a10abe5a7a02bc06100ca00e489380531f9a00b47bf8157006a011402b90fd0072449c0298fcd005a3dfc0ab8511100a201c3ac874f09ea0cb4a2040658072449c0298fcd005a3dfc087815708060ffc20383f901ee449488f912d2246053c1c790fd00ca05243ad874f00e623a45b64073aa06219c22382a080cb014c7e68e0d063204cc85f406180c200e489380531f9a00b47bf810f02ae3834a83813108060ffc20383f90e9a449488f912d22461d6427a8133217e0c7c88e40618072449c0298fcd005a3dfc0878157008a44ac27d912302621d4c030951f29ee077c892406180a63f340168f7f021e055c0988757101a00e489384fb224644ac03285170d76018482a807329d6030c87e966f04ba0ab485f40c3818644b4062c26907324382061c0531f9a103c1e680af9e4202560e5911c80e70cc487e804187320102030c0531f9a00b47bf810f00c253f201cc0531f9a00b47bf810f003e154401c9055038601cca7e801f007200b461a817d22550106002825b04d2098485f912d00824222039c03920aa018602980af1f9900e6039801fa25600e489280531f9a00b47bf8157006a0114061801f00c205ec4b581d72cf23c8407491292ad20654af7938b020a08ac002853b09b610cc88f83fd049a42fc12d82dd0e560efc3284061803e030c01c912500a63f340168f7f021e055c01a905500c206dc568919907aa02a4002848d0262448c3a9809504b6098468f4061803e) (ReplayFast.packedGroup 6 0x3ca07bc39501ee001a080c08f10663ea407d829f1e3e2b3a07dd0db1f7e0c7c85140f7812a08ac9c04079871601e2079c33d2d720e5400380f18142305c0468067191e2e6a076c3950142006c1a0951b271503ae1ca800681c7038c072c0a10006025414880e70682039406782cc81cf01f41e840e58142000c1a0801b01f20394071961305220122071c0e3068103961a0801b019e0122071c01b2502012206fc24d1072486a067c003291e0934128829125021654ad180f9032e021a066cfdf219a0c6488540cb876213ba064d4af03a1031e389846a818b07a41928aaa8177028405d84ef0187158c8b940bb89de0f6c28d810b061502be0918576814f08fc1e7863124b2118c20c942680bf549c02f4053814e279434680530a7202bc0b5886d24ee288c263929b0bf61cd44fc40af814e279405789c903a246e443987a106e227d43f6808b044646ec51840b390e61f5443b86a30a12063406640af8d6620dc1ae92c70c92272431591b9050a21d4509964f1469014e0298a03139227d435580af014e18ac92380b3028208fc04985c3055628449259229045a06041b082fc8167029c518868b23fe2872057c9f51392014c50181d10d56029c3429227274a19840c08295027e27946cf8a30814f14e451d40538a72014c4e680a7015e0c8443f91b12bc627da057c53900a616fa053c5390686305a029c3430e0614e405380af06fe02cc1b589c300a60c8443f872301261c1a059c37f05de1aac26240af868614e40058a1d01531aa418040a78a72029c1a1800b1789029e31e822f1391024e0a0807080bf16ecaf8859e802f10cc00b81ef00be005c0f7809315ed00ae34c86e305b600ac208803e81275164050809280bf57ec2ec89d4802f017c05380ab014240c41158016814f41c4b77805f014e02541bb82a0812b02840ca409386ee065202fc433177241c2015c1370056133c06f404986f2017a023c049008e431202cc48f00b1023605082b481171a2442a408986c60af2037c07d00dd01d6373828280e706441c440618ace0be201ac0350739016607d8424806b000c1cf402d8a3e1484043400b9e5a2bd45fb83631741000e044802d072e000c0058035035227dc02c89dc806b00b401a8397073201849a98075000101860ca802d072e000c00593cb011600b41cb8003001606a4030402d805a01ca02cc371137900b61cb80030016023402c802c80f3371404983732e3d01661cc8089020a00d43e58397011a000c00582b500ae17cc02c838d012645bc940807902fe08da049cb5906e63712046c22b072e000c005808b890a25045694089814201ce00589f480c327a44ee836713ed00b64d7836d2471002e0168105006a002c0b9850c80bb033c89f402d872e00d4082800b02e608445888061005a006c1158626809744f4059910e805b4b1c00581730732525c007826f02c60942007c19d0bdd002e02583970732000c016800f033a4dd400581a520060c54806400b80160e64016800f033a4dd41cb800300ba01b4940884f04563082036d35303ae4f2a02ec39700a2000a007c39700065bdc007835700a1003e1cc83970016012c082820511b60fccb7b826f000606dc33a821f00f2032439485a1001e01746d8818f06b60e9c1f181d303ae456411e89811fc50176064867f0cea19b460b86fb23360e9444a402d801600b40eb913e805b01b4016804b072e000c1cc9101060a002c01a805d2046044446f874d0e861d940208fd50636022489f8003036e0774794809103160d1c03940898352305a039c23b05b2151423380cb2406279a036c399001617bc020c1db227d00b6025839700060e64880830500160414a4780a1005a17bc9ba8afd1c9a57e44dd402d872e5bdca93835b03ae5674304400b80960e5c1cc802d0082523c0338003220205847ea85ef2dee1ca4162952706b63ca4847959d1d860164afc80e30015019e9ba806c808300d4939804100c20e5c37d801b2bad01861cb805e8083041401a821102da5a8c016839707321b7c02080670df60e5c1cc8bdf182e0184a9385d680cf260c039402d872e04141cc802d00ce0224003808b26ea4a1c011812101ae0d6485b900d1e3a0d146fd408b87320e5c01680670112022a03ad37f0d6601d46b6408b8f8a3f22044c72923be523c9638a5d171d019e1cb8007005a012c1cc80670612420ca938e4d216e00a418f92871f9101e614e866d0cea01d61a986d880cf0e5c1cc80670e0601d43c7948f25023934ace908305463ac2033c39927c200d47e4831f216e0b1478e81cb14ea3c4c8ee815e805b012c1cb831700ce00b418293e100f2523c94093871c9a56743c78fad054639da03cc067009600b4182803500f23c4c8ee8001175e0df44d84079805a012c182807580ea0e2c1be8bb280eb29b41bf8a7480cf012c03383050059019e18a8317072e019ca478dc50e5201e41c3807514e901e65a38075a7964dd47de406780ce0dec1be8a5880cf2d9c1c38a6c8097012c7c58399062a3dda025cf6b009600d403a80671f1501d6082816d0a19019ea9383970006012c9ba8f4d068a0e647bb96f706b63d9418189de80973e2c79f839916e1010688091390d7e450201ac03504820e5ca8d820d0096017c020867f05ce0d5a025d6ef026e046c1ac805e80830e6413e921d04ea)))) (q (q (ReplayFast.packedGroup 6 0x22caf7807d01eb094445c407d80fa0b8491740c3809a017c359812f1e25013602f8cc5009a321429980c28193306465181ed16f1030e056808b0a7a287460c8ca316f20e1c06080111e4901ae03580ec809b0134056caa30117028450e404d8c5a017c35b86b3009a28a40908ceb19862ddc43281fb10e9013629e86b7183218b45bc8ca3009a333a02fcb1f0d6e333c061857b023602b450e86b327ce21dc3b788730f4221d495d83750c561adc33a866518322de4142863b2be63bcc4208ccb0b86107402f822301162f3a02fc5510b321674301860b0c620ee49338c8500be00040c080a122fa078454f40c3943a1544359811e815b1acc0e8407f870644fa013cfdf26e645a2010c02100fe05cc013820f0a4d009e26f84e5004e390c2d540278042146c26f8207004d013e129800e804f1acc1854021804215a42b680c309c6009c22e865b1411009e0618021041626c49d084e30ad215b42b180ad004e013c9fd8108804f103401383ed07d2092ca268cf3103e191424e404fa89a0cca010c0f5018605cc3e580212d1a040429392f309ca21e42718507006a0cac0278127143a07445098a350b3a1a14064832682031b9409b40218f96030c0018123029e1b9c72484df03ba04040108e148247030c51480f5006a015e50e812300ae0742091c123062629020a7c0f502e604de01a844d026d03d606183950f96346426f81dd03ae000c078800d000a3cd489e91752062443c1358a908187028407a80c32d45031e03380c6813b0a4404e404981ca1a2c2e64017802e0122046c0170119002e00b800a80e7005c0394149802e07da0a3c01708c104b600b812c828b005c4a5413f802e4b4a09ac017270104ce00b8a668263005c6764127802e28ea092c01717c1048e00b8a428243005c663411d802e2ad208dc01719ad045e00b8c38822b005c65c40e5802e2e32065c0171a1502e600b8c728157005c6814095802e0de2044c0170a7500360bd800c80d701ac5bf966112922342035d3fb087d00ae1b08489186d006e34d802a802f005c00d406182e207aa02fc57b011101563258094803b00742cd402ba3760f1402f4017845600ac29a80b90ade15dc423806b01ca082c22c801700aa408c54c8385189100ae34c853700c247dc05c802b019613c2015c0610bb200ac2b280aa80230f5400840b785d21a243528143098e08243d49241016e214a089c20b07b904461c99558821f003c047410d8c4628c2085cb751712108c1ec8795290904260d08c7104da3bda07bc1cd011d02ae072976308b22bda015c0b90a6a15bc2b8817300550246048801b80360284072401b81ca08ac0ca80ab00360422055c0ab045605bc0358847104102ae072816f045601ac07b830d02160cbc00d800100d610cc381801b10f602ac88887e51da5042e0b7806b01ee08ac186869f0e06006c53b80e5044221ea07bc0f70a0601aa07bc0e50456042c5f88433003600040fa8ae7015603da085c06b273a21fc920919701c9040e0ab87de81cb08ac03587030036189a044c49f0c7210da035c06b020628f2035c06b011203940818cee802f05f400b40e582062ccc466810318ea0da403580e501422ada081c01b020606a446680a1032a0154224410380d606a4044c535002d01ae466806b0206211c0444109830a1122044c1a90112311c5f580a1150a006c8fb8001032a3c4c0c28773203d0226050816f0212042c5dd8a95165202243de87ab185232141be844482170d84050816f003647dc00081950b2e3c4c085810d14de2a5c4448a5e821b061c1be901e821729e45a581870702407a084c6fb17760d94003406b919a01ac4238c48820b2a340608c4e80d7040c42381a902de1a1c2bc80a1020a04245378b952a360d840358c84821306a4050816f0d0e15e41b28c85011e0424b62837d153104260358a4c820b06a4050858502de006c00085971e26041405081f9172a29bc59e8bbd03064bc2082c08f020a0df41bd8a5e820b5b145844103908e327207bd07327c63b4a067c99114510246029853a808344f415b8f34806f07640018091059a01040ed80cf006d024607b81d303b60e5402081d9000606dc0028f372066444415b809104ce0b7a080c60f0c3503de0ed80f7020203dc02081d303b6000c1038103049a09c401a410384522bfc14a811c8203165c9c6803481ef00d40ec81d30006081494082cd04e2012400d834081cf146c1c840cf9a1e3c341598f1480af1c0c35d817900060e5400283412d7209dc31380570c9e2722063c20f041626c406389b701ee0e54001817925020a4407980e7019e0d02063c395000e0404a4789e5018e3e2c1848b63211d04061ca951b009103ee7c58309211d03de62682ec81e74a04148961281e30b340d140ed8bc6049a075d3a113a903968cb93c326d5038e2e1812481a31714092406782f2019a058c0a113c9027e0018004812b0a4c04f82cb05a501e632a800f14b5019e033959d072a019cb7780eb003603cc07180950366001c0508078812b02540754079811a2d6c03c85f2812b019c9ba839501e6038c00d80e50142000c0479381012a523c0678b63020203ec4198fa901620342072c067072a03944b540eb81e60d02033c0eb01f20e5407680070142305c0338b9b011903ae07580ed072a03c2079c0f701da) (ReplayFast.packedGroup 6 0xbd40174045848e05ec10880ff004248f45ff401f832a007a01cc0031f823c540f28aa10396438a00fc24702f6084407f802117fd00765d589d88017002c00880c6801705ec0058107082e021c19e8d10801700e41ed8395003a002c0bd8039271e008419e8067005a03e44f280f1136e08a403b401da58e002c03c817b00724e3c68888370c9203744c793e1271a023c32a8b8916f20cfc531400b8016475435986fc80170e5401c83db003e0abc0bd8039271e001401080790656007416680f9067a021c07984130fc6011409f81450716002a00ec0390d9a05ec9c78079002e09c4a47928122de0bdca4c883901be026c00e9672808b017c89a91411f160114081403980a200e44b680a100ad0146103807280730e540368051007101e613f817b281501de07d800680e70cf4016406f85c6034c0b2406b80e60004268801280d30284048406580020152030c12d00ab28740938a0313920dac02a96bf13e9015651e812700aa26c4501806113b2477403286b103a21a14294406580aa023a030c055140626c41c0843d011d015650181272d1a015435991d513b220dc9638635142628d403289e480ab049c030968d00224b1c51481d1142628d428485a900aa28c2030d68d03a2284c0088a290552282202ac0e3047d012e1058108804f000c14c803b02a246644f9401180223c4c01385630a32147403082d7009601bc47d404b80223c4c013856302fa5b5c29e93fb069e004478980270ac6146428e82d7074201848ea86652dae1b940be829b0056012c3058111128627cc4d8404b80223c4c01385630a32147416b80610a7a5b5c372864b106e0154b5c80d8804f012c00896d70c9620dc0e891d500564b1c29e8027023a2a845468ab114a21a1409e404b802247543398f1302fa199427696d70c9614f4372804b082255e407e84bd05260262025c53d00223c4c0be91d52dae023c33286e5053602bcb398003004a0a4caac804a80c30b5c1d140118aa200442a085c9005601dc963853d04160e440308567131e27640348a350486284c3cc80db21a101a62a8807713e901861c8857300d201844ba4069865256d40f3802329410046963853d00d200ac2e4817d00f201ac03e8011142501f6060807d00fe28d2035c9d90023061400889ab20624dd4035407d818201f450e807f80223cd203ec50b011d01e6034802b0b9205f4963853d14c62ac45508aa31362004489e8f350572150a034d2c70a7a01e45318ab115422a8c3bb883500d2023a03cc53d00f22dd4627838100fd01e629e92c700fa108c03c8b67171223745bc88e1031218e441d86ad098e042c1ec8b6f2e52101412f88151026206492687ef25824af443b847109fa141447380bd01d2057409c91ef013e234203cc53d258e190406080790702062479483d5204501f608e81150236039405580b908465acc889972880f32d9c6378105189e37e462d406586ce1a3417581aa804f06dc013802b032900be33f82f7076e00ba027d0712e1e44f2026c11b011e047407281150a1602aa01dc46f01d900ae00c853d009e00ac195803506aa00ec02685410226082c4a2841e809b013c015832b006a0d5401d86b70e42561c12a810e8077006429e86b70c9600ea015c04f003214f435b802b0c960a4401dd6d700fa561c07a402b803214f435b86b300561504089820b128a03dcb3396b9018500ae33a80190a7a1c841ea802b11a2000c01d8357072a440478e81cb1f9100ee00c853d07aa1adc30996d906aa462c078817d28060464032402b803214f41ea86750d6e00ac00189b100765b641aa8655000e0e6c099403b86ae0134ac382548057006429e83d50e4219d435b86b300560d5c4d8803b0186023a01dd38d07261c4cb5c86550c0e04cc01d96608057006430983552316001c0be802b1361013e00c853d0d6e1acc33a86e5278e2bac1ac9267144a027430586132db205f401389b1009a03ac57b890f09265ae403c404d80064f841ca8078804f03b49f08b9a8033009c00c86b3004e28a400081b7010a009c0269353009e3092026cf13036e021457d8937009a141c35b86730cea199404e921900f61be427984f1037a0222042c0270d6619d49f0815102a61c84097807b00464f1c06b80c480bf4404a3b8fd4809b009c098804d004e3092026c6b3004e33ac342804d10c21c8c514976116490136359802719d606345e94027804e023c01381172d1a009c579804d0d6618ac0e889b91819009e090804d0d6e1acc091805f026e1c8491e9587004e52645fc913a804f0a5c128808513260fb4013413780be2892032c00700ca00aa091c1230d6600040484123944a4d4c0908721009e04dc7898122826f1acc37e96b90b12550c2608a00824704849a98721009e1adc061c0c30745013e35b938b072a1c5c027412180be0426050809122e5017e02f86b30002042208fc5590532149c27088688213279434682e9009a1a740cc8101a3722722061d1df001d017e02f86b30002049a02fc12701420134789811d028607d402f838701c9017e7e893e120b5013602f804d1636013433a853d01162c3c5278aed01862b2406083871e52027604e83d524cd030e026867515da022c29e86b70c960a448b793c71e261c8403e817d2bde04441288296809b1adc33a804d0c960a449e380c30a7a)) (q (ReplayFast.packedGroup 6 0x5134aad80b500f605341788aa315423584558401b88be2d3c01e40198c62072444784190f11004e11f80070d360f14af891bb04f208c401489e1001e0f3c3188433001a16841dd801f03a215147249159229e0b2400986110b5e029c152809109a2028411e95ef250e1e72009c433079e007c2a2823f0d360f14af891590b42453c16486a31f2e46ec13c82190b86006c02d80d515663b4c2838091035e34da003c429237608fc13c80710c8a001a007c0130126004c11f91bb04f200742f486450852001e00682390dce003c0034013802646ec11f8279079e1a6c21983c52be2006400e85e90b42007c2a29159229e0b24a4b89fd0479007e35b8643003500768dd823f04f2220200cd1bb047e09e400988810a6646ec11f8279079e17a400c803f02ee1db200cc533237608fc13c8231004a0f3c00d80bf142a12dc05a4013801a004c09a8004802708fc0a085c300262cac5898d61163d004e11f81410b86004c00acbcf17b635845e34013801a18ac00991bb047e09e411880292a4e27840a0812b04461a6c346801500320cac37983108033508c2e1801d0a8a3254006868d0c5646e4868915910ea21b42d385a525764614a40801919b10076373802b049235b200ac00d0d1a050411f85c3002a20d443f91791aea006466c92ad199d006600680191976080c659401990b61c6468240158d1a21ba009c141047e170c006800f002631bc5d78c5b1602313c42d868d00c5004e0a0812b047e170c8dd8223001a004c3158287002a2f3c5ed8bc70af618e40ff885a802b18ac09591bb04461a341758c588027003456f8b2b16262c7c34682eb061e4b7c42d400fa706304a006c117001a008408e400d836e004c065800f0056003496385c10c920132007c011026202e4001800f03a1004e1c5811b024e061426b80b90dce050c09280b703a2073c34a8127036e07bc0fa81310a36052414d8fce801f023c177811d02360df426384cb031211b2006c02b23a900164f283711391000e96386b323aa000c5bc8ccf1832001412190c3070e02b2001c0030d6647549638d27002a00342e086490dca003c00c83d9181a090c34a80132e2100662e08649218a00641218c0c8033170431a9131218a0ae4bad4005ad224e3414040038022001400186b3258e475419e82530daa1704324898f002a4ddc0348bee800700d400183a2802b1acc2e08649258e32cc055800d0bbe2caa009c4311a4e0912007c6b30b82192496383ef284646aa006c6b30b8219248ea92c717122dd40248b8519c2358434981b0800f0254003400980560a22001c023003a06dc00c800d0726000c04a800911a203b468d8015004d002637381b7003e182c00489f3052a499c3f9873305ee0a740a680310106025a004c6e7003e51340a595c50062004c0048b7f069e003c4348c2680130224035894908a60022009c9f9001e346c0094031800204bc52089e513f20cbc00787f31b29009e048804e804700740db800d004600044f2802703a2049c4e4967b2781008e00e8019001a0e4c0018023005f27944fa838b24de21fc3918101024d008e35d802303ea414482e838b036e153401d848d090225dca269067008e41ac8228e9707ee03bc12e8033116247f47af815b27423e9a011c1b70046009e1c5808e8047417402180812b72488200fc0590691007600f801d001a00040a3401d803e007400c839305b20d8401080a1016227244fa868d020218ac3558875290223ac2fc8637266232543c98a3080430284093401f803a00640cd401d80320d8408e801d192a4b8c55b401d803e0e4c00e81d10f260b6408e836114a22abc47889b114e2023c43a82270d5623ac91485f9054d007e00c8ab6803b003435d815e8033003400e801f0d7600044d88019003a009a00cc00d003e1aec000801923a9007e00f91dd03a1007e00f81d08033006402a401f803a4b1c1c9801f0fe6477c087401f9ada1b7c349827d1a020b9200ec393003a47742ac8299056209f496385e50d2635b46af968d09c220dcb7d80890d66477437280a123be16b414b89f4803b0034b46800300020074015896d23aa024408f401d80ca0036084800d2742000c3908153004645cc3ff803d01210036084839300ba023a005caab023a2a8c55880d1155d001600f8021000a091c0bd821101f24e2c001805526b6561c06f82cd0039001600f8021048e002c0068cf70122263402a800300964f1c0ee89d900820012006c01f048e0244103800d006e000c005804b03ba04ea010c00b0042007c02a824702f60b54a0d83db2b4a104c0db8037141e00bc029845d12125674523402f819e4f8cb4680890cb6051c64e401f8142007c123935b07b5007e12383db0d2a05ec10880ff01f2459c010801f005e00c435a864500ea125c486842901122d02018c17b22ce084407c833307b61a549398021085e0ed41128088805f00bc12383db03662adc551811d011a02a2017c021005e134426980ba805f00840bd824722ce084407c80ff07b6007c3f980452a9200e44b786bb01c24e2c001800b005e57bc06f80312216099c06691611f2645541fb88b08063000c00f82470fe605ec10880f9271600848b380ff008a552401795ef01be136c04496fb00620b4400187f301be002c283808f12ce0322017c2471682136c04480a50252) (q (ReplayFast.packedGroup 4 0x2a84003801b24da2abc3458aa323fe2ada00dc00d153218a455190fb249a21dc4d8934314e1002e0058007003600442a8812d1391006e0058a508033003447893bd0031002e003800b154600442a8812d1439002e0038551003a002c008801a8017002c003401d801a18ac003863d0d5200743dc8a70803b1c0c2a8812d0d52131c006862b016227d41b8800d01621a341748582803704b451e40138022001a005c011156d001e0068013154626c40038ab7273e02a2003c013154626c4006800303a2000453885970516001c005401392da006c00181d12d1a028450e8a130026188400380ce8037066c045800d23fe1a340584019993a001c67e4015801a1bb46b4800724e1004e006810d13ca2874509868d28fe0032007c52d1fd6108c6514007801e46ec11f8279079e001c2998ab309de146c28e8933066e02fa003c23f0b86001c0098019002a184430c91bb04f208c40128219001e0f3c318869b003613bc20d8933005a0074a2687ff2ab6302c00f80a12bde151c58e401f803e003200ec231001a11742158b4f01fa302c00e801f9392284c46289d8803b0284af789b4803700a404883b3014204d40518547051a561c04a4019802646ec11f8279046200a40128007001e170c1e786310d36029c04880a12bde151c00c85dd0036) (ReplayFast.packedGroup 3 0x800b000a00644369277000e28f422b8cd880030004002800d000607449e68011145227940598a1c800300140068017000607449e6886d24ee00440038185000200240074005826a0014006400b801600bc003400b800e06dc04786ab07164e4400640078016001c4fa400b8142006a003c01b0142004c51e800b1426007c003801b0416007429f800d109e276407381d10d0a0bcc010887f0a66092c1e1872306460d8400a4021801a24b4504401f800e006c105853f003a01bc10d8146803b004c00d80070aa2018200dc00b000e2a8429e800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35597 : (runProg 6 (evenMask 217) (s35597,get4 s35597 0) p35597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h107 h109 h120 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s35597 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R Z7323 u95 95),(R u1 Z5 1)⟩,⟨(R Z783 u32 32),(R Z4820 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1834 4),(R Z5448 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6526,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z171 68),Z3883,(R Z7518 u46 46),(R u68 Z171 68)⟩,⟨Z1018,(R Z4964 u91 91),Z1018,Z1018⟩,⟨Z2012,Z5661,Z2012,Z2012⟩,⟨(R u121 Z2945 121),(R Z6770 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4314 u91 91),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 Z372 68)⟩,⟨Z1296,(R (R (R Z5111 u56 56) u86 86) u120 120),Z1296,Z1296⟩,⟨Z2213,(R (R Z5863 u56 56) u120 120),Z2213,Z2213⟩,⟨Z3209,(R Z6943 u47 47),Z3209,Z3209⟩⟩,⟨⟨Z599,Z4683,Z599,Z599⟩,⟨Z1567,(R (R Z5294 u56 56) u120 120),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R Z7138 u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R Z7368 u95 95),(R u65 Z26 65)⟩,⟨Z859,(R (R Z4874 u78 78) u107 107),Z859,Z859⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z5488 u91 91),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2753,Z6634,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z218 65),(R Z4024 u78 78),Z7567,(R u65 Z218 65)⟩,⟨Z1090,(R (R Z5008 u56 56) u120 120),Z1090,Z1090⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨(R u57 Z3001 57),(R Z6802 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R Z7751 u47 47),(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5163 u86 86) u107 107),Z1363,Z1363⟩,⟨(R u106 Z2284 106),Z5990,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3325,(R (R Z7000 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z655,(R (R Z4719 u56 56) u120 120),Z655,Z655⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5325 u90 90) u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2613,Z6306,Z2613,Z2613⟩,⟨Z3566,(R (R Z7187 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R Z7414 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,(R Z4902 u78 78),Z930,Z930⟩,⟨Z1954,Z5521,Z1954,Z1954⟩,⟨(R u53 Z2822 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z301,(R Z4122 u86 86),(R (R Z7602 u47 47) u95 95),Z301⟩,⟨Z1156,(R (R Z5058 u86 86) u91 91),Z1156,Z1156⟩,⟨(R Z2081 u120 120),Z5752,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3073 u64 64),(R (R Z6853 u47 47) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z506,(R Z4520 u107 107),(R (R (R Z7796 u64 64) u95 95) u128 128),Z506⟩,⟨(R (R Z1444 u90 90) u91 91),(R Z5202 u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2437,Z6082,Z2437,Z2437⟩,⟨Z3380,Z7053,Z3380,Z3380⟩⟩,⟨⟨Z711,(R (R Z4756 u78 78) u86 86),Z711,Z711⟩,⟨(R u106 Z1740 106),(R Z5360 u90 90),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2665,(R Z6366 u95 95),Z2665,Z2665⟩,⟨Z3595,(R Z7235 u47 47),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3859,Z7468,(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R Z4928 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R Z5558 u107 107),Z1974,Z1974⟩,⟨(R u57 Z2928 57),Z6737,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z334,(R (R Z4239 u56 56) u120 120),(R (R Z7651 u64 64) u128 128),Z334⟩,⟨(R u96 Z1213 96),(R (R Z5085 u86 86) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2176 106),Z5838,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3104 u128 128),Z6901,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4608 u56 56) u107 107) u120 120),(R (R Z7837 u46 46) u47 47),(R u4 Z560 4)⟩,⟨Z1500,(R Z5226 u107 107),Z1500,Z1500⟩,⟨Z2485,Z6150,Z2485,Z2485⟩,⟨Z3428,(R Z7086 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z746,(R (R Z4787 u78 78) u90 90),Z746,Z746⟩,⟨Z1790,(R (R (R Z5413 u56 56) u90 90) u120 120),Z1790,Z1790⟩,⟨(R Z2713 u120 120),(R (R Z6446 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3651,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R Z7344 u95 95),(R u1 Z12 1)⟩,⟨Z793,(R (R (R Z4845 u56 56) u78 78) u120 120),Z793,Z793⟩,⟨(R u68 Z1848 68),(R (R Z5455 u91 91) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z6552,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,(R Z3976 u78 78),(R (R Z7530 u64 64) u128 128),Z175⟩,⟨(R u53 Z1036 53),Z4972,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2018,(R Z5679 u107 107),Z2018,Z2018⟩,⟨(R u57 Z2950 57),Z6779,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4353 u56 56) u91 91) u120 120),(R (R Z7726 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1305,(R (R (R Z5134 u56 56) u86 86) u120 120),Z1305,Z1305⟩,⟨Z2248,(R (R Z5870 u56 56) u120 120),Z2248,Z2248⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z6958 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z615 45),Z4697,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1571,(R (R Z5303 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2576,Z6254,Z2576,Z2576⟩,⟨Z3503,(R (R Z7142 u47 47) u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R (R Z7382 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z885,(R (R (R Z4885 u56 56) u78 78) u120 120),Z885,Z885⟩,⟨(R u117 Z1900 117),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z6654,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z242,(R (R (R Z4036 u56 56) u78 78) u120 120),(R (R Z7577 u64 64) u128 128),Z242⟩,⟨Z1100,(R Z5028 u107 107),Z1100,Z1100⟩,⟨(R Z2055 u56 56),(R (R Z5734 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3011 57),Z6823,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4414,(R (R (R Z7765 u46 46) u64 64) u128 128),Z436⟩,⟨Z1367,(R (R (R Z5179 u56 56) u86 86) u120 120),Z1367,Z1367⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z6006,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3341,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z663,(R (R Z4736 u78 78) u91 91),Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5331 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6322,Z2634,Z2634⟩,⟨Z3574,Z7205,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,(R (R Z4906 u86 86) u91 91),Z941,Z941⟩,⟨Z1962,(R (R Z5528 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z306,(R (R Z4129 u86 86) u91 91),(R (R Z7622 u64 64) u128 128),Z306⟩,⟨Z1165,(R (R Z5064 u86 86) u107 107),Z1165,Z1165⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z5801 u107 107),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨Z3086,(R Z6871 u47 47),Z3086,Z3086⟩⟩,⟨⟨Z517,(R (R Z4538 u56 56) u120 120),(R (R Z7811 u64 64) u128 128),Z517⟩,⟨(R Z1469 u61 61),(R Z5208 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2450 u107 107) u109 109),(R (R Z6100 u64 64) u128 128),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3386,(R Z7064 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z719,(R (R (R (R Z4764 u56 56) u78 78) u86 86) u120 120),Z719,Z719⟩,⟨(R u106 Z1749 106),(R Z5370 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2674,Z6382,Z2674,Z2674⟩,⟨Z3613,(R (R Z7247 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3866,Z7474,(R u68 Z159 68)⟩,⟨(R u4 Z989 4),Z4936,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R (R Z5573 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z6744 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4270 u90 90),(R Z7670 u47 47),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R (R Z5090 u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2181 106),Z5846,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3158,(R (R Z6916 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),Z4649,(R (R Z7843 u46 46) u47 47),(R u4 Z566 4)⟩,⟨Z1508,Z5233,Z1508,Z1508⟩,⟨Z2493,Z6170,Z2493,Z2493⟩,⟨Z3451,(R Z7098 u95 95),Z3451,Z3451⟩⟩,⟨⟨(R Z755 u95 95),(R (R Z4799 u78 78) u91 91),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R Z1813 u107 107),(R Z5417 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2717 u120 120),Z6466,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3677,Z7296,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R Z7359 u47 47),(R u1 Z16 1)⟩,⟨(R Z806 u78 78),(R Z4854 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u68 Z1857 68),(R Z5463 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2744 117),(R Z6578 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z3988 u78 78) u90 90),(R (R Z7551 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),Z4978,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2024,(R (R Z5694 u56 56) u120 120),Z2024,Z2024⟩,⟨(R u121 Z2973 121),(R Z6784 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4373,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1314,(R Z5143 u86 86),Z1314,Z1314⟩,⟨(R Z2264 u42 42),Z5958,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3258 u128 128),Z6972,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4711 u56 56) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1576 u32 32),Z5312,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2599,Z6270,Z2599,Z2599⟩,⟨Z3531,(R (R Z7166 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3783,(R (R (R Z7394 u46 46) u64 64) u128 128),Z35⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4890 u56 56) u78 78) u120 120),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1913 117),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),Z6666,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z251,(R Z4058 u90 90),Z7582,Z251⟩,⟨Z1130,(R (R Z5047 u56 56) u120 120),Z1130,Z1130⟩,⟨Z2061,Z5742,Z2061,Z2061⟩,⟨(R u57 Z3015 57),(R (R Z6838 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4486,(R (R (R Z7781 u64 64) u95 95) u128 128),(R Z462 u42 42)⟩,⟨Z1403,(R (R (R Z5188 u56 56) u86 86) u120 120),Z1403,Z1403⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R Z6026 u64 64) u128 128),(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,⟨Z3355,(R (R Z7026 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4747 u56 56) u78 78) u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1694 65),(R Z5338 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z6338 u47 47),Z2645,Z2645⟩,⟨Z3579,Z7216,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,(R (R Z7443 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z4917 u56 56) u86 86) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,Z5539,Z1966,Z1966⟩,⟨(R u57 Z2916 57),Z6717,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z316,(R Z4142 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),Z316⟩,⟨Z1178,(R Z5072 u86 86),Z1178,Z1178⟩,⟨(R u106 Z2163 106),(R Z5809 u107 107),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3093,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4547,(R (R Z7822 u64 64) u128 128),(R (R Z544 u91 91) u107 107)⟩,⟨(R Z1473 u61 61),(R Z5215 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4768 u78 78) u90 90),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1761,(R (R Z5388 u90 90) u107 107),Z1761,Z1761⟩,⟨Z2690,Z6406,Z2690,Z2690⟩,⟨Z3635,(R (R Z7262 u47 47) u95 95),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4948 u56 56) u90 90) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),(R (R Z5581 u56 56) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2936 121),Z6754,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4294 u90 90),(R (R Z7681 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R (R Z5097 u86 86) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2185 106),Z5852,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6923 u95 95),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4659 u56 56) u120 120),(R (R Z7849 u46 46) u47 47),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z5254 u56 56) u120 120),Z1518,Z1518⟩,⟨(R Z2503 u128 128),Z6184,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3458,(R (R Z7117 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z759,(R (R Z4806 u78 78) u91 91),Z759,Z759⟩,⟨(R Z1817 u107 107),(R Z5424 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2724 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,Z7300,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R Z7364 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4869 u78 78) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),(R (R (R (R Z5477 u56 56) u91 91) u107 107) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2749 117),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4004 u78 78),(R (R Z7561 u46 46) u47 47),(R u65 Z208 65)⟩,⟨(R Z1070 u86 86),(R (R Z4998 u56 56) u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,(R (R Z5702 u56 56) u120 120),Z2028,Z2028⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6795,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4386 u107 107),(R (R Z7738 u47 47) u95 95),(R u65 Z418 65)⟩,⟨Z1349,(R Z5147 u86 86),Z1349,Z1349⟩,⟨(R u106 Z2279 106),Z5974,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3263 u95 95),(R Z6983 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4715 u56 56) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1649 96),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,(R (R Z6290 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3543,(R (R Z7172 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R Z7407 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R (R Z4898 u56 56) u78 78) u120 120),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R Z1948 u46 46),(R (R (R Z5504 u56 56) u91 91) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2818 53),Z6682,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4105 u56 56) u120 120),(R Z7588 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1146,Z5054,Z1146,Z1146⟩,⟨(R Z2077 u120 120),(R (R Z5748 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3050 u91 91) u107 107),(R (R Z6847 u64 64) u128 128),(R (R Z3050 u91 91) u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨Z493,(R (R Z4497 u56 56) u120 120),(R (R (R Z7790 u64 64) u95 95) u128 128),Z493⟩,⟨(R Z1419 u32 32),(R (R Z5193 u90 90) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2391 106),Z6042,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3373,(R (R Z7036 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z706,(R (R Z4751 u78 78) u86 86),Z706,Z706⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨Z2659,Z6350,Z2659,Z2659⟩,⟨Z3589,(R Z7223 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3840,(R (R Z7457 u46 46) u95 95),(R u4 Z148 4)⟩,⟨(R u4 Z973 4),(R Z4921 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R Z5553 u107 107),Z1970,Z1970⟩,⟨(R u57 Z2921 57),Z6725,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z329,(R Z4196 u91 91),(R (R Z7642 u64 64) u128 128),Z329⟩,⟨Z1182,(R (R Z5077 u86 86) u90 90),Z1182,Z1182⟩,⟨(R u106 Z2169 106),(R (R (R Z5813 u56 56) u107 107) u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3100 u128 128),Z6890,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4604 u107 107),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1496 u95 95),(R Z5220 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6130,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3422,Z7075,Z3422,Z3422⟩⟩,⟨⟨Z736,(R (R (R Z4780 u56 56) u78 78) u120 120),Z736,Z736⟩,⟨Z1782,(R Z5407 u90 90),Z1782,Z1782⟩,⟨Z2700,Z6422,Z2700,Z2700⟩,⟨Z3644,(R Z7280 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,(R (R Z7500 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R Z4954 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,Z5586,Z2008,Z2008⟩,⟨(R u121 Z2940 121),Z6764,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4300 u56 56) u90 90) u120 120),(R Z7688 u95 95),(R u68 Z365 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5103 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2193,(R (R Z5857 u56 56) u120 120),Z2193,Z2193⟩,⟨(R Z3205 u128 128),(R (R Z6931 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4678 u56 56) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z5281 u56 56) u107 107) u120 120),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6214,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R Z7128 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z773,(R (R Z4812 u78 78) u91 91),Z773,Z773⟩,⟨(R u4 Z1827 4),(R Z5430 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R Z6498 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3692,(R Z7311 u95 95),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R (R Z7331 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z784 u32 32),(R (R (R Z4822 u56 56) u78 78) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1836 4),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R (R Z7521 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1023,(R Z4965 u91 91),Z1023,Z1023⟩,⟨Z2013,Z5662,Z2013,Z2013⟩,⟨Z2946,Z6773,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4334 u91 91) u107 107),(R (R Z7717 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1299,(R Z5113 u86 86),Z1299,Z1299⟩,⟨(R Z2214 u47 47),(R (R Z5864 u56 56) u120 120),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3211,(R (R Z6945 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z602,(R (R Z4693 u56 56) u120 120),Z602,Z602⟩,⟨Z1568,Z5297,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6232 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,(R Z7139 u95 95),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u65 Z28 65)⟩,⟨Z864,(R (R Z4875 u78 78) u107 107),Z864,Z864⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5489 u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2758 53),(R Z6642 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4026 u78 78),Z7568,(R u65 Z219 65)⟩,⟨Z1093,(R (R (R Z5025 u56 56) u107 107) u120 120),Z1093,Z1093⟩,⟨(R Z2051 u56 56),(R (R (R Z5721 u56 56) u107 107) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3002 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4405 u56 56) u120 120),(R (R Z7753 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1364,(R (R Z5164 u86 86) u107 107),Z1364,Z1364⟩,⟨Z2285,Z5992,Z2285,Z2285⟩,⟨Z3331,(R Z7004 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z657,Z4722,Z657,Z657⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5326 u90 90) u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2623,Z6310,Z2623,Z2623⟩,⟨Z3568,(R Z7193 u95 95),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R Z7420 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,(R Z4903 u78 78),Z935,Z935⟩,⟨Z1957,(R Z5523 u107 107),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,(R Z4124 u86 86),(R (R (R Z7604 u64 64) u95 95) u128 128),Z302⟩,⟨Z1158,(R Z5059 u86 86),Z1158,Z1158⟩,⟨(R Z2082 u120 120),(R Z5797 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3074 u64 64),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z512,Z4526,Z7803,Z512⟩,⟨Z1447,(R (R (R Z5204 u56 56) u90 90) u120 120),Z1447,Z1447⟩,⟨Z2447,(R Z6086 u46 46),Z2447,Z2447⟩,⟨Z3382,Z7057,Z3382,Z3382⟩⟩,⟨⟨Z713,(R (R Z4757 u78 78) u86 86),Z713,Z713⟩,⟨(R u106 Z1743 106),(R Z5362 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z6370,Z2666,Z2666⟩,⟨Z3596,(R (R Z7237 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3860,Z7469,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R (R Z4933 u56 56) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z5566,Z1975,Z1975⟩,⟨(R (R u57 Z2929 57) u61 61),Z6738,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4258 u90 90),(R (R Z7657 u47 47) u95 95),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),(R (R Z5086 u86 86) u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2177 106),(R (R Z5839 u56 56) u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6902,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4610 u107 107),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1505,Z5228,Z1505,Z1505⟩,⟨Z2487,(R Z6158 u47 47),Z2487,Z2487⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩,⟨⟨Z749,(R (R Z4788 u78 78) u90 90),Z749,Z749⟩,⟨Z1794,(R (R (R Z5414 u56 56) u90 90) u120 120),Z1794,Z1794⟩,⟨(R Z2714 u120 120),(R (R Z6448 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3671,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R Z7350 u47 47),(R u1 Z13 1)⟩,⟨(R u96 Z794 96),(R Z4848 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1851 68),(R Z5457 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3977 u78 78) u86 86),(R (R Z7536 u47 47) u95 95),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z4973,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2020,Z5687,Z2020,Z2020⟩,⟨(R u57 Z2951 57),Z6781,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z384,(R (R (R Z4354 u56 56) u91 91) u120 120),(R (R Z7727 u46 46) u47 47),Z384⟩,⟨Z1310,(R Z5135 u86 86),Z1310,Z1310⟩,⟨Z2252,(R (R Z5871 u56 56) u120 120),Z2252,Z2252⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6962 u95 95),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z620,Z4699,Z620,Z620⟩,⟨Z1572,(R (R Z5307 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2581,Z6256,Z2581,Z2581⟩,⟨Z3505,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R (R Z7387 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z888,(R Z4886 u78 78),Z888,Z888⟩,⟨(R u117 Z1903 117),(R Z5496 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),(R Z6658 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z248,(R Z4038 u78 78),Z7578,Z248⟩,⟨Z1101,(R (R Z5038 u56 56) u120 120),Z1101,Z1101⟩,⟨(R Z2056 u56 56),Z5737,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3012 57),(R (R Z6828 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,Z4416,(R (R (R Z7767 u47 47) u64 64) u128 128),Z440⟩,⟨Z1394,(R (R (R Z5183 u56 56) u86 86) u120 120),Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6010,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3351,(R (R Z7015 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z664,(R Z4737 u78 78),Z664,Z664⟩,⟨(R u1 Z1672 1),(R Z5333 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6326,Z2635,Z2635⟩,⟨Z3575,(R Z7212 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,(R Z7435 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4907 u86 86),Z956,Z956⟩,⟨Z1963,Z5530,Z1963,Z1963⟩,⟨(R u117 Z2847 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z307,(R (R Z4130 u86 86) u91 91),(R (R Z7626 u64 64) u128 128),Z307⟩,⟨Z1174,(R Z5066 u86 86),Z1174,Z1174⟩,⟨(R u57 (R u45 Z2102 45) 57),(R (R (R Z5803 u56 56) u107 107) u120 120),(R u57 (R u45 Z2102 45) 57),(R u57 (R u45 Z2102 45) 57)⟩,⟨Z3087,(R (R Z6873 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z518,Z4542,(R (R Z7812 u46 46) u47 47),Z518⟩,⟨(R Z1470 u61 61),(R Z5210 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2451 u109 109),Z6102,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3390,(R Z7065 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z722,(R (R Z4765 u78 78) u86 86),Z722,Z722⟩,⟨Z1750,(R Z5371 u90 90),Z1750,Z1750⟩,⟨Z2675,Z6394,Z2675,Z2675⟩,⟨Z3620,(R Z7248 u95 95),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R (R Z7478 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R (R Z4937 u90 90) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),Z5575,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2933 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4278 u90 90) u107 107),(R (R Z7672 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5091 u86 86) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2182 106),(R (R Z5847 u56 56) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6917,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4650,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1509,Z5234,Z1509,Z1509⟩,⟨Z2495,Z6174,Z2495,Z2495⟩,⟨Z3454,(R (R Z7106 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z4801 u78 78) u91 91),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1814,(R Z5419 u91 91),Z1814,Z1814⟩,⟨(R Z2718 u120 120),Z6470,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3682,Z7297,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R (R Z7361 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z811,(R (R (R Z4855 u56 56) u78 78) u120 120),Z811,Z811⟩,⟨(R u68 Z1859 68),(R (R Z5474 u91 91) u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2745 117),(R Z6582 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3994 u78 78),(R Z7554 u47 47),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R Z4993 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2025,Z5697,Z2025,Z2025⟩,⟨(R u121 Z2974 121),Z6785,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4374,(R (R Z7732 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1344,(R (R (R Z5144 u56 56) u86 86) u120 120),Z1344,Z1344⟩,⟨(R Z2266 u42 42),Z5962,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6975,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4712 u56 56) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 Z1643 96),(R (R Z5313 u90 90) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2601,Z6274,Z2601,Z2601⟩,⟨Z3533,(R (R Z7167 u46 46) u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z913 u86 86),(R Z4893 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,(R Z5500 u91 91),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z258,(R Z4064 u91 91),(R Z7584 u46 46),Z258⟩,⟨Z1134,(R (R Z5051 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2065,(R (R Z5743 u56 56) u120 120),Z2065,Z2065⟩,⟨(R u121 Z3026 121),(R Z6839 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4488,(R (R Z7784 u47 47) u95 95),(R Z464 u42 42)⟩,⟨Z1404,(R (R (R Z5189 u56 56) u86 86) u120 120),Z1404,Z1404⟩,⟨(R u106 Z2385 106),Z6030,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3357,(R (R Z7030 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z676 u46 46),(R Z4748 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),(R Z5339 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6342,Z2646,Z2646⟩,⟨Z3582,Z7217,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3835,(R Z7444 u95 95),(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R Z4918 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1967,Z5540,Z1967,Z1967⟩,⟨(R u57 Z2917 57),Z6719,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z317,(R Z4162 u86 86),(R (R Z7632 u64 64) u128 128),Z317⟩,⟨(R Z1179 u95 95),(R (R (R Z5073 u86 86) u90 90) u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2164 106),(R Z5810 u107 107),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3094,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4594 u107 107),(R (R Z7826 u64 64) u128 128),(R (R Z545 u91 91) u107 107)⟩,⟨Z1479,(R Z5216 u91 91),Z1479,Z1479⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3417,Z7072,Z3417,Z3417⟩⟩,⟨⟨Z732,(R (R Z4769 u78 78) u91 91),Z732,Z732⟩,⟨Z1765,(R (R (R Z5399 u56 56) u90 90) u120 120),Z1765,Z1765⟩,⟨(R Z2691 u56 56),Z6412,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3637,(R Z7263 u95 95),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z4950 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,(R (R Z5582 u56 56) u120 120),Z2004,Z2004⟩,⟨(R u121 Z2937 121),(R Z6755 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4297 u56 56) u90 90) u120 120),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u57 Z1251 57),(R (R (R (R Z5098 u56 56) u86 86) u91 91) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u106 Z2186 106),(R (R Z5853 u56 56) u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3183 u46 46) u61 61),Z6925,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z583 68),Z4666,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1519,Z5257,Z1519,Z1519⟩,⟨(R Z2504 u128 128),Z6186,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3460,(R Z7119 u95 95),Z3460,Z3460⟩⟩,⟨⟨Z760,(R (R Z4808 u78 78) u91 91),Z760,Z760⟩,⟨Z1818,(R Z5425 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,Z7302,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7365 u95 95),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R Z4871 u78 78) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R (R Z5478 u91 91) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),Z6602,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4008 u78 78),(R Z7562 u46 46),(R u65 Z212 65)⟩,⟨Z1081,Z5000,Z1081,Z1081⟩,⟨Z2029,(R (R Z5703 u56 56) u120 120),Z2029,Z2029⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6796,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R Z7739 u95 95),(R u65 Z421 65)⟩,⟨Z1351,(R (R Z5158 u86 86) u107 107),Z1351,Z1351⟩,⟨(R u106 Z2280 106),Z5978,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4716 u56 56) u120 120),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5320 u90 90) u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2609,Z6294,Z2609,Z2609⟩,⟨Z3545,Z7173,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R Z7408 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R (R Z4899 u56 56) u78 78) u120 120),Z917,Z917⟩,⟨(R Z1949 u46 46),(R (R (R Z5505 u56 56) u91 91) u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2819 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4106 u56 56) u120 120),(R Z7593 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1151,Z5055,Z1151,Z1151⟩,⟨Z2078,(R (R Z5749 u56 56) u120 120),Z2078,Z2078⟩,⟨Z3052,(R Z6849 u95 95),Z3052,Z3052⟩⟩,⟨⟨Z499,(R (R Z4498 u56 56) u120 120),(R (R (R Z7791 u46 46) u47 47) u95 95),Z499⟩,⟨(R Z1420 u32 32),(R Z5194 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6054,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩,⟨⟨Z707,(R (R (R Z4752 u78 78) u86 86) u90 90),Z707,Z707⟩,⟨(R Z1734 u42 42),(R Z5357 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z6354,Z2660,Z2660⟩,⟨Z3591,Z7225,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R (R Z7458 u47 47) u95 95),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z4922 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R (R (R Z5555 u56 56) u107 107) u120 120),Z1971,Z1971⟩,⟨(R u57 Z2922 57),Z6732,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z330,Z4198,(R Z7643 u95 95),Z330⟩,⟨Z1185,(R (R (R Z5079 u86 86) u90 90) u107 107),Z1185,Z1185⟩,⟨(R u106 Z2173 106),(R Z5814 u107 107),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3101 u128 128),Z6894,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4605 u56 56) u107 107) u120 120),(R (R Z7832 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R Z1497 u95 95),(R Z5221 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2481,(R Z6134 u95 95),Z2481,Z2481⟩,⟨Z3424,Z7076,Z3424,Z3424⟩⟩,⟨⟨Z738,(R Z4783 u78 78),Z738,Z738⟩,⟨Z1787,(R (R (R Z5408 u56 56) u90 90) u120 120),Z1787,Z1787⟩,⟨Z2701,Z6426,Z2701,Z2701⟩,⟨Z3645,(R (R Z7282 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,Z7506,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z4957 u91 91) u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2009,(R Z5654 u107 107),Z2009,Z2009⟩,⟨(R u121 Z2942 121),Z6765,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4303 u90 90),Z7692,(R u68 Z366 68)⟩,⟨Z1289,(R Z5104 u86 86),Z1289,Z1289⟩,⟨Z2198,(R (R Z5858 u56 56) u120 120),Z2198,Z2198⟩,⟨(R Z3206 u128 128),Z6933,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4680 u56 56) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,(R Z5283 u107 107),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6218 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,Z7132,Z3470,Z3470⟩⟩,⟨⟨(R Z779 u32 32),(R Z4814 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1828 4),(R Z5443 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),Z6506,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,(R Z7317 u47 47),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R Z7334 u95 95),(R u1 Z9 1)⟩,⟨(R u96 Z790 96),(R Z4824 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u4 Z1837 4),(R Z5452 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R Z7522 u95 95),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),Z4967,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2014,(R (R (R Z5676 u56 56) u107 107) u120 120),Z2014,Z2014⟩,⟨(R u57 Z2947 57),(R Z6775 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4342 u91 91),(R Z7720 u47 47),(R u68 Z377 68)⟩,⟨Z1300,(R Z5114 u86 86),Z1300,Z1300⟩,⟨(R Z2215 u47 47),(R (R Z5865 u56 56) u120 120),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6949,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z603 45),(R (R Z4694 u56 56) u120 120),(R u45 Z603 45),(R u45 Z603 45)⟩,⟨Z1569,(R (R Z5299 u56 56) u120 120),Z1569,Z1569⟩,⟨Z2560,Z6234,Z2560,Z2560⟩,⟨Z3495,(R Z7140 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7376 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z869,(R Z4883 u78 78),Z869,Z869⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u53 Z2759 53),Z6646,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z225,(R (R (R Z4033 u56 56) u78 78) u120 120),(R Z7575 u47 47),Z225⟩,⟨Z1097,(R Z5026 u107 107),Z1097,Z1097⟩,⟨Z2052,(R Z5723 u107 107),Z2052,Z2052⟩,⟨(R u57 Z3003 57),Z6808,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4406 u56 56) u120 120),(R (R Z7758 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1365,(R (R (R Z5174 u56 56) u86 86) u120 120),Z1365,Z1365⟩,⟨Z2287,(R Z5994 u95 95),Z2287,Z2287⟩,⟨Z3337,(R (R Z7005 u46 46) u95 95),Z3337,Z3337⟩⟩,⟨⟨Z658,(R (R Z4733 u78 78) u86 86),Z658,Z658⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5328 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2632,Z6312,Z2632,Z2632⟩,⟨Z3569,(R Z7199 u47 47),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3803,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,(R Z4904 u86 86),Z938,Z938⟩,⟨Z1959,Z5525,Z1959,Z1959⟩,⟨(R u117 Z2844 117),(R Z6702 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z303,(R (R Z4125 u86 86) u90 90),(R (R Z7617 u64 64) u128 128),Z303⟩,⟨Z1161,(R Z5061 u86 86),Z1161,Z1161⟩,⟨Z2083,(R (R (R Z5798 u56 56) u107 107) u120 120),Z2083,Z2083⟩,⟨(R Z3075 u64 64),(R (R Z6862 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z514,Z4530,Z7806,Z514⟩,⟨Z1450,(R Z5206 u90 90),Z1450,Z1450⟩,⟨(R (R Z2448 u107 107) u109 109),Z6094,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3384,Z7058,Z3384,Z3384⟩⟩,⟨⟨Z716,(R (R (R Z4759 u78 78) u86 86) u107 107),Z716,Z716⟩,⟨Z1744,(R (R Z5364 u90 90) u107 107),Z1744,Z1744⟩,⟨Z2668,Z6374,Z2668,Z2668⟩,⟨Z3610,Z7238,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R Z7471 u47 47),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),Z4934,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R (R Z5568 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u121 Z2930 121),(R Z6739 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4265 u90 90),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u4 Z339 4)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R Z5087 u86 86) u90 90),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2178 106),Z5842,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6908 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4612 u107 107),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1506,Z5229,Z1506,Z1506⟩,⟨Z2489,Z6162,Z2489,Z2489⟩,⟨Z3441,(R (R Z7094 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R Z752 u95 95),(R (R (R (R Z4795 u56 56) u78 78) u90 90) u120 120),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1797,(R Z5415 u90 90),Z1797,Z1797⟩,⟨(R Z2715 u120 120),Z6450,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3672,(R (R Z7292 u64 64) u128 128),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R (R Z7352 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u96 Z803 96),(R (R Z4850 u78 78) u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1853 68),(R (R (R Z5460 u56 56) u91 91) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R Z7537 u95 95),(R u1 Z180 1)⟩,⟨(R u53 Z1039 53),(R (R Z4975 u56 56) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2021,(R (R Z5689 u56 56) u120 120),Z2021,Z2021⟩,⟨(R u57 Z2953 57),Z6782,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z387,(R (R (R Z4355 u56 56) u91 91) u120 120),(R Z7728 u46 46),Z387⟩,⟨Z1311,(R Z5137 u86 86),Z1311,Z1311⟩,⟨Z2259,Z5872,Z2259,Z2259⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6968 u47 47),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z637,(R (R Z4709 u56 56) u120 120),Z637,Z637⟩,⟨Z1573,(R (R Z5308 u56 56) u120 120),Z1573,Z1573⟩,⟨Z2582,(R Z6260 u95 95),Z2582,Z2582⟩,⟨Z3527,(R (R Z7151 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R (R Z7391 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z889,(R Z4888 u78 78),Z889,Z889⟩,⟨(R u117 Z1907 117),(R Z5497 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),(R Z6661 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z249,(R Z4039 u78 78),(R Z7579 u95 95),Z249⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨Z2058,(R (R Z5739 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u57 Z3013 57),(R Z6830 u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z446,Z4470,(R (R Z7768 u64 64) u128 128),Z446⟩,⟨Z1396,(R Z5186 u86 86),Z1396,Z1396⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R Z6018 u47 47),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3352,(R Z7019 u47 47),Z3352,Z3352⟩⟩,⟨⟨Z666,(R (R Z4742 u78 78) u107 107),Z666,Z666⟩,⟨(R u65 Z1689 65),(R Z5334 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6330,Z2639,Z2639⟩,⟨Z3577,(R (R Z7214 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,Z7439,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),(R Z4909 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1964,Z5531,Z1964,Z1964⟩,⟨(R u117 Z2848 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z310,(R Z4133 u86 86),(R (R Z7627 u46 46) u47 47),Z310⟩,⟨(R Z1176 u95 95),(R Z5068 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5806 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3088,(R (R Z6877 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R Z540 u91 91),Z4545,(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R Z1471 u61 61),(R Z5211 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2452 u107 107),Z6106,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3412,(R (R Z7067 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z4766 u78 78) u86 86),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u106 Z1752 106),(R Z5372 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2680,(R (R Z6398 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3632,(R (R Z7256 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R (R Z7482 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z4938 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),Z5576,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2934 121),Z6749,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4288 u90 90),(R Z7675 u47 47),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),(R (R (R Z5093 u86 86) u91 91) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2183 106),(R (R Z5848 u56 56) u120 120),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6918,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4657 u56 56) u120 120),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1510,Z5251,Z1510,Z1510⟩,⟨Z2498,Z6178,Z2498,Z2498⟩,⟨Z3455,(R Z7109 u95 95),Z3455,Z3455⟩⟩,⟨⟨(R Z757 u95 95),(R (R Z4802 u78 78) u91 91),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1815 u107 107),(R Z5420 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2721 53),(R Z6478 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,(R Z7298 u95 95),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R Z7362 u95 95),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4857 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R (R Z5475 u91 91) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2747 117),(R (R Z6588 u46 46) u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4001 u78 78),(R (R Z7556 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),Z4996,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,(R (R Z5698 u56 56) u120 120),Z2026,Z2026⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6787,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4378,(R Z7733 u95 95),(R u1 Z401 1)⟩,⟨Z1346,(R Z5145 u86 86),Z1346,Z1346⟩,⟨Z2267,Z5966,Z2267,Z2267⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6979 u47 47),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4713 u56 56) u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 Z1644 96),(R (R Z5315 u90 90) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,(R Z6282 u47 47),Z2602,Z2602⟩,⟨Z3534,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R (R Z7397 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z914 u90 90),(R (R (R Z4894 u56 56) u78 78) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1937,(R Z5502 u91 91),Z1937,Z1937⟩,⟨Z2806,(R Z6674 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4066,Z7586,(R (R Z275 u78 78) u86 86)⟩,⟨Z1135,(R (R Z5052 u56 56) u120 120),Z1135,Z1135⟩,⟨Z2067,Z5746,Z2067,Z2067⟩,⟨(R u121 Z3027 121),(R Z6844 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4489,(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z466 u42 42)⟩,⟨Z1409,(R Z5191 u86 86),Z1409,Z1409⟩,⟨(R u106 Z2386 106),Z6034,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3359,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z677 u46 46),(R Z4749 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1700 65),(R Z5352 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,(R (R Z6345 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3585,(R Z7218 u95 95),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3837,(R (R Z7452 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R Z969 u91 91),(R Z4919 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1968,Z5541,Z1968,Z1968⟩,⟨(R u57 Z2918 57),Z6720,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z327,(R Z4166 u86 86),Z7637,Z327⟩,⟨(R Z1180 u95 95),(R (R Z5074 u86 86) u90 90),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2166 106),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3098,(R (R Z6883 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z546,(R Z4598 u107 107),(R (R Z7827 u46 46) u47 47),Z546⟩,⟨Z1481,(R Z5217 u91 91),Z1481,Z1481⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6122,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R Z7073 u95 95),Z3418,Z3418⟩⟩,⟨⟨Z733,(R Z4773 u78 78),Z733,Z733⟩,⟨Z1773,(R Z5402 u90 90),Z1773,Z1773⟩,⟨(R Z2692 u56 56),(R Z6414 u95 95),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3641,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R (R Z7488 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R Z4951 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2005,(R (R Z5583 u56 56) u120 120),Z2005,Z2005⟩,⟨(R u121 Z2938 121),(R Z6761 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4298 u56 56) u90 90) u120 120),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R (R Z5100 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2187 106),Z5855,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3203,Z6927,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z586 68),Z4672,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1520,(R (R Z5264 u56 56) u120 120),Z1520,Z1520⟩,⟨(R Z2505 u128 128),Z6190,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3465,Z7123,Z3465,Z3465⟩⟩,⟨⟨Z762,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z762,Z762⟩,⟨(R u4 Z1822 4),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6494,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,(R Z7304 u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7366 u46 46) u95 95),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4872 u56 56) u78 78) u107 107) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5479 u91 91) u107 107),Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4014 u78 78) u107 107),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1087,Z5001,Z1087,Z1087⟩,⟨Z2030,(R (R Z5704 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2999,(R Z6797 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z422 65),Z4396,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u65 Z422 65)⟩,⟨Z1353,(R (R Z5160 u86 86) u107 107),Z1353,Z1353⟩,⟨(R u106 Z2281 106),Z5982,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3319,(R (R Z6991 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4717 u56 56) u120 120),Z653,Z653⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5322 u90 90) u91 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2610,Z6298,Z2610,Z2610⟩,⟨Z3550,(R Z7179 u95 95),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3792,(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R (R (R Z4900 u56 56) u78 78) u120 120),Z922,Z922⟩,⟨Z1951,(R Z5507 u91 91),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z281,(R (R Z4108 u56 56) u120 120),(R Z7594 u47 47),Z281⟩,⟨Z1153,Z5056,Z1153,Z1153⟩,⟨(R Z2079 u120 120),Z5750,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3068,(R Z6850 u95 95),Z3068,Z3068⟩⟩,⟨⟨Z500,(R (R Z4499 u56 56) u120 120),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z500⟩,⟨(R u96 Z1438 96),(R Z5196 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2435,Z6074,Z2435,Z2435⟩,⟨Z3376,(R Z7044 u95 95),Z3376,Z3376⟩⟩,⟨⟨Z708,(R (R (R Z4753 u78 78) u86 86) u91 91),Z708,Z708⟩,⟨(R Z1736 u42 42),(R Z5358 u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,Z6358,Z2661,Z2661⟩,⟨Z3593,(R (R Z7226 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4923,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z5556 u107 107),Z1972,Z1972⟩,⟨(R u57 Z2926 57),Z6733,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z332,(R (R Z4237 u56 56) u120 120),(R Z7648 u46 46),Z332⟩,⟨(R Z1203 u32 32),(R (R Z5083 u86 86) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2174 106),(R Z5815 u107 107),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3102,Z6895,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4606 u56 56) u107 107) u120 120),Z7835,(R u4 Z555 4)⟩,⟨Z1498,Z5223,Z1498,Z1498⟩,⟨Z2482,Z6142,Z2482,Z2482⟩,⟨Z3425,Z7077,Z3425,Z3425⟩⟩,⟨⟨Z740,(R (R (R Z4784 u78 78) u90 90) u91 91),Z740,Z740⟩,⟨Z1788,(R Z5411 u90 90),Z1788,Z1788⟩,⟨Z2706,Z6430,Z2706,Z2706⟩,⟨Z3647,(R (R Z7286 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3881,(R (R Z7511 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4962 u56 56) u91 91) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2010,(R (R Z5659 u56 56) u120 120),Z2010,Z2010⟩,⟨(R u121 Z2943 121),Z6768,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4309 u90 90),(R (R Z7696 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1291,(R (R Z5106 u86 86) u107 107),Z1291,Z1291⟩,⟨(R Z2210 u47 47),(R (R Z5859 u56 56) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3207 u128 128),(R Z6937 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4681,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1565,(R Z5284 u107 107),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6222 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z7134 u47 47),Z3471,Z3471⟩⟩,⟨⟨Z780,(R (R Z4817 u78 78) u107 107),Z780,Z780⟩,⟨(R u4 Z1831 4),(R (R Z5445 u91 91) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6510,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3718,(R (R Z7319 u64 64) u128 128),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7342 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u96 Z792 96),(R Z4825 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u4 Z1838 4),(R Z5453 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),Z6540,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3886,(R Z7528 u47 47),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4970 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2016,(R Z5678 u107 107),Z2016,Z2016⟩,⟨(R u57 Z2948 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4344 u91 91),(R (R Z7722 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1302,(R Z5127 u86 86),Z1302,Z1302⟩,⟨Z2242,(R (R Z5869 u56 56) u120 120),Z2242,Z2242⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6950 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z609 45),(R (R Z4696 u56 56) u120 120),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1570,Z5302,Z1570,Z1570⟩,⟨Z2574,Z6250,Z2574,Z2574⟩,⟨Z3501,(R (R Z7141 u46 46) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z7380 u47 47),(R u65 Z30 65)⟩,⟨Z882,(R Z4884 u78 78),Z882,Z882⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5493 u91 91),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2760 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z228,(R (R (R Z4034 u56 56) u78 78) u120 120),Z7576,Z228⟩,⟨Z1098,(R Z5027 u107 107),Z1098,Z1098⟩,⟨(R Z2053 u56 56),(R Z5724 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3010 57),(R Z6820 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4407 u56 56) u120 120),(R (R Z7762 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1366,(R Z5177 u86 86),Z1366,Z1366⟩,⟨(R Z2293 u107 107),Z6002,(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3339,(R (R Z7006 u47 47) u95 95),Z3339,Z3339⟩⟩,⟨⟨Z660,(R (R Z4735 u78 78) u90 90),Z660,Z660⟩,⟨Z1659,(R Z5329 u90 90),Z1659,Z1659⟩,⟨Z2633,(R Z6314 u95 95),Z2633,Z2633⟩,⟨Z3570,(R (R Z7201 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,Z7428,(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,(R (R Z4905 u86 86) u90 90),Z940,Z940⟩,⟨Z1961,Z5526,Z1961,Z1961⟩,⟨(R u117 Z2845 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,(R (R Z4126 u86 86) u90 90),(R Z7620 u47 47),Z304⟩,⟨Z1162,(R Z5062 u86 86),Z1162,Z1162⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z5800 u107 107),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z3076,(R (R Z6868 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z515,Z4534,Z7810,Z515⟩,⟨Z1455,(R Z5207 u90 90),Z1455,Z1455⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z6098 u64 64) u128 128),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3385,(R Z7059 u95 95),Z3385,Z3385⟩⟩,⟨⟨Z717,(R (R Z4763 u78 78) u86 86),Z717,Z717⟩,⟨(R u106 Z1746 106),(R (R (R Z5369 u56 56) u90 90) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2670,Z6378,Z2670,Z2670⟩,⟨Z3611,(R Z7244 u46 46),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3862,(R (R Z7473 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4935,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,Z5571,Z1977,Z1977⟩,⟨(R u121 Z2931 121),Z6742,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4266 u90 90),(R (R Z7666 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1235,(R (R Z5088 u86 86) u91 91),Z1235,Z1235⟩,⟨(R u106 Z2180 106),(R (R Z5843 u56 56) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6914 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4614 u107 107),(R (R Z7842 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1507,(R (R Z5231 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2491,(R (R Z6166 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3446,Z7096,Z3446,Z3446⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4798 u78 78) u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1803,(R Z5416 u90 90),Z1803,Z1803⟩,⟨Z2716,(R Z6458 u95 95),Z2716,Z2716⟩,⟨Z3675,Z7293,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7353 u95 95),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),(R Z4853 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),(R Z5462 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z6577 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3986 u78 78) u90 90),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),Z4977,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2023,Z5692,Z2023,Z2023⟩,⟨(R u57 Z2955 57),Z6783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4356 u56 56) u91 91) u120 120),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1313,(R (R Z5139 u86 86) u107 107),Z1313,Z1313⟩,⟨Z2261,Z5954,Z2261,Z2261⟩,⟨Z3254,(R (R Z6970 u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨Z639,(R (R Z4710 u56 56) u120 120),Z639,Z639⟩,⟨(R Z1574 u32 32),(R (R Z5309 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2598,Z6266,Z2598,Z2598⟩,⟨Z3530,(R (R Z7162 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R (R Z7392 u46 46) u47 47),(R u65 Z34 65)⟩,⟨Z890,(R Z4889 u78 78),Z890,Z890⟩,⟨(R u117 Z1909 117),(R Z5498 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2784 117),(R Z6662 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z250,(R Z4042 u78 78),Z7581,Z250⟩,⟨Z1129,(R (R Z5043 u56 56) u120 120),Z1129,Z1129⟩,⟨Z2060,Z5741,Z2060,Z2060⟩,⟨(R u57 Z3014 57),Z6833,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,(R Z4478 u107 107),(R (R Z7779 u47 47) u95 95),Z461⟩,⟨Z1398,(R (R (R Z5187 u56 56) u86 86) u120 120),Z1398,Z1398⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6022,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3353,(R (R Z7021 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z669,(R Z4744 u78 78),Z669,Z669⟩,⟨(R u65 Z1692 65),(R (R (R Z5336 u56 56) u90 90) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,(R Z6334 u46 46),Z2644,Z2644⟩,⟨Z3578,Z7215,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R Z7441 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R (R Z4912 u86 86) u107 107),Z966,Z966⟩,⟨Z1965,(R (R Z5538 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u57 Z2914 57),Z6716,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z315,(R Z4134 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),Z315⟩,⟨(R Z1177 u95 95),(R (R (R Z5069 u56 56) u86 86) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5807 u56 56) u107 107) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3092,(R (R Z6878 u46 46) u47 47),Z3092,Z3092⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4546,(R (R (R Z7816 u47 47) u64 64) u128 128),(R (R Z543 u91 91) u107 107)⟩,⟨(R Z1472 u61 61),(R (R Z5213 u91 91) u107 107),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6110,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3413,Z7068,Z3413,Z3413⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4767 u78 78) u86 86),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u106 Z1755 106),(R (R (R (R Z5386 u56 56) u90 90) u107 107) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,Z6402,Z2681,Z2681⟩,⟨Z3633,(R (R Z7261 u46 46) u95 95),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R (R Z7483 u46 46) u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R Z4940 u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2002 u47 47),(R (R Z5577 u56 56) u120 120),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u121 Z2935 121),Z6750,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4291 u90 90),(R (R Z7677 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5095 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2184 106),(R (R Z5849 u56 56) u120 120),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6919,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4658 u56 56) u120 120),(R (R Z7848 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1517,Z5252,Z1517,Z1517⟩,⟨(R Z2501 u128 128),Z6182,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3456,Z7112,Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R (R Z4804 u78 78) u91 91) u107 107),Z758,Z758⟩,⟨(R Z1816 u107 107),(R (R Z5422 u91 91) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2722 53),(R Z6482 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,Z7299,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R Z7363 u95 95),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4858 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R (R Z5476 u91 91) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2748 117),(R (R Z6589 u47 47) u95 95),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4002 u78 78),(R (R Z7560 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),Z4997,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2027,Z5701,Z2027,Z2027⟩,⟨(R u121 Z2977 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4385 u107 107),(R Z7735 u95 95),(R u65 Z415 65)⟩,⟨Z1347,(R Z5146 u86 86),Z1347,Z1347⟩,⟨(R Z2268 u42 42),Z5970,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4714 u56 56) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 Z1646 96),(R (R Z5316 u90 90) u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2607,Z6286,Z2607,Z2607⟩,⟨Z3540,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,Z7406,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4897 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1945 u46 46),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6678 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4102,(R (R Z7587 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1137,(R (R Z5053 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2071,(R (R Z5747 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u121 Z3036 121),(R Z6845 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4490,(R (R Z7788 u47 47) u95 95),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1415 u32 32),(R Z5192 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2388,Z6038,Z2388,Z2388⟩,⟨Z3372,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4750 u78 78),Z705,Z705⟩,⟨Z1706,(R (R Z5354 u90 90) u107 107),Z1706,Z1706⟩,⟨Z2649,(R (R Z6346 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3586,Z7220,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3839,(R Z7456 u95 95),(R u4 Z147 4)⟩,⟨Z970,(R Z4920 u86 86),Z970,Z970⟩,⟨Z1969,(R Z5552 u107 107),Z1969,Z1969⟩,⟨(R u57 Z2920 57),Z6721,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z328,(R (R (R Z4174 u56 56) u86 86) u120 120),Z7641,Z328⟩,⟨(R Z1181 u95 95),(R (R Z5076 u86 86) u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2167 106),(R (R (R Z5812 u56 56) u107 107) u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3099 u128 128),Z6886,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4600 u107 107),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1495 u95 95),(R (R (R Z5218 u56 56) u91 91) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6126,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3420,Z7074,Z3420,Z3420⟩⟩,⟨⟨Z735,(R Z4779 u78 78),Z735,Z735⟩,⟨Z1779,(R (R (R Z5404 u56 56) u90 90) u120 120),Z1779,Z1779⟩,⟨Z2694,Z6418,Z2694,Z2694⟩,⟨Z3642,(R (R Z7277 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,Z7491,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R Z4952 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z5585,Z2007,Z2007⟩,⟨(R u121 Z2939 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4299 u56 56) u90 90) u120 120),(R (R Z7687 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2188 106),Z5856,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3204,(R Z6929 u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),(R Z5278 u107 107),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2506 u128 128),Z6210,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3467,(R (R Z7127 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z771,(R (R Z4811 u78 78) u91 91),Z771,Z771⟩,⟨(R u4 Z1825 4),(R Z5429 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),Z6496,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3691,(R (R Z7306 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7367 u47 47) u95 95),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4873 u78 78) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R (R Z5480 u91 91) u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),Z6630,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4023 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1088,(R Z5003 u107 107),Z1088,Z1088⟩,⟨Z2032,Z5706,Z2032,Z2032⟩,⟨(R u57 Z3000 57),Z6798,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R (R Z7747 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1358,(R (R (R (R Z5161 u56 56) u86 86) u107 107) u120 120),Z1358,Z1358⟩,⟨(R u106 Z2282 106),Z5986,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3323,(R Z6997 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z654,(R (R Z4718 u56 56) u120 120),Z654,Z654⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R (R Z5323 u56 56) u90 90) u91 91) u120 120),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2611,Z6302,Z2611,Z2611⟩,⟨Z3563,(R Z7185 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3797,Z7412,(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,(R Z4901 u78 78),Z924,Z924⟩,⟨Z1952,(R Z5508 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2821 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z289,Z4114,(R (R Z7596 u64 64) u128 128),Z289⟩,⟨Z1155,(R (R Z5057 u86 86) u90 90),Z1155,Z1155⟩,⟨(R Z2080 u120 120),Z5751,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3072,(R Z6851 u95 95),Z3072,Z3072⟩⟩,⟨⟨Z503,(R Z4518 u107 107),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z503⟩,⟨(R u96 Z1439 96),(R (R Z5199 u90 90) u107 107),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2436,Z6078,Z2436,Z2436⟩,⟨Z3378,(R (R Z7052 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z710,(R (R Z4754 u78 78) u86 86),Z710,Z710⟩,⟨(R Z1738 u42 42),(R (R (R Z5359 u56 56) u90 90) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2663,Z6362,Z2663,Z2663⟩,⟨Z3594,Z7228,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R Z7465 u47 47),(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4925,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R Z5557 u107 107),Z1973,Z1973⟩,⟨(R u57 Z2927 57),Z6736,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z333,(R (R Z4238 u56 56) u120 120),(R Z7649 u47 47),Z333⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R (R Z5084 u56 56) u86 86) u90 90) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u106 Z2175 106),(R Z5816 u107 107),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3103 u128 128),(R (R Z6900 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4607 u56 56) u107 107) u120 120),(R (R Z7836 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1499 u95 95),Z5224,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2484,Z6146,Z2484,Z2484⟩,⟨Z3427,(R (R Z7081 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨Z744,(R (R Z4785 u78 78) u90 90),Z744,Z744⟩,⟨Z1789,(R (R (R Z5412 u56 56) u90 90) u120 120),Z1789,Z1789⟩,⟨Z2707,Z6442,Z2707,Z2707⟩,⟨Z3649,(R (R Z7287 u46 46) u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3882,(R Z7513 u95 95),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R Z4963 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2011,Z5660,Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z6769,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4311 u90 90),(R (R Z7702 u47 47) u95 95),(R u68 Z371 68)⟩,⟨Z1294,(R Z5108 u86 86),Z1294,Z1294⟩,⟨(R Z2212 u47 47),Z5862,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3208 u128 128),Z6941,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z595,Z4682,Z595,Z595⟩,⟨Z1566,Z5292,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6226,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R (R Z7136 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z781 u32 32),(R Z4819 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1833 4),(R Z5447 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6514,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,Z7321,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35597 ok35597)
