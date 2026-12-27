import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30294 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 7010591491709087449108) (lf 155653)) (node (lf 96218610196643) (lf 9371972897029367824414) (lf 96218610196643) (lf 96218610196643)) (node (lf 1646665) (lf 126458065109046) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 1022425976594284558) (lf 16040911023) (lf 16040911023))) (node (node (lf 1646745) (lf 98964972961844) (lf 6936768489915630878746) (lf 1646745)) (node (lf 96218744414351) (lf 116562057609260) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513254010252492816) (lf 123157785477178) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 13872496543863466033208) (lf 855785090914435128) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659219) (lf 16913170565) (lf 7674701315354766327856) (lf 10134659219)) (node (lf 34638307680279) (lf 1135009372356165678) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622509721) (lf 116562057953358) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490079) (lf 7010438364923710062604) (lf 3490079) (lf 3490079))) (node (node (lf 499739) (lf 6862972508620426952734) (lf 972891875030270032) (lf 499739)) (node (lf 69823216705591) (lf 112162266546228) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870067985174806694) (lf 117655798153302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 7305586271203111387150) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 95666571690028) (lf 1153029266679037972) (lf 1204363)) (node (lf 7046766629) (lf 963865983540641836) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 16913268790) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 846759199962005526) (lf 974931) (lf 974931))) (node (node (lf 7453250302387237781643) (lf 16912523318) (lf 1153025968546758682) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 117655261069356) (lf 7583703085) (lf 7583703085)) (node (lf 14295916739) (lf 138550948331578) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 1044959920737026108) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 954862087049461892) (lf 16913268741) (lf 7010609525898806263864) (lf 954862087049461892)) (node (lf 101716906541208) (lf 123159530815534) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418639) (lf 1135032464248176718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359023) (lf 6494001588452941152268) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777399822) (lf 116558836187166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228358201) (lf 963869284357554228) (lf 4228358201) (lf 4228358201)) (node (lf 128108541542568) (lf 139653010145400) (lf 128108541542568) (lf 128108541542568)) (node (lf 3473755) (lf 6789194530728616263694) (lf 3473755) (lf 3473755)))) (node (node (node (lf 122887) (lf 8926461996) (lf 747680007824130070) (lf 122887)) (node (lf 3959791659) (lf 1144013269854748716) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 139654889193526) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 1022431474957811738) (lf 1859795) (lf 1859795))) (node (node (lf 113810124972175) (lf 117661435469910) (lf 1153035864822644772) (lf 113810124972175)) (node (lf 12550824099) (lf 8053981228) (lf 12550824099) (lf 12550824099)) (node (lf 1098997070629994644) (lf 16913170636) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162371) (lf 124808529166416) (lf 3162371) (lf 3162371))) (node (node (lf 1677910037) (lf 138553900974085) (lf 140749837156408) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 1026916380605972526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 126458871316582) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 8560117989505461846028) (lf 3309881) (lf 3309881))) (node (node (lf 123155906756752) (lf 963882481047224350) (lf 123155906756752) (lf 123155906756752)) (node (lf 1459205866317692932) (lf 1144013269855305780) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2056429) (lf 1144052859253276774) (lf 2056429) (lf 2056429)) (node (lf 3178857) (lf 1153025967741452302) (lf 3178857) (lf 3178857)))) (node (node (node (lf 335897) (lf 95666438012974) (lf 846759199626461206) (lf 335897)) (node (lf 90673421238059478307602444) (lf 123157785034796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929465414) (lf 9371873833230728282170) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8121147495) (lf 1022420480646676518) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 113257214492679) (lf 140748629196838) (lf 5436219409)) (node (lf 103916265447589) (lf 963865983540707374) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 125358016757860) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 1152999579327774732) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 139654889250942) (lf 1044939574134685758) (lf 1269787)) (node (lf 138551150198964) (lf 1026919677798301748) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003056068993060733092) (lf 139652204839024) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 1153040261258608652) (lf 3227973) (lf 3227973))) (node (node (lf 88255274378863047984037892) (lf 138552693473310) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 126457528238134) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484325) (lf 124803965763596) (lf 16980484325) (lf 16980484325)) (node (lf 3359091) (lf 8559982885914686996500) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 8560117993903508357140) (lf 286731)) (node (lf 783718705347707014) (lf 86869472575518) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 139652204838966) (lf 7047028807) (lf 7047028807)) (node (lf 62129722695761) (lf 1044959917650018318) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 1144013270325116980) (lf 792718203121172506) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 113257214492716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573321) (lf 8486529196882861523002) (lf 123709085573321) (lf 123709085573321)) (node (lf 2089211) (lf 124806918553656) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 1035945568885194757) (lf 1153025970023153712) (lf 10403111059)) (node (lf 93696104730989123407757334) (lf 123158993944622) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905540248) (lf 8412679181188222074958) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227941) (lf 1153003977374351372) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 783713204097630238) (lf 1153049061915164752) (lf 1302559)) (node (lf 69823216672815) (lf 7896134304032744914996) (lf 69823216672815) (lf 69823216672815)) (node (lf 66528037642343) (lf 1144031961552978006) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424599) (lf 6493947546356924235790) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 13690568711) (lf 972858889681436692) (lf 1597587)) (node (lf 11342766245) (lf 95665028186156) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 125352379449398) (lf 15638143177) (lf 15638143177)) (node (lf 13651122103079349665842) (lf 1022425977131155478) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 79174300680324) (lf 116560715882554) (lf 972862188216320026) (lf 79174300680324)) (node (lf 11879694504) (lf 126458870415404) (lf 11879694504) (lf 11879694504)) (node (lf 119311307530437) (lf 963883583645859918) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358953151) (lf 138001460740158) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 84022336846697872777953286) (lf 125351842578439) (lf 7674701319752812838968) (lf 84022336846697872777953286)) (node (lf 11584834534455804051498) (lf 138552693604398) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 141302345441489) (lf 9371981930616901648462) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522863) (lf 6936768482219049484300) (lf 3522863) (lf 3522863))) (node (node (lf 10671579279) (lf 86868935229470) (lf 10671579279) (lf 10671579279)) (node (lf 175926021685304) (lf 123157382889524) (lf 175926021685304) (lf 175926021685304)) (node (lf 128108407095464) (lf 9371981942711529554020) (lf 128108407095464) (lf 128108407095464)) (node (lf 3514795) (lf 7674638246268285353998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 139646432804871) (lf 7674638250666331865110) (lf 1171591)) (node (lf 12550791339) (lf 14227521580) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 123158994042938) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 1044959918455324698) (lf 2007157) (lf 2007157))) (node (node (lf 113811198828687) (lf 13691297904) (lf 7305703377987562766374) (lf 113811198828687)) (node (lf 31339638579237) (lf 139646433427500) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775720983) (lf 1035945575730430038) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 127558583386206) (lf 3449251) (lf 3449251))) (node (node (lf 5972893717) (lf 1144040758250029158) (lf 7969885255928744820796) (lf 5972893717)) (node (lf 1548349) (lf 1035923579860729902) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280644) (lf 139653010849918) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 7969840193544191967244) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 1144026466142371870) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 116560715268150) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056431) (lf 139654889193592) (lf 2056431) (lf 2056431)) (node (lf 3309929) (lf 972855591146553358) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1187975) (lf 95666438078510) (lf 1153025968278323222) (lf 1187975)) (node (lf 34637904994319) (lf 102262634922028) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 116560715710522) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800663) (lf 1022418282294476848) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 1144027563976278094) (lf 7305739412282139934768) (lf 14026940559)) (node (lf 134702591025301) (lf 95665565122606) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 138553901809766) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 6789068428839538032652) (lf 3260687) (lf 3260687))) (node (node (lf 483355) (lf 86865042833438) (lf 8560226106682844512324) (lf 483355)) (node (lf 1564735) (lf 1144013269854765108) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 123159664525398) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162439) (lf 6124985643284297842702) (lf 3162439) (lf 3162439))) (node (node (lf 125906229436579) (lf 963857189192777758) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393167559) (lf 139651667968054) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211047) (lf 1022398488803180558) (lf 7584211047) (lf 7584211047)) (node (lf 3252619) (lf 1153011674492731412) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 927828393717252126) (lf 7969840197942238478356) (lf 548899)) (node (lf 1035923583015338118) (lf 1144001175227400222) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 117655261069366) (lf 5973352521) (lf 5973352521)) (node (lf 111225344864161882050265136) (lf 1022424877485293588) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10403029131) (lf 14227521541) (lf 7010591495007622332442) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 15034122284) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1008921229322191048) (lf 9371972912422530613306) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153060609606975724) (lf 882808887701962812) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161240211) (lf 117655797940229) (lf 8560181059691454447664) (lf 14161240211)) (node (lf 66524279136309) (lf 954876382377787438) (lf 66524279136309) (lf 66524279136309)) (node (lf 778267) (lf 1135024767666667598) (lf 778267) (lf 778267)) (node (lf 3211559) (lf 7969687071156861091852) (lf 3211559) (lf 3211559))) (node (node (lf 34636696870927) (lf 810734797969588254) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 123159530864692) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 125359358935140) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211609) (lf 7969687072256372719630) (lf 3211609) (lf 3211609)))) (node (node (node (lf 172037) (lf 125353251864620) (lf 6789095455934860443670) (lf 172037)) (node (lf 11879653541) (lf 98959670804524) (lf 11879653541) (lf 11879653541)) (node (lf 614411) (lf 126451891093558) (lf 614411) (lf 614411)) (node (lf 2007251) (lf 1044959918186889238) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 1026922978548154426) (lf 6936768495413189017636) (lf 1171471)) (node (lf 11879645328) (lf 125351842578476) (lf 11879645328) (lf 11879645328)) (node (lf 119311307415701) (lf 113263388852302) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153061709118619838) (lf 1022435875822960708) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118208171548823) (lf 138553767010404) (lf 1153029269094957112) (lf 118208171548823)) (node (lf 11584834533905444192282) (lf 1135024765519183918) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140752589619408) (lf 1144027563506466894) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522869) (lf 8560081960708442816524) (lf 3522869) (lf 3522869))) (node (node (lf 12819095695) (lf 954865386187603998) (lf 12819095695) (lf 12819095695)) (node (lf 4765294659) (lf 1035926877858742324) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 138553766903908) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 7010591488410552565774) (lf 3457381) (lf 3457381)))) (node (node (node (lf 204807) (lf 95666571755566) (lf 7674674279463350894614) (lf 204807)) (node (lf 26941055131685) (lf 7516635180) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963875027697804) (lf 138552156831802) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980549861) (lf 846766896543399972) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842271574581174406) (lf 16913105029) (lf 7674674288259443916838) (lf 7600842271574581174406)) (node (lf 33538661720085) (lf 1008905284254859310) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 1144031966787518550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3383707) (lf 5682236762817187397644) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 139646433361927) (lf 1153035866433257532) (lf 12416393367)) (node (lf 4094124085) (lf 1144009971320356910) (lf 4094124085) (lf 4094124085)) (node (lf 130307766132933) (lf 138553767657572) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375425) (lf 7969849200743446724620) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 927828392710619166) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 102262098051126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859755) (lf 1022401787203895308) (lf 1859755) (lf 1859755)) (node (lf 3457387) (lf 6124994653782087483412) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1187973) (lf 1144009971924451374) (lf 1153035863883120662) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 14228750380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936862535504150670) (lf 1008923976758116410) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7986667575) (lf 1022424879364341808) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 125358553735268) (lf 8560118009296671146032) (lf 1450129)) (node (lf 9002857885867424759972) (lf 7600896323561772761134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 16913105016) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3277077) (lf 7674512144379207122956) (lf 3277077) (lf 3277077))) (node (node (lf 86871821664394) (lf 123155905871902) (lf 1153049061109858372) (lf 86871821664394)) (node (lf 8523341883) (lf 837768494254080052) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777095) (lf 8486529212276024311894) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293511) (lf 7010429358823966933006) (lf 3293511) (lf 3293511))) (node (node (lf 8412526037914533249156) (lf 1035951070201561118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1026933971449659446) (lf 127007486173379) (lf 127007486173379)) (node (lf 8523735143) (lf 1022407284896333838) (lf 8523735143) (lf 8523735143)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 86868935032839) (lf 7674701299961603538964) (lf 1335429)) (node (lf 3825541159) (lf 837765192095219756) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 125359358771254) (lf 14027399367) (lf 14027399367)) (node (lf 974965) (lf 124804502634516) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 7516635143) (lf 1153022670011826202) (lf 11476787339)) (node (lf 62125695688749) (lf 14228062252) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229187940496) (lf 9371981919621785370682) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1139548161054703804) (lf 972880880249536572) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117110136283283) (lf 126458870685798) (lf 1153040263674527792) (lf 117110136283283)) (node (lf 8120639513) (lf 927837188266770478) (lf 8120639513) (lf 8120639513)) (node (lf 6376054815) (lf 123159127720014) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 6493992581253686394892) (lf 3375405) (lf 3375405))) (node (node (lf 52228882882575) (lf 810734802398773278) (lf 52228882882575) (lf 52228882882575)) (node (lf 139650796044462) (lf 138552693653556) (lf 139650796044462) (lf 139650796044462)) (node (lf 108807751456828358694338600) (lf 138553901973606) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342681) (lf 1153011674090078222) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1220741) (lf 8926396460) (lf 693636812295585814) (lf 1220741)) (node (lf 15637815465) (lf 1026919677798285356) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 16912351286) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 1022420479841370138) (lf 2023603) (lf 2023603))) (node (node (lf 81605370651179753903570950) (lf 102263507845178) (lf 6936804524210208047140) (lf 81605370651179753903570950)) (node (lf 3959873587) (lf 126451354222636) (lf 3959873587) (lf 3959873587)) (node (lf 972894631594852500) (lf 125358554316900) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249059068) (lf 1022431477910601798) (lf 17249059068) (lf 17249059068))) (node (node (lf 963853893275631750) (lf 126452763590758) (lf 936849883871707192) (lf 963853893275631750)) (node (lf 103916399648939) (lf 138553498910766) (lf 103916399648939) (lf 103916399648939)) (node (lf 811075) (lf 117661972168790) (lf 811075) (lf 811075)) (node (lf 3473719) (lf 7305739392490930634764) (lf 3473719) (lf 3473719))) (node (node (lf 855771350710796430) (lf 837756400163045406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 98964100481076) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 138553901056102) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 8560117990604973473806) (lf 3424615) (lf 3424615)))) (node (node (node (lf 204805) (lf 116559909863429) (lf 1153022669743390742) (lf 204805)) (node (lf 33538124849165) (lf 112162668757036) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232238784583) (lf 1008919578711539770) (lf 52232238784583) (lf 52232238784583)) (node (lf 16443547829) (lf 140752723410980) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288473615) (lf 1026933973664432206) (lf 1153024869840420902) (lf 3288473615)) (node (lf 103916265447603) (lf 9371756733043346669614) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 16913268940) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260681) (lf 6936615359831718608908) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 16912539768) (lf 1153049060572987452) (lf 14563877013)) (node (lf 499757) (lf 837768490630168628) (lf 499757) (lf 499757)) (node (lf 128108474179749) (lf 138553901875302) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522881) (lf 1153030365653811212) (lf 3522881) (lf 3522881))) (node (node (lf 8338730055520019054755) (lf 123159530684446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 14228750390) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1022420478901846028) (lf 1941613) (lf 1941613)) (node (lf 3441009) (lf 6789095454835348815892) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1253521) (lf 1026919680013271092) (lf 1153049058022850582) (lf 1253521)) (node (lf 105015240155303) (lf 13691125804) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 963872582892437562) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139654554501334) (lf 140749300326448) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1543675923) (lf 14228185200) (lf 7674692308155511570480) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 8412553062806469427246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 123159531077710) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227927) (lf 1153002877862707212) (lf 3227927) (lf 3227927))) (node (node (lf 1812111373) (lf 138549068660766) (lf 8560262136579375169606) (lf 1812111373)) (node (lf 4228243487) (lf 927853685504589876) (lf 4228243487) (lf 4228243487)) (node (lf 135805189808295) (lf 9371972927815693402198) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490127) (lf 5682272792713718054926) (lf 3490127) (lf 3490127))) (node (node (lf 56628540203047) (lf 1144037461258649630) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 138552290164790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735087) (lf 846754801915494414) (lf 8523735087) (lf 8523735087)) (node (lf 3219847) (lf 792714904586289172) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 7674674278363839266836) (lf 155655)) (node (lf 127004935774371) (lf 1035914783230836766) (lf 127004935774371) (lf 127004935774371)) (node (lf 4899528773) (lf 14227996726) (lf 4899528773) (lf 4899528773)) (node (lf 17114718415) (lf 1022431474152505358) (lf 17114718415) (lf 17114718415))) (node (node (lf 1646761) (lf 98964099989511) (lf 7010555466210603302938) (lf 1646761)) (node (lf 105015105904783) (lf 963883575726948396) (lf 105015105904783) (lf 105015105904783)) (node (lf 1513271052884049936) (lf 123157785542714) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 13872496543862660726840) (lf 1022421581366280248) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094675) (lf 16913170439) (lf 7969849220534656024624) (lf 10403094675)) (node (lf 34638307581975) (lf 9371783754641110941742) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 138552693866574) (lf 123709622493385) (lf 123709622493385)) (node (lf 3522847) (lf 7305586270103599759372) (lf 3522847) (lf 3522847))) (node (node (lf 172045) (lf 918829992098775070) (lf 8560262142076933308496) (lf 172045)) (node (lf 69823216705583) (lf 112162266611764) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 138552827314262) (lf 1908841) (lf 1908841)) (node (lf 3260753) (lf 675618015739559950) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335435) (lf 98964972404780) (lf 1153030366190682132) (lf 1335435)) (node (lf 3825606697) (lf 123156979630124) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 139653010145334) (lf 15638012101) (lf 15638012101)) (node (lf 974899) (lf 1022420479572934678) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 139646903238710) (lf 891797394923503642) (lf 1155085)) (node (lf 7583703081) (lf 117655797940268) (lf 7583703081) (lf 7583703081)) (node (lf 14295916691) (lf 1144016568390189114) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 140750105632828) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 954862087250813060) (lf 16913268871) (lf 846777891324133432) (lf 954862087250813060)) (node (lf 12416516248) (lf 1026937274950778926) (lf 12416516248) (lf 12416516248)) (node (lf 52232641437727) (lf 1035941171509903438) (lf 52232641437727) (lf 52232641437727)) (node (lf 3408175) (lf 7010510422517748121612) (lf 3408175) (lf 3408175))) (node (node (lf 10551960982613777367054) (lf 123155905953822) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228325425) (lf 1135024765921837108) (lf 4228325425) (lf 4228325425)) (node (lf 1049465172316979368) (lf 139654889996414) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 6936768483318561112078) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 8053424135) (lf 1153012774138593302) (lf 188423)) (node (lf 3959808043) (lf 102258474139692) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 927853685907243066) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1022435873004388378) (lf 1859763) (lf 1859763))) (node (node (lf 113811198713999) (lf 15034056837) (lf 140748494979108) (lf 113811198713999)) (node (lf 12550824083) (lf 16912351276) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 139652205478014) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1044959922079203408) (lf 3195139) (lf 3195139))) (node (node (lf 3825410071) (lf 138553901228134) (lf 1153049060304551992) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 1135032462100693038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 15034122352) (lf 1859747) (lf 1859747)) (node (lf 3359035) (lf 1153022669072302092) (lf 3359035) (lf 3359035))) (node (node (lf 15033680024) (lf 112160790151198) (lf 15033680024) (lf 15033680024)) (node (lf 11953940559313576148996) (lf 1144052855897833524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941707) (lf 16912416880) (lf 1941707) (lf 1941707)) (node (lf 3211625) (lf 1153029266276384782) (lf 3211625) (lf 3211625)))) (node (node (node (lf 598041) (lf 95665028186119) (lf 1153024868766679062) (lf 598041)) (node (lf 1433647) (lf 1026922976333217836) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 963886880972783674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147479) (lf 1022421580158320678) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 113257751363591) (lf 1153049059096592422) (lf 9731956877)) (node (lf 103916265447573) (lf 123156979695662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068102) (lf 1144039663368912996) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162383) (lf 5682263784414951669772) (lf 3162383) (lf 3162383))) (node (node (lf 3959676955) (lf 139654889267326) (lf 140750239809598) (lf 3959676955)) (node (lf 138551150198964) (lf 98963563135028) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 16913170552) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 140746884366348) (lf 3260741) (lf 3260741))) (node (node (lf 88255274414891845003001860) (lf 1144030864188882974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 13691125814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 1044959917515800588) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 1153006176934510612) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 8926396423) (lf 1153022669609173012) (lf 548875)) (node (lf 8486285992611741450374) (lf 138549069217822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 123159664312374) (lf 5436416069) (lf 5436416069)) (node (lf 62129454063665) (lf 140752723230734) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812045835) (lf 102263507337270) (lf 8560081968405024210970) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 113257751363628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 1026922977138868282) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056379) (lf 1044959920468590648) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 1153029268558086192) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 112161863893038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008925627771322520) (lf 8486466157483194499150) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3309861) (lf 6493947545257412608012) (lf 3309861) (lf 3309861))) (node (node (lf 17044242358287) (lf 783713204634501150) (lf 140751984640088) (lf 17044242358287)) (node (lf 69823216672799) (lf 927840487338524724) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454243913) (lf 1144052858179534934) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473751) (lf 6789095451536813932558) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 113258757996588) (lf 140747421237268) (lf 1597603)) (node (lf 11879653543) (lf 95665565057068) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 138553766740022) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1022435872735952918) (lf 2023669) (lf 2023669))) (node (node (lf 918813498284261508) (lf 116560715898938) (lf 140747823890458) (lf 918813498284261508)) (node (lf 97318457376912) (lf 15033303084) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530389) (lf 123159128408142) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304358887615) (lf 1044959920871243838) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 84023517438318590189256710) (lf 125352379449349) (lf 855785090578890808) (lf 84023517438318590189256710)) (node (lf 11584834534455804051482) (lf 1008923975952810030) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272273) (lf 113257751642190) (lf 15101272273) (lf 15101272273)) (node (lf 3375413) (lf 7010555458514021908492) (lf 3375413) (lf 3375413))) (node (node (lf 12819095707) (lf 86869472100382) (lf 12819095707) (lf 12819095707)) (node (lf 175926021685296) (lf 138553498959924) (lf 175926021685296) (lf 175926021685296)) (node (lf 909421) (lf 125352379547748) (lf 909421) (lf 909421)) (node (lf 3375461) (lf 792711606051405838) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 139647037456428) (lf 792716004097916950) (lf 1237127)) (node (lf 11745452171) (lf 117653515976748) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1035940076964331578) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131109) (lf 140752723329050) (lf 8121131109) (lf 8121131109))) (node (node (lf 6420178585566483398790) (lf 13691125767) (lf 8560081975002093977638) (lf 6420178585566483398790)) (node (lf 33538930286629) (lf 139654889193516) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106488855) (lf 117661435297878) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 140753059471464) (lf 3482023) (lf 3482023))) (node (node (lf 5973155865) (lf 16912523376) (lf 891816086621175868) (lf 5973155865)) (node (lf 4094124085) (lf 1135033561612337198) (lf 4094124085) (lf 4094124085)) (node (lf 107598678076773038304280612) (lf 1035953272848695396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 846753702068322316) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 954876381304045598) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 123157785034806) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958091) (lf 138001326563388) (lf 1958091) (lf 1958091)) (node (lf 3342697) (lf 1153040261392826382) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1253511) (lf 138550142418949) (lf 882787996645490710) (lf 1253511)) (node (lf 34637770711055) (lf 138550947823660) (lf 34637770711055) (lf 34637770711055)) (node (lf 113813078204559) (lf 116560715776058) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 846773493613166640) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187981) (lf 117661972340822) (lf 7674674293757002055728) (lf 1187981)) (node (lf 103915996881045) (lf 138550142484526) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270018969750) (lf 13691191408) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326223) (lf 6936642381429482881036) (lf 3326223) (lf 3326223))) (node (node (lf 3959676955) (lf 837756396002181150) (lf 1153035866970128452) (lf 3959676955)) (node (lf 4228341815) (lf 954865387663999028) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 123159664590934) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211591) (lf 6493920524759159963662) (lf 3211591) (lf 3211591))) (node (node (lf 125906229469349) (lf 963857189729648670) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 116562057609270) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751535) (lf 1022399588314824718) (lf 8523751535) (lf 8523751535)) (node (lf 3375481) (lf 6494001592850987663380) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558836834334) (lf 846758100114833428) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1144052854421438494) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 117655797940278) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510795824) (lf 1022425976996937748) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11476770955) (lf 14228168758) (lf 7674674281662374150170) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 125358553464876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 1035930176393625658) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445872513900345131196) (lf 1022424880169648188) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7748434236364146507923) (lf 117656804851798) (lf 1153030368069730352) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 7896134300734210031662) (lf 3825655833) (lf 3825655833)) (node (lf 1558297153620230170) (lf 9371909873022863589454) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3227943) (lf 693631314737446924) (lf 3227943) (lf 3227943))) (node (node (lf 52228882915343) (lf 954862087652671518) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 1026937275353432116) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500738633) (lf 138553767755876) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227993) (lf 693632414249074702) (lf 3227993) (lf 3227993)))) (node (node (node (lf 303109) (lf 125351036813319) (lf 7010456384819777716246) (lf 303109)) (node (lf 12416524453) (lf 837768490630152236) (lf 12416524453) (lf 12416524453)) (node (lf 13893214411) (lf 138553900974134) (lf 13893214411) (lf 13893214411)) (node (lf 2007219) (lf 1022407285701640218) (lf 2007219) (lf 2007219))) (node (node (lf 25840603766799) (lf 102263507779642) (lf 7010555471708161441828) (lf 25840603766799)) (node (lf 1466419) (lf 125352379449388) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 138552291197006) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153061709118554302) (lf 124807723860036) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118208171532435) (lf 1144039658604183652) (lf 7674737348549831868472) (lf 118208171532435)) (node (lf 105016045559987) (lf 1035951071275302958) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859683) (lf 1144052857642664014) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 1153018271025725452) (lf 3359031) (lf 3359031))) (node (node (lf 105014032031895) (lf 1008908581716049950) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 1035926878395613236) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 1144039658134372452) (lf 909387) (lf 909387)) (node (lf 3539301) (lf 7305739393590442262542) (lf 3539301) (lf 3539301)))) (node (node (node (lf 335879) (lf 837765197128482862) (lf 7969822184643240591382) (lf 335879)) (node (lf 33538393350181) (lf 8053506092) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062962225558880396) (lf 1144026468021420090) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549845) (lf 1022424878559035428) (lf 16980549845) (lf 16980549845))) (node (node (lf 7600842271574514024582) (lf 139651668025470) (lf 8560118003799113007142) (lf 7600842271574514024582)) (node (lf 93091568025198314593337380) (lf 810743597954924590) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 126458871251046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 6124958620587021942796) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 16912416773) (lf 972880879913992252) (lf 14563877015)) (node (lf 4094124077) (lf 138550143025198) (lf 4094124077) (lf 4094124077)) (node (lf 130307766132901) (lf 1144039663905783908) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408193) (lf 855760901323079692) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 1135020366398865438) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 102262634922038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056395) (lf 1022408384273760268) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 6789077440436839301140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1253509) (lf 98964972421172) (lf 972859989193064470) (lf 1253509)) (node (lf 91277957943850287122137102) (lf 117661435084844) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 8412679170193105797178) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783975) (lf 96763667791920) (lf 17114783975) (lf 17114783975))) (node (node (lf 1712273) (lf 125358553464839) (lf 1153022671488221232) (lf 1712273)) (node (lf 9002857885867424759956) (lf 954865387261345838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900403601495359512) (lf 139651667968120) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3326229) (lf 7969660049559096819724) (lf 3326229) (lf 3326229))) (node (node (lf 102265185853586) (lf 1026907583170314270) (lf 8560226107782356140102) (lf 102265185853586)) (node (lf 4228309039) (lf 837768494790950964) (lf 4228309039) (lf 4228309039)) (node (lf 135805324288199) (lf 1026938370301657174) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 7674512145478718750734) (lf 3342663) (lf 3342663))) (node (node (lf 1026919682161262724) (lf 123155906428958) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 1035941170838618166) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 1022408384407977998) (lf 7449927759) (lf 7449927759)) (node (lf 3473785) (lf 6936768486617095995412) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138823) (lf 86869471903749) (lf 7969849205141493235732) (lf 1138823)) (node (lf 7046766631) (lf 112161863352364) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 126458870415414) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 1044959918052671508) (lf 958547) (lf 958547))) (node (node (lf 13624270987) (lf 9060614198) (lf 7010609509406131847194) (lf 13624270987)) (node (lf 7583703087) (lf 16913170476) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 102262635364410) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 103360737558588) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 15033303045) (lf 1044931877553291312) (lf 117110136316053)) (node (lf 94300641405253634983526424) (lf 927837188803641390) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523604047) (lf 138553499172942) (lf 8523604047) (lf 8523604047)) (node (lf 3440941) (lf 6789140486433576091660) (lf 3440941) (lf 3440941))) (node (node (lf 52231030431767) (lf 9371756724247253647390) (lf 52231030431767) (lf 52231030431767)) (node (lf 139650796044446) (lf 1144030865665278004) (lf 139650796044446) (lf 139650796044446)) (node (lf 108807751488355205353373736) (lf 15033368688) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359067) (lf 6494001589552452780046) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1351813) (lf 7516553223) (lf 1153006177068728342) (lf 1351813)) (node (lf 15637881001) (lf 98963563118636) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 139646433361974) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723237347941498886) (lf 102262634921991) (lf 8560118002699601379364) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 126451891093548) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109332) (lf 126458065944678) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141304291885280) (lf 1022435875957178438) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 963857191877664902) (lf 126451354222599) (lf 8560226100085774745656) (lf 963857191877664902)) (node (lf 103916399648923) (lf 1144037462332391470) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 117661972234326) (lf 811043) (lf 811043)) (node (lf 3506487) (lf 7674674273965792755724) (lf 3506487) (lf 3506487))) (node (node (lf 15100797081) (lf 1135009371282423838) (lf 15100797081) (lf 15100797081)) (node (lf 14161600707) (lf 138550545612852) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164704931299370) (lf 1144040757645934694) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3457383) (lf 1153022669206519822) (lf 3457383) (lf 3457383)))) (node (node (node (lf 204817) (lf 116559910576174) (lf 7305757412386998288406) (lf 204817)) (node (lf 90671650296583557193433100) (lf 927843783054671916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535523106831) (lf 927843785336537146) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443416757) (lf 1022413883576811558) (lf 16443416757) (lf 16443416757))) (node (node (lf 5435957263) (lf 1026933973798649934) (lf 7674701309857208188966) (lf 5435957263)) (node (lf 101716973740181) (lf 837765192095285294) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 139653010784382) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 7010402336126691033100) (lf 3293449) (lf 3293449))) (node (node (lf 1515673) (lf 139646433427461) (lf 891817186132803646) (lf 1515673)) (node (lf 4094074925) (lf 927840484519755828) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041039229124) (lf 1144040763417411686) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3547567) (lf 936825694615896076) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1026937273877037086) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 117661435084854) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584194661) (lf 1022424876948422668) (lf 7584194661) (lf 7584194661)) (node (lf 3457393) (lf 7674539170375017906196) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384593) (lf 1026919677798285319) (lf 1153011674895384602) (lf 1384593)) (node (lf 97318524477583) (lf 13691191340) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1135024766324490298) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 140754334122032) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 14228062213) (lf 846773493277622320) (lf 1812111379)) (node (lf 34638441930791) (lf 8486340039101441851438) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441764553) (lf 1026937277098262606) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 5682272791614206427148) (lf 3277079) (lf 3277079))) (node (node (lf 4093861909) (lf 1144001175226777630) (lf 1044943972181196870) (lf 4093861909)) (node (lf 8523341871) (lf 116561924227124) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 1035945569556414550) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539279) (lf 6493929531958414721038) (lf 3539279) (lf 3539279))) (node (node (lf 88858040197222780681601030) (lf 8486529181489698734110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1144027563506122806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 1022421578547707918) (lf 7449731119) (lf 7449731119)) (node (lf 3416479) (lf 8560081965106489327636) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548871) (lf 3473791) (lf 7969822183543728963604) (lf 548871)) (node (lf 127005338443943) (lf 1035914783767707678) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 14228062262) (lf 5436416071) (lf 5436416071)) (node (lf 17114718383) (lf 1022435872199081998) (lf 17114718383) (lf 17114718383))) (node (node (lf 7379454317793767374980) (lf 98965107179572) (lf 7674638252865355120666) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 123159127375916) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 138553499009082) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496542763149099064) (lf 1022424879901212728) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013707411) (lf 139652204896382) (lf 855780692532379696) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 116561924177966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 1144030867410108494) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178789) (lf 7969669056758351577100) (lf 3178789) (lf 3178789))) (node (node (lf 499733) (lf 1008901984646184990) (lf 1153040265822011472) (lf 499733)) (node (lf 69823216705567) (lf 1144026467618766900) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 1144031961552912470) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342673) (lf 1153003977508569102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 8925921324) (lf 936830092662407188) (lf 1597579)) (node (lf 7046832169) (lf 1026916379263352876) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1035953265466703926) (lf 14564335817) (lf 14564335817)) (node (lf 811059) (lf 1130507970141470742) (lf 811059) (lf 811059))) (node (node (lf 1140957195) (lf 139647037456438) (lf 936833391197290522) (lf 1140957195)) (node (lf 7583703057) (lf 138552827101228) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 1144052856300486714) (lf 14430134467) (lf 14430134467)) (node (lf 14093884494345342271550) (lf 140754334220348) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237015) (lf 1035953265466703877) (lf 8560136028093227171896) (lf 1237015)) (node (lf 101716906541208) (lf 116559910404142) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364418591) (lf 1035941172046774350) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440943) (lf 1153012773467504652) (lf 3440943) (lf 3440943))) (node (node (lf 86441664369572064459407374) (lf 1026907583170396190) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094107697) (lf 9371909858729212428340) (lf 4094107697) (lf 4094107697)) (node (lf 1049465172316979368) (lf 1035953266137808996) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539291) (lf 7010555459613533536270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 16912523308) (lf 6789194535126662774806) (lf 319495)) (node (lf 3959775243) (lf 13690650668) (lf 3959775243) (lf 3959775243)) (node (lf 130306155323589) (lf 116561924276282) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 124804905287706) (lf 1728691) (lf 1728691))) (node (node (lf 96217938911371) (lf 125358016864356) (lf 6789194543922755797030) (lf 96217938911371)) (node (lf 837768498751226002) (lf 139646433361964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106587159) (lf 123159665279062) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293443) (lf 124809066037336) (lf 3293443) (lf 3293443))) (node (node (lf 5972893719) (lf 1144040757645852677) (lf 855787289602146364) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 9371972905825460846638) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 15034122360) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7010609501709550452748) (lf 3391803) (lf 3391803))) (node (node (lf 15033680016) (lf 112160790216734) (lf 15033680016) (lf 15033680016)) (node (lf 117111747289283) (lf 112162668757046) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 139646433427568) (lf 1941675) (lf 1941675)) (node (lf 3228009) (lf 1153030365788028942) (lf 3228009) (lf 3228009)))) (node (node (node (lf 598057) (lf 95666572230702) (lf 7674701301061115166742) (lf 598057)) (node (lf 34637904994343) (lf 1035930175722176556) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 123159530913850) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147447) (lf 1022424878693253158) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 113258758340686) (lf 6936804530807277813808) (lf 1187983)) (node (lf 101716973625493) (lf 1026916379263418414) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 126457528320102) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 253979) (lf 783713199668428830) (lf 1153049060707205182) (lf 253979)) (node (lf 16912982202) (lf 98964100005940) (lf 16912982202) (lf 16912982202)) (node (lf 1892455) (lf 139652204839032) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 1153049057351761932) (lf 3293509) (lf 3293509))) (node (node (lf 99517145063587) (lf 1008923974879068190) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217821732469624815622) (lf 13691191350) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 140752723214348) (lf 16980484301) (lf 16980484301)) (node (lf 3424627) (lf 6493992585651732906004) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 8926461959) (lf 7010609506107596963860) (lf 286739)) (node (lf 1035920284480454790) (lf 1144001175227334686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1026938369496236086) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510992464) (lf 140754333843470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 13691297846) (lf 1153018271965249562) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 138552290164780) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085556937) (lf 1026922977675739194) (lf 123709085556937) (lf 123709085556937)) (node (lf 141304224719037) (lf 855787289937690684) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14161207443) (lf 117655261069319) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 1515577) (lf 112161863958574) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 963883577471844430) (lf 778323) (lf 778323)) (node (lf 3326245) (lf 6789095450437302304780) (lf 3326245) (lf 3326245))) (node (node (lf 34636696870935) (lf 1135002774212558878) (lf 1153049062452035672) (lf 34636696870935)) (node (lf 69823216607263) (lf 1135020367875260468) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454243881) (lf 1035953273654001764) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490135) (lf 7010456380421731205134) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573228) (lf 1153049057888632852) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 138550142418988) (lf 12416524455) (lf 12416524455)) (node (lf 647243) (lf 1144039658134208566) (lf 647243) (lf 647243)) (node (lf 2056437) (lf 124804636852246) (lf 2056437) (lf 2056437))) (node (node (lf 112159649513604) (lf 963872583899070522) (lf 1153049058291286042) (lf 112159649513604)) (node (lf 11879694480) (lf 15033368620) (lf 11879694480) (lf 11879694480)) (node (lf 117112149942421) (lf 1026933978429161550) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061709118619886) (lf 1022425980218163268) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 84023517546408279848181766) (lf 125353252028516) (lf 8560145035292481929272) (lf 84023517546408279848181766)) (node (lf 11584834534455803985946) (lf 963865985285799982) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 17248821465) (lf 138552290443342) (lf 17248821465) (lf 17248821465)) (node (lf 3424565) (lf 7969786150348663422988) (lf 3424565) (lf 3424565))) (node (node (lf 10671546511) (lf 138549068742686) (lf 10671546511) (lf 10671546511)) (node (lf 175926021652528) (lf 1026919678603984948) (lf 175926021652528) (lf 175926021652528)) (node (lf 893003) (lf 138553766838372) (lf 893003) (lf 893003)) (node (lf 3391845) (lf 8560081961807954444302) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 810743599364210734) (lf 1153018271696814102) (lf 1368199)) (node (lf 12550758563) (lf 15032827948) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027697860) (lf 112162669199418) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121131061) (lf 1022413883442593828) (lf 8121131061) (lf 8121131061))) (node (node (lf 7600770206283894702214) (lf 13691191301) (lf 1153018272770555942) (lf 7600770206283894702214)) (node (lf 33538930286613) (lf 810743594062610478) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232641470487) (lf 117661435363414) (lf 52232641470487) (lf 52232641470487)) (node (lf 3514795) (lf 5460875833932270125068) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 16912539760) (lf 1153030368875036732) (lf 10268893333)) (node (lf 4094124077) (lf 95665565597742) (lf 4094124077) (lf 4094124077)) (node (lf 107598382910851810972958756) (lf 125358553563236) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522875) (lf 1153024868095590412) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 7896134291938117009438) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 1026922976333217846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958059) (lf 1022395190134030348) (lf 1958059) (lf 1958059)) (node (lf 3359083) (lf 140747018584078) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1384583) (lf 138550143131694) (lf 891795195900248086) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 1144016568389681196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 138552693702714) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986798679) (lf 855780692867924016) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 15034122373) (lf 7969822198936891752496) (lf 11879456909)) (node (lf 134702322458773) (lf 1144009971319881774) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 16913105008) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195157) (lf 7010429357724455305228) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 112160789594142) (lf 8560262135479863541828) (lf 102815008776339)) (node (lf 4228341807) (lf 1008908583192444980) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 138553499238486) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227975) (lf 6789068429939049660430) (lf 3227975) (lf 3227975))) (node (node (lf 810740302977712260) (lf 1135024764445442078) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023060679) (lf 963883575726948406) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 1022401787338113038) (lf 7584211023) (lf 7584211023)) (node (lf 3408249) (lf 6789149498030877360148) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 116558836850718) (lf 1153024868632461332) (lf 1138821)) (node (lf 2751782949) (lf 810743593928343596) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 138552827101238) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488242360368) (lf 1022431474555158548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13624254603) (lf 117656804573238) (lf 7969822186842263846938) (lf 13624254603)) (node (lf 1450033) (lf 126458065109036) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 1035930176930496570) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153060609606975676) (lf 891816086956720188) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1220629) (lf 1144031962022789206) (lf 936845485825196080) (lf 1220629)) (node (lf 8120639543) (lf 1008919577906233390) (lf 8120639543) (lf 8120639543)) (node (lf 6376054863) (lf 1035951073422786638) (lf 6376054863) (lf 6376054863)) (node (lf 3260711) (lf 8559982881516640485388) (lf 3260711) (lf 3260711))) (node (node (lf 52231030431771) (lf 1008905283181117470) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551768223) (lf 116560313057332) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642313) (lf 126458870497382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 8559982882616152113166) (lf 3277145) (lf 3277145)))) (node (node (node (lf 565253) (lf 126450682658821) (lf 7674539171474529533974) (lf 565253)) (node (lf 15637749925) (lf 112162266054700) (lf 15637749925) (lf 15637749925)) (node (lf 13758980291) (lf 1144040757645852726) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 1022418280818081818) (lf 2023651) (lf 2023651))) (node (node (lf 43433863667727) (lf 102262098051079) (lf 8560081973902582349860) (lf 43433863667727)) (node (lf 3691421747) (lf 138553766740012) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 117661972922454) (lf 134704470204565) (lf 134704470204565)) (node (lf 1148555360443678910) (lf 1044959921273897028) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 711652314142883974) (lf 1144039658738401380) (lf 7969885253729721565240) (lf 711652314142883974)) (node (lf 105016045559979) (lf 123156980170798) (lf 105016045559979) (lf 105016045559979)) (node (lf 827491) (lf 123159665344598) (lf 827491) (lf 827491)) (node (lf 3408183) (lf 6936804511016068513804) (lf 3408183) (lf 3408183))) (node (node (lf 105014032031887) (lf 8486340030305348829214) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 1135033562014990388) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 1144052859119059044) (lf 909355) (lf 909355)) (node (lf 3359079) (lf 7674674275065304383502) (lf 3359079) (lf 3359079)))) (node (node (node (lf 598023) (lf 112161864065070) (lf 828744801116946454) (lf 598023)) (node (lf 26941055082509) (lf 16911876140) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027648652) (lf 954876383183093818) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549813) (lf 124805576376356) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 963883578881130574) (lf 1153022670817132582) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 810743598491795502) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038389123694614) (lf 15034056816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 6493893502061884063756) (lf 3211529) (lf 3211529))) (node (node (lf 1253525) (lf 16912523384) (lf 1153040264479834172) (lf 1253525)) (node (lf 4094074925) (lf 1144009971320422446) (lf 4094074925) (lf 4094074925)) (node (lf 134705812644037) (lf 126458065191014) (lf 134705812644037) (lf 134705812644037)) (node (lf 3440961) (lf 1153025967607234572) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 9371873817837565493278) (lf 12013854883) (lf 12013854883)) (node (lf 8412634141899923931268) (lf 138550947823670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 1022418279878557708) (lf 1663147) (lf 1663147)) (node (lf 3375473) (lf 7010438369321756573716) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1384581) (lf 116560312565765) (lf 1044917583902130198) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 15034056748) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416656526) (lf 8486466146488078221370) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114783959) (lf 124806381682736) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 126458065108997) (lf 7010609521500759752752) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 7896044228741662457902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495359512) (lf 139654889832574) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 666609716973174796) (lf 3162391) (lf 3162391))) (node (node (lf 102265185853578) (lf 86868935147550) (lf 1153035867104346182) (lf 102265185853578)) (node (lf 4228309023) (lf 1135009372758818868) (lf 4228309023) (lf 4228309023)) (node (lf 128108608413863) (lf 1026938370838528086) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440975) (lf 666610816484802574) (lf 3440975) (lf 3440975))) (node (node (lf 1026919682362613892) (lf 123155906494494) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 113257214492726) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 1022413881966198798) (lf 7449927727) (lf 7449927727)) (node (lf 3539321) (lf 7010555462912068419604) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204359) (lf 138549069406238) (lf 855765299369590804) (lf 1204359)) (node (lf 3288670245) (lf 927837185984806956) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 15033303094) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 1022401787874983958) (lf 958515) (lf 958515))) (node (node (lf 11476885643) (lf 8926462006) (lf 1153024869035114522) (lf 11476885643)) (node (lf 62125695672361) (lf 139652204838956) (lf 62125695672361) (lf 62125695672361)) (node (lf 712787) (lf 138550948266042) (lf 712787) (lf 712787)) (node (lf 1720444884563640414) (lf 124807186989116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 810731505810817156) (lf 15033475192) (lf 140749300285488) (lf 810731505810817156)) (node (lf 12416614568) (lf 1135020367472607278) (lf 12416614568) (lf 12416614568)) (node (lf 6375989279) (lf 1144037464479875150) (lf 6375989279) (lf 6375989279)) (node (lf 3457325) (lf 7231862344203410636812) (lf 3457325) (lf 3457325))) (node (node (lf 52231030431759) (lf 837756396002263070) (lf 52231030431759) (lf 52231030431759)) (node (lf 1144019321196232862) (lf 1008923976355463220) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608659625) (lf 16913268848) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391835) (lf 7010510423617259749390) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1613957) (lf 9060614188) (lf 738672808569372694) (lf 1613957)) (node (lf 1400875) (lf 98964099989548) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 16912416822) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 1022424877887946778) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590043142) (lf 138550948438074) (lf 1153022670682914852) (lf 81605370723245044590043142)) (node (lf 12148170915) (lf 138553900974124) (lf 12148170915) (lf 12148170915)) (node (lf 9002984002601856041108) (lf 14228750448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249059040) (lf 124807858077766) (lf 17249059040) (lf 17249059040))) (node (node (lf 963857191810515078) (lf 126451891093509) (lf 1153035866164822072) (lf 963857191810515078)) (node (lf 103916399583387) (lf 8486529190285791756334) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876195) (lf 138552828133462) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 7969822179145682452492) (lf 3522871) (lf 3522871))) (node (node (lf 15100797073) (lf 9371783745845017919518) (lf 15100797073) (lf 15100797073)) (node (lf 8338874188302428700867) (lf 1144013269855240244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 138553901121638) (lf 1958125) (lf 1958125)) (node (lf 3506535) (lf 1153024868229808142) (lf 3506535) (lf 3506535)))) (node (node (node (lf 335889) (lf 963865986829303854) (lf 7674692293861860409366) (lf 335889)) (node (lf 90673421238059478307651620) (lf 116560715268140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 927843785873408058) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023543) (lf 1022418281623388198) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1035941170838618117) (lf 1153025969352065062) (lf 3288473613)) (node (lf 103915996995749) (lf 112161863417902) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415255) (lf 1035953272311824484) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 7674485122781442850828) (lf 3326217) (lf 3326217))) (node (node (lf 1777817) (lf 139646903238776) (lf 936853182406590526) (lf 1777817)) (node (lf 139100906021045) (lf 116560312582196) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 14228062320) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178821) (lf 1153035863212032012) (lf 3178821) (lf 3178821))) (node (node (lf 55528894341157) (lf 116558836662302) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 15034056758) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 1022425976460066828) (lf 7584194605) (lf 7584194605)) (node (lf 3482023) (lf 7969687075554907602964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646737) (lf 1035926877187244037) (lf 7010510430214329516058) (lf 1646737)) (node (lf 131403519221927) (lf 16913104940) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434569) (lf 1026943872825851962) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872496543863466164312) (lf 846777891659677752) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422724115) (lf 14228168824) (lf 8560136023695180660784) (lf 3422724115)) (node (lf 34638441930775) (lf 837765195719196718) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441764505) (lf 1035944476353019982) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 221205) (lf 6641611579735509680158) (lf 140750776680518) (lf 221205)) (node (lf 8523341855) (lf 963882482523619380) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 1035945570093285462) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 6936651389728249266190) (lf 3178833) (lf 3178833))) (node (node (lf 88859811084653856798556166) (lf 1026907583976079390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 117661971955766) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17114718439) (lf 1130507969604599822) (lf 17114718439) (lf 17114718439)) (node (lf 3359103) (lf 1153018271562596372) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 828743701605318676) (lf 155659)) (node (lf 127005338427555) (lf 1135033560538595358) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 16913170486) (lf 5973286983) (lf 5973286983)) (node (lf 16040714415) (lf 124804099981326) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 138550545784884) (lf 7969786158045244817434) (lf 1138699)) (node (lf 131403384938639) (lf 1035941170838618156) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858316945) (lf 1144037463137697850) (lf 114912858316945) (lf 114912858316945)) (node (lf 2072827) (lf 1022425979412856888) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 1026938371710943318) (lf 8560145030894435418160) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 963882482120966190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 977398781112287384) (lf 1008923978100293710) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195173) (lf 675616916227932172) (lf 3195173) (lf 3195173))) (node (node (lf 499725) (lf 8412499010814847860766) (lf 140751447769168) (lf 499725)) (node (lf 34638307647519) (lf 954876382780440628) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500755045) (lf 138552827379798) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 6125012664882062114830) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 102263507337260) (lf 1153035863748902932) (lf 1335443)) (node (lf 7046897705) (lf 1035923578652311596) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 125351842578486) (lf 15638077641) (lf 15638077641)) (node (lf 679987) (lf 1022424877619511318) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 927843786880041018) (lf 1153035864151556122) (lf 9887652990688889487364)) (node (lf 97318457376912) (lf 125359358771244) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 116562058641486) (lf 14430134419) (lf 14430134419)) (node (lf 141304358953199) (lf 1022424880303865918) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832447049751) (lf 125351842578437) (lf 1153024871048380472) (lf 47832447049751)) (node (lf 1531963) (lf 116559910469678) (lf 1531963) (lf 1531963)) (node (lf 69825364353055) (lf 1135033563759820878) (lf 69825364353055) (lf 69825364353055)) (node (lf 3457327) (lf 6789194529629104635916) (lf 3457327) (lf 3457327))) (node (node (lf 10671579287) (lf 1035914782559354910) (lf 10671579287) (lf 10671579287)) (node (lf 1441185969646010416) (lf 123157382823988) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108541313192) (lf 1135033565236215908) (lf 128108541313192) (lf 128108541313192)) (node (lf 3318163) (lf 7305703364793423233038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 139646903238700) (lf 7010555464011580047382) (lf 581639)) (node (lf 11745452195) (lf 113254932594732) (lf 11745452195) (lf 11745452195)) (node (lf 114912724033677) (lf 963882482926272570) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 137999044821018) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 113810124955787) (lf 126457528238085) (lf 7010555472807673069606) (lf 113810124955787)) (node (lf 1482805) (lf 16912416812) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1026938376475672662) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 1044959922616074328) (lf 3416479) (lf 3416479))) (node (node (lf 3825410069) (lf 1144040758115811430) (lf 1153029269363392572) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1035923579323858990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 16913268948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440955) (lf 7674692288364302270476) (lf 3440955) (lf 3440955))) (node (node (lf 15033630864) (lf 138552156602398) (lf 15033630864) (lf 15033630864)) (node (lf 125907840311491) (lf 927843783054671926) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 139654889193584) (lf 1958115) (lf 1958115)) (node (lf 3260777) (lf 1153035863346249742) (lf 3260777) (lf 3260777)))) (node (node (node (lf 79791760605869320014184452) (lf 95665565057029) (lf 855766398881218582) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 102262098051116) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 1035944475010842682) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 828759095103651888) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 138552290631758) (lf 7010591507102250238000) (lf 11879456911)) (node (lf 134702591025317) (lf 95665028251694) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 126457528385638) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 221203) (lf 810734797835304990) (lf 7969930296323065118788) (lf 221203)) (node (lf 16912982196) (lf 138550545137716) (lf 16912982196) (lf 16912982196)) (node (lf 57731273252903) (lf 139654889898110) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342661) (lf 5682263785514463297550) (lf 3342661) (lf 3342661))) (node (node (lf 125905424130211) (lf 8486466131094915432478) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848774) (lf 16913104950) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 140754333827084) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 6789140490831622602772) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 810734797835190277) (lf 7674692292762348781588) (lf 548883)) (node (lf 1035923583082487942) (lf 138549069283358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1035945568885194806) (lf 7047028805) (lf 7047028805)) (node (lf 13577312605488510992432) (lf 846758100450377748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597722763) (lf 113258757996598) (lf 6936804518712649908250) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1144027563506122796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 1135032462905999418) (lf 123709085556881) (lf 123709085556881)) (node (lf 141304224653501) (lf 1022421581634715708) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013756563) (lf 117656804786262) (lf 891809489551409200) (lf 12013756563)) (node (lf 3825655861) (lf 138552156733486) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 963883578008715342) (lf 778315) (lf 778315)) (node (lf 3162407) (lf 7674539165976971395084) (lf 3162407) (lf 3162407))) (node (node (lf 52228882915351) (lf 9371729702649489375262) (lf 140753058463838) (lf 52228882915351)) (node (lf 105015911243935) (lf 963886880570130484) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500755017) (lf 125359358869604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 7674539167076483022862) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106501) (lf 125351036813317) (lf 6493947550754970746902) (lf 106501)) (node (lf 15637749927) (lf 1144009971319816236) (lf 15637749927) (lf 15637749927)) (node (lf 614467) (lf 126451354222646) (lf 614467) (lf 614467)) (node (lf 2007267) (lf 137998776385558) (lf 2007267) (lf 2007267))) (node (node (lf 112159850864772) (lf 123157785665594) (lf 6789194542823244169252) (lf 112159850864772)) (node (lf 97318457376912) (lf 16913268780) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771141) (lf 113263388786766) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445881521099734106302) (lf 1022431477776384068) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118207768879251) (lf 125352379449351) (lf 1153025970560024632) (lf 118207768879251)) (node (lf 11584825526706189451290) (lf 963865985822670894) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 17248821457) (lf 138552290508878) (lf 17248821457) (lf 17248821457)) (node (lf 3473717) (lf 792710506539778060) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 1144001175226859550) (lf 12819095703) (lf 12819095703)) (node (lf 175925887434800) (lf 1026919679140855860) (lf 175925887434800) (lf 175925887434800)) (node (lf 892971) (lf 1144039658134306916) (lf 892971) (lf 892971)) (node (lf 3424613) (lf 1153018271159943182) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 95666437537838) (lf 7305739397988488773654) (lf 1630343)) (node (lf 12550758539) (lf 125351036895276) (lf 12550758539) (lf 12550758539)) (node (lf 936861435992506508) (lf 112162669264954) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852564533) (lf 1022418281489170468) (lf 7852564533) (lf 7852564533))) (node (node (lf 7600842263877932630150) (lf 13691297912) (lf 7010591501604692099110) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 7896017207143898185774) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 138552828067926) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 5534662810227242549260) (lf 3547567) (lf 3547567))) (node (node (lf 1253527) (lf 139646903238768) (lf 936852082894962748) (lf 1253527)) (node (lf 499771) (lf 138550142959662) (lf 499771) (lf 499771)) (node (lf 107598678076771388835266596) (lf 125358553628772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 927828392173748254) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 1035930175722176566) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859787) (lf 1022399588180606988) (lf 1859787) (lf 1859787)) (node (lf 3391851) (lf 1153049057485979662) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1646727) (lf 1144009971790233646) (lf 936831192174034966) (lf 1646727)) (node (lf 91277957880799342247591950) (lf 113263388508204) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074416656582) (lf 1144030866067931194) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798647) (lf 1022421580829409328) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 15034122375) (lf 828759094768107568) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 918836590242381870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 139651667968112) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776331) (lf 116558836105246) (lf 140750642462788) (lf 102815008776331)) (node (lf 4228341791) (lf 8486340042399976734772) (lf 4228341791) (lf 4228341791)) (node (lf 135805726957799) (lf 1144037465016746070) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 6936642382528994508814) (lf 3260743) (lf 3260743))) (node (node (lf 1026913085091496068) (lf 9371909846634584522782) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 123159127375926) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584210991) (lf 1130488178395004942) (lf 7584210991) (lf 7584210991)) (node (lf 3424633) (lf 7010510426915794632724) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 963857190736281630) (lf 7305766418486741418004) (lf 1204357)) (node (lf 3288670247) (lf 95661135872044) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1144031961552699446) (lf 13490512069) (lf 13490512069)) (node (lf 13577312604388730732592) (lf 1022435872601735188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403045515) (lf 15032827909) (lf 828747000140202010) (lf 10403045515)) (node (lf 3288719405) (lf 14227996716) (lf 3288719405) (lf 3288719405)) (node (lf 1008921229322158224) (lf 1135033562417643578) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153060609606910140) (lf 936852083230507068) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182836929063844724740) (lf 126458870415365) (lf 1153035865627951152) (lf 10182836929063844724740)) (node (lf 8120639541) (lf 8486430111093989425198) (lf 8120639541) (lf 8120639541)) (node (lf 8523604055) (lf 123159127654478) (lf 8523604055) (lf 8523604055)) (node (lf 3309863) (lf 1153006176397639692) (lf 3309863) (lf 3309863))) (node (node (lf 34636696838159) (lf 810734801861902366) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 116560313122868) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642281) (lf 126458870562918) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293529) (lf 1153006176531857422) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1155205) (lf 126450682658823) (lf 7969687076654419230742) (lf 1155205)) (node (lf 12416589993) (lf 116560312565804) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 8053981238) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 846761398985261082) (lf 2023635) (lf 2023635))) (node (node (lf 81604190059559036492267526) (lf 102262634921989) (lf 1153018272636338212) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 1144039658134208556) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109380) (lf 15034122444) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141304359002337) (lf 140752723673156) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7895918115861830975622) (lf 126451354222597) (lf 891813887597920312) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 123156980236334) (lf 105016045559963) (lf 105016045559963)) (node (lf 843875) (lf 1026938377012543574) (lf 843875) (lf 843875)) (node (lf 3424567) (lf 7010591487311040937996) (lf 3424567) (lf 3424567))) (node (node (lf 105014031999119) (lf 837756399626174494) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161584323) (lf 9371981916323250487348) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 126451891175526) (lf 811051) (lf 811051)) (node (lf 3408231) (lf 828740403070435342) (lf 3408231) (lf 3408231)))) (node (node (node (lf 139269) (lf 927837189810274350) (lf 8560117995003019984918) (lf 139269)) (node (lf 33538393350157) (lf 139646432886828) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 7896134307331279798330) (lf 1695823) (lf 1695823)) (node (lf 16443547861) (lf 1044959919126413348) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973581) (lf 963883579015348302) (lf 8560136018197622521894) (lf 1140973581)) (node (lf 93091568025198314593222676) (lf 1135006073821233198) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 15034056824) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227913) (lf 6789041407241773760524) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 16912416775) (lf 140750105591868) (lf 12416393365)) (node (lf 499765) (lf 1144052855495180334) (lf 499765) (lf 499765)) (node (lf 134705812644005) (lf 126458065256550) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473729) (lf 1153029266142167052) (lf 3473729) (lf 3473729))) (node (node (lf 12013887651) (lf 963886879093735454) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1144016568389681206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023323630321834) (lf 846753702403866636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408241) (lf 6493947549655459119124) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1646725) (lf 116560312565767) (lf 140747555454998) (lf 1646725)) (node (lf 97318524510375) (lf 125358016593964) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071971074416623758) (lf 963872582355566650) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577781975) (lf 1044959919931719728) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 14228168816) (lf 7305757426680649449520) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1008908582789791790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549304248486395928) (lf 963886882314960974) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3211543) (lf 8559955859918876213260) (lf 3211543) (lf 3211543))) (node (node (lf 102264984453258) (lf 86869472018462) (lf 972886377472131142) (lf 102264984453258)) (node (lf 8523341879) (lf 9371783757939645825076) (lf 8523341879) (lf 8523341879)) (node (lf 131407143297191) (lf 1135032464785047638) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457359) (lf 1153002877996924942) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 138553498779678) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 113257751363638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735119) (lf 1022418280012775438) (lf 8523735119) (lf 8523735119)) (node (lf 3187075) (lf 7969786154746709934100) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 95666437472300) (lf 1153025968144105492) (lf 1335431)) (node (lf 3825541157) (lf 116559909863468) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 15033368630) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 1130488178931875862) (lf 974947) (lf 974947))) (node (node (lf 13624369291) (lf 8053506055) (lf 855768597904474138) (lf 13624369291)) (node (lf 3288702993) (lf 123159664312364) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 1144016568390123578) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640382) (lf 1044938474623098940) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954846693886673028) (lf 15033491576) (lf 1153049059767681072) (lf 954846693886673028)) (node (lf 12416614552) (lf 963886880167477294) (lf 12416614552) (lf 12416614552)) (node (lf 8523603999) (lf 1026933972255146062) (lf 8523603999) (lf 8523603999)) (node (lf 3522861) (lf 1153011673955860492) (lf 3522861) (lf 3522861))) (node (node (lf 10551960982613777399830) (lf 112160789676062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 139650795946142) (lf 963869283820683316) (lf 139650795946142) (lf 139650795946142)) (node (lf 128108541542600) (lf 16913268856) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 1153012773601722382) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 8053424133) (lf 7674593214670058078230) (lf 1105927)) (node (lf 3154485291) (lf 138550545121324) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 139646433427510) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 1022425977399590938) (lf 2056371) (lf 2056371))) (node (node (lf 96217938927759) (lf 138550948454458) (lf 1153024869706203172) (lf 96217938927759)) (node (lf 12148170899) (lf 1144040757645852716) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 14228750456) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249042656) (lf 1022435876628267088) (lf 17249042656) (lf 17249042656))) (node (node (lf 1253401) (lf 126451891093511) (lf 972878680890736696) (lf 1253401)) (node (lf 9224227824150620029098) (lf 1026916380069101614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1144031967324389462) (lf 1892579) (lf 1892579)) (node (lf 3178809) (lf 828739303558807564) (lf 3178809) (lf 3178809))) (node (node (lf 10604445840) (lf 116561924046878) (lf 10604445840) (lf 10604445840)) (node (lf 1613893) (lf 138550545678388) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 1144040757646000230) (lf 1941731) (lf 1941731)) (node (lf 3539303) (lf 855762000834707470) (lf 3539303) (lf 3539303)))) (node (node (node (lf 598033) (lf 1026916381478387758) (lf 7969840199041750106134) (lf 598033)) (node (lf 90673421238059478307651596) (lf 963872580610506796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 1135020368277913658) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523817079) (lf 846767996055027750) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 1035941173053407310) (lf 1153035864956862502) (lf 5435957261)) (node (lf 103915996995733) (lf 927837185984872494) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 125358016692324) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 639588119208902668) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 139646433427463) (lf 1153035866567475262) (lf 14564139161)) (node (lf 12685099188) (lf 123157382348852) (lf 12685099188) (lf 12685099188)) (node (lf 8707908163813707907236) (lf 16913170544) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195205) (lf 972854491634925580) (lf 3195205) (lf 3195205))) (node (node (lf 88253503491431971867082756) (lf 116558836727838) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 125358016593974) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693613) (lf 1022435872064864268) (lf 7315693613) (lf 7315693613)) (node (lf 3539313) (lf 693635712783958036) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1384601) (lf 98964972896308) (lf 6789194537325686030362) (lf 1384601)) (node (lf 105015240155279) (lf 139651667968044) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434513) (lf 1035951072080609338) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872496543863466164280) (lf 1022420481854636088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1812127763) (lf 14228062215) (lf 1153024870511509552) (lf 1812127763)) (node (lf 31339772698647) (lf 837765196256067630) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 116562057887822) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326231) (lf 6789077436038792790028) (lf 3326231) (lf 3326231))) (node (node (lf 221197) (lf 783713200205316126) (lf 1153049061244076102) (lf 221197)) (node (lf 34638576148527) (lf 123158993993780) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 1135033564296691798) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211601) (lf 7010438366023221690382) (lf 3211601) (lf 3211601))) (node (node (lf 88859811120682653817520134) (lf 1026907584512950302) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489704943750) (lf 15034122294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 1022424877082640398) (lf 16040911055) (lf 16040911055)) (node (lf 3383707) (lf 6936804515414115024916) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p30294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e1c886ae975f08bc114855c8f9f173c041822f045248ca3e6d1a10d391e8e36887cd0b751c8e2dd826d0f9e1fec39146cd8d9a1e8a394c50501091b1e3fd879c840308040e68881045207b2299c437086a00b224ac4950f3909be0148170840307dc1378201049228f456a85eb0a361ca43519209243908061008a3c84f309e4157420184de17ac28d919f03ee09bc28d8533248e17ac363921f04011b1e3fe86d10faa177429a8bae84031ff436887d504de2e0c923868b040207dc28d85330bae10d421b842d0bba17ac3638baf975e489c2ae8583241f0a8430746c78bd6200436387cf0bba16ec11f8ad510061b243dc879d0d1607dc4428881241e2ecc103802d058649341a3838f24862662926c16102060444289849d172e2e845d48bbf2497194c27c84baa41f16142b545338bd614cc29e853f175e2ecc3338585241d49269158802a48f2e0c2f28bbea48b15042a1802ca48717ac150919f06fa0d648db52238cd2148434e519fa43e1a721f8c5e50d2d09be91a82010d162e2c8cf8bb30a7e488c56a8249247e17ac5b283770cd61a7c40186c90e6e1ff436887d50ea2081c13781f70c1e160c9219241067e0d0c159863906160fc42bd52438d160b0c19f924186920eaa91fc5d92472175a1f8c88511020fc41fa802d174205bc0938998a447487c1bd85eb03ee488a137cb8b0bd607dc1b4826f13320e3c56a8b650cd6488a137d21f04dd48f68ca87d4a477177490e860f0e421ffc3ea426fa33e2ecc137923988662e0a91ac2a1147909be1b4923110061b243c487370a7e07dc13783dd07ea2e842928b65024e0c2c31384d4a46317ac34f52278ca22efa137c201147a17741b485eb03ee489c34f87fd100a1b4436587d50e4e09bc56a8285246148ce2e18433087215742af865707a548c634585d708e6176451e847b245f0a84309519fa33e266433385370bd607dc1be869f10061b243dc856b0b0616145d7853d246a2efa913c5eb047a092451e8ad505320e3490dd21b0d3d467e9188565110a489c8cf868b245e092419f8201245a28f42ee82950cce15942f582b106ce01f42d392330ffa1b443ea860f0b0a2ebc91bc53d246b19442f0855ca467484434f52318aca2214913820ea45f0e3c10752278cce17ac10081f70456489c9168ad52447488c34f522d819209241c7828ea44f08ac10083690e522b54064920784920a3a137c20103ee28f411f82990c2609bc23d80b108e51ca61c48b64840308045df46cf8d9e1ca2100c8850402481c5e086050bfa0842903d227243e48441008885240e084428d86071715489e90f92110bfe481c910c51b171548461bb8b64a40f481c114822f24222ebc29a85e703ee1a9440188050d921b2c3dc872724422b541028bb31772489c2b55221a4422ee2100c2011771080e1d283048403481c1008ad516ca0dcc1018bb30cde08a41179211175e14d42f381f7244e48842b587258e4a48ae3f887b8a443179c0fb9220a453090c136521d847e0a6413652078bce07dc90381cd243a2b5410386070c0a2ecc5c58bb9178214dc333851b177e489c907d20f0ad5489e2c1858524222eba90ec88504c648745e085fd041d0c7e18f85baa44b0f7c2b6521d84c6221490e851b244909ce29b85e70b961a7c3fe8803100a1b4436486cb0faa1ee4393856d04da09cc1ee85af016211c423d8612a44b2e2c2ff820ea43b487c90e5223900a1b2c3939221a44209b411f8a3ca4430a6451e521f8cd62d9290ec5e703ee28f411f8bb916ca0a6c1c486a524374824136521985720ca290bc24305720cc2908c5c70b7a484290ac47b0c19481e4429206a427194c34852118ca21572907c7b90d92200c34e520d84860a6c136520b8fba1c9a904c7270fba2012903c2090c020832902c037020a047236cc7d30db1480e1d983f885f300ec11481cd03e10bbe177863305f1041e07881c6820b041c0828646a4030aec19f51ff8c72191427151fd8072055c04251fb8aea10748f151f98a7e15dc2eb51f7839a07ba8fac04f077210cc1fb51f38a7a15041ea51f1882e106422651ef8bfe47b621985d6a3c701348f151eb809a08b404251e9820604721cbc3970c0a0e6a8f3c10302ae04728f2c07d00f601a48f1c20d00560fea8f0c15b037d477e027841d010947760888170a3b71a2c1cd51d98a7e1a243398646a3af040c172811c815300dc05447078ff21c1a8e9c04d23a54756114804d039a08328e9c20d003202128e8c0eb01e63cea3b4c7f70ed112362468084a39f1a1c2f086510d254736335838b0d49472e2138084a393040409051c78c0e11e28e2c7ff0e85470e15c866b066247068d7869e892b1b1c4004491892201f424a51bf87de00b28d4c5350c9e177c8d451bd8b8a0cfa8ddc2bb05ed156e29e855a8d330d041a186330b8a1a628dcc6f90fd21b9a8dbc809075646d63678758833f049c0cf51b3878e00b28d8c53d07a2158a8d7c8010e8b1fec3a251ad856e0ca28d5c6870d3146a60ee854ea34f108c2d351a58dc61fdc3be51a38bf208fc34f91a18b76200418fc7fb0f9d0c7618f807f0639467e160820ca33b05ac196519b852e17e41bd9199874e1a7c8cbc751232b1ffc3fe41c58ca61a620e1c1c300f207128c9c3b907fd464603c807f0561168612182411455167e2cf80830b41) (ReplayFast.packedGroup 6 0x7621dec5410779048601c8120823f00e408f411d80720472067c049019d034e02480d28b0314fc2c051c98072472209bc04b026d04e60258138827b012c09e413b809604ea068c04901a1032e02480ca819b012406640ab806e02aa057c037015d04d60258134a3e700e4091455d8a7a15722b0c53d0ac115fe29f857e8afb14fc2be457b8a7e15ea0f6c03b03d907d601d81f483e300ec0f841f3807607ca1eac03d07a90f4e01e83d287b300f41ec43d7807a0f5a1edc03d07b50cfe345833e86831a2c1a043438d160d0a1a2c68b0689157e29e855e8ac714f42b146978d0e1a5a349c6870d251a46343869084af00f48f9425384ae094c78f46c18d82004a975c0cb01324ba604d85d6a5cf049c83c52e5a5ca0a6c1508a2ca5cb2d3c14b8ac2a5c70fec2a083bb0c8d4b86323811325b54b7e2e8824f049a191c96ec4a5094e00b296dc5d10b9e028492252d98052008421e52d787720fe296ac049009a0a32969c5df03ba0972968c04f09c94b3e7e0826721b94a5e012843b252d4b3621d80c701414b2e0ae81c6a59310cc23a50179ee2406422d9016a2b73efc8ae845b22b54b1e00d801d02e14b168ca87aa8e8714dc2fa866f03f215aa368c6d10e854b0e397871d8fba1c72960c37710494afe8cb83a8a19f07e486752bd8486498a8d6c24323591dde3ee8776a577145c34e44d789ae191a958c1dd25614ae61628646a56f49ac95752b585a61ec63d887dd0e5d4ace120834d24c54ac632785350bbe0a5c11f83550a9609743d787f10e351ee614b87b8a55f0ad418783048eb31d64314875b0fcd44c690587488e431ffc39050bda17a151c89852ada38a1d423dcc23f04d91dd63dc87f10ee94aae3ee87b0a553010405c838d01754a9e2f885688daf1fa436b8066a54b0f7423952a382a20212950c78f0deb1fdc37a529f8f761e8294ec15b25151f8e3fd87e30c511bb63fc86ec9adf03e40954d1da53a347428a8d6ea53b145c28d8d06a3b71a248ed529b82a604d294ccda30a2e35b294bc3fb08f14a56183929390061cde3f88736947f0d5c1ac8a3ea523193c3f2c7f10fca18a23c9c7e90f251b8e3fb86e2a4fb145c93e528f8f761d2236fc7f90dbd4a360ae928b81e20212944c0f301094a1e28b851b1a114a1627b86d980ce1b643ca52838f261fa43c0528180920a4a384c7e90e1124d64998935010949fe074808482eb465c1d3417382ea00840b9527d8a36344293dc1430296134a93cc32d098349cc28944b9897218c4260527787760ecc25b527585860b04299521f8d12181490f52738e9a1d6c3d246af8d1219cc2fe86aea4e30e04393525f8ce2497a909c68724251e263f887888ef31ea43bc516fa2de151c86147cd8bd6145c33487cca4df03d4042526d8eb61d32935c7390f771f743dd521987024862934c29704e1499e34f92658c460ca2931c36b243148be2ee922ea44b14dc91252618cce17c434e525f824e0c2a92ec3df0ad1496e2c2860ea4b308dc1925257852e0eaa92ac4330899494e2118084a37b1a2c34a86970c6646f2928c6d900cd493e11a85a68e831e9c3a05243893a134a5b2c4f916c92e865d08bbea47f1a2c1c886b2a47315d42d246d18da21c6291ac5eb0d392e86100868b17421a443e8c653172d16ee3e885baa44319d4356521b86b243ea908c2490bad467e34582490722181435a8639068d2ece064847484e70f442264201975209cc1004b65893e139a56ac6330c8a12ea3fec68b04920e44302833f0c721ad2100cbc1177e2ee491a85eb04021ff4368875116ca2b545d0c5e517052d961a4921107552b5634581c5172d1e6e3ff879a840308048cf48858bee1a8a34cc68b0d311c9e33586a08d97194c25d44eb8942128c01642ad8d160e4c35a4201855a2f0428b8ba10a362e2c1008a3d04922b5414b837b0bf217442e6823d16ca19ac393921a855b0804124824d0b9a1a2c1568393133214645d08ba90cea1b2a156cad5147a221435a867316ca2ecc10881f9052e0dcc86382a9855a01ec1544201a44213ac5d0820117821a2c28c8ba913320e4c35a86b30c721adc1b3833ea44313ac5d082011782180c28a8b8a89d713ac4cc8201178219d4345851d17162ea430186cb84e61ab2364c0b108e913ae1008bc10cea1a2c1c986b1175209ce35b8bbe8403146c5c582010bfe181c5d98bb915aa199c14d8b6503f20e241394201a48613ac365868b04020d1c442888102de05b492292470bad13ae28d923917151396275863709c911a62fc866b07121a7a100c88511020b041618201249a4882100d2210a2e2e845b2866b05860b0436588851102147c4cc8ba90d9200b41f791ff249e032456a8389040248fc237420196ca0e2432184690a521c9c5dc820121b9493e29584708d931b2c28f89990a2e2e845b28643110a031c1bb924f0d922b52927c2c10c0e48b423c829304560fd4106524d887610e401652438a3e2662913c6670be21a7a364c66b0bf21a2c34f87fd10061b4436487d50f72489c91fc5ff17722ecc14d81f904e5489e393922708ee0f741fa8bb30adb14dc2b6522788f62ee491f829b0c251c9e0fb81f9244e2eca365c51f13320da41c78ad516ca17e4335851b17161a7c40286cb0e4e145c5d08a3d047e0a5c13681f703f22ecc919c53f0bfe489e1fa86770b01)) (q (ReplayFast.packedGroup 6 0x19fa9ffc64f0c962e5a9fec6650cc630529fdc08d01714fe62088ec2a7ef055c17b53f58102020c19153e580f64f929f9c07b00f20c929f8c15106454fbe6b293ed8c9a2e6a9f5d2dd09cd1f86333922724921f829f4c6390c8a139a9f3c11300594f9603c8322a7c7020419147ff882e1ffa9f0c667244e4c6c9efc7af1005077e0e581dea7bb039c15353db86ae0ea29a4c34526920d029ecc15923e54f5e07580aea7ab053c09d53d381ca03429e8c6ed0ded4f3e2ff85d6a79b02440b853cb812e05c29e4c0e3015d1a4e32a835d05761a4c9e3c5c506894ef61ba93bca78b088492853c380f20aba9e0c249068d4efe32f86a0a77b049c33893b8a777042409b53b9861e4ede15a8306a76b17341a353b38cb6191a9d8c5ff0cee0fd42bd53af885216a29d6c1dd0c9e152a9d5c38b0e4d4ea615a87e4a74f16e419853a5871a1a829d1c6550d254e860ee82d2a73f18141c886b4a73b0aec96f9200a73708c41575399885a17ec2315397862a1a029cac33b0c8d4e4e96f8344a43b1ac4359863924394e462429341886617fc9a0538f8bf22d1a9c6c5f723994dee15c937aa717053409a538983f209b29c3c66f03f21d0c935d26b06094e1629b866f0fc94e0e15d8340a38717ec8e15381849e0d0a9bfc5830af94df62168caea6f70ad45b85379893a34e29bbc2b906554dd60a9813aa6e72eec1a88c9ca6e3178c0f7536f8e6218a29b6c22d041d4bee03d807f03814bde2c1855ca43b173419f49a993524bdc61c921d183a1adc97d521d93524db461d837d180630e461b865f0d4220044048745236a2f8c2f281c506924bc41d48bd1062e48729b6cc3925ee1adc60e536b8cae105c1ea5369897612e432b83d4a6cf0a5c1d35365893e12ea9b1c15b06454d861e284b6a6bf01e424c535d85760bca9adc33702e522162938884a6b3053c09a53578bc60f5a9aac35d23554d4e1a6824106594d4630385d6a69f1ebc3a3534d866e0e6a9a5c2bb0c8d4d26124839e81a702640695347849a4d1612784eaa687024c05452f7a5ee30e49758be2a6830fd4237488586fa221299fc3b707a54cf633985fd0d594cee3ad8780a673008c16253378c0215ea99ac3b307ed4cce2fe86730b0215ec11785a8a5ef4bdc61c5331893e12da997c3d5096d4cb61178208a6570f043a78066a6531ed43f543cd8bc60f342ad532784920a4a992c30d05e14c262f09308a647025c065532184660c8a98fc4850a61485e90b802907f14c7611d85a2a637192c2c3867ea63308ec2d353178daa1c5c0fd4247851e0a44123820ca62b092419f474d870a1d349785313812e034a988c105023935be6b7918ea61f0f4425b530d8d861b92985c6570ab54c26328855aa60f0f4424f84f90cae12da139c4850866178c1395305812e0332981c485086611ba980c60524414bfe30286b2a5fb178c32b83d10ab54bee28f8c3aa5f3178490952f78ca6300a97ac5e50d254bce3019220a5d7179434852a781e6070294ec3dd0ad14a5e2f28450a4bb19442f08690a47708e42d1521d86ba2d8a90bc4e509c6129c09a52058472169a8eec6030d59475e07380d0a38708fc2dd44718b9611c26b7d1410cf6462a3ffc3b307f51fee02492ea8ff3006c94b47f7853248ea3f8c15524091fbe336925c8fd30e048e147e7808635ba3f0c537254d1f7611b929c8fb717bc90e47d386fe485a091c03702451f2e0ab91d68f8f02448ee47c581da0ac22a4c5350a9115a629b856883c300cc0f041e38066078a0efc03303bd0f0601a83c0878700d41e140a7805e029a095c043025504b6021812c8253010c09441178062045a05bc041016d02ee02080ba8173010405c40bd808202f20fec04503f907fe02281fe83f701140fd43e3808e0f8a1f2c04707c90f8602383e087cf011c1f3456b8a6e15aa3d6c7fb0f591b6e3ff86da8f6b1ffc3da47878ffe1e1a399c7ff0e651d8e3e987628e2b1f4c38a47a98fa61f1a374c7d30dd11e0e3e987828edf1f4c3b7476d8fd21f123b0c7e90ec11c4e3f487128df31fa437c46ef8fd21bba3adc7e90ed91cf63ad873c8e631d6c398471f8eb61c7a381c75b0e051e363d4878c8e031ea438045bb8fba16ea3e4c7dd0fb51ebe3f887ee8e5b1fc439647678fe21eba3a7c74f0ecd1e9e3a787ca8f331d3c3cc47858e9e1e123b9c74f0ee51d7e3d387c88e2f1e9c38b470b8f4e1c2a361c7f90d851c3e3fc875e8d831fdc36046dd8fee1c3a314c7e70c511b6e3f0862880cf1b7403346d58db6019a369c6d500cd1b16369806680271b1400946c38d86004a3a6c74d0eb6202435252f18a3e0e140b5832b0c4e0cb42dc86230b6a1a943cec8010ff61e74289454b8a6a152a2a6c5350a99153e29a854ea5af013c96b529b80964a6a91fc605247d48863449220a5df03b405441c58d0e07125d7c53d175d1f3e03a87cea407013c901522d8c0e48b21f8c68707e1488e2fb9222a4031a2c90051f7845247da8f3c03923cd47ee11791faa3d300e48f452ed812202a2104c04d0411082e026820a841b01341064211809a08421fdc04f07f50ffe02783fe87f3013c1fc43f7809e0fda1fec04f07f9464e02791928d631a2435846b38d121aca356c6890d591ad634486b4841f013410741ef807607ba1a3c68b068d1a563438694815b00dc05641d98a86) (ReplayFast.packedGroup 6 0x8bc7e7807f000619ec44182cf1eee04ee080811c80070b9c0228f9f008e3f140928e0d1c16196c00184db09be3f2c15981d5057604ec1068211045e08b49808fcf1f7619ec44f88bb12be24fc335838106164a4c913413b808e3f1400180451f3e136c7e58fcd0aea0fd499e8fcf027608b47dd867b11c6146c4af413b808e3f140228f9f0aea3f3c001933d029e382c70682e70cb6136c7e583231f7604ec33d8fc1113e0ddc4af4003808a3e7c0238fc500060ba40a8815323c63eec7e585750cf63f3a001c2e7058e000c02882e9023613cc7bb87910dda045a174c2e905ce196c0228f9f008e3f147068e0b29b913ce028805502a613dc7e542ed808e3f1402880550986136c2798fca85d30ba40238fc50836105c04082e70cb612f424f84a302710ba604082e70cb6011c7e28e0d1c1604041748fbb05b6536a174c2e7008e3f1420d8083010201f432d880c85cf4a2c0238fc505ce136c7e594df05d23f0ca7086590aaa538c7e742e985d23ddc0238fc505ce136c7e584c3251601147cf82ed10ee23fc2a282f91f320b3ca2d8fba85db195448142e9a9be011c7e282e709b63f2c94580451f3e472417682e90cb23e647dd94e11f8624bc7e79239845e48e2497c67b0a8e24baa70c3b307ad537e0238fc505ce136c7e584c3008a3e7c1f6841d082e47547e78fc31f32151c47fc00500a20154479c4f107861d8e3b1879485cf01147cf80471f8a47ec7e794df1f960b9c040808311fe19ec1918fba85cf537c7e580471f8a01147cf91fb1f9e0b9c09c815129c10b9e945802929c619641eb8fc311fe23cc33d85471f760b9c7cc54e3808a3e7ca2d94e19f7619ec47f54df808e3f140a9841b0a0d21ee167854710f54a2e0228f9f008e3f147068e0b2516054c26d841b29bb04e4014946b0af20fea09dc14f035e04ec09a810b09bd20360228f9f008e3f147068e0b101a083401381d529b7137c09c480d9f9601147cf80471f8a012c7068e0b0aea15e47e7946b0cf604e440683ed01094a2e0a78fcb008a3e7c0238fc50096383470594dd0aea15e47e7946b027204d41f681af1f82536c9b18fbb074619ec7d7880d251553760228f9f008e3f147068e0b29ba00a4013810b041a137c04183faa9bb053c0228f9f008e3f147068e0b027204d426f81af03aa3f0410694db845608b47d783a31f75137e26f84e10c8d478e040807f23c55366116820ca9af04040a68138a9ab05340a88f77059e3eeaa69c1cd03d9534632992eaa99f0b04126833ea99b055408e457b8b024cb42bd54cb8ac608d42ad547b8c9651eaa64c0eb08a1531e0729322a98b012c02481b8a98703c496554c1893a144aa5fc66b0d3d51dea3b87eaa97b0d74a1454bb8a7e19dc9d953a386ba4e8a9d9c49f276552e628986cd100e488aa5bc1dd26dd1fbe29b87eea96b180c15654b38f92483aa58c5690cfa0f7427784e2a95f0fd49d894ab09da160494d822f004e0822a56c15102754a9695284d4a9570fd433b84e2a57719a495d54a98b2219f28f7c53f23dd529e0b5903aa363195c8d854a586ee1a7aa51c5850bd2483aa50c7ed0cf9527e34f85b50651527633f949b8f5e1f62a4cc2a104b9525e33b857aa41f17749075495a7be1a7a9b7d403056a4dbaa49c2b50db550262f583712811524618a836b2566523e95683a6a91b160c97e548b8d6e484a306c5eb0cbe1644306869ea68b1914a309345068949562429254a9130e2c0cf5325900a200c95587af0a9619fc0ed9324a90f18e41785479a8f22012a42c2eb0971520e1be9481a36e1a7a3ebc2bb23760bc40ab811e8f5b1eb43eb5401a802200aa3fc5910a961fb433f547d893e1422a3dc5910a911fb63d687eca8f31f243075477a32a1a72a3ac3d1097d4e76345939c8c1b48f430654738f7e1cf41855471892212640748478a8df14ac0e0412f804e008409793eaa8db0414a2f53cf87f60fdc8fa93cea8d704340858646a8d3023c07180a8a8cf0f84375c7730dd55196300828aa8c703940d481be88ab03e408b444f88aa170c2275461858209341a2545f82aa047aa2ec56703f9516e0a8822d064147b61eb83d30bc647b22a8c551088a0f52929c5c50baa114237fc15b01ca494a23bc7730dfd11c62388476a0db011c021906ca8b317f435a545786f60db41b98bd6a847508c382545581de125a9e1c07f27850036094800d03f5514e11b9191064551460ad81c6a89f10741fe544d836211d2964c6032591512e3158637097551260ae9441288f01f40e354458c0a0e5435954438b7a172c228544182ba1422a1fc5851af950f68e2943b8ea20ea2a1cc60b231d50de21485a6a86b057c191543381e20abca18c07f038d50be07592caa85b020c157542b875e183c3e48756a85319548d54441888211242eb5427895212bc323542580f6169aa11c6dd03f950862ac83d6821f043c32341d183a207c22abc235004e0414176855703e1507e1148208a83b15642d4541b8962047aa0cc4db0271505e03d85a4a82b040c08f54138aea169aa08c0910155503e17f81cb03fd503603c8508a817023c07180cca4cf46548e292668ea71d4c3a88745232a499aa04c61f0b761d2440292668c3f187c31294078d3e46bc19451bfa5ba4fac2718133237d501611981eea8070ad418782d2a4a700f492954018f5e))) (q (q (ReplayFast.packedGroup 6 0x523c8d655b1862a2ffaad7c37102d2470419655ad8852142aad5c231056156a611881ecaaff109cabf55a789ba04e2ad2c3d32ac60f5aad1c41101c21b12077c0ef015d56862128506ab3f17948d555478846551aacec4ad096a191aacdc08f2816181c065405380a613c2accc4c708b20f82acbc043028a1b5aacac08300fa0ac2974c21b0a8e072c0f0424b84960a1c97455938b8611d20f8c55903e1564622e8480ab1f089c0a586d6aa8b551408f558d81da4bb2ac5d1a5090156262e685d508f1561e07981c6ab0b4ccc2cf558381e64b2a8e5c2392395027604f809d0bad15c6079849888cb15c423283f8aaab03bcaaa5581857a00b2abfc2390b51507e01581eea6d70734a0f44e9a89612ec25c936b09d14a260a792888ec71d8c1e0534b8d164d2aa48c34d292155f615e82bf249955ee2a0853f0c8218d4271841907f1344e68989ef0a2a2752689c5190a3a344aabcc155037d503625c84b70cb647a2148c07d28190a2614885cd051109c62f782708f5317843d45577a4021954abac5c5235555ce400874526ed55c6a4487032adf20248e653ab8a4a45da9abd35708a14c162a0853d07ad46060729304a2ef4eaca448701100d407607592ec9ea73d4c0c1901c8fd3090c3f44fc99f92460422d9176aadb02a4227556b823e52ec08e44f5a4a21e5427a556988e21ffca9d91f52acf17fc23a551d87a654ec1da846e8e830c6c3a0812882230fdca8e83fa821f044408755658b3e46c62f191b090f701fc43d55638bc61572ab0c07f00f606faaafc45707ed557620d8084aab70234a8b554faa9e040c840851121f555660c89516aaaf106423383f68ee71dcc0335555888e02aaaa9c189037d55460bf8f28aa9f3fccaa781831e51553e010953caa9b11dc1f2554b858e045aaa4c15d2a19551e2ac85a4aa8b008405447638ec613c2aa1c42307ad550620e83faaa7f10a4283553d81d602a2a9dc3b3082e0f4aa9cc6752a0d54de11d80848e831d0437e55358b8611e2a99c08901ae02e2a98c109027154be11a91deaa5b12043c0877d0ec21b8c1e0800b017154ae30186b2aa5310942958508aa4f005c00e80848037005400d8084aa4b041408f552380f201f4284849f0a1554869f992caaa3f0ed41ea532b808e0ec4995551d8bfe15f28f3c2e323cd024e04980950bad546e2ac83d4a843108ca10551984d602daa69c22929a5545e22d80b8aa2b062c13380b6aa27062c9fd541b8206506aa88c6530d29543e24f84ecaa1b00dc0758084aa1710942948498aa13100c1d883e107821c3c3b555078c061ad2a23c471086611bca218607288d46b61a5836d2359499e1b8824124cd46663358377061e4662235c46b08da175aa82c4cb0255504e12a80a684c301fc040941284b7096c2d78260aa0710742ba92d6a83b108ca0e53c58066051402184152789540601280cea9ff08540e581e2a9fb01e403e8506a39703d48e554fb806a103492854e5811a02da441d4e51105352e2c48d4aa9f3050407c8128a9ef161467354eba9d63ad42058ec2a9eb038ca23c08f019550fe04094469aeb14f429f8d81287e35d2a79c14d0202047aa78c0f102aa071aa77c15501d6071a9f1c53f0a7a08ec9f185a4a7ef0c749fb8322a9db00d40198e52a9d7104c2078eaea9d34f7c91354e7806200d470854e5803601a4055490385ca240aa71c237064547268e4811ea9bf023c06754dda936183a6bec6fb025535c629e853f1ae235f42c88d7a8c1b176c30654db88b2131c67b54d58a5e1a42a2dc14f284f06bc0df54199c5a144470e533b82aa47ca6a7cd4f0b0a355a95bc14509924a4e095928ba54213c2173c4c705cd48e606b92508277053409d4b5f862a2d7a481c53d0a86240a8f1d23923c6363291cc5870b12363a8f1c5911b29472601080aa9f9f008408e4fcb8c6a19042734fc3818211d27ccc53d0a7e167a12bc53d0a820f5ca6882569eef19bc1b9874303f24ada706c41f07a9227e01c889e82af055c8f9495f883e03bc2238498927f20043a2832a91c70dc4471492f9c9e151c7424903846607c247fcebd1d8a132c71648e386ee2f2a44fc1031107024492245a38a7a14fc040807f0b4521ee03d81c68f5319448d546d986d64acc2aad2ad075513ce2f5865f0d3d0bb620e92388007010c0018f8485d31b6427842e7882211641f0933b090101562de85c5051d014e3b787948007382c70680451f3e011c7e282e90af20b9ca35800306163f2a001c5550a8a000c0228f9f28b63eec7058e0d008e3f14174857905ce51ac2ba8fcf0aca0154029867b0b321ea43ca82ed09e604e22aac003008a3e7ca2d8fbb1c1638340238fc505d215e4173946b0aea3f3c17c8f990aaa3f2c33d888329aa0b3c08e8f76901b07541624555808a3e7c7058e0d008e3f14174857905ce51ac18542e7808e3f140228f9f05d215d47e7857900060b9c7068e0b0c66195ca2d82f91f763e642aa8fcb284e12cc7e1887b1eed0ba60228f9f008e3f147068e0b05d2083401381d5101a137c8f18138901b011c7e280451f3e0ba4106802706163f2c8ea8f9900060b9c32b945b1f7615547e7841d0b49155632b892f0cf63f0c44184b5059e3dda185c15328310ba60228f9f23aa3e640238fc5010601fc1748fcb09b60fec014813885d301147cf822d1f76) (ReplayFast.packedGroup 6 0x1f428556af9562161c55c56a5862e5a923d9d5ad08521ecaa49c66529255ab614d91b287b710841ed56ab8cea5a7a33ec5e90b12198433e56a98bc2158aad9c3172b655a9e01e803b0ac55a961aa8622ad470e44aed56a18cea138a5afc31716bd5a7e30283950d694e5e332939697af0c545eb569d8a6e17cc21685baa6cf0dcc9b3569b809e4b7426f81128c4b105427a432f8c4a0cba8b0c60b22c15a661a3834305760d9ab1cc4852c715a5e124838f06855a5615d95eead2717ec2dd569185420eaab47c04d009e160238ac1fb0e2a1beab25c5e92c955a36041820aad1725d414b8988ad132b4c14b8a3aad0f0dcc3edc1f90fb55a160b0823d068d15ae2f485890cc215aab41c5890cc219fa2afc5e30abd5a061b49458acff05a41a7967ea5730414090402b805200ac95c567facf23102b3ec1692cf70db4121832c8a93177c2a4534fa5664d3c9fb567986d64dda3d1c5f30f4559de01583c72bed19f633e920eaceb16e4196471f8b221c7ab39c1ab037d51fe0878176a56b02043d9c07f0b511c7e2ee854b0f661d9c38f87d904ba16d430746238bba07742c8947f0a96188c95a5671869a4d4c1508554ab9f0d2cae7566b8bde482c3e487db2cd6483ab37c5e90b12526a392c26d0e4a15aaa6ec5db0b225374ae4566da4161f24136860f2cd707dc9bf548f84860a6ca478328acd31c2c009566786d60db457556658bfa19cc2be56638c065922b2ec1632cb9498ea479262ac9310ccb245661885a49e2b2fc2a1292159761a7836f062a596ea1e9376acb356dc3f6947aacaf1214b2ac43308a1189631285baaca714d4a5b53a98cca4ea2b28d3f323c1593e22e9104887b03b405542a7846e0a9a1dac3b508793dde2c48f76ac9b10b4289532983f24ca2b25c5890c1d5816b028bbf061e30f2b02c3152c0959262428474ac8f0d644bc53f180f64fc22adc6590ab5591631c86b49b5b370c6d685871b71590e2c88dbcac83110c22585d6a7830e449e0563fa7865882a3fc5db28fd58f604980aaac771b8cad147ad8bb61644a3d87ad0c1d58e62198bb2ac6f16f42e5844ca4ab179492a5635884616a2abad575068958ce1ac8357148158c6848817d200146ce2f7860e8ab7178c2ad91b30ab909be012826eac5f0e3caed562d88221e160338785090158ae2ae8561082e0ecc2f183d2ac5301f404081beac27160c0ed855c824741fc0bf817d1e4e048c7f84b5196a2584c562561dac3a2f041878c3eac4f2d5c1b98c4087e7013c1f9802cabf347dc1458293046257e2a51c5db0b0a528c3d693acac4b1ed43ea51119f5a117c8885623a322588607881bea26b08e41584b5185420a5c5a85053a27e414c2679134ac3f16246d4409f813e0244228561d862e0c545b4561b883a582ab0cc0f50561585e2ce82310ab9585669885151b11584e14d8a2eac230b04ae38346ac1f0134940560d8b4e1572b05d4cb0b4e156ab04d5f70106108c0f6855ca65319842f485890ad64ca433f425f8bba097ab03c44f08a200f4299549ba41e526c9fb55a580525692b02c31716cd580e5d791a78aba469c2b156018b12527233ed49b0cf957fe19182f4abfb01fc116811f05e957ee14995f981ce0ac28d9c1e9236557de2b194cb03d957d63dd856cabe7197c3348d3a9767181c5d955f186ee52faaf7c249071e0d1aaf6c37d0a3e1a82af5c37d0a3e1a8aaf4c0910159579e90787a30fa9579615d95e5020646eca0282f2abcb0aec3eb81ef00fe08cc08f82f2abc7090c15c81f92bc30c1413695dfa4161ce2a43c62b290d57762c1860eabb7092490055d9853651e2060c0c108e104de0808136abaf19ac8ca91c50d3e16d493155b78b224fde33295b685df00ec03a803900e60c8c177448fa7ee0bc2246c48f09195756a3c865f074a574e2c8940109e551e62f585db09e61644a3c55d18bd60d541509198a5a70d5414b823f25a5573e187836b2241573618783732241572e28f816b0d461a842da85b30c4249e292dc29b24b5572632785912b7d571e011802702e157162fc829b236e1a8aa4ed49d0c1d4f7e9ef84f2ab87147c4ee55c18b0a1d0a6a5c5911a9556fe18886650cfd56be1a795aea7271a2c9c944e9893e13a23b1c40d0ec54cae201932a8e83050c3a052df8d164b7a971c04f25c5470633591c0ab231044ac8558f882a563a933c34d24cd556606d9558aa2b0234a8a55718a4a55c2a44c525291104be039812ea86f04049c5461f847650da2d8c5b10c3d1d3628f874c8fef17bc3fb54bf8bd652faaccc4072b314a260259288aab7036caad541381ba504aa8bc0db2a2d54160a29504aa4314b4a904883806e220a37fc23b0dfd517610d945ca637198498d55a782a6569aaa3c2352a8d07c611a81f08aa3109c2a84465883a1192abbc35d2aed54a60ae9528a8370564a0d541d846a5072a8dc4232a354e7e33a939e83bf08540ef547b8bb651ea3f7c5f30fdd56f611881eea71b149c9c647e782821f9a091c15502451f2e01c87ca8f8b08dc3e2559b81c6566aaddc1552829000e0208002a9c3105ca7054df81c6537aa2cc67328b156e62f281c4a66b105c99a5203882e480a8fbc03b23ed486630380c9052547061c091c12431468629b91a1244d56ce1a5829b2b65560615f9580ab6f0c5433f55b59a86177454855b386da)) (q (ReplayFast.packedGroup 6 0x31d618b83a696df2dbc64b448d8cae0f4422794cb0919312e05a829b1f9a475c88e4bcf884e54da5b7d4d118952bee6498b6f18ea2bec64c85eb257620143e4965918952bee64b8c7f19261adca22925d15f62f3c64a8c8914ca17bc2c8864b293559666499659241e2992bafc3170c9a19fab2ccc9518ce324c2c185912cb157161bd95c4acb34bf46444b6facb22dbabaec65f0d39596664b8c7f18ce2f3c27c849f0ca612dc64983bf192a192cb2c575b85360eaabacc15d010a106c2128470aeaf0a6c11f825ea2b70ddc8ad54a58cd65292ba9c4e5035a11c25b7cc951912325c3d4834916de32646499753101246d45e78377062a0e9c1508a64aea72dbc64c865f2ea61a7c1bb8bceaeab1adc97554dd869256e25b7cc9318fe312cb558afb05362f3cba98c970d6e32543f2925d16de53746445753992617ac2f78c992d562beaba8c77708c5003637c87130019584e04480b6a807193439687af2806584cadf574f86ea0ea2ba6c37513355d2e0aa91e8ae93136423854b786aa52da9a8c24926a152168d883d129095d1e2c19236ae8b06c414657438992132c28985b30ad150f61a7831506d650f4b905725a52600041745723897212841ea55cb870a572aa11c21528455bf629e96fcade3190cb7856778bc659dab08c24d2c2157661bd95d8ab23036cac85559811a5562a8ac0d92a2904be035812eadeb199cb7a570f8cea1ac29d6c5df27595c3629694c28dff012437f51dfa3be02140248470a64b192c99256c580f6126298dc07b0b511fb62ef8587275a1fb498d530f893e13e4987543b8b0e36ba947d2bd251e5c1a9a7c2b92e1e4af2938c5bd2441471e21085069a4711ec22843978d5a0e5c3584d1f83a6084247cc5e12d4d23de06491c68653090c19445b18cee5c92182c3810cca5d0c34f85e72d8a489c93884f3060a347c2d88d552b8623e459288f70a2e032469c867707ea4ec42c0847108f2109c1178207091610ec0428501237d16c668f83052e465d0c93883810cca1a7c2f396c509e6348c15c81c50b8a0c5428b851f0b6216dc5968aa113d24acca4880c90e8e0a54b86828c8b635d0c93897231a461ea41c084f3244e199415c8ab91b4a0d3432585b09a3f0e04ba184f31a86348cb91869b2e890c16b918d230f520e0433297430d3e17dc93884f31a3e145c325943b069a4d3c2c18304ae8b194cb6f5723ae860e0427997452e46357aba2d743070213cc6ce45b18a1a16c2b90c34f2e415d0e40491b507020c541a783a8ae830ecc1ea53a78e8a1b1c9d35293828a4a4ab34c47f08c11ca6019966929fd0f3e32b84bf09760f3c394411b8cb612dc25d83cb02355cbe25d84bf0a060f529d3d3a70a2507c60e681f0ae470e043329271244e5cbcb91573f8b96114aadfc64d2b7d5cf612085dd0b755cee0fb971d15415ce6a3d94a9077e13bc25b54a98c9652a2b9bc421097d046e08d8084ae6b0efc25f573389f214c2b98c315225d572e97891af2b955cbe28b8d83093e13e4a558db8860f0c54183572da4da20243a586cd093a145c35285b30a255cae27397298cee480ab93c49f09f21394273862b0cee480c25e55d78b121fbaa1dc4f30d3e17dc54454238396508c0f145b7893e16da8e0c49f09f25c62691c34907020c54aeb943a8b6f13e4a554305862a0e0415c86650b6e1cdc18281f7280e597c12091c10be217dc6918d0d2e3a2c62b92c3f509d95c8e279869f0bee34b2b90c16926ed5c6e2fc971aae3f0d4456b571d8cee18042be571b8bee2c72b86c1f72e191fa62fc87e8878f178c29983c700595c6633b84e6878f0f1c22653b786224eda368c6d104bd1fde2c481f90fed525e3009496ae2f16f4a218453083e125ab8ac2bb05ee040c3eb571387de0ef2b62c3892d895c4612091c0ae1f07e43a3970d8e6e0c12afad46b02791e2eafa878a8fa716243e9928f0e855c2e8ea828aa9431644a50947aa7470d7490085c527455c26117820eae0f07e42b557058b1215a291ac65f24695c0e24a92baa73b19541ae939cae0317ac95d56ff813a05da197c3530482177419756fd8a7e167c7655407870617e412194068593152c164867eadf7177453a56f98192181c5d985d5051d5bde0588292ad2710b4b4956f58be215b26c6c5911b195bce35f86aeac1b176c2dd560983da5824b0656f18c5e14f48fb82f0addf45548ac867b224d5bb633a8646add7499c38c56e9a37202e2a4fc3170cbe527ab73c6bf0d614e2611f8297271104de0a68136adcb0fd433b85ff0af55b8e1bd96c4adc30d645575645ac8a0d1a9c9c67727251c8e29b85f503f21c8ab6fc6bd0d295b761b98bdcadb7195434a56d981920a22b6bd6bd15560a5c59a56d5869e3212b69c34f16d95b468d79678acb70d3c1b581632cb55b162fc869ea7b70c5c9ed549f86aa466a3f2c5e52d8918a631982b323560d2419445b78e8e16da2d8c5b10c521f9493685b79006527a2d8c5b70b615b3e1ac919aad9b0dec57b56cb8112035c05356c98842142ab63c4e709ca12941fc4b3b86da2cea3d1c537085a1e8a908c6890c0a4842a16c07d28595b1632a8690ad87455c7de819920c55b0633a82acad7f0dbc19656bd85420a6c51156bba7ca071ab5cc3952a0d5a8e1ae96a2a8ff0274a3f56b7a7ca5142b5ac31517955ace96596b182ba) (ReplayFast.packedGroup 6 0x1c0c2d9956e8b6b1ee4504849d072e0e2c28f80b11b8a144c36688070b6937166e28b4d0c0e1ee450481270f9e12741cb866b0a3e10ac2d991cd19d6200c2428789254937161cb87b9141215b42fc9570872f0e5c6e28c370f7228246c0812723ca2ee418e830f0f7228246c0851927aa41528f2c64924361f3a2b6c7b923c90e5e6e287cf0cea0e5c695922523b90e5e2b68397193637146ae87b914121f3c9cf8b4d016a147421683790cea2d94092877b82ca19522b6c7b914121f3c1cb8c9b1b8a4e7c5a683790cea126c31086271aba13e45b281250ada34ac28e877a8adb5a841ee94ab1b6e30dc0fc85f528e615b23bdc49b0f9e37146ae84f92d420f7433a8b65024a1ee4504839719364e7c5a68379016a4e643bd870302ca06921cbcdc51b861ee43e783270d6e0e5c31592eb19d534662fa8d188f731ee43e7512b8cd25cb23dcc7b9193605a4895837124b21d2c93686cd1012307c6c08ceb244e16d46db851b272234aa92cc37126a62b02895d12b1b89486e67597551b8544ae6758dc30d6e53446ae4dab83ba36aa3dcc7b9225637149129444a257370c3dc838f22560d74aed512b986e0ddc5dc831d061e33acb1c8d2b0a3644aa3dcd2591b862d3461b83890bf211a4402920b24ea360490d851b1a5633ac9c88db703f21ee293ac51724372d342fc8ac105520a5c90d834906ba46645dc52599b8a0e4ca2c92590cea49d46c047278b6e3572195c2b907020d3c19545b58e4e30da198c517093a5cb49d38331100216d43525275986e36dc32e8b4d0bea0dcc0fc92650f7e15b456082a9052e441486384cf098e08448239103004e569a932c3730d9e1ee63dc8ac0a4b3371435892258d6e370a8f2c165141144c624e964ca12310641fd4da18cda48926cdc66f269d203629f867707ea17fc2d886470b0251ac4064c838876031c23c4c1f86e2145c334849d069e05a4289972d2ce92ab629a960c8f9f2ab43e78c831b36307c36cc2a1069a1b626cfc5dd2bcd365e29f853d0b49364647b9659243135ae1c094be9a8b1b3440387a524da0dc49324d1986fe4af40fc913104d92cde11a81ee923f0b0412683468f9f1f3c0e18b37071e247caf782bb063a307c5d4830f2122190c31c86330d1605fc0be8f370fe2400259bcaad166e0a5c6a28d6b1a3236842fc8c1f1b3e0d746c84d199ad634645d4831d183e070c1c98aad166e0a5c3e7830f0552439a6b5cb371a8a2ab414b81c3123e1f3c60f8d6b07260d0487a82bb27864964ae68ba89ad7307c6a28aad052e36842fc8d6b1b2346645d44d6b923e0aec1a08da10386351455682970f9e46dcbb04d4586b22ab268cc35d1b3d335e32482f705e608cc9b1491f923e368466b83930385335e60f8d9f0f9e2ab4abb8d9b17520c74150830f21ce56348c88f3723d2060c8004723847e0a5c39149f5879212fa48fc69b1b3e351466b891d8d7a53423e7cc1f06ee3684bb28b370f9e2ea4b518d9e8f9f247c60f837513ea24741bb8da12eca2cdcb55976b04920da455682c7061e0c741b39275278205b40b7924528b251146cb868f1b364844a518d911a32486491687cf056203d48f280c09a33365c6b58d19232614541ef9136a44b17cc9125275923e24741bb8da12eca2cdcbb586390c86487c347921124ea335abb5d765166e307c1bb87fd1b415d961b98c1ea5ef1a3c97b860ea19f0e1c8675761871e5daaaffc5f906f61a92afed6f50eea118a7e1c649007600e417a4d51890e3f0a64cc64900ea00ec01c80732bfd325e0f4857da3ee1604bb0857c992b0a844b24a9b845257f23d1cd2d0ad6349a32dc6bf267919663d187d48cab325c28946498caa196c603865b0caa2a6c59497651aa2196432486651abe326418a85db053617bca4e4a9b8caa196c3158a9b192a5a7cbb28c0718da5dfeb2e89e0aefb189c2894c978f4a1c0c0d24c958cb619546af97651aa2195432d86490bb6164464a96ad192e1f6264aca9b0caa196c594839119292a6e32d8a9b0caa359abbdc59f22b15dce29a977284a3152c128860ea9631984a5850bd862a42f28c0c1a923014f7e32f93dea42b48545d9576f870626329efd3df295153a61bb94e927ed2a6e54d86550cb6351a54dd76f2eca2a6c6a886550cb6146c28f8d0313c258e459495d91abd5de6295852d230d5dde64e830518715dd61828be6aee7177c8e15771963a2cc49c88b4aa9670c146034a9baeca196432a865b1536357c64c92350bd652cc402576f8caa196c660576d86ee1c9abb5cb3708d2307a574cae907022bfa932c6a30d4216d49325769852a0a3ab49c2432d251e2e3c584d4aecf161450257658caa196c6b1576382c2144abb0c41d046a16a2a57c5ff295d5cc62e686b4acb30f740fb96f4aa6f0ddcb98549b8bee146c34e4d518caa196432d8d50a8030e4c35851d787162f4a6d8c65f280248d26a7cd4d1aba161c6aa4d4b9a96353a64ccd5f1ac616446a84c958caa196c64a8d5e992f1ebc9fb8c06992b195432d8d630cb235442c885db0c56541c68185ed0c92516435a8d590c0a1984594829b293a0c546034c678b1216146d849b5936a319a649c60308dd31fe20d83fa96df0c5c57d49b5936a31fa57dc37d257e4efa532c0f1056126d65b78afb136a324c64b86b71932325432f8a65191317ac15083592905)))) (q (q (q (ReplayFast.packedGroup 6 0x36ec72b81dd16d20d741cd81ab1c9214447644dbb8a7a150c93081f306ba03141cc490383423a2c321862f1d4258cc1d2890305e107be0f78db38a7a14fc2cf93549a5314fc2a18b4584560832547ca8f009a171c2e8838f25022a3a0f7c1ef0d712b66a34938a951f190c54748899f862222562c0e52af103162e885c725aa1904321853f0a8615048ea82eb051a0a2c1cd80c5036e06d49f34abf8072150c2a08097020600b2308c33706c5095e517853d168a06842a181f3128e2b620f7cac503de2afc1ae82570b8e173c29e853f0b3e36ec18a8eab16aa36cc6518ac91b7e06942ef92b30cde17a415087491cee1eec3e4827f0ad2184470483dd08b611ec2398d30958b06847cc8dbb1d152afe5628d290a7a2adc29f8abf0342150c0f98e4f249616142cf8e8a9a532b1429e81a10a8607cc727924b054239a45db81a11a523a2a5dbcec322692b161878ac490e314fc2a1822f041907be0d081ef1cfe3a3c438862f0342171c2e8864307360e64b0e82f12de24984ba2487183de068473f88712c392b1618a8bc090e3190c2e883451cfe2b1429f862f1f860bc417993c123aa21c2562c04b009a2b120f7d6330c5e068432182f10a7a150c5db806d03dd2ede32185d104ae2edc1a2853f0c5e068417891d50b8e0d3c5819261051a0a2c0d8839a976f0d3c0d086431f8617445db8b03067e4f041cf4bb78342190c7e1862f05e6040c92280970a7e0bc48ea85c70ba249841464871a86e2b1212bc53f0a86098c10888710732398c0d08e83062a095a4a3c30f03ba393a438c87104c60aa2438c2630a7e396c43881f9128e2edc9e0839f1cde531c1338dfa976f14fc0fc81a10ba2190c1a28e5d1cd20c3c5db835d1b81397629f81f9052e2afa72dc53f0a86098c1088e5b0a7e150c13182110342397418a82971591388e44f806925d92b1671182ff1cc1240e9308e768cfb19bc2fa837f2bc5095e6df8c3f03f22d520d0d3e326aa1ae412b89030342356c9f185c70ba214f418e93f928a636ec72b8e7716a20a34a348de304aa2adc562867d15394fe629e85bf0a8218bc90992eb07b1095e9fa81a127f21af412b53f9a7c61aec9aacecb1b7734a429e853f034a50ec6dd4ebfa6aa10542098ebea6ab4fe4763526982b6041a481c90304660684320862f286a0c8c040922589764c1272cc40f082a3ac26d7ce5329fe39926adc53f0a865362547d3c12bdd25266378c09287a3592438c8a5129207e443841a18a8614f4a0281a11a5206846d78e590a7e356c2f4853d1aa6176c1868a8f285539661ac8a9c9b5f16fc3178daf23561ae472c4daf8c8218bc25f82e30639068629e8daf0a7e36ec0d085870349068661d85bf0c5e0c740d09225287a4d5464f4e59a7c614f47658eb71cb2151c9348daea78305b40b79244a49736bc9258bbca74b03cca2851cd847647326cbc2391b2d4e7e29e853f0476108c2d2538d834e06fa9c5ce691c9e09546ea534f8ed20f82743ce5d0ace3a1a987c44707a94c3629f854109b60fea93fc4b1254949d60a781be8cfb16fc0e285cf0c8214f42a0862f05c612ecb9784ef0a521144a34867c9d8714f429f807d282d34a629f927e951f0a8454e467d8b8e173c23a853f24ea3b0c7648e0908ba34a45478d310c9619f2957c22b05614a962109304a4ff49a493ac5910b0a36fa934c53d0a7e587c6d94d059a7e145468252658c6a190429684e2a4c314f42a195bca4b303940df524b83ba2b12924c52d259548a62e786410a7a16fc2a0862f083e108422884bb07b1489635c96fca437115c06851e5ad62109424b51cd884e365a861c49f24950a9e07882a6a183109493f5091a186447412a8f629b8b498492496f49b872e6c6ad8a9d1ac2528c6a94db7a22e430412a8f5c917f0d9c1a048af8b7a564a456c4232a3922ae24f86ca914f22fc457806b009e012403788ab0a0e194c45688a708e214a43488dab8b7a54d2456c8bf00d601bc4558507115a01a4027804908ae36aca6884930a2a34aa6d5c52d115d22ae45784f91155360624284709abb3f1c22f91749a57461c8be845b1f9933ae301843308f1326e7ae90a702f2409a61bc5f72eb92ee62fe86732d1d2d365d9909111ed2b0601d952e9413145c6b447bf847e49a23dcc66b06ee4aba39ec04b009e13b2393c377244d1b3e98680b88cab0f64a7084852cae51a4238461b898e132c83b45b585fe07fa2d9c04f2ab9080e2fd82b906d619c40fc8da10f6e1efc3a286cf0e7a4af410192288adb10cc1e29712872f18cc19f432ba4be577c13a42d583ee5bda0d2cc3703431ee450483970a3e0684695938d085a200436381a51b0212740b28512834b06945dc82b51aba370c3e78ac10ca6127c27c84bb022a0e5c3dc8a09034234ac9c688010d8e200c396842d0a3e05941ad85130c3633ac16a930f1b5506966ae8dc30ca6127c3e784f9097612dc0d28c9b0d1606843dc82bb023252ec9c5920309c906961cb87b914120684695938d10021d140b5832a834306946c087cf03421c9c6db41a1872e17c43dc8a09072e0e2c2b685b30c0e147c8e688070e021f3c3dc8a09072e147c0d080b12c9233aa2d9c1a51b020e5c33587cf0f72282428f8b4d0bf24e94404872724ca07e46db41a58f7228240b287b91412049c24e83970716147c2da81a50caa) (ReplayFast.packedGroup 6 0x2c42e385bf0a7e11d4228920302be32ac32086350a7e004490184e30165057e22e845f1d7102ce2a080110a7a0f642df8ca91966145ca4580c4802318d42e385cf0b7e004470881fb0166057c12b8e3d1d6656ec295852d09f2484c23a831b8d5a49f4062415f8b7e173c18d844d009200447088abf1c7a05fc0af431b816607ec2948eb6816707ec059862f0c8212dc2df85cf089a004470895bb28be38f401080ad063513d6181885087cf14f429f91e2863705fc6ed41fb83f638f412bc5111d6507ee2e786411d66004470886350b8e040c05381fb1bb6227c048804f258e1cf40bb8479055a34720fdc0111c22029c05181fb0b9e16fc2298dff1d66171c757847508ba32aa0fdc0f3002238440fd8159038d07ee0088e110c8218bc25b95ba83bf0554ac340a780922afa008c0110306376c07585cf0b7e02cc053401183be39c40088e8504ae060c6ed80eb03be39c40088e85028e14fc2a181c3031206ac0d781b11c7a389c6ff8eb301f607ec09586fb038e1ba403f820d2a2a399212bc3a31d4d077e0088e850a7e150c0ef8b451cc9057e9e48dda80230c6c00840b38a5e3ada008c0110b9e16fc053c44d02fa060c71e94111bb500460af8e71002202cc36f80eb01ca376c6ff82570112029a12bc53d0a860954a028e5282bf1f140c18dda81673abc07080db01be228c73840119ab61bdc0188e65008a13d4713814104ae164c36980110d8a3aba008c0111cca13d4713814104ae00c402286f70b261b4c06a80f902be098c06a86f70ed6109420c84271d623ab475a95050996159c0c480b307ce486c6ff40119cca13d4713814104ae00c402286f70b261b4c06a86c500223aba362c0e128a639c2008c6f709ea164c7138e650e221dac0af84250832109c7588ead1d6a132ca2e856700220f920afc4f51c4e1bdc07c86350c8618ec29f862f02be3ac47e592e31d5a54140c491e082bf13d471386f702be07ec759415f82be1f9c0c4946e8b27389c29f85410802164c8e68eb508123ab41fc83fb08ce130c7598dff03321f9a2c9c53d0a7e164a27ad3f109ea3a9c0a894268b274c74a7544f582a2399427a826529c639c227ac3690c6a171c2e8827f1ce20a2c18d8eaf09ea1ad4062837715cd13d629e853f0c16167c75a431b9d6e14bc9d2427f82a2538a12bc21b1f323ad20fdc4c30a7e150426484cf1d6231fc75641df83be03c40fd82ff1c4e053c12b81be83f709fc7cc8eb51d6e19ec0fd4257835e06b475382571bfd09fe13f8eb50a7a14fc61881ef185109fe07881df04c608e415741df9d6e077c0a581fbae1a3ac20efc1df03f609fc10c9261008a394ca7681cb262d07ee0fd82ff1c4e0404452427f843214f429f84011d6e09fc71382ff247609fc713806300be100475a94eb1cb2102407a85291d5a125c22b84671d6637fc0cc80bd001a1b9a0fdd26103f60bfc7138e111ca6072c0a394e7043201140ef831504fe1b1403386dd0f3207f45db8eb50ace3ab418d841b09ee3ac218dc53f0a820fec98684c309ea3ac213fc53d0a7e100413f923b1d6909fe2008e5908124c3475641fb9c22051ca73821903ee011472981cb059e07ec38886dd0e0e1cfc6d7831b03be3e6436285931d69077e10c80d51112394c0e5827f1ce2077c36e887103f6389c17d814f284e3a9a13fc0d9074603846ff8ea71d5e3adc0d8852f0385077e38281df0e7e2224729805b043209fc6ff80d71bb64bbc01088a506360b1c16794cd1c21229617f82fb1c4e3a9c0a781af026909fe024870503be1cfc4448e5300b608642e8864304fe3a9c17d83a106363a4c16382cf1c222afc1a3835e84ff09fc15441df83be22269308e7101b203746ff94691bb5077e0fb8315062e394c6d781df053e39c44528eaf01be376c44480db1bfd229629e853f2afe3ad42c38591185d228e6ff8ddb1113023c977487184320bfc0fd484786ee2b6a12bc53f0a86098c13582111cc907ce8db922683df161c2c281a4818b031435c8db283430dd41b589bc818b21c40f783690342190c29e853f114622940f98fc306ba26d46488a6d06ea0dcc4de8b0304ae211c93080c4908f174429f88471a522edc90c8e8b1d0e480c49748478b8e174456c828e84af228c45281f306ba21c418a8ca283e707cc43881ef06e6095a0f9c8a310e207bc0d0864303e622245bb8a8f2e9907ce2a1853d03e6228c48185d10c8607bc1b4834710e206841ba8b37128e212c4bd884727812cde29e8933151e2802481c871034214f4648894714d9229643881ef06d206842e886430a7a150c19f8c9114da0dcc58188a503e6251c5bb48a58b8e1744321862f2de20bc4930828a914707bc1b5887190e22edc481887124c2295c0f783690b8e174469488a315da0a4c452853d185a0684321862f1cae07745b482f528d22afc6f1817f1c91240e29f8c350a7a36ec61648718a7e30d429e8c2d03de06844388dbb1d160e8c73b487183de0da42e385d110e20a2c57688a3914622940f783690ba2190ca2b8379068e4f044d741ef83de31046e0890310e207bc29e8c2d0b8e17442a18a57166e2edc7278e6f1c9a07745b4835d07365d141cc4e4f83de295c1508c3a9b8307bc2df862f23563102481c53f03de30d429e8c2d120636ee2c38c3e920707bc451853d185a3aac6208a571206)) (q (ReplayFast.packedGroup 6 0x41cc44a8281050e175c8fa843f09861d8c835489588ce22540678577086e02642eb4903808a41040208f8304f623fe11593dc914b10642338492912b03a420c84672a020fe2444c02f008248e2428c19129c91cf603d807f1f9e02a238ac37d06de2c0a362d3d90c9254922efc07f010647cc08f86492b491746343868b06c512ae25584b30c8d168e277859388f614c21ecc5cf0b7e114a18dc4c901fe063c949428d82aa070212bd54d0fcd07ee0e5805f00ba1c5c385875f03fe53fc188859881771c5409440b388124942053c41109024a0c27840118022029c12b80b30bbe039431a86410a7e06fc0e381b1035a06a4297852d09ce1ffc2c98ebf0a7a02ec6ba8d710b12161c6b940bb9d8e3aac72483d91c6102ce00880b3014e095c05d828d03f6071c18d85c70c8214f4317852f0a5a380c70284bb1c0e5924a708e0124ca536a0fdc6410c5e02040ae9224817714fc93f8e0501761ffc70085a3098e381a05dc28d02aa49fc29f85d1240602ec39e852f1f9607ec42845d18c6a190427145a39c120a340aa85c70b9e14f429f87ff1c02071c2978e0308e6381c6ba8d7108b2161c68443d981fe0634949428d8a7a150403e888884af029c05980110a7a150421183d50b460a3412b88ff07b2055470281c7037e14bc0c481af0356380c05d8deb1bda10442c985a581fe4a4a1ecc4231b2e37d49cf8df7074637ea12bc0110166029c2d18257051b108c6cb8df5273e37dc2a0853d07aa171c2e886430a7e18bc93f852d1bd223fc2d29547045e37c417a828d059e0f6436281ab02fa37b2362cdf31bee37ec13282fb1599168e00885a3084614f42a083d50b9e16fc36245a381ca029c29785a3038d1b16a348450814f02cc05343e7847647f2053c011014e1b1429885df0a7a15041f3842307aa23fc0e3488991fe0f52053c011083e4c1432086c50c5e12ec39e8e0b014e37940bf8e4a8d8b00f431a85c70ba249fc18d88ff112a1cf429588a507b201240d681a911121ab436292cd248923fe2e785bf01e65322452cde903063732451c4672405225693f831b254a00f42e385cf0b7e14fc2a1854108a2225427c87ff08de382c024808f28162224016489581d605742a185411c160124047802d038222263208643035a06a408943e79d960f9c3e743d98bbe070218dc6410a7a150431783d906360f523e2c0eb2af1057e075815d037d02ee2e385cf0a7e1f12059c0b30022057c05d42e780d6071a05dc0b1007a14fc444920305ce01bc200841f084248a496d80f70202164c44a8e3f1c82391422d80ba912b05fc6e78ddf03164a4a173c5cf0a7a16fc2a083d508a203cc17386d78a564b2a362c6d70d890b9e982853f1112480c3208041016200f431784bb05ce01b410992db01ee040444a8e431ba238fc70e8407005e035c44fc14509960ba244ac17f1b9e37746ef818b0996101c94942e78c824c1431784bb0b7e173c29e854107aa114407985df0a7e2224901803d25120b9c0428fcb113e01340c0817f1bb2373c6ee8ddf1ba60b8c2658dd505fe225244fc0411c86374471f8e1d080e00bc06b8187028a132c71c82e305d638d4719821f05d1177e01e86410a7a1504040807f00d601e40ae93050bbe0f52444c5cf0b8e02c423c88518ba2173c050803d0c6a1904321863b0a7a16fc29f85430a8218bc02784170ffe4b6c1ea8451090a121c42881c1026646fc93f92e090a30574097415f816200442e385cf0a7e1cf40af87c588ea480a0afc0b302bd177e08d82e78c8218bc1e584bb02aa549c08e415f80221cf40af87c510a249fc28880bb8c8218d427185cf0b8e02c4239853d0b7e14fc7218e3f1c82131c06d8d091a16341c28782e72b22344467b800b0efa522c3718a83018a343405d85df047e17ac95491a090a300443e2873d02be03ac428815d111238fc72080db080a12043be86e3113e554ca8b489f810e02a2444c19302fa3854709888381b61014ac5955a90a318bc31a864109c612ec4288e1702fa390a428c5cf0b8e02c423985111c7e536c72047c59c8a1f140be8e188f8b391475e873d1d82101406d86350c82057c93f84e32b16036c9fd9513031204dca0c415f8e7a14fc22b920302bd1cfe320862f09751cf629e8541083e4c3a059c0b3203a00442e786410a7a16fc2a0862f24524c141ea84bb08a21b8629595828daf18d4320853f240613b468e46c59c32060c6f0415f82be3b0422d8ebc8b2723fc2c984c7099238a22c9cebb099e38aa27bc0eb03810c6e21084ba84af190429e85410c5e12ecaa140b3802202cc12b810324fe010405885c70b9e14f429f85411d8a3b0423a841101b6480c75e845b06360f5444184231bc23b24017818709023a743c091e72b1e3a2218dc5cf0b7e388c2284257a4fe010429e853f0a82107c1ea844704ae480c7628de11d7a00bc04480d7030e05542038e9d23d2479c1758e891caa052c10f86d700ce1b843cc94131cea077c29784f7176e35ba12bc53d0a82107c1ea80b1090a121c93f86350b8e173c320853f04ae11e2059c103002218d42e385cf0c8202cc44f8091009e4b1c39e955502ee11bc0af82ad11ae145c06240b3802249fc29e85bf0a8202cc20f83d503be595cabd86350b8e16fc317852f29aa0c6a12bc7ff09ce05340fdc1a7038102ce2e7801124fe) (ReplayFast.packedGroup 6 0x1c61218d18806f00dc0398071038d00e632793a0806f039c01b88c5006e039c17794d111e100de1778015006e2154a68885a806f00dc47e82ef29a2233a01bc01500e201d4157803705360a5c41c403785de039c01e807500ee16a4180894f006e161c99e8938806f00e401b82b68603164488f42ef81ce00f400a8071007200dc03a80770d6e21bc499895d129e0abc2d4829b0b220ade79881831ff500f6180855f0cbe1aec40491b506f610fc01e82b705de20e41a49256807b10fc2af803d060220e4a4f857910fd10fe2af803d01ce0c04aec843f088a20c4a4f857910f110fe180855f2bb20dec32f86bb101246d401e80e72b6621e4177843f10611aeeb7183008abf0c042af84691139157e01e80e7125a0c04402871d0abe22e442092d3110215e61ae82ee8abf06941808809236a20043a2837b235a22041778841087f0d24b4843258bb60dec2fc925b247a489a15bc65f060222cc43f8351056d00f64a58301053600f2191c179211900f64aa88450cbe252c18085f92bb2527cb718931110e201432487c9007600f4b5385610bb2577215bc2b7280d0c061808323002a21b443085eb103e10fc1ae8324887f0054180881f10c217ac1918649007200ec8dd8325909e5c4442943238c92005401c803b069246ec4278853060a21a2180c01510c20054426801510da207c00a80e710be193cb528868850f00ec01e855e850b0ad43fd417586ee0a840ba95f084f717ac307424b8bd6483a00ac24b11fa09ec14282871046039c418801504f620e200ac3170c9a005432f92c12ba50a1e142827b002a0bbc1ae8323104d09ee13d82858496240213dc27b050e01d40398285058e0c940ee8039006e00ec18b8fe703063c6a143c24b11f90a1612588fd050a0bbc1804285850a0a1c180c0150c96197c439857906ee574c43f42878c96005432f835d11160c541bb95d311650a161258015060a224a13dc0e7049623c213ac1692135092e1438015007200dc01d803d00ea01dc12588cf236209d4496424b850e0054142824b118a039c468424b8d3601cc0388039006e00ec01e807500ee46c425c844f049611ec242890704f65de2142c287002a00e401b803b007a01d403b8545050a09d625c844f049614a424285a904ea45bc8c742758d3609d2142c64b0a6a005432f843f09de13e414287eb29522322142c8c1002a46543c38285093a490c35086db06022232143c28711850b4e15a82d28a130aec64c443f807200f425c4323860a2092190c377062a0e9a143c0150d36142435d8509007646c4039803d00ea0a1c3e7893111420c8c85e4287807601d403b91b10b5214244058649050e01cc03a83212285005600a843f11a614244b0480b80e600e401e8077101514260398039006e00f403b865329a212e425f844f093e14a4284480b897251f425f47fb8a6a4a420cfc375033d11ae1b282ee887f18140398039007a01dc25c843f0d5a11ac21f86050d5a00e401e852d097115e618a831710e511b632284be88d7142424f84bf0ca61afa21fc039007a0bb63158637097d005600a8904802f0324ac49218802b0bb421f8017002a05da21fc2ed087e22a44498073002e4c04a22813911d6204c09394a6888b22c407388bc887f23b435b890085db24143028391049201cc038807500ee51648e9828b00e201d415842879142221c1888954850b145c460427b926a148446c427584ea145c28a88e884eb245428d88d4849700e401e84f90971039e32888f8807f013402485d50b960a4a002c045008241b48208f83000a00fc0738f070496178c8fb82ed207a41d447f904b04aa20ec41982750a8e41bc222906a849701047c1906d049641bc07488a48497092c13d80e71e0e00fc00280411f060114820822f0aa640f4414825527ba412a13dc045208241b4176824ba0ea09d446540e7808251a47c1403f808a410401f91d5207a01047c1827b2096039c12a94691e0d039e01f80411f0601148208285000a16f483688371076039c42486b50cea210c8fd858920e9039e02280471b8902fe20b9740807f41b402290410aea41d40208f83050a5164833827b209600fc305906f20ee03a420c84670a5e125a01fc89906ee2542002c0411f060114820906d1c5e38b4002807d01d241bc01f8281050a0a1c05f80c320ce175ca8192d720ea516413a89a912a20e2c40c403f80823e0c00280e920de038c78380e7209601ec022904120da083c9b58575207a41d412a8275107500160208f83008a41048368e2f1c5a001401f846b03a6092c10442759206182c825424ba0da0114820824b0aea41d471780411f06001401f83f50af238b4235823d08da1fec233906f0456412c3058863121a2264338827512a206c4a834275808201141c485f904ea4824352424ba0da011482080051c5e01047c1803f1c5a347c235403f819e00940118099013647e4b4683f8800b01047c18045208241b47178e2d050209ec1428287049611ac82590670bae0334a819075000a41b41dc842b007e202c470843f112a464c1039459113200b44a88381116a24be0b682c32bdd22560208045008e0fb4b55893b12a217ccafe443f90160ee401f92d707ee15e41028207010a05749f5400580823e0c022904120da00140288e2f1c5a182c83790770832119c24984970a52))) (q (q (ReplayFast.packedGroup 6 0x191425b46eb88b6556437583e2944b1564a0f951a92e7111c07749619a8a307a4aed27b07510cc60b48330858b008c16241d583aa08324adc0291c1925562df869092a305a44db494f82d226f24a5c66b0cce19a46074947853201c247bc0c111ed25164a28ef502fa3c4a4a2c17f03063f7a4a1d4c50372039404242c580420b124a0d23303a65b9249ec04d045e021249dc5eb0bf228a249cc10f0c8e4ce40bb49378bde17b42f48b168917122c24480848f6300e43d891a8926b28c41c48a149267423485389318c1642b2496c0c900a9245e2e285bd2c1d241601a8033005e3c721c1c3831676321a1c1d6cd07060e04571401b8036549c0bb482f828e052c81447e3956a16562ca87e314c6241451c882f066e192448b490586ae16541b48905156e2ac45598317257e13ca417c82f1525249632482bb06ba55d2417ca4f156a1f8c5318595120a2adc55885eb105e25cc1c78a25053620cc51c82bb06ba0d142e281c490670d5c8cc482f83122ad44828925156d1f8e4828ab715660c1452745978ca612da2cacab115662ad44828ab7149e19ac1bb923110061ebc1828a63125a4fdc2ca8597272e0c5440491b50e6e200441788332aee28e418e82b527723a043f18145098a0ba415283ac925b193455a9577147124ae9d38734924b25cc28f8653149e2acc18a8afb0692245eacf8a76922b5b44af849118c920d74b6f490da4065a82484c22505d1241e32384b7077e0042482cab515262a9c53b86b729a1240eab98d6a92030dd415a849d024e1f8c39a93b891f70b0c0b683408a97192c3b387af0a9619fc0ed830d05e10c4618886650d011a5e34a86970c664f1a040c08126bd23d611a823b05e92376b9b84ba865f17c42f5938e81770ddc95f976c801b0a8414b8b0a80131e843d2926d065d001e10b800d0dce02dc0038009017502f622e80bc919b0e4c90e48c782d24d4a43ecc1108d626a212fc2410bd60a84b75825e907f1adca4585bd0d5920d68dc9532897b194c25e472f853246ca38dc11d004e07b2249c41f092515361b6948e85af0b5c4a988fb034a20fc15085e90ca600bc019835904b6233438d87192eaa1d9c8ca895b0a9a4aec4959307122115362ed854c8a9f06ec0de80848a9b00cc01a85850a990b5e47a894105ae56e446342d792820b5c43e835d136a20d40b488c7122e534435b8945126e0dc4b3842d792020d2401980310a9e0b5c18b893c8a9f1cbc955854f124a250492e88c7122e4bf435b930704e6160c4a2893d126e242446e83170a2a36c22a7c54f0bb624da2a7c033006a193c2a749018c9a24f200ac015218123fe00a8a8e91fb00549e045b3802a16ca246c015091923e600a97588237005408d43cf802a0f3a47bc01523bd0f1e00a83c691e300549c948ed802a4e72475c0152d350fce00a83f28ab700542ad48e9802a4a22470c0152af9236600a958091ab00548e548d3802a4d1a468c0152689233e00a91be919700549f548c9802a4b72462c01525bd230e00a92da9183005494647dd802a1f7245ec015249914ce00a853289d7005427548b9802a47aa016c0150059021600a8084916b43e487b845b1f4522ce7a68255217d22c6574838907062f4a454c6412e6a0042426d5bf109a1faa452c6892dd9228629a864f056a1f8a44ec6410c6e18f431895f491330054212926e8253050c09445df8bbe01fc041811f23e600a40f583d6912b0514265845b014d224e22e819909024694a99403d882200f240cc21d10311b160ac86c4866319a419843078cca0c1a394c0450e5122363248a9a90d3176c43448438d164d420d0c377034115b62198d5081d3192c42140cd81d20332252c4a50ad9222e06b9612910f19249ae48818c924d2a178c64905e10bde32482f685e7192417940058086001243fc1a9298d21e61a9969090e71924992486f8c925792394c1cb0e5121b62e597168c471934311471f8c961c7a434c5e924b5218e98291ec90c319dca57485f8bda59a242dc6492e29215632594a090a71934b52484f8bba5262426c64d2925212632693a8908b192caea48438cbe574a420c64b2b6d20ee01a932a8faf19243eb483986d65c8241bc015085208e49464831834e50da3b7c199028203e4267876f1af920a691a92c528f5209e1ae87a8904b121498184712b36510a411c36506ce0cec17ac64905e9207e00a8bce90330954a09800903c112ae0ac84ab0d89204e7a18f650cf63d823b7c6e90ede02e400583e090170ec43c3c40307851b5601780df0da9033623380cc8eeb12c40ac96c88db7051417446bb8d160aeca5d457980fa50922afc6630bda0f7c2c485690eea1182284c0c90c0e0e3c993446b802a181c33b83f50b0223dc6418207249a4b74099c13309d9111607995788773128c0b842ef8bba08fc14c825c850f0ad4188803880ef0094014817680eb0514095403d829213240cc84f125421f9a01dc3b92a8100de00a804b2545006617e94f8802b006400a803708d500662848015806e005400c8075007a00ec2c1894b11a20a1c498858500ee250a01dc44505de00dc01d88d1108a4ac449891b11201111600a803710d910fe7d6910704d6432a180c45f221900f601e803712c10bbe01b888684b343fc7998259216d0ade1b58d9a81cf16f4348407784125992039c3172285) (ReplayFast.packedGroup 6 0x5ee6ec817d126502864fa815d2c4202846f2933d086a05ea4fad5291bca511499e80a1086a390a467ccb31a5622cc2918d7d1b6e292a2cac60b209912a655d859485ef037406f911684a7037467340a1aa5205740508de5267a06fcb1085791c5902860508de5288a37b499e8df502f754a471640a19bca05ec05088cd288a4cf40ae9529035621fc35886b32a5618ac31c863705da376c17b88dd063a51040de807707aa12a49028daf04a62a4c51a8e3f059512a62de8e2d273615720bdcde5014254446f2933d2a5212a46f2933d1bb625146598c9b02f6116481142f785e64c8417b40a19bca028499e84a9aa5611b6a9481b11b1902866f284a905da1ac40d58de509520bb435685cb0b9a16f435881af288a2ac42369529267a376c4fa8649097e1a4405084a3119d27d617686b10d5a0e4c2de921306c512a6a948de5084212a425789f5176e511499e836525f2167c7214bb7a88a0aec5db8e43855238b24fad52902ba379499e8ddb06be0e4ca008e410d6618e4a98833d02da05bc2de86912302233e4fa8e35119d38b67168e109c830e4ca0086b30c724ed2467cd0720e23d748139175230e233c7e34e3f91662f3a71ec42d1a4d38e629594429c6b22cc6594e338a0e56847194dd3a0e2437c17f913c85970b2c6e94473817e547c2394e338842113a12cc259228527d621485a72b0a37d46d7806d045e07644fa4e3181be038406d8ed49c5f05bc160802c86570e1c1954e2d83063762715c4b1238d10d62148df50b4e08d4ab242cd889e179492e8451086a0f5a0e9c1d304110b2e1668ff105963f920bdc17b213a061c78b417b82f205ec7a6483ba286447c8c4917f22e241e40a180e1107538a683c904d0c1641c2713c60b22c9388e2de973e94670d3c1ab83591465387607980eb2885001e88b90df227a41c47e380d90286001a70ccf9b08b6432270bc30305fe44ba70ad06920860bec82c4e138432435a1d0c3a1221138467998f650c163d726eccffd205a182c8134afbad320d921dec1d907790ce64408dd8849b571c9638171117a2bea089c339049e09340894e0b86ce0d12704d4690c0611d4964843b0159381e21992969bff050c6ff4e05889e009421b93569c0710dc05041d5a3aa075417a4e01869e0d64535430186023ea26eec24f019d29de2df85cf08990ef62998a7707792afea6788fb157d043e344810f1bba51fa607cc6b172e573c60242d18cc619943308c0e859b374c16882cd215d37fe17f80069bf70564a0a4b1780862c5a6f9c0831be537de15e82f49beb10a42d38df380fe141a6f8c6b7198137b6a1693c30a0d37a61a88bd4895737a42554deb8d1214fc33991d91bd30b7c6ec4de58a5a51226f0c0910771377e08783372dfd37761c9817093eb13ac4fa4cdd8b22162466e4ddb88360ff26ecc15926211a16a2c86052e151a0e1878bf68c331a0c30c8684933b182c78a41a1834226741b889ae98630a8461849f58cae27d40164dd5aaa242026e9d0b121ca0b3c7f94dd1854228f418a8a30995742146558fa89b9f0a8414d8a149933326482443c987924c2a6e6c4a900560f526e2d0ef0a2241fa1dec02d09d60ef26e0c2890c2e2c24b5e843e9b77444488d4db382a654c2633cc672c86369a6d8c2312bf60aa26d7c429249d150e0188035005e3bba0e8c1ed03a2150a58bc047162d366e109820f042d365e0188033005e3b926c6c471083635ca57dc09708e927fe5af87ce93f72bec4ff858913f522a631788a89afb35f4894906505fe436a6becd7d20a20bec81f4d7d85fa0c0c8684afb8b225d9a236c63308d900ae2a0802a81c7038c0478afb2815325614d8c949aeb169c2cf82352d5135ce3018d7188ea11c421c83fa9adf117c8994247a8b2181412344edaa7219d4a2c920309d9150e2a186469ad7087c11390b49ab702fc1d993ce809b013411580849aa335448418197205d35460c8818b208d34a659d81eb017d347e76a8efd03163c2a30bc6170f9d346620583c290e3013404241cb839621c2683cd07231210248ba4d07882610148bf4ce781ae037c7d44cab83164122654c1e505e9044e27584bf022629da64cd0eb05fa4402641c4cf2a1131fe7eb85111ff1185e2c48d8c8c2b08c411b82f48b57185c2d5861498630a6c5154bcf85420a6c50e4bb78c9223d48ec85a696ef0a6c50d4b698b4e2ee40424b45880a45e259dc04f082e021259bc8a50b8e1ad255dc5910b0a2aea58bc0411f012beeb4f80ce913f010c44f415182a254c2410c2a105362082059c04701652ba613282691ed12b6e07281c695b306bca1b421795b22b6c112821721a52b6e56c90c5043643c256cc219044e088c8654abfa70200b255bc6510bc2586c98447db94f6339c5f287db16192ad62c4884c87930f24016400784ce001a3b7c45f0edd2ace781845b1d9d2ac60d893d2954f101422c876e95373c9c7f8817920fd233e22f88ce916734ac22e84591f89096610f8223216d094e12c825311652a4e88b913d074a4542191c3231e652a3e18a817494ef0f14016432b83f2148c1ef832a94c70f242b04a1f8542287a527c8ff1085207e298873982b603cc40f45b982064f32195c0b50bf6497c19587390b725d4200ac0490029233e06b876e83af127c46781d70c8d073e0e781ec8b4b10442d24a398c66)) (q (ReplayFast.packedGroup 6 0x3b4a549ca931db5337657481791937326c13282691f0d326e7c6826720f92ba65748fef04ce3dc2641d74919052d6e2f195f6966f0c5418b8b5a94c73724652943d188128961828c2092ab01240278470926722f423a48fd87265c3a47cc30f017523ae9388690800f530c00348dd871e0aa2461c0711a4d22c6329850a91534b3c13282691f3d1bae0cd819d1f09095e202825686471014375419186463ff20c6c8a9116206340c88f8491633e5c0cb903a91533f04834818b21410bb66a882ec90db0ec420183e48f6751a497681b88e5f06240e142178442089c10b82f9215d1c8e2198c928e2b0a6c03846db8bc65952003c007038518fe0b68e2e84f308ac13c40bd81b602f22e9c5dd0e5d170610a940e88ab050422a4571844635aa27bc15509ed158632b8a628a8308d451244fd8bde59b2257c0430db512ae32892f6892f1274ba14451828a5c9221ac02711d50de61b9872285db3e947bd818d1f1106ce713915e82670de438a4007ad6e50bc21a8cd9000e06cc37096b3026612c425984fb0d0e114425586771aea0bb2099c6bf096613ec24f868725961af403480e50cea37ac31f84ab1906150446183f9026511463178954886b1b840d98159089e1084258850a870717242e9847884b317042e98452836706ccb598007070613ec2b884fd038e01ec66c925d04b10e0e0d996b3093e001c45886e1259601ec12cd3af05d906ce00392cb0d7a06cca2c8579086906ce35e86752d3e06cc003836907261f3cb5e85611892371418a817d2ce229120d9c0072d6606cc454849f089e494ca2184af078a4b2c35e838300d25b044528e0304b10e0e02494430d7a1afc33a86b5072622943478451086e096646c835e836706cc12c8487259506ce212807781e6125a003c1a9285e1ecc00386870ca62cdca68925d0d2216fc03b81a70356543c02a86770b3e4b2c03d820f1b8101de24f84d9017e12ac25f4007800e336446e92ca800f1ecc27d8b37000e19d4b87933d066e06cca87807707f1001e003941b0dc2113c66c40078f6613ec24f8b37000e01ec0798e2d0b5222c466c400783122cdc3d981a7035613ec24b84fd093e3364436844f24a60a3c2578d1b1c5a24cc2ca893d009e136400388fd08ba0e0c7e047b3ad624bb4b5887b302ba142c037808311f11ece59b8d4724ba1ecc6fd91e51c5920d641a87e6976f442482682fd21e52cde0d5815d176e326cadd91e9093e0b7c35e8675166d326e5db81ab034e5acc24f84bf09da1af2641c47109ae173c2e38474976f1a3435f4abb8d164e5247ec68b067623f43234a9384ce3c8a4fdc093015127d68c39439223926762ea81d9117918fe31f864309550f6e92e8421059a0f6a4acd16322820e8c88e4933a056060c7b148dd9c3a15b2458c65728e90dfe45888dd19460dfc61f48dd91622d52467ca6d287a295a076ccdd01d922ceb0a851b0a2e343a13dd231247a09ea41dccdb0a2e331230fd15d22c244122b0cfd702fe3b9a236c29b0542288221ac52d2e1a1b84a17843508da3c3c0c18fda88db11b40c18fd70c163f82236c99d1e1510d621a817f02fa3bc221ac17d02fe3b9c3058ef684b303cca8541378bb617743f140eda9ee3382050c0ed01423794a958159267a54a423692591b1903b605080ed01e205640df8de501da511415440ed81420564076813729fa551209bc137014205640768e32826f03b4a7e80a102b24724050815901da3794ad095bb12b23302076c0ed026e1f14050413781da379499e8137086a4f5a09bd52901da02846f294d7288a537c258933d1bb64f5ca6892fd2c6e1acc1c981ab1266165409b825922ea41c48c38c8322d5096612c8511231d0966305818121fd04de1af82e305d6319c12c883a81db028425888dd0142187c25981591bca4cf4a9481bf0af2384409b95110d2216f4359935b01d904dea948de5267a02840ac861f037e15e4708807b01ca04dc25984b11bb622cc2b0871b1c6a0bac7e38187138e41740cc914e916706fc9f2933d0af23844072807b026e061c0bf893323d205cc91f820f11660cdc8ac96c313f522ce09b921d05d6233c4e3461f9bca22cc2de86b303560284258861f11bb54a4227461f9bca4cf4a94895905da187c46e4959a67a49742cf82ec91bb3794a2288b30b7a1acc55895290142535c0c4933d1bb6056417684290af224f471a8006916722cc05088dd0962388c6f2933d09661a446ed95290352165465948dd9bca1acc0d588b39bca4cf405084b1096622cca9482ec916710a4b05859e85db3844076c17f1265028645982ed014223740768153284d23766f282ed1166028435895a700424bba459d52913ea379499e843505da36cc0bd4855a11211747c442ed814203ac0ae82ed037d16564598d5d1a550bb66f280a101d605744fa9445267a0bb46f98df52a52141c15784212c6e1acc0d5817a85db028455d958d1bca2aec0d586b10c5618dc46e89f505da0f441df933d2a56376c21a95290cba0284a688a93288a06246ec8031162e341c5db8855042625640a0859520f12156a1a8854976f341c7e3917520e2461c88b80d90edd2566459878511b7036c0708fae90ab13bc1079549000e2564459885511b52aee6f289f5288a4cf4a948435055205ea003cdd3000d2a4ea2281b12a56537a4fad3d70141) (q (ReplayFast.packedGroup 6 0x1304b51854d152234d46a18cf91a8256d45c882a10cc617b4234483b8c9a59ba2a6c1cf0c2e0b4426096a3125e1814a2482ad299a512a260c6190f9e247430c87cf039e185c16883932aee5b5c1548b5f063a399c87384c12b720d242a68373166a2cac5998ad1093a2ad230cc1cf05a20e4ca2c454d983a2fbc5718a4d085a17748e18757075d1306b6e8b0885a31f3c1688d6918e22a1460542d18f9e153416896b5190226d42f4858914c2177415083592855125e9c3836b8c3a4ca2168c6170f9e1534a248a9f0a6e0b4460e8d43057220e424e874710924e1466a8ba70c9656e4a428d8e85a3153426087cf153e14dc16885e90b1218640b4883b05720dac18a88390e921d1c3a587bb0e6e1ebc36684969077073cb5c86370c5651245ff8a4d0482367c5ee842b26c22d3230cc5890bd20d3c41d81690e921d1c3a587bb0f921cdc3d786cd241e293415c836b062a125e18384970c312a7e6ca8c1b2cbe2aa2260c4c11ad231c460587cf150b597c54f44c18a9a130464089b518b217a43e785892bae48ac3ec920f14c113062a6849d02d21f3c1a78b6d150a307468b84c110712a160b4849d162a2fbcb2f8a8496db127468a8e5b0983145421684c0962b14542168b1496b71454b304b158a264a7caeb491d9a6a350cada8cf91a822c84aeb8589245616b63ec96ac8a9b16b46b48c71039e0d3c60582b928b20e54595854d0f9d16b60e786170ce616b4a2c96b90f9e0da448e8c8115ee5ad4632829b162a0e9c1a48b6c962b2bdc64086730bfa1d5cb358a60923b1f3c1a7883b0e9247143a8891d183a0c54b6b83a6923b1f3c33985fd123a2abe571965f144524763e7829b2cd60e9c18a8a4c8b5b073c30b86730bfa51245ad83950f9e16b433985fd123a0d3c41d85150e922abc58a4b5ba8b2073a2d6cb7f093a16b46328af72d6a2d6a2d6c83b0b5a1d2c3668e6e96ff0d241a78c6516db56e462445ad82d20db4121967d24f21d242d6842d1a2e0a6c27e4b5b96b61d243ab967d19020a6c1d74b5b8cc62db43cf87a50f5e49b4b3e8c8118922d6cadc4b6d893a198c557842d1caa144c14d8169075e31243aa95b90f5e2d6e5ad975f1b5e2db4a428c7c96b7160c2c88e3e955f316468b836d2cd62a1249fc34f12330ae42a6c3150a9920ee0b4893e8cb7399462c46179b3a1f3c0e7865b07262d6c6cc861705762abc2ee8e630bd214dc6b68d1b085a575c3db86c7063e5a1441d46178f9e162429b8d6d093a2eac4268c2087931f3c2c185890c2e24641e44b5b839e196c1c996f2949f19c40fc837324d6368232dc1cf190a3084b6a865b16720e54731816910761e9493688388cb71f3c6ce928f0cb63662504c7490bfa13f241dc83b1cc235b248ece5d18e1238e2f785e91665073e0e78a0911c624746a44a09839e368a169c31506ae193416948e3839e336a41dcd6d2262346a1adc4a126c1073e47181cf06b60d74324883b0d7a4bd2450c0db2b164fea41dc8e306b6073c1ae962f2dae0aa453a8359107643ea234c3170c9a58021adc46906b62e9a2a9c433149d0d6e555835b141223e460e446988d22e4454895d117fd11a60e78469123a2dfa234c1cf123a29d4ae88bdc84f716449d641cf9a8e35b46ce866911c6073ca2485eb04f60e3caed8cd908d21a7440187af290a364c61088410f9d11a61c782491a3a48b42199219176608acb0c427badc22ce494c95c4839f073c6b48b9d153e574460541cf91c609ec6ce8cd90bd60e3c6ae8c2117564a6434e849d100222843638d930cae0f448d892fd0aa62d6ca65891f039e0584b268d1a84f7357466c8d9d18422eac59c8aaf08d20e2414c849d0bba200413d88a10b064bf46c94c23a2aa418c264915691c7308c4718c649ce3174c43cc7df236a21e2611c8e3144a247462448e398461f3c1828c0b11c62934463c169118d39be5958b151cd305a4898441d883a5dea717d1af107118d631a8e2e9ccb2c5495e8bee9847308c3e74e638d7e54aa730c5151a35397628a8c589cb759e460d42b7862a0ada72cc42d0f39395e497811c9cab320472a816904860db493c493facf6395a19cc68b06711a8e1b8893f0d45231e89588c69caf59e45714e3fa5fa31f260fc6451c7d125624a8c1e9cab0d3c6404dff81b237fa729c1831e5d393e2ea96449c9b426c80681791e89392e79a8fff02f2423a10bc571042e42ec10e90f0883b478c3e741b383664422130c41d04c224f210bc225042d391627586ca9c870c5c18789aa9c7f234c1a34e35ae461b2a719c031005e3baa717c62f0c86190448346db87ae1b6c99f4e279f7e427c0c5906680ff01fcb0c4e23884624f221ec43d004656a2094c2fd025137ee2759361005937d68f895689be703e49494a25944a1f3a6f6cc4919b60c145ee4deb893a379621694b8839f534c0e792189ba718dc25b4dc180fa4c6a4a5c94b0d3936debba8cf0871b36dc4dd838d160136de1c2976e9b67197ca3b867e8fd332845a987e9187936be325867e9ad75c7c5804d5d8cd219ac6054d518bd65c0c2894b6f86ae2dba695d3ab1489341e29a85db0f9928965128c84815b0c146b04095a8d202b4077809508e9339e18a80ba9953069464f943d1875321e15e8ca89847321ca1e8c22944b28946d14ce186f64afcb714cdd99ba2a4e549826504d2) (ReplayFast.packedGroup 6 0x904539455f869e145c4b0436b834a17ac1b58aa3069e0dc412082a109a71d4c1d544938bca10cc24292552cae51a46fa8d8088ff0d4cb8842d19e5605fc84142038a5e22ba0b3c6870bca09cc92a9657077e0f2c00894691b0259242e68d5a801300ec0e7800902ce1adca22933d136a080c62d8c7715fa2f442f983df085a1454336849d03f236843de87790f1a11842d184d084071adc99e89b50142080c6318c5518d6145421685930abd080e35b8653107e534431b849282cf00240b38c6902ce0024637800902ce318c24e85170bd64aec40086c718aa10b42898c6b0302339c5e44167801200ec0b38c5b193e31dc29081a5189a56e41a48ce717a1059e01d80090406059ca6882d082cf00ec00482030bda0b44adc834902ce328c23f8a6d0542483c3ef91b517ae0eba23fc5830b224bf464841678bda002428d856b0d3a20143e4816718f211fc1258a5e88ff160c2c892fd18e5059e004856b0a3617b434e88010d8e20143e492ab007656e41a4842d039e062424e851302ce05fc23f835f09a6339c52182511799134e296948484a31774325859104a2341a23fc56b0bda1a7440491b510061e2440287c90e3a56e41a488bb116e0d7c53482c70bba0a84125825b07560ebc309841304420ddc3a0927b08fe4a1426942d78eaa0eba168cc53085a17b428d856b0d3a20043638c47093a0b440c0851285a3146c6278ce71789091652c8bc502ea0c545e2420398c2315c2f58c5d257620248da8c432b720d2452d82a106422f1a004c03b039e002435b944505a2091416b933d040634e216bccff048b1adc99e9445031218640b4824505ae355cb2f8a94848b22445fe824518010b5e16b87d3163e216412242d785ae091469d46198d6e4cf4a228b111a022fac30c8cfc85a31adc99e94450ca6522c41f94d12a2216f42ec863706921acc1b48493014232bc0b485db065a1d243a5969d0d9a0b446bd45db8482090c5144493892612da234ca7b060a2912063c5f70f7d00260048ca9069e11a42fb80c688d334345448371118d002623485db10f250f42f68169085a233c00482d1182d21e62f68d89159205a4216800905a112565d288531af111a62f58469092a1efe0b4842d0a362472351d4090c26028c2158d22892b2a0c6878241149911a62f5836b892a4aea13cc65f0cd6304a063c42d0a3605a435140ab90f2483a01dc1cf06d600ec05580c718a102ae01d836b039e02acb1c8c50815700ec6528b010076073c1b58c6d18f602ac4da8c5104e6323c1928c9c8157145c2fc86690bfe0decaff880524163144b2480b10f7e29aa01dc36b039e11a401d963919825114297969f0c6e18ac1ca9459019211c46c687ff096d00ee01d834f155100ee1b58469039e180c063966704f20d3c67680a1037a00ec244852f2a5606c40d587f901560d9455acf4d07d705fc84e403b818e180c01d81b103524f24a83862b0c6e12dc3ff846f07d63d140bf909a87d7175457d403b8c0611d445784711ae600ec3ff942d2616298c1b290fd001a29f213cc603018e0d3c344853f267a2ee4a2c81bd0a5e06c40d588af08e258f41f5854f04f20d949728dd484f309e411c96649553358c5948c071232357a54fcf550306407a234c1cf08d20daa542d443089e1ffc9814a6398ce36b2234c4692c7236dc53147e98a2e3052234ca6308d2090c0b485f90fd24ff4ad74a4d8cbe56ba063c603090a598c2b69303018e55b43ff81b128b1211e1bd88468ad7197c3348c78802f17a42c4856b0ad207dc1ee8016923b0d3c351cd452efa1a8a471cda104d64e62435d67d16a91826a598d6288d32bac1828b5286d711a43048c7b18be32742f6849d0a2a10b41b58b01072a5a7ca2c865d136a328426ac3df2bae1edc3de86c70ef21e34289846309aa0584058812503710dae64e8ca117aa0c5443589b506d6293a435c31506e60a6c4358e01074d21ae33985fd06e61d5cb358a6a8c1318246968d8305a21e94936883918711fee1a7967c8c1318241ca94590ff6361c60a965f15491fee0c4886b0ff6238caeb87b70d8e0b42471c3c9186521ae6978bf92cbe2a323fdc953048a36f230cc1690fa518263048d8716620d3c48c8c148c13062430c8609163a21ac1228b4a8c130db43044619a8b20da43048aeb163a0f261e488388c130d3c1218619123218245fc46199a5e182624e816916b5080e6018b2504063552122c3df0be619b429b849d0a2a10b416887a10f3e1ddc3dd878908c6118442f87ef09a21354304847d0b1a565cb49969d0dce091405b44938a6206f42494617a2964524264905a88d311a46c5927d1a2217dc63d8c15070219ac71786a488d311a46998ca505a21e94936967e8bb734c4a1e8bfa88d311a462f8c9d1942148491a88010d8e127421685130302339c5ea4469869e49f44b043c9a4e60b4628a8e6885931ebc32685db0b220b243fd41cf839e185c1688393289211a4a5a94590c6e0f242a6d22d0a1212f61158a6487931f3cb6b82a9097a0d7490088fb299e171412783c91a8635045908a9117fe13061b987f687935b5cadc8cd511c60f24b7d860f0faa1c8453a8b0917ba5a1c66944bd8f9e0c745af90ef21ce130425e8b2106e62ffa260cc0b06e62caa25ed0ed0992131c82290e929ae1ffc25e44698f9e073c30b82d10c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b8c40491b506f633841d586190536069418b8a3a87ff0aa418e8b512c3a3c9c0bf818320fe3fc40dd91e8865b179424292552caa1ffca348d8084b717fc2f284852c9247bca34925281fb00ec0e7825b05de0e4ca5a94590cba0c842a682a925ca03f45a98b4f15d62d2c5948a2d2cde192c5a18273161d03f619680fd07fe30e418a837303f2439c9b690c687ff17d42c4837914aa174c3ec8be72456121494e872286f3162418a8373092d03f61638d7f1b722af461980a10bde0d642ee823f062a0dcc16a90e721ea39b488191050eae1d54170936d05c613242dd87370f5e42cc8638ff5060e10c4217884101fa1ca2196cc3d158e06946de83730bba0de4287910485ab0c5416a432185de096c01d831d2c0a0c841b3854d25ca0aa456b835721c90c861c99605063a098c1b392e50552439c872837306ae2d9a177c03b04b60b5c35c854d05524b9488e832105de589c1bb87e886431ae42a692e505524474196832115d62d3c5168b53077b0d64547432184f25b8c40491b50a2e361c60a8aa506b20c82196d2e505521ae46208dc716ae2b2c6e4831506b24d9c87990ff0eae0b8c19b871d0322028cbab42d780760b5c18e82790d7258141968ba3182a0d5c1bb912f071e3384598432d863a581428b914085af2f0c1ab831d1b922f0c18b86b906ce449a13cc66904f10b561b983a684b700ec12d82d7072651641ff82d51a2235fc6c18aa50bda16241ac82a10bba305418a942a85ab0e4ca2c8649093a0cb46968db9085a14541ef85f31abe0ef43028249233e0b5436843bd85524b94887836b9bb60daa196c39328b20ffc24e86630576028423085e908c61814124892f233e05840b7832d0b1217a44738a8d241e340c3ec922b0f4615a40fb83dd19660a2c6d883bc88c716241c9945905524b94231851507be446ca27910e88c7162458e8a8d0ba61f64915970717f111863318d271c7a2af428a85ed06b20a842ee8d5919d211843fe8c33290a0c546d38a630c965272230cabd05420aa45a590fb1ce608fca428a631b3d0ffe3248d87034a34bc6de8ac7014214541ef83591ac633c41b5914b290a167c531917a86d749dc1ff42d784b600ec2d082d6865b10b428a82d50f42144a16bc25b00760e4ca2c82d71662361c6bf8d8317463ddc60a42d78726516424e846105ae34b45dd8b4f1b7210b428a8317065a144c0b088bf0566293c61c432d87be17ec28a842d0f421e943bb87bb236a118c1b58da104ce0cb216bc663093a0e4ca2c893708fa10b428a84d516962ed46ac829b062e0d5c16b87670f5e0b24baf8da70b064bf4674447d971a2c746938f7717f1118624e9459177e06946978b5312a6255c6de8357126e10b428a84610a26058445f82b3187a5814527446187be19b428a842d093a1e843cf87a50eee1eec3c491b506d6118442f8da10fde13444ae847d04364a122d0c3670ff9096e01d825b0b4218fc15d95ef02c2362c24e8d330a2a10b4289879f0f5e1e843e48acb1b8e17b467a8c411b92210490785a31b6918fe5e18d8b1a661454216849d12c60e3c1248cf506ce5a6498a8161188218cc31f85130ce259dc3cf82851b69168601d825b0d7216843a58d83154a1ab440287c90496160c6678d3d25fa35dc2c88d868e970aecaf7816124fa12746f2838f24fa458c1bb8bf88e834bf453145a1a4fa1d042d08ba28e8300ec12d86b9093a49f447f868b0e8210b491188010d8e144c0b0817f02fa57bc3198639063a581480587f11e851d06334849d171a340c6598d2d2e02201440192ab0f5e34bcbaf82c90b064bf4690425b8d72096a2d1c58325fa359a12dc5a31b162d5c6b3825b15951b463d097628b4749f42d18d111662360c216837b053630543358aa50552177436845a3893a168c21692e505521d045a78a2d0bba0d6491190ff1cf2200440487cd0d8e46d411e851302c20eac1b48afa8e83127433485a325ca10b41bd95ff1002202436391b50a2606041d546d19cf2468a2d0c3570b41168e2d18a8c8d9b0dcc2fa938886d70f7c47142ef8552442216ac3df0eee1eec23182d51b41096e1ac8d33085a33d412d87a10e3a5dcc6da91b103b60bbc6e3425b893a34cc28a8cf5052e0d64216851302fe31041b983ab0eae1c74bb9836b04b51ab693e976d182918661bd92568b470d64b8d8b1d25760dec14b91b68b4323e460a456b893a145472c8c3686d7076c8d88db480e31804147403b839e00ec004807102ce1adc30186ad0c565d5462286b70c061ab431597550c6e1acca4592f906d60284626436b896e06c405f8daa82cf00ec0e7800900e20dac637816718a50dae01d81cf001201c42b5849306d515ae01d81cf00e200240b3836b989a313c52c835904890cb61ab8c7480e3073c004803b06d61adc30186ad0c565d543598369267a51141a7832d0ad6168453c8b0b19ca003403845a1acbe246450d456b97c62b745f08a450b1239c2196c1690b420694196874924161f6a1b5c36b018a073c004803b0d0e15ac2f2843324aa595ca348d812c9247c41d985cd279d15ae0e7803b00120dac2b5834f1592069412082a119e658e42f2965710d6028c368456ba87a2fa21b5c1cf007600242b5836a8b271f941af83f08ad750f42af856b0bca4954b2b94691b0259242ff87fe8ad7304432f85eb2b5e) (ReplayFast.packedGroup 6 0xd4654d8cdd16090c86a1f80952d5621eca19831d0cea0c840d3813b01c60d5c1a843218cea5164b63815d0a1622c433a86b50b8e1a2424f950f09ce24e40ae841b1285092e18e80950cea1ad42e585bd28b25aacb73824b06c614b407381a70276125419085a1a11e05f47ff4495893e243425c4321862e303a073c4e52d8e2d948f88cc0812b0c8424a809501ce00ea2b5d2eb092115a618a8b5c8aa7454c265906081c703ac07181c7029e06e226acb3717150d4672583510746393224bce410075125604a81cf0d6e0c82231c13b02aa2b6c0dc4461a01642640bc8f42874b05549884397979e2c621a8cff31e5205e484042d78e7e590425c40e787265004359862b01cd031618783171809025616b8167018a02548de81ab0d2d0b9e03482e6868b2e5c6738b5c862317942a9427b8102561a13cc60918d9096e6508ac7034a2d4c61e89471b7909462c1874084974dcc1a88d6b1bd232847bb89b4842f193418840fd839e00ec07e83930d6e54aa0dad11d21c245047e68dff20ed041626384cf20bd025601d80fd018a02541a4925d036a53440828217049616841288b8084970a849eb824b085a146c12d8ccd198e214c5be425b84b605f40bf8ef9076a3cca125c24b0cd21274b808805100632b46588b7925560b2210bca6f0a36085a12dc49d1aa1041653f8105093a338c29a825b034a2ef492586630c9a4dbc61d425b99e6214c5c2425191f22f8a10bca3511f229120dac0fd018a00ec1a48095042e06d2125cd0f1712214c6844217842e4974af9824b085a17dc28d949b100a200c40092ab0f921b1c12d92eb0c6609e45cb8b93172a09445c74279abe609e424e93791a7609ec69b42798a26058421795ef164a2c9c1648b2284b757cca4d88050f924aac2fb842d196a32fc65c82511979092e67f8d01170e33ec18b8622842f49743f193ff15022a6451b85f70a360c5c6d98591152d06d607e80c50692497454e93ef1aca2e6c69f8d531812198c24e9652820b361424a8d88818b073c01d80fd012a03140828161049606ec80e81a9035647a40da805584924c5431991ab0b7a085c02a41b5863a0aa40da84d102720e941d19144836b0aa418e85a1036a11842b4837b21cd092e0e7803b01fa0254062810502de1ea40dd852d0a5e40740d591e90496533c6618e3500de3912125d59f24a60e5a082d697037a1ea434c836908c6125c13c842f08c21354adc959f267618cc4a293430689031607e81cf0076025406281bd037614b4297810523d2096c0d4901d067a0cec19b816f02c21a341a48279085e174c47f824b02722994ad5806d04560a4c0ec85e728861804722869d0cf2200455d86c70936144c2168ca684970c741a488b30b4206d42f583af0eae1d443e49195294a15ac2ee824b2c96184c2c185910be656ac91b92868be701c47d0845d17e5174e15484610271096e0dd852f020a40740d491e90d1e1a3412d44a9a2763d047dc889320ad096e14a833d066e05841a4831d04f210bc12d88ff051e0a2403885e72886534c33c96031576167c24d84a91296200436384d10746187c9be851289a3401c0c18f3e8953167c18e85a1036a0a84254856b06ee44b212dc56904b504e67298ff8820b14bc29681bb037a1a3c34683490d16041426893d72a7a008421b8279027211343d983bf06d2004404985e72901134626888b30cbe10bc230892f071e57bc08e891f298a2b5418e81b52c0e58c41bb8bd889a325141da908902fe3cba082c52f037606f4345810527ae54f4010843704f204e422687b3077e0da41c780110126179c34f8809236a13441d4850f034916ee803817d212d041629681bb0d1616ec99d811d0c6a24bc08284d10cba06942d0842f19ce2b9a2ddc9450b420a84268838f063a06d4b1883770a2215aa2d1d09702fe3cfa2b5ca47149615ac52945a18a36145c686425b88c2096c6f58b188ad30a6c5e7846d186211842168c37093a1e72287c65f062e0c542178acc89a3373c150829b08c223e450b41b5836a22ca1dac2a92322395a062c1cf0076025407e868b063a5874268816f066e0cf428781bd037614bc80e81a9034e47a40629443240e085e25e8292818b14bc29680c50d1e1a3466184bb0972128499a83b50bae180410b8a652b56565411c92371c69085e14494d32c06388c6cb821707aa10041298569227e415444f913684a7094c7188f3a8ad315a47748fd31eda224c801456983063b5c79c876f1dfd15365c2885319c5143e80e83fe89a31a3c231892f071e247c26881bd037614bc09c94c50f66581a268c4632bde24bc0dd852d27ae04744a28ad51a09118eb0e831d05522d446e244618a2e146c58941b58a362cda04ac1cf007603f40da8094840724940d59576836b06d49d181ab0d2506d6abb94bd124a06d41014431801a29e2196c297154102560e7803b012a03f212dc46d1659025604a832d27ae096c2a68095065a118212dc54d012a0cb49eb8430812b15342ff868b04b60254231846187fe134423085170f5213541ab8359126a125a26ac2a921f6003450d44d184f20dec3d4842f092f0d5c1ac8a3d147621143f144638a9a17fc345825b012a10c61a483ff04f210c4230851708c611f61bb8adc88c71a8440491b5143600341d5446194422cb457095d1159d10c613c8349085f)) (q (ReplayFast.packedGroup 6 0x18ac01085312aaa12da226c367147e00ac4ff9126886f182c8c643ff8a7e19dc1d243e98a36316a1e9c6310c7a18dc320849f25710f1e4549109219a09ac7d743b5844e384a1d4d00103063cda19dc49f120e12dcb9484e4814f029c7ff432f82464d92188caed287a2c0a15bcfd31fda0c0c800405589523d0406f913a805700ac04a805502764cec15b86bd093e14b409185cb09c90ade01586bd056e0da401580550276025499d852d09ca038c33b849f024612dc90181bd02aa2cec32e834906be1cf41da922d07fe0cbc34f8809236a0eac1d4850f05a330c40d242b780aa04ec04a933b0a5a13940718677093e048c25b92032e9606e406482a900561ae4347834900aa04ec04a852d09ca038c33b933b093e048c25b92032e9606e406481bd02aa2cec32e802b0e7a0ffcb2b832f06220b4434f8809236a10bc15b83a9062e2c32188c42f08f9094e272804f1195015601580550d7901c6227963728d2592202ac07100561ae43d48095218606f4296852f00aa094ca70975284a70c7492a84ed04a606040c381851fb2504477442538b423ffca0880a783063cd202ac31d00e200ac35c87a9012a430c296852f00aa538427281a7035a029c0c081851ece3f647ef8fdb08ba1352053c31d03ce168202ac31d00561ae4038852f014e06040c280551fb215d47ef41238c5618c42734055834e06a40d58095218606f43d98a330ba601541ff40a7863a0254861852f0056079c19d901d0b4101c6296809504a600ac35c90c300e206f4297831d014e0f1c2dd8345012a115c261835f0f6623741e940a7863a025401586b9218601c41a48311068a0254297852d00e200ac35c90c304a60d241889469012a430c18e85bb03720254261835f11ba048c28890931f16117405343118056079a129c09500561ae4861868f00e20c741298311068a595c276431180e20f1c04a831d0a5e14b412984570b7600ac35c90c3037a130c1af80af06220aa41e9c1230a22029e84990951fb203840a480a6878f025401586b9218603160628569172d094e18e80710056094c4a28575068b0d140bf817d1dd10d1678681831fb10cee22785d31985094e04a831d035e06b401586b921861a3c34680710ba20d240de81bb0a5a14bc1af80a9268602bc0128437068e113432191ff082e590459d920307ae18042bb961703ce16ec091851121263e2c64d845d1621079eb0e8575018a0d12038c02b0d7214b404a81a709ca01c41f483ef0a5e06a4457901d2cae13a41e983f50d1a35d402781bd03760d7c0b6833d067605bc01681e72b5601340ec41e7863a0c8404a84e5156e13b412984d1197a03b4254407180561ae4347868d034e0254b93901d0a5a13940d481ab037a06ec297835f02da0cf40b781e7078e01c453282390456532cb8e85e680e314bc04a802b0d725c9c29684e500e22adc2f3c5d31b8511460218450878f0254b9385d307fd079e027953b082e0ecc59d920307ae0f1c2ce81e68ba7113c18e84ed09a2146c65345cb8d7212dc3d4959f017d079e0f3956289af136426b457589aa146cb0e44d589aa2cdc34144ed818a2dea19cc67b0c490c8619c83212306103c8b3426184c215d42bc44bf89020ce62088338892b0844107802300f6033a071cb6501c50d8e2798c2886a3117422c8fa68673102c209916c8643103420a916885970ddc33592952949092e1b8884683a35924660412f8b12164459e412188220ba2071d1f302424f64097402b812a5aac33a802b2a7252d40d881af01c6074435b80e704965acc273863106be46aa15bcdcf2d11092e073849f0b62139c0e28349000e2b4c5b18bb1034a0adc5b841d181c602540159539035e0742071c095005654e40d5831d035e06c41b48675296a5aac12586b701c65acc273863101ce46ac1a4832081cf179413d88ae81c71adc33a849f0ca6139c37088af25920d0c8d5402b81ce025433a831d01c60e4c0d581af05961adc015933b2d66139c31896d306be46ac2d08569248d00ae16586b7287e025407181af0726039c33a8689093e194ca87802b09ce0fe40ae853f262212fc19c8007174d0ce632995b90f523732165c0e3035e039c04a81d18cea07445cc40e3812a19d4a2c86b505961adc43d943f06725accb6381a711d2038ca218cb686730b2c04a86b710f650fc33a86b50b8e16f4344849f0ca60e9419c81a711d2038c0e286cb28860d0e0038cd486731a2433a86b50b8e194c1d2849f09da12fa165c09528b2039c5cc867503a204ec35f852d0929039e04a96ab01ce0da41c981ab035e0c7412586b705960d5c190c0c528660ea49568b21024646b414d8c808597039c1c981ab035e092c35b943f012a0c7433a8689093e194ca8784e7005650bc1fc853f074a0d7c1ab82cb1c95092e18e80950cea0d8c1ab81d1267603142d041d196ca1afa073c0950cea1ad42e694592d560c7412580e70d6e50cc43d943f041e07440d3813b035a23a4071834328863354003849506a20b2e18b87ce83a30254a2c887b287e5aaca1986750d6a171c34496c702ba4b2c28595231162250ca878e1d09da0ce455d8ab703a20b2cb5e843081cf092c04a86750d6a1734a2c96e70a5e14b407381a702760d1c24a91ff240658dc66040e78cea5b9c29686b50b9616f4a2c80e68497092c35b835f0641) (ReplayFast.packedGroup 6 0x22bc8f885c90b9a1ca4b1b41b18c5a18f425d412f825e07bc5a385911691028e0518327090a06c43438e0729a2194cadc86b7005600eca3484f9115611c41cc81bd05be137c3d941b1869e06c213ac169120506c624281b11c1209d2097cb41025e2cfa13ac1b1064e40741cc824b06ca09d20d8c0a3064e12142199657089e510c45783cb078a11bc0998485007613e435c8530826706c4a2c953907f5028e13984850866115c3ce824101462d0c4c68b4f071a0d4cb318b53192653d41ee844f077e51ec3d587b5238a17ec8ce96811695028e3ce8327090a381ca6895b901461adc1a482a9073a199c4c78b51026605ac0b990828ccf572c12f8988871b0c9c4c68b4f16ae05ac2f5838d06a64bc43a6912b0cce5dc23cec79d0f3f0254516479da9ea598c4b28a2f145a5374ae5478b8996132489b46278a3e189a364c51f0a2e27a2327cd130a36145c28f89cc891f192424745cf8f3a272c28a89d68a7f14d4327853e870b173c1c291d7137117566508b010f162f52138c23d0b9a175436482708f3b146428e8cf68f1b19949db478b86f226d23c4ccbf287a2f62234c46914b100360068b7708611de6a1e8a508eef0a6c50f4693a39e21bc349461782ca25422a9c16502d226c2082c617020a154a3b7cd2d05362c723a9c49f2d411d2e28c90aa8ad33244a1e8c2c802300442b444d78022135a1d2c01107491d0600893108e7f00444fd47298022356a087c011021d1c8e0088dde8da30044a3f41d78022075a362c01110851ab600888a48d4300443624435802210d204ec01101391a7600892108d330044ace469780222202049c01101251a0e008952489bf004426f468180224eca33fc01128d519b6008946c8cc300449e745578022155a220c0110881175e00885d68c8f004432345098a124abc916465594f257c452246439b52210461a46418be626a20dac649057606d231fc603126518ee4de943d135d189e28c8d848933189c24c46359f623e7417f8f7e8263533c098462f8cfe242434046258a3e5872311cbe3060a313230fcc5f163a24fc5fc4619a7ea4c62309c375060d17ee33085fa8c17025c1dc460982ca253a056cc03015a31a22fdc5e92e0917ce18a81a48b9f26e41c089aa8b8f197c33489ea80e3121403845bf86e64e22076c5ef01d9097e1a6825e82270cf408944af899212ba29fc671120114f644d887c893319b43c5448d81be224a1ecc0db11290dfe203889e8687178c24642cda9a20b32076c36d241900461bf80ed00220efc2e785bf0c5e0f648d5942f2892114c1a143d986fe1b840768011077e29dc66c437f81da18ec31a943f10f632dc00883bf0b8e14fc53b83d928aa23a4a9e94691f961fe2076c0ed00220efc53b852f0a561262076c37f0a5a03b21bfc63b0a7a14fc31a93d70b3e0dfc6f1818302fe386cadd8e4886ff18ec31a837e81db5bf429f853d01da337c0f78ce48bcf13e466044998c7618d424c408381065b122c3c58710e51266b7e837f8a7a14fc6a5853d0a7e353a08fc06f00d2126200ec01d00d6047a188d5b10f9d092e125831106fd174e4678ac88ba34dac6fb82088b9737b43e745a186ca2bec15d95ef1bb9164e64a968a8aeb4f4422a456b9c2a0bf42d04569ab3a5492275c4eb097512a65a88c95034a25d44cb949f131112467218991062a2662231d0dd1c2e41a221bd4d1086d1186549818315d111362098411168910de329925d265d0ffe00380a087a703c4146421b92d625ec4b4830512ed079e0d289a9141a0c144db41b5918a0d1a098cabf02de00b2083c65f292a1a02073c437230902ce10d80b280570c7401540958bca595a015c3d30056025407381bb020e4cec098901d018a143a098c09500560f4c07381bb020e4cec09881b52a7a4f5c01292eb0bca495432886548263025401583d301ce06ec083933b026206d606284608263025401583d301ce06ec083933b27ae164c47e81e6820f534432990c325f213e408e853112b64cc2073c02b012a04c422b84c30312039c0d3974b035240744ff85d081cf0b9ca1f887b0056025409883d3020e4cecb59857528d2543407385ca820f025443d802b07a61a1c0c494d10ca64f5c2ba813b02aa118c1ff811d020e06c4013820d036a27fc22641318262069c04a84912d66048c015901d03520f4c25484c3031227fc2b58568892300ac04a8131203a06a40d383d30952130c0c494d1092227fc2b4d141201641647dd8f43227a1f9c22e808901b65ba2098c09500560f4c25482e7287e21ec2b4857501d6543409887b28ad300ac1e98095095215a4b5981af024615d497593d68ad353449eb8568895321ec343818902764cecba5815508c6194c08e810703620ffc01388eb041a12a20f3c1e707e1172e09885ca8ba3402c7a19059106a3eea231d74b08c513b601880352041079e1a481e709da402a2e5c1230d21168618190d48aef16840c081851fb115d6015856993fe1182287d00b03063d0a276c17d21310f4e1b383d289d3165468144a9836a15d4226c51121310f4e01583d30276069c23e43d3889a00ac1e984a92e96135626a8187030a3be2254c02b07a611f451f84a887a702540dd802b07a6407423ec47d030206147f144d59e9a060c80a44a980565d2c55a447da13a05f480a43d3a6760f4c071811d09f2))) (q (q (ReplayFast.packedGroup 6 0xb1c01541918016053c1ce81c7065e069c0758190873b002c0e1432f87820e7487f832f21e62b641d043c19cf620c48468101001604ec324935929ae077c0c481ad09be445c7d791130b2a220a197c14f2d76002e005862682ef05f47fe4109884e24f2005c00b013a413205cc03b05de4e8c015409d8212069c9ac400b8016189a007d25d29c1002e007800b221602747fe941b0a6102760c1901d1e65002e04e8ffd001651a40bb400b801e445c197840b1f5e236c24087810efa1d8437183c1001602e40cc911c865f115c8c08faf08ba447204ed11d001e445c20585fb1f5e236c0cc845d2a59003e079852b223a44640a284c9013a442c206832f1ffa1724949800f0ec5027604e8ffd02fa423432a817783063cca04ec62d076614ac88c911d01e604940aa8b3b013a17ec4519557211a19dc18d8b65082a53842ce911e813b44747d786170c5a03cc0aa8b3b04260ecc027852b2232447473d81032e961954799802f01ae12bc20a911f103e15445608e2308ca027401688d903b20bc419e81768cab111caf4462da23a14ac88c84c9028a03cc8898407065e3ff42e486270bf63ebc94984f108be003c9a7878e8c4f447430bc511211917ee08181a9279517260c49578865f13246f9819903063ebca348f32822b1cbc0a78115209a13bc88e84c904ba0cbc0e789e48b7f16fc7db913908b644da2dfc5bf1f6611647da45bf88ba35ba27ec78b20a50a6611f829909f912260fa86b723ba14c431b944b02aa122408e8029086d074e2ff92330bae2ebc0e9458583ee07e49198dbc8aeb07e414b823f2bc1125e4d581f9131504ce24b81328abf17d40fc87248a5319fc94d450b884a14a428545498aea1f9a282c04b25a104f633f813c8957127c32986ac84bb23bc2708c6504ba35246a3872f13b20e261c9802b0956073a01cc35525a64b0c01c425d8a92276401584e118ca0aec324825d0a9227642828b210bf223bc0e78d4717fe0d7433583890d4a2004363855f11e219dc0b0885b0d2e4dac24d92330a2610b467c455f84ba14145908bff071217e433586a5100a482c6a085bf152109762708c650a9227640e7802b1a8e0aec1ae851b19f22a442828b210bf20a5c1ac825d0fae0bc4934954e84bb14145908297047e2ffcada81db26d6097491987191a821c842df45499a86147c2828b212b8a0d6454845058a0a00ac0e145059a8e138463296a3122113862708d4917fe350c71795f089c32ffc27089d90622596a270cbff1a861f3c0e796ab127e2c82255c67511d90fee1ae802a8517177415081678e3a1f240b34275ad2a00aa058c2a10536286c13a8a7f01620a2c1fd84a58d6e51121fdc2a114e90a2e1508a7c81630a84058827514fe0a6c50d9301054209d453f8a750d6e29f2058c3c5054225b428c849d148a049c1ba8a7b0162296415c81a382d624ac30940b1854209d453f8a7b148a0c541e2896d0a3219c409383750536286c302829504920e44903828b016207dc184873b0e02068a13ac2a107f629641b8834f04ea29121fdc2a114fa0a845228655101246d41fd88030f5e29ec42088270fc50fee0158a3512da0d5c187974e87bb0a84252849d07ba29bc290922310021b1c216851302c2130c34d83fb026704cc17744a585420f742618a59094a00244b644a585420f74537922310020d3c1b8874502c64ddc52243fb854225b41ee8a6f2446201c38088030e6e1a6c52293bd291228d40b082bb26920d7453e43dd85420a6c50d82950abe2964916896d02ca34aa1e5c3171ba10f161e28cd1199a197c66583cb1382322453943cb999e332c66683c519a200ac01d835d2c5e2c1caec87a9198d0f166678cc5078a1adc4e08bdb06ea29cc1e58b07267a333466487f719950f2e6628ccf0d6e0f2c6238a7317b65a8c1c88b7d0d5e3334664864d2cde332a1e5cbdb14e63334b2f8cca878b33346678ccb00560f2c62383932d460d741e28b0708da0aa487a837317b50f2e6658bdb2cbe29ca1e2c35914e50e7616f813a87331b243138a0c85930ddc4b441f58a5a53449eb852b0ca614b434a82c906ba00ac34894d125f2141427c9621037e01ec0728dc103ea22bc1cc864f0142270c28e8cae873327d48488a78859313e401d81730ca614b434894d125f214142959621037e03946e088af0592028432789f48593332c4e186170e95092e18b810682cf213c0ed84aa826700ac492816680e31214038973329a2028c24297330a62141492c8352814703f41774071814612141649391093e13e41e28071026603ac704901d28d20e74225847100560e64270869715fa2c0c4da824b05420d640f9439983721ae4a5e839882670b2427c838d00e20f2c25284850866595c04a9443115e11bc07281bf02661ae21c6c15507190f163cf82730fc60b245149391144e16142428e0928d228bc23883dd142e0ddc3f0439d8f8a06fc1c6c14f065d0b26164839d169e09cc5a18b5300e2192c2c883bf0a920e34575439d814609cc92a86b7077e0f1457e839d16050f162f284851c0e52f4a34802b06a50b2616486b714590b2605182730d7256e492a83bf145228bc510851705910e7657a851707390b265108669093a5c04402880325560e741ae8a150fc60b24515439d95f220a457f438da5561fcc420435384e61214219882508ea) (ReplayFast.packedGroup 6 0x761738505003a229c296804f00360124238859511ca50f4447401d85ce14142968081003a013c00d804908e200ac03682bb26c60bcc1ae84e8803701ac03481c7003614ac282401b80d601a40df8299003600acabb803a80370ab44a68923053201ac034804f009601b403794c50a5614bc272801b05de00fc155882100150ab614a881c85330a6403580692ce50a660358069009e012c173852b0a5e139409981be852b01ac03495528503073c096427ba316186c8be4271904220f414b8864807f0e4401f89170d39074e05a83870c69047e14d885c81fb243c2c489128187013c02480c181fa443a040c4f90a0900b635b933c802b047c9d88429246608bc33b85ff2d1e02042d88153010a005423880c10186218200ac0810b62054c9d895ad0cee17fcb478429246608bc0428487002a4ebca3883830cae10e421d86470cfe096c01682c1101902069d8849f2b5a127c2538631276248cc33b85ff2d1e02042379341115a170c45e81cd0ac64ad2040c63d0c624ec491985ff256a020421985e308f2175c14081d2823f4ec42149233045e19dc2ff968f0b6e4c0c28093af091623dc042846f08e222b42e180c310c24dac318856281fb3eac22d911481930dcc5a94083862a0c3c1f0400f823e075c2f980ed0192003c213808308661794301856d0d12175c9a1835f01fa194c30186892a7219d4255872305b20b7c1a2400f810603b4138860326061adc007925484e3047c6a140c988a6020e07e8083023e075c30186892a725aac33a96c106d2069418a82710bb603249314271823e180cb608c4c81930c54a48834b14522a5c51d867d15721924340849f0531020e08f8083288a10c2041c0ed052a047c35b8431072a032412380832df107be1968b2c823f03b407e92f30d6e047c301953903de0974255802b11c209eca26426d904e00aa0f7c0ed03de19d43159755039d07be0eb81ef0c0603b42f286890866175c15691dd2a0e5ae435b836904e20b141ac826c858b597c57b4271aa0e0da407691dd0d6e5ae430182ad03de1a240eb8a230bca10cc2eb826d069e2982136c379053617bc18a823d12320e9c4da875724161f24138826d08f607dc9bf85aa83df03b4301856d0bca1a2421985d7268602543e741d7863e137407681d70d6e2f720ebc0ed03ae0b1424981ee88a703b42f2942900550e762428a84858b03b42f2948b03df073c0ebc60301da179434484330bae250407686030ada1a240eb85e50e7d075e07692f30d6e180cb6081d709c22f2a0ebc0ed25e61adc08f953906d2180cb6086750bca1a2421985d7047a56e424f84ab0ca6114c1e881d7000e2f440d28c2f184e18a432581ef073a17d457341d783ae2b5416f82c481db0c7c0768427193a30e40d28ac325ca524226ed2f301f903b607680fc88572ca41bc8d5884b7192446c8646823f0124027895519d6047a076c60324425aac215842725ca0aa4a9c8369069e0d9435f80ed0aca17a412d858921fa1864872831501562952076c4dd01da2d2c2db8b2889bb30cc2db8c0681db4af448c85850e92482c07644af8cde0a6c3a1855f245616bc2d64465ab825894434442b884e321418f85d518da16dc07e431fad5603f200bc01724561f64064831f2c9608f4bb4431f8a6e17a42c480170f6e48ac18f87d908564852213c6032d8203f220dd44b19810f865df8201248e1f44348420187c208045b943e197062efc5cb95b906920f845e086b717510f86ae5802b1331097e2f585dd05420904933834d04be1f5435143c189ca048c24f972b26610e8678081831fa909ce50881c3141a25ec1d08a01054217744cd83170c9a27244f1930704e64bf44f789d50b06198c2f6949c8743266c4298a10873b1d243a387bb0f5e52c216ac9ab133257444bb42bf97d250f462942bd8552002a14cc80d24664ec415e932c844308fc1454215a6b24f5433a867e832314a426e9374825b25c44f9812d1366268c09ad65f0f9d04b609689f90f9e27cc1ac8a8f134504b64f989f7025a26141c896a30f9e51644d18995107627c2096c35913e61774150812d06d2268c09a89f10bfa19cc14c81778f9e1d5c16a413593e61fdc3e7412d93e651644f887cf06f2268a094c14f035e50dc09a82bf05e5045e3158dd28017002c1ce4115a8ce4fea01ec2df0c8d002e88e8617007a44640ae8191209a0e8400581a91f5e045488b845d022e3ff4add941b2216073c20584c309f61234a848f332226013ca86411783523ebc08a911708ba236c0d59109007a44640ae8191209a0e840c4814101f22a9c889804f083616ccaa48f332a661b9c37786f9025243ccaa593f2822b06ac88481a91f5e00f488c815d032241341d080f3084a21c404290cd051209ac27a403d801600f40aa81151ff900f6005943f05ce04b48468191209a13240a28043074200f408b81c72a1a077c06a8f33222e00bc090412d832241340c4812d222e002c0ef8176825b13242d2411780ca06ac0c8904d099205140c48117176e4a2c0964117807a13bc0c8800b0f9642dc1108215223e43340e7826109c900f60d5910903523ebc0c8904d099213bc1d08ffd01f200f488b80f3022e02144388505219a0a24135885c8743002c43d41179ffa1004212841f08324464885911302920ec422f84c707c21dac3768117065f)) (q (ReplayFast.packedGroup 6 0x25944be85eb0bba214c3268317130e5274a468982884f0df41f8c5eb07561d448ca95ea86a70d4c32743e7a6ea50dca2543dd8372039406742c389460b0c32343cf8c720e921c4c92500550e1e01c835d0c92567c0164039818a00e46b08b9500562774ae18b6f034900e6062838724ba06945ca8d4d152e0c5c01589dd18060ad429f80391a724c045924387818a1adc6a1438388661b121b7c35d0576152a1a1c0bf2c6a4cda196c1cf03850c7e8c690790992463a0cfc7a50e06067a18ccaf705a72bf457f82d315ea198c01d898106322c0c6448a1886332c0435b82a514310b4e58082d316062bdc33a883f15e50b4e57b8aff15fa197c58082d3100a200c95587af15e6127c329973915f24c1c57742d385a62bfc32f949a85a72bdc5788af300e22bba152c2a1057908060fa93d881c704ec07141f383ea1b2a062c1f3005a080401580c5054a30245cd89e306ae5d3c3aa872d0f5e35949f682d32b924fdc0ed97471aa50a96062831d0056097435b97550c560a9490f83138eee0af2152c1730aa64262100c1f3005a1794a5e87e504ba1adc4a4416382c65afc1b7855483e709742f5802d04021f9415283e115320a840f942a5805a080492e87e5054a0a8432f802b19120e2442989da854b00b410083f106921f942f582a507060c4a152c02d040249743f2831f16d621dc43a8b9306e251e4074860d27be0a9415183190822031c3c24201805a080418f832d0686179412f8b6b0c92567c1a48a8f17910d0e1828a5c865b1794196431f805a179418f832d98d6097c54c431f86860b1c1b8837d005626c2100c5eb0bca52f419683870402197c015838910660d5c18f43899726264c1be947884030e1c2f294bd0bd608040f9c02b06ae277c1be9483075607ccaf987511aae4e448ca88851a010e1e1508a9907071794a5e82a1005625bc150837d09e620248da93db146d0cb62f294bd065a0a8451b8a99005625bc1a5c37d068713cc8cb93da865b1794a5e87a90bd60d24189832d17425744602432d8bd6197c547802b063f520c4d04313953200ac32f948312dd08861a48220805b32f40168cc319820c4c5828789188a29c465f95d9293e32e44138b7a8627330465e802d19862f64335831314e257445bd835d2c5e32244df431397b20c4c400874510723112189ccbd005a0c4c661402d805a37c412e402da67a0cb418f802d137e52b465e8cbf196a32ec2c48bd90c324b9a196ccbf197a51145828bd9267a0de465d431f997e2f6418a89bf005a32d45ec812727aa4162016ccc1065a5aac582825d197a00b465d831f197d0cb6196845704ba32f44df8cc10d6e4c04582851d18950cb612e8ca71be24bca18fc37917b10c4eaf88bd8860b29241828a98802b0fd400a430f882210548b942f382a60a5212dc29b00150026004825a8263002409842e7801218fa0dac00903690b660048738858b002427542c18012153a157c009183d0ab60048dfa855700244ce41138012044a14cc009157d0a5600488988503002423542718012552209ac009106d047e00483e6823700241a141058012046a07ec009079d030e00488ec815700242ad40a980125432042c00911a9020600488d280df0024468406d80122322035c009118101a600487dc809f002429940498012021200fc49f1a8d006e024801b003e00acb55803b2c5e0284076804f17f234bc5468d032cde192c69094851965013e0768d26803f012400d801f055200ac1c980ed058e013c58e80ed06e62fe2027cbcf163a2fe4693846503f212bc863858d0b1612549b5821126da083c7d290b300460724873807b008200cc0f1831301521c1c79580d70da5007e024801b01da007c4da8bc715e20de462e401f803603b400f8049163a1dbc4618bf88093006c076945907260e5430f8d2e803f0d3c62f401b8d6e006ca2c836907260e542fe8673001e007c02780490e92196a027ca47143a00fc52d4049acd62b7c09a8af0803f0d3c1ac8a5a80371adc02486b7003e006c0eb801d0bd22fdc56f8bc7148e16241b680aa809721eca1f85a680370074024800f003604d457884c118b90126b558280807f0d3c48c87ce803f1adc00e89b5001e2a1c69282a129222fca00ec0090711006e5238a1d06f22a2a004c295003a00fc004801b0d6e0a0200dc06b00d2007c0df400980960a5400e881700560124027801b08e2235c487803f00d201b4004835d2c5e0abc08f88b506b220b2025c03f0092013c00d8471003a0a540258081102200ac173800900de0d7408283591055007e015803f0092013c00d8471003a007c004835d2a221a4a040c081005600fc024804f003611c400e804b01860b9c004806f06ba04141ac884a8187007414a80c3050200ac01f8049009e006c238801d00960024037835d020a0d6441e40c38092013c00d85210056192401f8471003a01a4036800906ba567cb1782af07ba030a040c06b00d206fa037c03f003a01ac03781f50a0d00fe00e8295007e0bbc40e403f803a0a54024804f003611c4035806900da01bc5dc82990102205c4858009007e2da407e82af04e236ea14ccbb9003a0a544a68049009e006c238881111be0024447803f11ca0de442b4081852a207400e8049009e006c238806900da002401f82af04e21454061401d852a007417380811029) (q (ReplayFast.packedGroup 6 0x13242784045806e38840218013051a0f4c06a8e6b00ce088c10e8e7d05ca394201bc0130a7214d401b8e91008a383c08094d70986011c74a830b1d3210344794047808a383ca6b84c3006e3a4429b853510da1dac387880a808b027471b80371d2200d429d853901f601140d68df900820234360875d00c6014474c4045806e3a44009853727aa130c022876b0f2221b474a84db1d3210342784045806e3a4429c85350e1e018c74c84db0f0e3a5201bc09d008e027474d8e37008a3a5c01b8e99082206240d68df908ba228201bc189008a3a5c01b8e6b0a7614e429b809d035e06b471b8e8d1d3637e419182690082023474a80bd06161b9407b81010d8600c47074045806e39ac20f80451d3223a404e82131c6e03d40c481af035a3a346fc826901b2023405b86e70eb61c24389806b1cbe08b4114822f1cfa394474f813f00b2535c70740f58a56107c97d88e880d714ec29b81fd04ca099c74681b71bf1011620f88e9013a03cc0228047a86e01aa022c09d1c6e084c0a780371cd614ec29b81af035a3a346fc80d904d2214437387130eda07f472f822d1c4639f408a8e9e806f14ec29b8045083e03d401b8e7d029e23a4042804d042608c474f8e5f1ca2011c74c81150f821f0c36e870703fe04fc17d8e0f15b23a32023d52901ea054c1798085009a084c1188e9f1cbe011c7284037846e00da035ce0f00b705f471b404584fe39f429b8535008a3a64210813500d6016c74f83b50462397c728804726ea535c0d781ad1c1e3a346fc82cf04d6508a023c0330a6e14d402c804703f61dc2022c0f1029e09fc73e8e97002614ec29b8411028201340248e5f042608e411880451d3e394408a80330f821e9c3af80670dba1b5406d81fd1bae37e4131808f035a032a0a0c5390846105c74f8e95022a1f043b495991d3500de20f80f5006d018e2068062827f14ec29a82cf03c5045629b85350cf6089c20a859880c714e429a83c280c314b4751405b845601aa023c4db1d2a011c009805908121dca02cc5390a6e130c26d8e9508120f92028c5390a6a0f0c68c880b08023a5c74a852b09b65102009c06300c214e429a8013013a38840a081431c1e39f4add81f30e1a1d3c121401380b6018c29c8e37002639f40a5814702863a647078e21286e535c74d8189035a130c26d8df91d2a117c08a40139c6e04fc707831d028238840a48e9901f6016c02c805100c2372c29d85390a6a0b1c3248191031206bc0d68e8d1bf2023436180130dca1c2c428951903c6098c72f936b1ca104fe0318dcb0a7214dc0ab876b027e3884a6b813b0986192416d83e509be3a5209fc05900a2018c030813f0a7614e429a814501fe3a6415781ed0e0a1c34360874f011a37e407283c31d2212c421086ff0bbe0122157d5211d45055e03180610a7214d4383870f03da04ec0ab8e21048705141e18e9909623a420f6c53b0a6a0b1c17281ec83e714ec29a974b0f960b1c0f6c1e31ca1075e30a82b082ef3e940cc9104807f18e416f8740803f389c00f8193031e3dfa00fcf8d033240ca00ed6ab003e2cd401f8319003a2ce201fc7cf2d562aba00fc03f003e320460e96ab15565b5ca4881a4807f00fc0bb83592dc200745304177807e05dc5e5801d184105de01f801f03ae29842fe8373053619d4b358176803f00ac33a801d003e1a5a0ebc9b506f21f3a01fc1f3069e1fec8e287510e92090c2f7802b06da0a6c1d38311007e075c5f78bdd085a07b45568c1883e700fc61041edab720ffca4241758f5e1d9c32497390c8a152a09ec32b024e148c1ef84988263053c9c6411391f604c2041c3e7027901f60fa89250712194c3439651055e58a403e95b90bca0d6cbaa93d503da2b5425c811302ea0efc1e88661104a193c04184910b75020e157864f27aa020a0f6c389124a5944157807d27aa194cbaa81f50d0e0e940aa87c50c72045c08d809502ea0efc32781ed010707cc041961d062e26a44148b6083db12442d1407d871258a44929651055e194c0fa8687066604ec1d28155023a18e431b8117037e00a4013957500f6039421b83d503da0d2434786b7246e469c03e81750ade4b642eb8249066a0cec217827286770abc327962305da389c1d181f286674f5c1c49629124a594415781f51c6a1784a45833b0666193c4a2433b89220d12199c389124a4f5cb288345124a122403e8625128901f6492848907120abc0fa86530d0e01f2157c65303ea127c8619331071a04ec3e2811d078206fc27285b1004e025403d80f301ca02fc457960880fb0e940aa81170cf204740df802900fa01ec07980e507aa1c6c91b857308e107ce3279055212e062c0bf8fb728163cfa0bac6532aea194c1a48175124a0e7c12482af06660e441f081a52c460d240f982a11592294c28f88f883e70c741a481f3093e22742138d89187e5874093904483e707d4329868703e604ec0aa87c5023a06fc014807d01e6039421b8d1f0d1e05fc218965521120cec1a942af8ca61a1c1578347079e07ca1cfc653069205d40d289250d0e0aa41688439073e0abc22981f30bd60e9432e948288a70c7461f961d06ea439a21cc2d10552194c1a48175124a1a1cbaa8489042a4f5c9e98d1f08630c740bf907f01062f920bac1a5124a12444bb89ab02ea09ccbaa89c4885f12a42e3842f1312) (ReplayFast.packedGroup 6 0x43640849159082a0894a7d8889228e25cc7a6405380a611ec0288155008e016c0318c230a6227940e080e52d85018e02d85b91e9a455cadd804720c612c48a3840b091a17ec7de405ba2ae56ec23d8051008e418c0e781a90a623ef425891470816123480e8f4c80a3016c03180672e960144add406780b6451c0319155081a011c831909d00cb0c6c8ab406380c612cc34a84f900b601940ef915080cb13e466c847b285e113a031d5bb00a5016e02d941b00a7014c84e405b80b6011c27281230d2a53bc7a6817f213a56ec1e083f519b20f4420e405b80b63d344b9853080b70fac0aa804709ca14c40798b3b0426455426190632e9656ec2fd83c116ca3ef4b61848501ae11446948415290e0b648ac405982fe3d32023c04700a714448ab40518c924cc2023c09d2139011633a8b64806f53cc09d84b505be137ca6b4013888e4f22000c05b1d32014401b8e2100a6383c07c80590002011474880430a7614e400980750dee1b0c03180872aaa375a009c06500b63a640288001006e38840098e9b0332063c6fc8e37008e025c0668e9480cb016c74c8051006e38840298e0f01f2016400080451d22010c29d8539031201d437b86c3010e5554032405b80b6375c031c0530111016e000852b000201144af8e9080a70114748805309620564052800080a73a640228e9100a6375c02d8e3700a2000420f80371c42004c29d85370a6a03cc0aa974b00920b1c10980631ca2078c382870d0dba1e6427884151d3e0b647118e7d0b82397a031c21300a2016401b8e210086004c11a823304623a7c73e8e6b01ba0ce202dc05100b200dc71080430a7614e407f808b0d861bdc033807480a7011474889730001011e2038053008d016600080451d2200bc4b98dd68003011474880011d32108474b815d00b238dc02d8dd7005e022c0358df901ca012403181791c1d01ae01b8e2101fe062c05b40638a7214ec01b8e2100b238dc07f805b1bae00bc021808b0d861c4474b80df008a3a440008e990842004c03d82130da601ac2098e9e80b7000474c815d008a3a44075805b1c1e12c4aa2405b80b601660008e9900b202446eb806309f250ba048c0011d320114748941b0113060c707406380023a640228e912836383c01884211d2e00dc7108043002609c4a3495e90886084c6fc80db01123a54202877300c5022699a95670ffd01660228e9100023a6421080371c4201642618e9b099e3a54a70953b266a178cab494692ca9016601b8e21008a3a440008e992836383c07c80311d2e010c29d853900b21f9c37b86fb0d86024474a94e12a76178c07080f11bae595404491811bf103c60228e9100023a64a0d8e0f0062108474b80371c42010c009827128d2084c6fc80db24a103860228e91006e388474b80011d32506c707805901223a541d987e70dee1b7c37e870b0a6a104c74f8135284239ac7288819203a375a048c5390a6e095a02cc189008a3a440008e99084200dc7108dcb1d3606640cd8df91d1a03948c0887f0506181c431951d0766511a000c001006e388402c8df903323a6a02cce970002014402c8e0f28d201960c18dd680b313bc02c80371c42019471b8067831e3a6a032c1550822004cba582c700ce13c202cc189008a3a4401b8e21006200cc0178e0f1ca2375c07594691bf2062c71b95bb2e96040caf480910f8e12d408281e50559000674b80651c1e055420880371c42004c07a800101fe38dcba582c700b2019e20880451d2200dc710804300261e3c3c887950ed21b7c3c180471d2a105c03380a91676375c06a80f101ca49447358df909060a74b6540678f2e1c2c3cc80371c42010c009853b0a6a084c03381e301c239441188e6a81eb3a5c20880371c424a4c028c03700a2388205bc0db008a3a4401b8e210086004c29d85390d8602dc37b845708b604ac74a84c3266901960328e9a816f14ec29c86ce80cb00dc71080f908224ada023c5390a6e132c1f240458a7214d402280471d3210341e14061aa0a11dc0304047808a14e429a83c3016e3a5c212815d01e6012410980651c1e103c20180471d3e3a5438882d915821c1c73e813f1ca102de29c8535008a3462032c0450a7214d40328e9f081e0f0a052c50b1d45019629a8539008a0f0c21481590a7614d4032840b08063a5c74a80851cd6011c079871100922b043838e5103c6078416382550e7a375a035c0371c4214ec29b8159023e24f473e85b51cbd018e29c853708b60f8a030c4cb10d90166278805189923a6a022c7650e2e0114023c0371c4214dc206840b081e100c74c8e971d3e3a540ae80f302120b645608e5f1cfa170472840458e9e1bcc387877f0eba1da401a80371c42010c29d85390a6e011470780f908aa1b0416380870056011c71b80511bae02240528df92302115c1f18e95019a120474b4051808a00dc7108e0f0a7200d43ae80430a7603e43608047203a38da023ce0f02f2023402840458eba00d401b8e21008614ec29c804501ee040c36080591c6d011601a81550e9e04740238e9900c638dc80e8dd700d60184022406b8eba1b8c3a780371c42010c0098189035206ac74d8df91d1a035c445848d00ce09a474b8213052a39aa031c75d006e3884021853b0a7203fc3608059811a022c028cdf928d2375a023ce9b0e1e1e4401b8e210026))))) (q (q (q (ReplayFast.packedGroup 6 0xd1480280a72b224d343be83a90dc60674a99404180823f748088ff7269a0e8c80d4041805e1174020814b08221e141118219043e3faca698fe480eb00140159621008e58a4ab080a9037e035407280430032117402081c30a5a01d47738ef31dd2088c0a580911dc6064c9fd808f2c750246779814b1dce088c22e8041005609bcb168543011e0674776934d1c6628fc3d480f0811f206c18b880e80eb00acb1080472c52558405481bf01ca010c0028019038614b40c2808f068a029c7938f3d269a10441d48269033a02f4373879300ea130c26493bb1dfd023e0be8031000a00acb1080472c52558405481bf01aa0394021801908ba01040e1852d028e023c7858f11044658b2047c1850056588402396292ac202a40df80e50086001400c81c30a5a024411382230432087c7948f211e623c649a681f11e5612e40ce808e812300ac0e18147030a00c40029621008e58a4ab080a9037e0354072804300321174020852d01be4eecb1681c30a5a024478240df8082130c0908f491e5a4d341d18f50803300ac00c8ed71d9a3b540be81851da23b649a683a31db50066015818702fe060c7b78f671eda3dac9a683a31ee1001601581c30a5a010c0df80f301ca0354b1495610152011cb10800501be006476f81831ee9037e81281831eb5006602084d10272088c4178945005603ac77a8f5f0062061420895a301be0ba437a934d09863d4c9dd8f07032e0062075c4d1027200ac4a2818701be4d3407540058056070c29681bf01e6039406a96292ac202a402396212e9604ec08e810901f600142d140fb9dbe05fc7c94005805200ac0028f0701f63c4a002c005005e05fc84490a90446052c20882e90986040a084d0a502fe3d6a081c005005e05fc854903907b2052c2088102820b00ac24840ff8056010c8f981c3073601f435c40f78782193a078c3d72b720f52034c19d0921010e01580f1008601a4b1495610152011cb02974b06ce03d651f80a6808700ac0e180f100d214b40df80f301ca0354b1495610152011cb1080f5027604748f98045005203e407f851101ee04ec0218f0f1da23c4477d841103324ada021c13b01aa00bc021902f1ef240dc81a8223008211740a5962c808700ac08284c9008627b40cc8f8e820b00ac7c8809183321242021c143008600bc06a84c9082204841e2848d044e02447ca40ff800a03fc8548f13214a422481c814b005e1044111837f02071e14aaf90a281ff00ac0bf8f071dbe03ee0c5849081f3168c07c8511212903e607980e501f247440bf909281f310442888f8b1e1a123481840f5ac0a0d12078c02b037e03cc07296292ac202a40e18047267a03d407c80f1027647cc1008045096202846ed844f135217cc2df8cb281f300ac0df80f30a62070a07ad33d25e635ca078c02b2c5206fc07996212ac24cf42d380a91c5a011c4d485f30a1d01967e485bf0296019494240ef9e8e060c80740eb87463d4a070c3a3153d037e80981831e95011e015804681bb325400540db8b7e340a06cc4b90942383206bc2791acd03361fd803a817312c4a0d8f1729e63c243ba852b07b63d8c0c780b9084212c40ac89e12a7e177c16040b99ec614ac7ae8de70d42330426c8e391eb24c0c22c8d02815f02bc225873e816f0aec34c888681670b6c34c401587ea005427240a5893a14640d14091894601e46e0857907a246c408d865704b212dc2ab8677052100e60428038811f264c18b89de8117194c04286870e82022c20f8116811b070cb1481f51c69022e042811d23e600a42518436810b0214b6d835d01161f94626408b810a1f940d2943d17c502260b4891514a50216b6d834906ba1f9492e80850112022c6278169122a2f92045c0b1048a0dc4a1e947917bd022615f8cf2810f09040b140858fca02c415e80850fca02c425296230015007600e81c2810b5b6c1ae87e50b96192434885bd24420cb203dc46d03dd006e0c4801a80eb0524278406b824a13f2028c63100a100fe319803e80d31adc0e140678d12085200ec01d039d0196203830e80c71a2c161406183620b5a02fc021086901762b5846280b70adc02d8fef05fe3f5202dc2fd05f63f4202cc4f90781015e1db86da80a7056471540518c6e127c341404d81ca06b493a4049811e3812023d3f3037d004e009847d203a1352009c05322a20554ac3804900a64544009909d2b760144023852b2a22308c4f681ab0076233405c40498026427402385fb2d85004e02390630026063c8ab4013808e418c07f805322a203cc00986d7008e418c8aa8c2300e9004e009915500a61b848a8401380923ef40099147081a011c03290628027014c8a8801300b10126023906301fe014c8a8808d00b6017402f805701ae03647a690ff009225cc8a3404980a645440aa808522b213bc37e875f0e161c5c37b80f3008e418c02690d900c2453420c804900d208c489396ef217e072c2a392e904c60a942cd40618ace0182026c05322a203cc0aa804720c6010c752804d045610648a683b100c21b0c2b281c9041609f413b844101dd016e046804720c6051437d86e90dee03fc029915101e6055402194e504c6016c87f808522b24f1485f82310092107c20c9147229a00d41d8806101661b0c2b290d90392082a02dc04720c60514374805322a203cc0aa80432a2a) (ReplayFast.packedGroup 6 0x6f415d81d7009205bc0b681a7004e0cf400c40498c0a481a00cc6490d6e03b4a2c852d0a5e006402282c506d6024c0404019837a1ecc35b80ed0312516429780550092340c60383731ea6405c1d0851500310126901804880ab06f40eb81bb0d6e03b4296852f00aa026c9fa8619014e0ff433a8252814f1adc05386b71a0636ec3bb8b24813703b417a809b15821394040409b8136029e09780ab1981026e7a081832011015604982f509a2321c0f482c10b3e04bc200805481270b849b681d8812300940de86b7002214b4297891f0056010e324938315f6093c9a19253058a3302012c1bb0d6e03b40088043233e018c0dc83dd004a008404c8299023a0b7c1a34063a9ae04ec33a81b480871adc076801128b214b429781a703525d2cadd901d0c920aec022836b0102479c17280632402044c02182a724a615840068a631b7632ca040c06b0b7e006c686406b80d6414c82a84c7209d01be01589a880c709243029453051d018600882490c0a57e40f481eb28b21814342820d1b61009e15d8cd680470aa46e2859300f6146484b8fb703164152008c3930d561adc344852d2ac24d8c0088023004e5814002807902aa12e40578344804f0e4cab09363066e5d2c013402387260044ab093630d6e4cec0118337004f4074b0280f48047004499d83932ac24d8c35b960506ce15da008c39100222ac41c9956126c658a429686a90d561a2432482bb0d2e019c013866d110e0bd419b833500461adc03084e50b9e2512011d53d27ae008c9b8809280c30eec66083f907ee380c64b8252804f0e4c354869705760e440088ab12ac24d8cb14852d0a5e1aac35b86890d0212841fb8027066e571c6f08cd7016e15ec0aa844f0b4e5884678800d196616fc6dd88b5078a19ecb2385231f91009e1c996290d521a5c15d80810c92019c1c88ab12ac21aac154806125ca009a030d3d70f8a0182013c4a10d121a041fb802700ae271c6558d1f02fe215202bc44f07a216a499982511b75009e01384ad18fe05f40c18f0a804f113c6594011872655849b196290a5a14bc1c886a90d561adc3448457004e192415d869700ce015c3408063094209341548e0900de592423884751ae20b9c64b82f505560554008957904c2003419080d5120a271c07c8cab1a3e15c425f817f0f02421cacb902e80df1a24340936301ca032cabc809b05ea174425c8c93283a044202bc3930d2e58a470480570093113c660402787261aac35b8027009206fc07281d08093009c35586b703a20e4403c8027072658a429786b701960124660402787220e4c01395612c5214b429786ab0d6e2b5403780790122032c99180991c15024625c964908ea11cc21d80fd0cae0b141dc836728c101be1c88393004e14b425c96290a5e1aa435586b7037e0394b248471115e11d423983b30876195c9b4810f06ce01ba013d5612c5214bc35486ab0d12038c0aa933b0e8204740df8657004e03946e082092cca35c2045c2010a620554045933a807b192401e40178502181c00b89b4811f313c5f2847f08d101b603684e280e7309c0478c2d183201cc35b8c2a80e730a460c808f185a4cf4612859f0b1202446148b61063a01ca048c6491856023c616975517bd023e05c8091134a1a6c047409181221d4405383690fc60d64b4840a781221f5405385eb18561f8c09b82a1241e160c614964b184a19dc9d880c317e2031c5e640b996c200ac4d2834b1851029e01586490d3600ec177835d2b3e2f7a048d1950bd657ac4d2836306e22f341bd8ae50f3602445f8842d2936146c310851302c209d2048d1952e0230342f595eb134a0d8c1b88bcd06f62b9412483690f6a0a046128d9108662f7a047cc29185a197c6138c890fc5010e178823b091d00d60ad831d26c6538c15d9561045a57bc1c79463051100ce1b28012805f029c0188033006a3fa40178ef9011e10f4021408f84ba53444904043806200cc01a8fe9005e3be4276891b12be15046ec4035808653c401a40438066010c18e82e300260b940c0901d20f5010e019802f1e3e0b9418e4035805e00d40478f57017a029c01580910ab2055405c92a70085023e053808e817b029c0178033011e3c7a053c0851241024601782f90276023c7928f431e120bfc44b408f805613da03ec02b138a53444ef4075893e1ab2034d43726c9011e03e81c28087204c70881a480330cbc2a44005805658a4ab081bf0152001400c804301e600acb1482cd24ba023401640438032001401596292ac202a402396210a1e010400584d50c220382020c04102fe05f477c40419fc6060c78b4019800a00acb1495610152011cba58019008204140bf8f428083124484c4019805658a4002813b2e9606fc07295610152006481d8f97033242aa00fc193031e3e1200cc019031605fc7704019827605fc7844005805606fc072800500325d2c09d80ff0082007c0cd819d032a3de2020c02b038606fc07980e5008614b40028019027647ccba580f7115e58a4ab080a92cae271c03e835f03890066002802b008606fc07980e52c5255840548047003201047788f3b1dba05f40c28f0f01de4d340348f4e808300ac0c3817f0306403c7ed8f7320064d3403490188033001401581c30a5a010c0df80e501aa58a4ab080a9008e588400c845d00ea061c0bf81830082)) (q (ReplayFast.packedGroup 6 0x18ac0fa84b680b7005c02486492b3e188a024c057002e2f4418a8377009e4f844da864b0cbe00441a4919b05a601249fb858300b6079c02fc51f0175016e01d971d292e08141f682c0809f015c00b8bd106ee0c5432f8c8b0bc219443d4834923360b4c0278b712806200cbb6922707d226d428b95ed18ee0a044db404f80ae005c64587a9002202b40fa94850c4501261bb87eb0fea46548da976d244e5d3c1f489b5136e0a0401d4017877a016c1b4837d002e0124039885300c1012600b805b06f60df402f824904da25fa00bc06300b617742f580570022005c5ac835510a601cc3d4828b00c9005e031805b0bba0a842f580570022192402785c52356005c40287c90092183c2c88072809f016c00880570bba013c032c805002d018e02d837d06d2177402b8011047a013c402805f00e6214c00b8061aaee00ac4c8405f809e20143f9805b06f60df41b485dd00ae197c0088017104e00ac248897f13221934baf96830b06269c91b94d300c5005e91a837b06fa0b4c0d0803b06d2197c28d8017178d013e02d837b06fa0da42ee82a10bd6015c00886870f92183cb2585830b2201cc2f086510f5248dc03089b505a6068430085d700c6534c10382eb05ba00ec5e28677292e013c368805e80c718046d8946480c348dc32885e10d0e209ca69802b134e25fc4cf86012e3a15fc1e696770cc1016e15084f328f2202403991b524821ea202bd43d06e2090402b85eb054213cca3c880500e601243d44057848250f44d483270cbe00ec26180c72b5e2fd42f885f9185e14f4573405595a60c5c015898906fa4afc32f96e3277e147c4c440498bba0d240b34045ac7201c2021c0c106a20c0201ec6b900221afa00cc9c500322844507803d0bca52f416a403d9372271450780191422179412f89768033283c00c803d010a0f8201ec019058e01f2019d6292ac2169a018d7771b8d009e7008032804b0ddc18a8106804701ec005401b9ac2004635b8011004a006c00c81a5004626a418a965b1415006600d802500221adc00c8c3d0db22b1a00cc019004e2954b2e8978804f597c120834d0542058c4d64019803203b40138a551c02246401d96ab1459009eb2f8241069a1774150802b0076192433a96ab0ea601d49988aeb0566480c1b68a090651006e01280110d6e1a2464e8019003632845358bd505420c547008365005600ec32486752d564d9499882a90166439200dc6b70022328401286b70022327400c89bb17aa0dd401386490035009e00886b717aa199418a8c9d14d60a8418e8a3306c22dd489183a70002193415a850d0eb1008e01d84f901da1a24015803b0c9219d424f80450ea64d949989203016600f4094945880370094344801b0106004435b89bb18f6049c0b28022804b004435b8c6d0d6e301c01380250d6e5dfa013c6b71ac5009635b8d6300220094b55803a804b009435b8d5f0856301a012c6b7002231b435b801128b20e546b1834f1abe301c63689191651008e28c81732071006e0348044803313e405040118022006404e801b26b202449ea401b8022006404e891f0a5a14bc35b81bd0056018c02140198022008c01582bb00360d04aed81a90031006e0088023005606f435b80ed003646042d0401b8022008c0dc8019067a181414984bd00910066008802300321adc076801b0a5e00940d2831518710096a2c830d0552009418a8c3119320324b278fa4804b2bac61e8a55053608fc2ee8c330cb2592a00dc025062a006c5fa402580360692011c0110a5e006435b80232c525584012962300aa009c123803100c22fe418a8373034a27446188177208d00c635b8011003214bc2968023006255e406a830d28b209bcb1480252c4601540139561048e083c1fc84e50b4e366c02d806513520a6c02b4065861a35f40e98593062a386424b8a0480b7139458b830d15d60c54433898b165e148c032403180220064186852f28b21adc296802304de58a4012962300aa009cab08247041e169c6cd83f9203a0b1c033806b15d62c5c186805b1afa00c40a381831c62113455992510de21152035c6b700220064297852d00465164b1495610b4e09bc0129623203a0154013824707f2083c1868d9b00ce139423080c100ae0d446be405793520044a2c86b70a5e55841379629004a588c02a8247041e009c1fc901d0b4e10fc06085cf00ae33c42c4851d0a2a279a033cbf9162e0c3402d8d7d0062051c718844d0f09018656f83151635015615d8019061a21fc2fd806105e9009600c86b72c09008e040919f2c0a58fc9c18afb049e54f492989c7001a0bb200cc0110032015432482bb00ce009404083472ac217349b18022804b006402a864900ce0044296852f0d6e5584b11802526c6091caed80610bf6208a012c87f28b209bcb149561004e0fe49b1820f09ca16fc012806b1625015600c801100aa4d649ea809d0123042c33a9731068d015618e801900225164296852f0d6e1a2402a80810122008c2e686a7068e18cc32284e72c520e941fe84bb01b5008e8cf86b50cea008a048c6031c9e11d2040d19f01ca034406586030132591202ad4592e9601548c094692a72541c1ce841a80ab51641379629004e0fe4272806b0b7e3442013d4592a7235ca012c3f909ca01ac2df8d0b17da433c4e640198056004404881a9004a) (ReplayFast.packedGroup 6 0x290418b802b04e600dc3aa940314ad0116000801b06ba0044022803f0d1e1a341a4801905422e1418b83af0eaa500c5f4404580020044677403f80020044677800100360d7400c80110a9a00040088a7e806f5d3c52b401b8002004400d804914fe004400080190f52006c02480372aee0da4016813706b2338c15082bb0d0e164438f81db05e20c341d3875506de19743318681078900de00d80c50036012434381f50ca600dc31c83a515a900de329802b0f5255d4ba5808c80370004008801b2b7233ba00cc0010022359400c803f006e40740234037802200046b28019007e069401b8ac9054207d467980952c4600140a7815501ee04e201bc35d006d00fe02a8019800200446b28019006f56e467940198002004465181a5006e00645648017034900de0668011000200dc6988349194635940d285b7187e36fc38a804519e500de066842d034a17b422b8001002235940fa83c1218604040a680110002359461f90c3194606943438839007e55ac3a48dbf0ba614dcb9e40018002069402b8063006e57c45e9403780be015c0008063034a018401d851b00b6115c027868d0bd61a1c40287c9245e11ec06281f526620f048618bd3006e01340d7915a80c30004031805f034a016c150804f069200641c2806080c7017c00081a500b60a84027834907f600641be8061a36e221202fc04f0002069403083fb00bd01860308001034a015c62e806300bf017c00c40638002015cb1c8c4e80c300040d2805b00ae013c1a4805f00320fec62e82d300c2145c63c8063136a16dc635406386f617ac9138325100a08846464061ab8a0b4a02fc37d0002069402d82a1009e0d241f8405b80ae013c3478349000206942f58a6906ba0f84015801900b62a2c02f82d12332294a02fc38314f5016e29388f914a5015e02783490002069402b82a10111015e00081a5009e0d2402b8a53069205a448a405786e217ac12084d2809f00040d285eb009e006401586492b3e023c02ac2030055013e00081a500aa0f84324959f009e0d6453d4055800206941ab8049009f0df42f595eb101246d405883aa809356e40624017869e0a8404340018092005c000804f14761924acf8a78809f197c0008049002e013c02a8a292dc6200c3d7837b12761ea43f1864b04965d7cb5784ef0e6e0dec32f8a51050a1e3424d8125098a5c6455040558f521f8c29a865f14a20c541bb93e11572015451d82b500ae160cbaf884d0fd64654399976d0d3e0c1c3dc85f7099a07dc54492331541015e1bb831527c22ae432f805710065db434f85f71512145c9d88aa080af0ad41bb831527c22ae4325865f0e6e1ebc14283070f724e5c262973a80ab299c52883770f521f8c18a93e115721804492962f00aa05844ba93ab1541013e00087790093005c3d4800100920dc427987e30b2204dc401865f060a05d40274049802e1ea400087e3026e012402b805f00b6290a02fc31506ee03a202dc5912bb2197c1b7962f100657c450b40578056012600b87a900021f8c02b8049009d015e00b87a900021f8c324959f009202c4a3c4017802e000434794bd00ae299c1a48a43062a57c41bb92be80af0004a1e8a51002250f400b868f297a0d24000805700b6572c10d405b818e291cb1c8a4480af0dc42798809236a50f4bad8a16802f00ac347868d0692000402b80170092013c3f140579476016c4ba404fa8f20f2c074404986fa0b2200bc017009228c41a5896880930c54af888031012500c8da974f12cd005e51d89a912ea1904a0187552e9d00060088017009200041a4868d0d1e0d7401589a90c82013c02f83770cbe500c3aa8803004a5db434f922714060e642fb89cf0b6e2772027c057009e017e02f8996809f013c4fe805b8a3e2dba027c3770cbe14d4a5b87ed050e126c395872d0e62465439987550fea5db43c68025042e0e640928a0309de5c62000c049002e00443d480010c9252f4492959f0b7a013c02a82030732270cabb8369277e20248da89a9062a009202ac6bb0cee15f442d404f80920004abb83690f52005c32f805b00e6369402a83150be2489c30e88090aea46d40278b3e80b70124000957706d252f42ec82bb002e197c02d8315185e161c913405b80920004abb8369002e4f84324959f19c9015602480012aee0da43d4801700e6369418a94e9244e2014404920b236a1b34097804fac5e27f4012c3592e9d00063d48049002e197c18e800100aa015c027859f00b60c5c1aa949f22424494097838f00de0ad40308929124e27f46d285f1244e163c8cc80250596200c14f8145024e1ebc3174061856a0d5418b80170cbe4f84a5b87b109360efc6aa81f50b2d016e5b18bad17620c549f040578c9619345d6405586ee01ba027c017009e015c1aa949f00a9015e32f8b6315a60c54b67404f802e1ea40008049009e194c1c340018a6a00041aa8bac809f01241c38017009201bcacf801103ea46ac2e285bd0f52013c02b8a39096e4cc419f849b071e0e649df880310922e0202bc0bf068608142c0404f862a197c31c8677022e0cfc05f838f07324efc40187370f5e4fdc2c1857f03ee1ee41848b9f024e265a024c01700ae197c0088bd1062a0ddc02785350a8a192c9f089b50092016c18e8b7126f652dc1aa949f03ba1ec424d82d321720efc300857d015a))) (q (q (ReplayFast.packedGroup 6 0x5c1be851f22c5007e0b98004801313e405c400580365584b148017001200840c7819300be070c030801f11d214c405d803d015e00147be40218042053ca1b96292ac202a44a240218042005c00d8052804351a456289448013002400d90aa8013006cab0962900be4d8c032814f11d24f549ac9621005200840869099009e02dc004867700650196030801b017e005a030c01b158a51a4020404fa14e013c005405fa3b61a2c344801700be3aa4723837d0c11017e00b805f032a064c0c78e25009a37f202fc0171c76066c0ce8e1f009a37ba028c6bd0b2a2f3c005404f92620002002c14f000901260ae8004808702bc0624039802e00c6008801b071e006200bc0890086013c000808501662a3a008c01b0179003e00d869b001e010c00d923f002e01cc0558099002200e401f8165085a1474047819f2981005e00d800104c6005a012c63d00a1004600891dc801f0264a0040018106006c007806500d60004038838b034a00c401293be8003003c03281a5000201ac018837722c60e3c05e4025901246d418a8071004a0122007c03f001d00c6007803100d2146c032803f010500c6007803100ca147c0418071003601ac1bb81a5062a02c4030801500be1c9c40491b5037a0eb4284809480c306bca9b8035017900c600792f30022020a007c06b001e019c038803100ca0e4c011808280631a6c03380a700e1003e007806500de01841c080310661003e0338071001e01a403083c900dd019e0c4807d00ce019203ec06f0a4a05948bb4067810601c44d4806f024e008c1b4806700fa018401880a50349019e034806f135201c4291802306d2049c24e842d01160e4403380b50ef5022e24e812700c200c40b593a70e6a184c0d2406da3aa073433b83f300d901f600880c280f7458c7e6819720ed01e671692ed02f5015e16084ff014d010e03e812d01120044021808b00e24cf403c404380ae1814038812d00224884050931f025a0044021860524420244046807b0792022204dc1b50135024e0498697007900fe01f8022818b00f400940c38132477205dc6490321016e1c9802280870e44011c01125fe0044b87802300860044357970f0176030c033806900be01bc02d89a88187010c03840a384764d8a021c0112e1e010c011c6b1004600ea021c0a32c7e010a051c011017606249e986b100225c3c0c480c5004605ca021c0112e1e028c01d80110085028e00880992802037203cc07906f2021204cc0230722030c00880bc8087164c00540238186004491f82a9004619d4061801100864f5431c80bb014619cc06383c70131031eb08821081330174055404380464f948f04023818602ec00880230ce619d4720816f0d660aa4005804327ca4fd40a8936d019e0ff41e3800d203a026471c827a8087030c00882a90016390405d867312b206a404c83c72e12010a04cc0230a2a0e5a021c0c3002239040d481bd0262002c35985bd004619cc33a862b052e0a6c1e381a523aa580c04c80432d5e0c7a04cc0c3002219cc72081a9078e475404c88cc818b4f540c640c38cea0cb205dc0112a55028e05d9313068d008e33a80230722006c97f40238036008a02dc1f90bea04f2029d0ab20ee062c7e64043a49255e406192cb0a5604cc05180a700a656ec80e933d288a113c28183fd0552016c0068042818755e492481a9026503069eb8040817f40ec0cc8f96817b025415e40bb8492034a018c061057201aa000c001006102e600080d6816f0004b0240b38002591a051c001014502c60009776815f000451f40ad8002301a055c00115d5029e00082ee813f0004681409b800222fa04cc0011045025600092e4812700041b24091800227b2047c0011661023600089d2811700044c64089800226b2043c001158d02160008a0e810700046ce40818002359a03ec001142501ee00089ba80f30004503407380022ce2038c001141501be0008d8280d7000461c4069800234b2033c001169d01960008dc680c7000456540618002327202fc0011b71016e0008cb280af00044e3405580022f9a027c00112f101260008ac2808f000451240458002380201fc045007e004499e92f30cea58a402396c700f2485c9ac4047ac52516cb634045807e004499e92f30cea06bc27296c7083214c201fc0010022488401f815f1c72179a01fc0110726006201ec00106cd00e60008b1c806f051409040278002295200dc0010079006601380018036000400c8036803700ac00d40378d7a0212011c2a90045006e00081c280330074000c01b003200040fa85308033000400c86530071006600c801b800200e200cc00125d600640fa801b01b212ea00dc0010116000404240198002497200bc2a904b500060088001003632a40008017003600442e940178a5a005c3d480370002006c00c8011018a521415f4017806e19241508001003600640088017007603140fa93310ad20efca3d87ad255617a42f6852f0fe621043218be926822fea00bc00100360064008863b0542000400d80190022005c64885910c1205ccb1495612c4616a484540378002006c00c801106be1ea4024854c80370004008801b018a358200dc01b06ba00ac01b974b008d00de00d868d0d1e0d740fa8037005612ec2978047013e0ee201bc00100360d74347868d06920064008803f008a) (ReplayFast.packedGroup 4 0x1e001852b0056001c99e80a7001600340d5809d035247049f484e52b7610641608615005d00360038003267a029c33b81bd037600ac00680150c7a0094060804108921cfc3008312802b00ac34b80b8801b1aec00c400b800e000c99e80a70a56006433b8003037600ac0c482bb0d2e1aec01c809b094e0094446816f26c601b417a4007800e027401580192d2a0042003c0030a5606f40dd800726c6028c9fa94e3117208cc018800b2db20042005c0030046029c272802b0c920164b158d4b22ca41e487183030159001e0c48039000614ac0de81bb0056192401180a727d2139420c82c1000e12141f784670372005411591d5127a002c17a95bb004a5034706855d125a003200ac05d00a9001e001852b0046029c272841905824fa4015805907f200a4446805d0159000e00e832d0386001c0d481ab034e000c079802b2862077cb5b943f038e01dc00a81d500fe00be14480108007000c003c047038600ac35e969528665af40054003838600ac32481a9008e1a2c15d80032892530c64184d7000e58bc0284003808e407435e81c30352000c0d581a7005609743e7802f039e130c35d804b2d6e21ec4098a6505ee002c0278e290546039c01b913c809f000400583a30365010e19b803d80f61bac7e0819920d100ce00d80428043)) (q (ReplayFast.packedGroup 3 0x4c004800300160014006801103765054b4a400d802a0202002c0090232003400b800526b605c404b803c802b00149ad8020801b001c0019733014d002e0018007003e00ecb9980b88013001c00185310012027402680050266030427c84db1b02165404f40098006001c29880490016005c004805b001a015a004c017000600ec01f8008801b000c0de80070576075c47a8078801705740c4801f000a5584b14946304e20032003c003000e005c295801f000a0274222800b002a2b54a25803319ae00343058092802b000c00a8485005900560058007002e007c2228005013a4604006c04309a9002e003901d0009) (q (ReplayFast.packedGroup 1 0x14022835900660d240078063017a021c013962f062a005c28f80352281001600980090066192416f80050d12003c00f803b00ea19d433640058066) (ReplayFast.packedGroup 0 0x1003600140048007000653ccb9994d6800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30294 : (runProg 6 (evenMask 217) (s30294,get4 s30294 0) p30294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h45 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u46 (R u45 (R u14 Z2352 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2355 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2357 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2358 14) 45) 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s30294 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7119,(R u1 Z5 1)⟩,⟨Z944,Z5046,Z944,Z944⟩,⟨Z1818,(R (R Z5468 u42 42) u91 91),Z1818,Z1818⟩,⟨(R u117 Z2845 117),Z6074,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4302 u124 124),Z7333,(R u68 Z172 68)⟩,⟨Z1167,(R (R Z5138 u42 42) u86 86),Z1167,Z1167⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5568 u48 48) u120 120),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R Z3075 u64 64),Z6497,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4582 u42 42) u62 62),Z7654,(R u65 Z415 65)⟩,⟨Z1353,(R Z5233 u62 62),Z1353,Z1353⟩,⟨Z2275,(R (R Z5714 u42 42) u124 124),Z2275,Z2275⟩,⟨Z3465,Z6755,Z3465,Z3465⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4923,(R Z7834 u111 111),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1566,(R (R Z5359 u38 38) u120 120),Z1566,Z1566⟩,⟨Z2665,(R (R Z5811 u120 120) u124 124),Z2665,Z2665⟩,⟨Z3691,Z6910,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4124 u86 86),(R Z7151 u64 64),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5064 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R (R (R Z5492 u48 48) u62 62) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2921 57),Z6193,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z225,(R (R Z4362 u62 62) u91 91),(R Z7369 u64 64),Z225⟩,⟨(R u32 Z1197 32),(R (R Z5161 u86 86) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2117 121),(R (R Z5584 u62 62) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6562,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4665 u48 48) u62 62),Z7688,(R Z491 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5270 u42 42) u48 48),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2418,(R Z5741 u62 62),Z2418,Z2418⟩,⟨Z3536,Z6806,Z3536,Z3536⟩⟩,⟨⟨(R Z729 u16 16),(R (R Z4956 u42 42) u91 91),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R u32 Z1607 32),(R Z5387 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z5851 u48 48) u124 124),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3738,Z6971,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4178 u86 86) u124 124),(R Z7224 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5087 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R (R Z5508 u62 62) u91 91),Z1954,Z1954⟩,⟨(R u121 Z2942 121),Z6270,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z316,(R Z4478 u38 38),(R Z7556 u64 64),Z316⟩,⟨(R u121 Z1279 121),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u110 110),(R (R (R Z5670 u38 38) u42 42) u62 62),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3317,(R Z6662 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z548 4),(R Z4701 u62 62),(R (R Z7731 u64 64) u111 111),(R u4 Z548 4)⟩,⟨Z1496,(R Z5300 u124 124),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5769 u42 42) u48 48),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,Z6837,Z3586,Z3586⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4993 u38 38),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5416 u124 124),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u117 Z2739 117),(R Z5868 u62 62),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3793,(R Z7008 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4238 u120 120),(R Z7254 u111 111),(R u4 Z155 4)⟩,⟨Z1102,(R (R Z5108 u48 48) u86 86),Z1102,Z1102⟩,⟨Z1998,Z5541,Z1998,Z1998⟩,⟨(R u57 Z3001 57),Z6410,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4539 u120 120),(R (R Z7631 u64 64) u111 111),(R u4 Z353 4)⟩,⟨Z1325,(R Z5213 u91 91),Z1325,Z1325⟩,⟨Z2235,(R (R Z5695 u38 38) u124 124),Z2235,Z2235⟩,⟨Z3375,(R Z6730 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4730 u62 62),(R Z7794 u111 111),Z599⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5321 u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2610,(R (R Z5785 u42 42) u120 120),Z2610,Z2610⟩,⟨Z3635,(R Z6877 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z887,(R (R Z5019 u42 42) u62 62),Z887,Z887⟩,⟨Z1787,(R (R Z5449 u38 38) u91 91),Z1787,Z1787⟩,⟨(R u117 Z2784 117),(R Z6018 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3833,Z7066,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7126,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R (R Z5051 u120 120) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5472 u42 42) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2871,Z6094,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z176 1),Z4310,(R Z7340 u111 111),(R u1 Z176 1)⟩,⟨Z1176,(R (R Z5144 u86 86) u120 120),Z1176,Z1176⟩,⟨Z2061,Z5572,Z2061,Z2061⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6522 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4601,(R Z7659 u64 64),(R u65 Z424 65)⟩,⟨Z1366,(R (R Z5251 u38 38) u48 48),Z1366,Z1366⟩,⟨(R Z2293 u124 124),Z5719,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3491,(R Z6763 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4933 u120 120),(R Z7842 u64 64),Z705⟩,⟨Z1571,Z5364,Z1571,Z1571⟩,⟨Z2671,(R Z5815 u124 124),Z2671,Z2671⟩,⟨Z3719,Z6920,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4143 u38 38) u86 86),(R Z7164 u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5069 u86 86) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z5496 u91 91) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R u57 Z2929 57) u61 61),Z6206,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4382 u42 42),(R Z7389 u111 111),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5173 u48 48) u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2164,(R Z5654 u38 38),Z2164,Z2164⟩,⟨Z3244,(R Z6592 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z514,(R Z4679 u120 120),Z7699,Z514⟩,⟨(R Z1469 u61 61),(R (R Z5275 u42 42) u62 62),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2497,Z5746,Z2497,Z2497⟩,⟨Z3543,Z6819,Z3543,Z3543⟩⟩,⟨⟨(R u80 Z733 80),(R (R Z4962 u91 91) u120 120),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5400 u48 48) u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z5856,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3763,Z6976,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4187 u86 86),Z7232,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5092 u42 42) u86 86) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R (R Z5525 u38 38) u48 48),Z1966,Z1966⟩,⟨Z2946,Z6286,Z2946,Z2946⟩⟩,⟨⟨Z327,(R (R Z4498 u38 38) u120 120),Z7571,Z327⟩,⟨Z1290,(R (R Z5191 u86 86) u124 124),Z1290,Z1290⟩,⟨Z2196,(R Z5675 u38 38),Z2196,Z2196⟩,⟨Z3333,(R Z6702 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z561 4),Z4708,Z7749,(R u4 Z561 4)⟩,⟨Z1500,(R Z5304 u124 124),Z1500,Z1500⟩,⟨Z2581,(R (R Z5773 u42 42) u48 48),Z2581,Z2581⟩,⟨Z3594,Z6843,Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z5001 u38 38),Z811,Z811⟩,⟨Z1746,(R (R Z5421 u42 42) u91 91),Z1746,Z1746⟩,⟨(R u117 Z2743 117),(R (R Z5872 u62 62) u124 124),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3799,(R Z7028 u111 111),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4242 u124 124),(R Z7264 u64 64),(R u68 Z160 68)⟩,⟨Z1137,(R (R Z5112 u86 86) u124 124),Z1137,Z1137⟩,⟨Z2013,(R (R Z5547 u42 42) u120 120),Z2013,Z2013⟩,⟨(R u57 Z3011 57),Z6450,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4550,Z7636,(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5219 u91 91) u124 124),Z1330,Z1330⟩,⟨Z2239,(R (R Z5700 u38 38) u62 62),Z2239,Z2239⟩,⟨Z3386,Z6737,Z3386,Z3386⟩⟩,⟨⟨(R u45 (R u14 Z609 14) 45),(R (R Z4906 u86 86) u91 91),Z7806,(R u45 (R u14 Z609 14) 45)⟩,⟨Z1553,(R Z5326 u91 91),Z1553,Z1553⟩,⟨Z2634,(R (R Z5798 u48 48) u120 120),Z2634,Z2634⟩,⟨Z3642,Z6888,Z3642,Z3642⟩⟩,⟨⟨Z899,(R Z5025 u120 120),Z899,Z899⟩,⟨Z1796,(R (R Z5453 u38 38) u91 91),Z1796,Z1796⟩,⟨(R u53 Z2807 53),Z6030,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3854,(R Z7094 u64 64),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,Z7132,(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5055 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2882,Z6138,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4329 u42 42) u91 91),Z7344,(R u65 Z206 65)⟩,⟨Z1180,(R (R (R Z5150 u42 42) u48 48) u86 86),Z1180,Z1180⟩,⟨(R Z2077 u120 120),Z5576,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3205 u110 110),Z6537,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4609 u124 124),Z7671,(R u65 Z431 65)⟩,⟨Z1398,(R Z5258 u42 42),Z1398,Z1398⟩,⟨(R u46 (R u45 Z2299 45) 46),(R Z5723 u62 62),(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,⟨Z3500,Z6774,Z3500,Z3500⟩⟩,⟨⟨Z719,(R Z4937 u91 91),Z719,Z719⟩,⟨Z1594,(R (R Z5375 u42 42) u48 48),Z1594,Z1594⟩,⟨Z2677,(R (R Z5840 u48 48) u124 124),Z2677,Z2677⟩,⟨Z3726,Z6927,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4166 u86 86),Z7177,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5073 u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R (R Z5500 u91 91) u124 124),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u121 Z2933 121),Z6226,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z281,Z4398,Z7502,Z281⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5179 u86 86) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2177,(R (R Z5660 u38 38) u124 124),Z2177,Z2177⟩,⟨(R Z3260 u111 111),Z6610,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z526,(R Z4686 u62 62),(R Z7711 u64 64),Z526⟩,⟨(R Z1473 u61 61),(R Z5283 u62 62),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z5751 u124 124),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3570,Z6827,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z739 80),(R Z4969 u42 42),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R u1 Z1663 1),(R Z5408 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),(R (R Z5860 u62 62) u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,Z6983,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4196 u91 91),Z7242,(R u4 Z145 4)⟩,⟨Z1077,(R (R (R Z5098 u86 86) u91 91) u120 120),Z1077,Z1077⟩,⟨(R Z1974 u110 110),(R (R Z5530 u38 38) u62 62),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2977 121),Z6361,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z332,(R (R Z4506 u38 38) u62 62),Z7582,Z332⟩,⟨Z1305,(R Z5201 u48 48),Z1305,Z1305⟩,⟨Z2210,(R Z5679 u38 38),Z2210,Z2210⟩,⟨Z3341,Z6715,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R Z4719 u120 120),(R Z7758 u64 64),(R u68 Z580 68)⟩,⟨(R u14 Z1506 14),(R Z5309 u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2598,(R (R Z5777 u42 42) u62 62),Z2598,Z2598⟩,⟨Z3614,Z6851,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R Z5009 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5427 u91 91) u120 120),Z1755,Z1755⟩,⟨(R u117 Z2748 117),Z5966,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3806,Z7040,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4252,(R Z7282 u64 64),(R u68 Z164 68)⟩,⟨Z1153,(R (R (R Z5128 u38 38) u42 42) u86 86),Z1153,Z1153⟩,⟨(R Z2025 u111 111),(R Z5552 u48 48),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3015 57),Z6462,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4566 u42 42),Z7641,(R u80 (R u68 Z377 68) 80)⟩,⟨Z1336,Z5224,Z1336,Z1336⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R (R Z5705 u38 38) u62 62) u124 124),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3417,Z6742,Z3417,Z3417⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4914 u48 48) u86 86),(R Z7817 u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R Z5336 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2645,Z5802,Z2645,Z2645⟩,⟨Z3649,Z6892,Z3649,Z3649⟩⟩,⟨⟨Z914,(R Z5037 u48 48),Z914,Z914⟩,⟨Z1803,(R Z5458 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2817 53),Z6046,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3861,Z7107,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u120 120),Z7139,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z5059 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z5488 u48 48) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2914 57),(R Z6158 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4355 u91 91) u120 120),(R Z7352 u64 64),(R u65 Z213 65)⟩,⟨Z1186,(R (R (R Z5154 u42 42) u86 86) u124 124),Z1186,Z1186⟩,⟨(R Z2082 u120 120),Z5580,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3209 u110 110),Z6549,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z476,(R Z4656 u48 48),(R Z7681 u64 64),Z476⟩,⟨(R u32 Z1413 32),(R Z5264 u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u45 Z2414 45),(R (R Z5735 u48 48) u124 124),(R u45 Z2414 45),(R u45 Z2414 45)⟩,⟨Z3527,Z6794,Z3527,Z3527⟩⟩,⟨⟨Z723,(R Z4949 u124 124),Z723,Z723⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5380 u42 42) u62 62),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2690,(R (R Z5845 u48 48) u62 62),Z2690,Z2690⟩,⟨Z3732,(R Z6958 u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4174 u86 86) u120 120),(R Z7185 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5082 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),(R (R (R Z5504 u62 62) u91 91) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2938 121),Z6254,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z303,(R Z4410 u124 124),Z7512,Z303⟩,⟨(R u57 Z1248 57),(R (R Z5183 u86 86) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2184 u110 110),(R (R Z5666 u38 38) u42 42),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z6630,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4694 u120 120),(R Z7720 u111 111),(R Z543 u91 91)⟩,⟨Z1478,(R (R Z5296 u48 48) u62 62),Z1478,Z1478⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5757 u42 42) u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3577,Z6832,Z3577,Z3577⟩⟩,⟨⟨(R Z757 u111 111),(R Z4976 u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5412 u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R (R Z5864 u62 62) u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,Z6990,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4213 u42 42),(R Z7247 u64 64),(R u4 Z149 4)⟩,⟨Z1093,(R (R Z5103 u38 38) u86 86),Z1093,Z1093⟩,⟨Z1982,(R Z5535 u48 48),Z1982,Z1982⟩,⟨(R u121 Z2981 121),(R Z6398 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4530,(R Z7596 u64 64),(R u4 Z340 4)⟩,⟨Z1315,Z5207,Z1315,Z1315⟩,⟨Z2223,(R (R (R Z5691 u38 38) u48 48) u62 62),Z2223,Z2223⟩,⟨Z3355,Z6721,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4724 u62 62) u124 124),(R Z7768 u64 64),(R u68 Z587 68)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5313 u91 91),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2602,(R (R Z5781 u42 42) u62 62),Z2602,Z2602⟩,⟨Z3619,(R Z6868 u64 64),Z3619,Z3619⟩⟩,⟨⟨Z859,(R (R Z5014 u42 42) u48 48),Z859,Z859⟩,⟨Z1763,(R (R (R Z5444 u38 38) u42 42) u91 91),Z1763,Z1763⟩,⟨Z2753,Z5990,Z2753,Z2753⟩,⟨Z3828,Z7057,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4290,(R Z7292 u64 64),(R u68 Z168 68)⟩,⟨Z1160,(R (R (R Z5134 u38 38) u86 86) u120 120),Z1160,Z1160⟩,⟨(R Z2029 u111 111),(R Z5556 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6489 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4576 u42 42) u120 120),Z7646,(R u1 Z389 1)⟩,⟨Z1340,Z5229,Z1340,Z1340⟩,⟨Z2269,(R (R Z5710 u42 42) u48 48),Z2269,Z2269⟩,⟨Z3425,(R Z6747 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4919 u62 62) u86 86),Z7825,(R u14 Z657 14)⟩,⟨(R u32 Z1561 32),(R Z5352 u38 38),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2659,Z5806,Z2659,Z2659⟩,⟨Z3686,Z6901,Z3686,Z3686⟩⟩,⟨⟨Z935,(R Z5041 u48 48),Z935,Z935⟩,⟨Z1814,(R (R Z5462 u62 62) u91 91),Z1814,Z1814⟩,⟨(R u53 Z2821 53),Z6061,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3868,(R Z7115 u111 111),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,Z7122,(R u1 Z9 1)⟩,⟨Z947,(R Z5047 u120 120),Z947,Z947⟩,⟨(R u4 Z1822 4),(R (R (R Z5469 u42 42) u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2846 117),Z6078,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4303 u124 124),Z7334,(R u68 Z173 68)⟩,⟨Z1169,(R Z5139 u86 86),Z1169,Z1169⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z5569 u48 48) u124 124),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨(R Z3077 u64 64),Z6498,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4583 u42 42) u62 62),Z7655,(R u65 Z418 65)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨Z2279,(R (R Z5715 u42 42) u62 62),Z2279,Z2279⟩,⟨Z3467,Z6757,Z3467,Z3467⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z4925 u38 38),Z7835,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1568,(R (R Z5360 u38 38) u124 124),Z1568,Z1568⟩,⟨Z2666,(R (R Z5812 u62 62) u120 120),Z2666,Z2666⟩,⟨Z3692,(R Z6914 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4126 u86 86),(R Z7157 u64 64),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5066 u48 48) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R Z5493 u48 48) u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2922 57),Z6194,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z228,(R Z4366 u91 91),(R Z7380 u111 111),Z228⟩,⟨(R u32 Z1200 32),(R (R Z5162 u86 86) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2119 121),(R Z5585 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6565 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4668 u48 48) u62 62),(R Z7694 u111 111),(R Z492 u78 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5271 u42 42),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2419,(R Z5743 u120 120),Z2419,Z2419⟩,⟨Z3538,Z6809,Z3538,Z3538⟩⟩,⟨⟨(R Z730 u16 16),(R (R Z4959 u48 48) u91 91),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R u32 Z1611 32),(R Z5388 u62 62),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2715 u120 120),(R (R Z5852 u48 48) u62 62),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3739,Z6972,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4179 u86 86) u124 124),(R Z7226 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5088 u86 86) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R Z5521 u38 38),Z1957,Z1957⟩,⟨(R u121 Z2943 121),Z6274,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z317,(R (R Z4486 u38 38) u48 48),(R (R Z7565 u64 64) u111 111),Z317⟩,⟨(R u121 Z1280 121),(R (R (R Z5188 u62 62) u86 86) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R (R Z5671 u38 38) u42 42),Z2189,Z2189⟩,⟨Z3319,Z6666,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z554 4),(R Z4702 u62 62),(R Z7732 u64 64),(R u4 Z554 4)⟩,⟨Z1497,(R Z5301 u62 62),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z5770 u42 42) u48 48) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3589,(R Z6838 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R Z4998 u38 38) u120 120),(R (R u80 (R Z807 u78 78) 80) u96 96),(R (R u80 (R Z807 u78 78) 80) u96 96)⟩,⟨(R Z1736 u42 42),(R Z5417 u62 62),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2740 117),(R (R (R Z5869 u62 62) u120 120) u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3794,(R Z7015 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4239 u120 120),(R Z7256 u64 64),(R u4 Z156 4)⟩,⟨Z1129,(R Z5109 u86 86),Z1129,Z1129⟩,⟨Z2003,(R Z5542 u42 42),Z2003,Z2003⟩,⟨(R u57 Z3002 57),Z6414,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4543 u124 124),(R Z7632 u64 64),(R u68 Z361 68)⟩,⟨Z1326,(R (R Z5215 u48 48) u91 91),Z1326,Z1326⟩,⟨(R Z2236 u111 111),(R Z5697 u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3382,Z6732,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z602 14),(R Z4732 u62 62),(R (R Z7795 u64 64) u111 111),(R u14 Z602 14)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5323 u91 91) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,(R (R (R Z5786 u42 42) u62 62) u124 124),Z2611,Z2611⟩,⟨Z3637,(R (R Z6882 u64 64) u111 111),Z3637,Z3637⟩⟩,⟨⟨Z888,(R Z5020 u42 42),Z888,Z888⟩,⟨Z1788,(R (R (R Z5450 u38 38) u91 91) u120 120),Z1788,Z1788⟩,⟨(R u117 Z2785 117),Z6022,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3835,(R Z7067 u64 64),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3959 u120 120),(R Z7127 u64 64),(R u1 Z14 1)⟩,⟨Z966,(R (R Z5052 u62 62) u120 120),Z966,Z966⟩,⟨(R u4 Z1831 4),(R (R Z5474 u48 48) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2878,(R Z6098 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z180 1),(R Z4314 u91 91),Z7341,(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5145 u86 86) u124 124),Z1177,Z1177⟩,⟨Z2065,(R Z5573 u120 120),Z2065,Z2065⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6526,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4604,(R Z7666 u64 64),(R u65 Z427 65)⟩,⟨Z1367,(R (R Z5254 u38 38) u120 120),Z1367,Z1367⟩,⟨(R Z2294 u124 124),Z5720,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3495,Z6767,Z3495,Z3495⟩⟩,⟨⟨Z716,(R Z4934 u124 124),(R (R Z7847 u64 64) u111 111),Z716⟩,⟨Z1572,(R Z5370 u124 124),Z1572,Z1572⟩,⟨Z2672,(R Z5816 u62 62),Z2672,Z2672⟩,⟨Z3721,Z6921,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4148 u86 86),(R (R Z7171 u64 64) u111 111),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z5070 u86 86) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,(R (R Z5497 u62 62) u91 91),Z1871,Z1871⟩,⟨(R u121 Z2930 121),Z6214,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4384 u42 42),(R (R Z7396 u64 64) u111 111),(R Z277 u86 86)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5174 u48 48) u86 86) u120 120),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2166,(R (R Z5656 u38 38) u48 48),Z2166,Z2166⟩,⟨Z3246,Z6594,Z3246,Z3246⟩⟩,⟨⟨Z515,(R Z4681 u124 124),(R Z7702 u111 111),Z515⟩,⟨(R Z1470 u61 61),(R Z5278 u48 48),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u80 Z2498 80),(R (R Z5747 u120 120) u124 124),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3563,Z6820,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z734 80),(R (R Z4963 u91 91) u124 124),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5401 u48 48) u62 62),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R (R Z5857 u120 120) u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3775,(R Z6979 u111 111),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4188 u86 86),(R Z7235 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5093 u86 86) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R Z5527 u38 38),Z1969,Z1969⟩,⟨(R u57 Z2948 57),(R Z6290 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z328,(R (R Z4499 u38 38) u120 120),Z7576,Z328⟩,⟨Z1299,(R (R Z5192 u62 62) u86 86),Z1299,Z1299⟩,⟨Z2198,(R (R Z5676 u38 38) u120 120),Z2198,Z2198⟩,⟨Z3335,(R Z6710 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4714 u62 62) u120 120),(R Z7751 u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1501 32),(R Z5305 u62 62),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2582,(R Z5774 u42 42),Z2582,Z2582⟩,⟨Z3595,(R Z6845 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R Z5002 u42 42),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,(R (R Z5424 u48 48) u91 91),Z1749,Z1749⟩,⟨(R u117 Z2744 117),Z5914,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3800,(R Z7030 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4245 u62 62),(R Z7269 u111 111),(R u68 Z161 68)⟩,⟨Z1146,(R (R Z5113 u62 62) u86 86),Z1146,Z1146⟩,⟨Z2016,(R (R Z5548 u42 42) u124 124),Z2016,Z2016⟩,⟨(R u57 Z3012 57),Z6453,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4554 u42 42),Z7637,(R u80 (R u68 Z371 68) 80)⟩,⟨Z1331,(R (R Z5220 u62 62) u91 91),Z1331,Z1331⟩,⟨(R Z2240 u111 111),(R (R (R Z5702 u38 38) u120 120) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3390,Z6738,Z3390,Z3390⟩⟩,⟨⟨(R u45 Z615 45),(R Z4907 u86 86),(R Z7807 u64 64),(R u45 Z615 45)⟩,⟨(R u32 Z1554 32),(R Z5330 u42 42),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R (R Z5799 u48 48) u124 124),Z2635,Z2635⟩,⟨Z3644,Z6889,Z3644,Z3644⟩⟩,⟨⟨Z905,(R Z5026 u124 124),Z905,Z905⟩,⟨Z1797,(R (R Z5454 u42 42) u91 91),Z1797,Z1797⟩,⟨(R u53 Z2808 53),Z6034,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3858,Z7095,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u42 42),(R Z7134 u111 111),(R u1 Z18 1)⟩,⟨Z970,(R Z5056 u62 62),Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2883 u64 64),Z6142,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4330 u42 42) u91 91),Z7347,(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5151 u42 42) u86 86),Z1181,Z1181⟩,⟨(R Z2079 u120 120),(R Z5577 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3206,Z6538,Z3206,Z3206⟩⟩,⟨⟨Z436,(R Z4612 u124 124),(R Z7672 u64 64),Z436⟩,⟨(R u32 Z1400 32),Z5259,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R u45 Z2321 45) u61 61),Z5724,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3501,(R Z6776 u111 111),Z3501,Z3501⟩⟩,⟨⟨Z720,(R Z4942 u42 42),Z720,Z720⟩,⟨Z1595,(R Z5376 u42 42),Z1595,Z1595⟩,⟨Z2680,(R (R Z5841 u48 48) u62 62),Z2680,Z2680⟩,⟨Z3727,(R Z6929 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4167 u86 86),Z7179,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5074 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1900 117),(R (R Z5501 u62 62) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2934 121),Z6238,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z289,(R Z4406 u120 120),Z7503,Z289⟩,⟨Z1235,(R (R Z5180 u86 86) u124 124),Z1235,Z1235⟩,⟨Z2178,(R (R Z5661 u38 38) u62 62),Z2178,Z2178⟩,⟨(R Z3261 u111 111),(R Z6618 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z532,Z4690,Z7712,Z532⟩,⟨Z1474,(R Z5293 u48 48),Z1474,Z1474⟩,⟨Z2507,(R Z5752 u62 62),Z2507,Z2507⟩,⟨Z3572,(R Z6828 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z743,(R Z4972 u48 48),Z743,Z743⟩,⟨(R u65 Z1689 65),(R Z5409 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R Z5861 u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3783,Z6985,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4198,Z7243,(R u4 Z146 4)⟩,⟨Z1087,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1087,Z1087⟩,⟨(R Z1975 u110 110),(R Z5531 u38 38),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2978 121),Z6370,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z333,(R Z4510 u38 38),Z7586,Z333⟩,⟨Z1310,(R Z5204 u120 120),Z1310,Z1310⟩,⟨Z2212,(R (R Z5688 u38 38) u48 48),Z2212,Z2212⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4721 u62 62) u124 124),(R Z7760 u111 111),(R u68 Z581 68)⟩,⟨(R u14 Z1508 14),(R (R Z5310 u62 62) u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2599,(R Z5778 u42 42),Z2599,Z2599⟩,⟨Z3615,(R Z6853 u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5010 u62 62),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R (R Z5428 u91 91) u124 124),Z1760,Z1760⟩,⟨(R u117 Z2749 117),Z5978,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3823,Z7042,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4254 u91 91),(R Z7284 u111 111),(R u68 Z165 68)⟩,⟨Z1154,(R (R Z5129 u38 38) u86 86),Z1154,Z1154⟩,⟨Z2026,Z5553,Z2026,Z2026⟩,⟨(R u121 Z3036 121),(R Z6481 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4567 u42 42),(R Z7642 u64 64),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1337,(R Z5225 u42 42),Z1337,Z1337⟩,⟨(R Z2266 u42 42),(R (R Z5706 u38 38) u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3420,Z6743,Z3420,Z3420⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4915 u86 86),Z7821,(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),(R Z5337 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2647,(R Z5803 u120 120),Z2647,Z2647⟩,⟨Z3651,Z6895,Z3651,Z3651⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5038 u48 48) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1805,(R Z5459 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2818 53),Z6050,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3862,Z7108,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4109 u124 124),Z7140,(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z5061 u38 38) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R Z5489 u48 48) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),Z6162,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4356 u91 91) u120 120),Z7353,(R u65 Z214 65)⟩,⟨(R u32 Z1191 32),(R (R (R Z5155 u42 42) u62 62) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R (R Z5581 u120 120) u124 124),Z2083,Z2083⟩,⟨Z3211,(R Z6557 u111 111),Z3211,Z3211⟩⟩,⟨⟨Z482,(R (R Z4657 u48 48) u120 120),(R Z7685 u111 111),Z482⟩,⟨Z1418,(R Z5265 u124 124),Z1418,Z1418⟩,⟨(R u45 Z2415 45),(R (R Z5736 u48 48) u62 62),(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3530,Z6795,Z3530,Z3530⟩⟩,⟨⟨Z724,Z4951,Z724,Z724⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5381 u42 42),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2692,(R (R (R Z5847 u48 48) u120 120) u124 124),Z2692,Z2692⟩,⟨Z3733,Z6959,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4175 u86 86) u120 120),(R Z7187 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5084 u86 86) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),(R (R Z5505 u91 91) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),Z6260,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z304,(R Z4411 u124 124),Z7520,Z304⟩,⟨(R u121 Z1268 121),(R (R Z5184 u86 86) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u110 110),(R (R Z5667 u38 38) u42 42),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3313 u96 96) u124 124),Z6634,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4695 u120 120),Z7721,(R Z544 u91 91)⟩,⟨Z1479,(R Z5297 u48 48),Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5758 u42 42) u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3578,Z6833,Z3578,Z3578⟩⟩,⟨⟨(R u80 Z791 80),(R Z4977 u62 62),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u65 Z1700 65),(R (R Z5413 u62 62) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z5865 u120 120),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3789,(R Z6991 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4214 u42 42),Z7250,(R u4 Z152 4)⟩,⟨Z1097,(R Z5104 u86 86),Z1097,Z1097⟩,⟨Z1984,(R Z5538 u120 120),Z1984,Z1984⟩,⟨(R u121 Z2982 121),Z6402,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4532,Z7599,(R u4 Z341 4)⟩,⟨Z1317,(R Z5208 u91 91),Z1317,Z1317⟩,⟨Z2224,(R (R Z5692 u38 38) u48 48),Z2224,Z2224⟩,⟨Z3357,Z6722,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4725 u124 124),(R Z7779 u111 111),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u14 Z1517 14),(R Z5316 u91 91),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2607,(R Z5782 u42 42),Z2607,Z2607⟩,⟨Z3620,(R Z6871 u111 111),Z3620,Z3620⟩⟩,⟨⟨Z864,(R Z5015 u42 42),Z864,Z864⟩,⟨Z1764,(R (R Z5445 u38 38) u91 91),Z1764,Z1764⟩,⟨(R u53 Z2754 53),Z5998,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3829,Z7062,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4291,(R Z7319 u64 64),(R u68 Z169 68)⟩,⟨Z1161,(R (R (R Z5135 u38 38) u86 86) u124 124),Z1161,Z1161⟩,⟨Z2030,(R Z5557 u62 62),Z2030,Z2030⟩,⟨Z3072,(R Z6492 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4577 u42 42) u124 124),(R Z7649 u111 111),(R u1 Z392 1)⟩,⟨Z1346,Z5230,Z1346,Z1346⟩,⟨Z2270,(R Z5711 u42 42),Z2270,Z2270⟩,⟨Z3427,Z6748,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z658 14),(R Z4920 u86 86),(R Z7830 u111 111),(R u14 Z658 14)⟩,⟨(R u32 Z1562 32),(R (R Z5353 u38 38) u42 42),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,(R Z5807 u120 120),Z2660,Z2660⟩,⟨Z3688,Z6905,Z3688,Z3688⟩⟩,⟨⟨Z938,Z5042,Z938,Z938⟩,⟨Z1815,(R Z5463 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2822 53),Z6066,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3875,Z7116,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,Z7123,(R u1 Z11 1)⟩,⟨Z950,(R Z5048 u124 124),Z950,Z950⟩,⟨(R u4 Z1825 4),(R (R (R Z5470 u42 42) u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2847 117),Z6082,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4304 u124 124),Z7337,(R u68 Z174 68)⟩,⟨Z1172,(R (R Z5141 u48 48) u86 86),Z1172,Z1172⟩,⟨Z2058,(R (R Z5570 u48 48) u62 62),Z2058,Z2058⟩,⟨(R Z3078 u64 64),Z6502,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u42 42),(R Z7657 u111 111),(R u65 Z421 65)⟩,⟨Z1363,(R (R Z5248 u38 38) u42 42),Z1363,Z1363⟩,⟨Z2281,(R Z5716 u42 42),Z2281,Z2281⟩,⟨Z3488,Z6759,Z3488,Z3488⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z4930 u48 48),(R Z7836 u64 64),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1569,(R Z5362 u38 38),Z1569,Z1569⟩,⟨Z2667,(R Z5813 u120 120),Z2667,Z2667⟩,⟨Z3696,(R Z6916 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4130 u86 86) u91 91),(R Z7160 u111 111),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5067 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5494 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2927 57),Z6200,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z230 14),(R Z4368 u91 91),(R Z7385 u111 111),(R u14 Z230 14)⟩,⟨(R u32 Z1202 32),(R (R Z5163 u62 62) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),(R Z5586 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3237 u61 61),(R Z6568 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z493,Z4673,Z7695,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5273 u42 42) u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2420,(R Z5744 u124 124),Z2420,Z2420⟩,⟨Z3539,(R Z6817 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z731,(R Z4960 u91 91),Z731,Z731⟩,⟨(R u32 Z1617 32),Z5389,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2716 u124 124),(R Z5853 u120 120),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3741,Z6973,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4182 u62 62) u86 86),Z7227,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5090 u38 38) u86 86) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1962,(R (R Z5522 u38 38) u42 42),Z1962,Z1962⟩,⟨(R u121 Z2944 121),(R Z6282 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z321,(R Z4490 u38 38),Z7567,Z321⟩,⟨(R Z1282 u91 91),(R (R Z5189 u86 86) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2193,(R (R Z5673 u38 38) u48 48),Z2193,Z2193⟩,⟨Z3325,(R Z6678 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z555 4),Z4705,(R Z7738 u111 111),(R u4 Z555 4)⟩,⟨Z1498,Z5302,Z1498,Z1498⟩,⟨Z2560,(R (R (R Z5771 u42 42) u48 48) u124 124),Z2560,Z2560⟩,⟨Z3591,Z6839,Z3591,Z3591⟩⟩,⟨⟨(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R Z4999 u38 38) u124 124),(R (R u80 (R Z808 u78 78) 80) u96 96),(R (R u80 (R Z808 u78 78) 80) u96 96)⟩,⟨Z1743,(R (R Z5419 u38 38) u91 91),Z1743,Z1743⟩,⟨(R u117 Z2741 117),(R (R Z5870 u120 120) u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3795,(R Z7021 u64 64),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4240 u120 120),Z7259,(R u4 Z157 4)⟩,⟨Z1134,(R Z5110 u86 86),Z1134,Z1134⟩,⟨Z2009,(R (R Z5544 u42 42) u48 48),Z2009,Z2009⟩,⟨(R u57 Z3003 57),Z6418,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4544 u124 124),Z7633,(R u80 (R u68 Z365 68) 80)⟩,⟨Z1328,(R Z5216 u91 91),Z1328,Z1328⟩,⟨(R Z2237 u111 111),(R (R Z5698 u38 38) u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3384,Z6734,Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u14 Z603 14) 45),(R Z4904 u86 86),(R Z7796 u64 64),(R u45 (R u14 Z603 14) 45)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5324 u91 91) u124 124),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2613,(R (R Z5787 u42 42) u124 124),Z2613,Z2613⟩,⟨Z3639,(R Z6883 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z892,(R Z5022 u48 48),Z892,Z892⟩,⟨Z1789,(R (R (R Z5451 u38 38) u91 91) u124 124),Z1789,Z1789⟩,⟨(R u117 Z2787 117),(R Z6026 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3837,Z7083,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3963 u124 124),Z7128,(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5053 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5475 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2880 u64 64),(R Z6100 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4322 u38 38) u91 91),(R Z7342 u64 64),(R u1 Z186 1)⟩,⟨Z1178,(R (R Z5146 u62 62) u86 86),Z1178,Z1178⟩,⟨Z2067,(R Z5574 u124 124),Z2067,Z2067⟩,⟨Z3197,Z6533,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z428 65),(R Z4607 u120 120),Z7667,(R u65 Z428 65)⟩,⟨Z1394,(R (R Z5255 u38 38) u124 124),Z1394,Z1394⟩,⟨(R u46 (R u45 Z2296 45) 46),(R Z5721 u120 120),(R u46 (R u45 Z2296 45) 46),(R u46 (R u45 Z2296 45) 46)⟩,⟨Z3496,Z6768,Z3496,Z3496⟩⟩,⟨⟨Z717,(R Z4935 u62 62),(R Z7848 u64 64),Z717⟩,⟨Z1573,(R Z5371 u62 62),Z1573,Z1573⟩,⟨Z2673,(R Z5838 u48 48),Z2673,Z2673⟩,⟨Z3722,Z6923,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u86 86),(R Z7172 u64 64),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5071 u62 62) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5498 u91 91),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u121 Z2931 121),(R Z6222 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4388,(R Z7397 u64 64),(R (R Z279 u78 78) u86 86)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z5175 u48 48) u86 86) u124 124),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2171,(R Z5657 u38 38),Z2171,Z2171⟩,⟨(R Z3258 u111 111),Z6602,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z518,(R Z4682 u124 124),Z7703,Z518⟩,⟨(R Z1471 u61 61),(R Z5281 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u80 Z2499 80),(R (R Z5748 u62 62) u120 120),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3566,Z6824,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4964 u62 62) u91 91),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5404 u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2724 53),(R (R Z5858 u62 62) u120 120),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3776,Z6980,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4190,(R Z7237 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5095 u48 48) u86 86) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1971 u110 110),(R (R Z5528 u38 38) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2950 57),Z6354,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z329,(R (R Z4501 u38 38) u124 124),(R Z7577 u64 64),Z329⟩,⟨Z1300,(R Z5193 u91 91),Z1300,Z1300⟩,⟨Z2202,(R (R Z5677 u38 38) u124 124),Z2202,Z2202⟩,⟨Z3337,Z6713,Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4716 u62 62) u120 120),(R Z7753 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1502 32),(R (R Z5307 u120 120) u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2583,(R (R Z5775 u42 42) u120 120),Z2583,Z2583⟩,⟨Z3596,(R Z6847 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),Z5003,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,(R Z5425 u91 91),Z1750,Z1750⟩,⟨(R u117 Z2745 117),Z5954,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3801,(R (R Z7035 u64 64) u111 111),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4246 u62 62),(R Z7275 u111 111),(R u68 Z162 68)⟩,⟨Z1151,(R Z5114 u86 86),Z1151,Z1151⟩,⟨Z2022,(R (R Z5549 u42 42) u62 62),Z2022,Z2022⟩,⟨(R u57 Z3013 57),Z6457,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4562 u42 42) u48 48),Z7638,(R u68 Z372 68)⟩,⟨Z1334,(R Z5221 u91 91),Z1334,Z1334⟩,⟨(R Z2241 u111 111),(R (R (R Z5703 u38 38) u62 62) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3413,Z6739,Z3413,Z3413⟩⟩,⟨⟨Z637,(R (R Z4909 u38 38) u86 86),Z7810,Z637⟩,⟨(R u32 Z1555 32),(R Z5333 u48 48),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R (R Z5800 u48 48) u62 62),Z2639,Z2639⟩,⟨Z3645,Z6890,Z3645,Z3645⟩⟩,⟨⟨(R Z911 u86 86),(R Z5027 u62 62),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1799,(R Z5455 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2809 53),Z6038,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3859,Z7096,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u42 42),(R Z7136 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z5057 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5479 u62 62) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2884 u64 64),Z6146,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4336 u91 91),Z7348,(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5152 u42 42) u86 86),Z1182,Z1182⟩,⟨(R Z2080 u120 120),(R Z5578 u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3207 u110 110),Z6541,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z440,Z4618,(R Z7675 u111 111),Z440⟩,⟨(R u32 Z1401 32),(R Z5261 u48 48),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u45 Z2412 45),(R Z5733 u48 48),(R u45 Z2412 45),(R u45 Z2412 45)⟩,⟨Z3503,Z6777,Z3503,Z3503⟩⟩,⟨⟨Z721,(R Z4945 u48 48),Z721,Z721⟩,⟨Z1599,(R (R Z5378 u42 42) u120 120),Z1599,Z1599⟩,⟨Z2683,(R (R Z5843 u48 48) u120 120),Z2683,Z2683⟩,⟨Z3729,Z6930,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4169 u86 86),Z7182,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5076 u38 38) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1903 117),(R Z5502 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2936 121),Z6250,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z301,(R Z4407 u120 120),Z7510,Z301⟩,⟨(R u57 Z1239 57),(R (R Z5181 u62 62) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2182,(R (R Z5663 u38 38) u42 42),Z2182,Z2182⟩,⟨(R Z3263 u111 111),Z6622,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z540 u91 91),Z4692,Z7713,(R Z540 u91 91)⟩,⟨Z1475,(R (R Z5294 u48 48) u120 120),Z1475,Z1475⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5754 u42 42) u48 48),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3574,Z6829,Z3574,Z3574⟩⟩,⟨⟨Z745,Z4974,Z745,Z745⟩,⟨(R u65 Z1692 65),(R Z5410 u62 62),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z5862 u62 62),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3784,Z6986,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4206 u38 38),(R Z7245 u111 111),(R u4 Z147 4)⟩,⟨Z1088,(R (R (R Z5100 u62 62) u86 86) u91 91),Z1088,Z1088⟩,⟨(R Z1976 u110 110),(R Z5532 u42 42),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2979 121),(R Z6390 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z334,Z4518,(R Z7587 u64 64),Z334⟩,⟨Z1313,(R Z5205 u124 124),Z1313,Z1313⟩,⟨Z2215,(R (R (R Z5689 u38 38) u48 48) u120 120),Z2215,Z2215⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z4722 u62 62) u124 124),(R Z7762 u64 64),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u32 Z1511 32),(R Z5311 u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2600,(R (R Z5779 u42 42) u120 120),Z2600,Z2600⟩,⟨Z3616,(R Z6855 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),Z5011,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1761,(R (R Z5429 u62 62) u91 91),Z1761,Z1761⟩,⟨(R u117 Z2751 117),Z5986,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3826,Z7044,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4273 u42 42),(R Z7290 u111 111),(R u68 Z166 68)⟩,⟨Z1155,(R (R (R Z5131 u38 38) u48 48) u86 86),Z1155,Z1155⟩,⟨(R Z2027 u111 111),Z5554,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z3037 121),(R Z6482 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4569 u42 42),Z7643,(R u68 Z379 68)⟩,⟨Z1338,Z5226,Z1338,Z1338⟩,⟨(R Z2267 u48 48),(R (R Z5707 u38 38) u62 62),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3422,(R Z6745 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4917 u86 86) u120 120),(R Z7822 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1559 32),(R Z5338 u62 62),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2649,(R Z5804 u124 124),Z2649,Z2649⟩,⟨Z3683,(R Z6898 u111 111),Z3683,Z3683⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5039 u48 48) u124 124),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1808,(R (R Z5460 u91 91) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2819 53),Z6054,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3864,Z7109,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4116 u62 62),(R Z7142 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5062 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5490 u48 48) u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),Z6170,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4358 u91 91) u124 124),(R Z7361 u64 64),(R u65 Z218 65)⟩,⟨Z1195,(R (R Z5156 u42 42) u86 86),Z1195,Z1195⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5582 u62 62) u120 120),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6558 u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4662 u48 48) u124 124),(R (R Z7686 u64 64) u111 111),(R Z487 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5266 u62 62),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2416 45),(R Z5737 u48 48),(R u45 Z2416 45),(R u45 Z2416 45)⟩,⟨Z3531,Z6798,Z3531,Z3531⟩⟩,⟨⟨Z725,(R Z4952 u91 91),Z725,Z725⟩,⟨(R Z1603 u96 96),(R Z5383 u48 48),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2696,(R (R (R Z5848 u48 48) u62 62) u120 120),Z2696,Z2696⟩,⟨Z3735,Z6962,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4176 u86 86) u120 120),(R Z7212 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R (R Z5085 u86 86) u124 124),Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R (R (R Z5506 u62 62) u91 91) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2940 121),Z6262,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z306,(R Z4414 u62 62),(R Z7521 u64 64),Z306⟩,⟨(R u121 Z1270 121),(R (R Z5185 u62 62) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2186,(R (R (R Z5668 u38 38) u42 42) u120 120),Z2186,Z2186⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z6642 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4697 u124 124),(R Z7722 u64 64),(R Z545 u91 91)⟩,⟨Z1481,Z5298,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5759 u42 42) u62 62),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,Z6834,Z3579,Z3579⟩⟩,⟨⟨(R u80 Z793 80),Z4978,(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1706,(R Z5414 u120 120),Z1706,Z1706⟩,⟨(R u117 Z2737 117),(R (R Z5866 u62 62) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3791,(R Z7000 u64 64),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4220,Z7251,(R u4 Z153 4)⟩,⟨Z1098,(R (R Z5105 u42 42) u86 86),Z1098,Z1098⟩,⟨Z1986,(R Z5539 u124 124),Z1986,Z1986⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z346 4),Z4533,(R Z7604 u64 64),(R u4 Z346 4)⟩,⟨Z1319,(R (R Z5210 u38 38) u91 91),Z1319,Z1319⟩,⟨Z2225,(R Z5693 u38 38),Z2225,Z2225⟩,⟨Z3359,Z6725,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4726 u124 124),(R Z7784 u111 111),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1533,(R (R Z5317 u42 42) u91 91),Z1533,Z1533⟩,⟨Z2608,(R (R (R Z5783 u42 42) u120 120) u124 124),Z2608,Z2608⟩,⟨Z3632,(R Z6873 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z882,(R (R Z5017 u42 42) u120 120),Z882,Z882⟩,⟨Z1765,(R (R (R Z5447 u38 38) u48 48) u91 91),Z1765,Z1765⟩,⟨(R u53 Z2757 53),Z6002,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3830,Z7063,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4293,Z7323,(R u68 Z170 68)⟩,⟨Z1162,(R (R (R Z5136 u38 38) u62 62) u86 86),Z1162,Z1162⟩,⟨Z2036,(R Z5566 u48 48),Z2036,Z2036⟩,⟨(R Z3073 u64 64),Z6493,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4578 u42 42) u124 124),Z7650,(R u1 Z395 1)⟩,⟨Z1347,(R Z5231 u120 120),Z1347,Z1347⟩,⟨Z2272,(R Z5712 u42 42),Z2272,Z2272⟩,⟨Z3428,Z6752,Z3428,Z3428⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4921,(R (R Z7831 u64 64) u111 111),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u32 Z1563 32),(R Z5354 u38 38),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2661,(R Z5808 u124 124),Z2661,Z2661⟩,⟨Z3689,Z6907,Z3689,Z3689⟩⟩,⟨⟨Z940,(R Z5043 u120 120),Z940,Z940⟩,⟨Z1816,(R (R Z5464 u42 42) u91 91),Z1816,Z1816⟩,⟨(R u117 Z2843 117),Z6068,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3880,(R Z7117 u64 64),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R Z7125 u111 111),(R u1 Z12 1)⟩,⟨Z956,(R Z5049 u62 62),Z956,Z956⟩,⟨(R u4 Z1827 4),(R (R (R Z5471 u42 42) u62 62) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2848 117),(R Z6090 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z175,(R Z4306 u62 62),Z7338,Z175⟩,⟨Z1174,(R Z5143 u86 86),Z1174,Z1174⟩,⟨Z2060,(R Z5571 u48 48),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6506,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4598,Z7658,(R u65 Z422 65)⟩,⟨Z1364,(R Z5249 u38 38),Z1364,Z1364⟩,⟨(R Z2292 u124 124),(R Z5718 u48 48),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3489,(R Z6761 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4931,(R (R Z7841 u64 64) u111 111),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1570,(R Z5363 u42 42),Z1570,Z1570⟩,⟨Z2668,(R (R Z5814 u62 62) u124 124),Z2668,Z2668⟩,⟨Z3716,Z6919,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4134 u86 86),(R Z7162 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z5068 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R (R Z5495 u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2928 57),Z6202,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z251 u38 38),Z4380,(R Z7387 u64 64),(R Z251 u38 38)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5172 u48 48) u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),(R (R Z5653 u38 38) u42 42),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3242,Z6570,Z3242,Z3242⟩⟩,⟨⟨Z512,(R Z4677 u120 120),(R Z7696 u64 64),Z512⟩,⟨Z1447,(R (R Z5274 u42 42) u124 124),Z1447,Z1447⟩,⟨Z2421,(R Z5745 u62 62),Z2421,Z2421⟩,⟨Z3540,Z6818,Z3540,Z3540⟩⟩,⟨⟨(R u80 Z732 80),(R Z4961 u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5399 u48 48) u120 120),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z5855 u62 62),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3756,Z6975,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4186 u86 86),Z7229,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5091 u86 86) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1963,(R Z5523 u38 38),Z1963,Z1963⟩,⟨(R u121 Z2945 121),(R Z6284 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z322,(R Z4493 u38 38),Z7569,Z322⟩,⟨Z1288,(R (R (R Z5190 u62 62) u86 86) u124 124),Z1288,Z1288⟩,⟨Z2194,(R Z5674 u38 38),Z2194,Z2194⟩,⟨Z3331,Z6682,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z560 4),Z4706,(R Z7747 u64 64),(R u4 Z560 4)⟩,⟨Z1499,(R Z5303 u120 120),Z1499,Z1499⟩,⟨Z2576,(R (R (R Z5772 u42 42) u48 48) u62 62),Z2576,Z2576⟩,⟨Z3593,Z6842,Z3593,Z3593⟩⟩,⟨⟨(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R Z5000 u38 38) u62 62),(R (R u80 (R Z810 u78 78) 80) u96 96),(R (R u80 (R Z810 u78 78) 80) u96 96)⟩,⟨Z1744,(R Z5420 u91 91),Z1744,Z1744⟩,⟨(R u117 Z2742 117),(R (R Z5871 u62 62) u120 120),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3797,(R Z7026 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4241 u124 124),(R Z7262 u111 111),(R u4 Z158 4)⟩,⟨Z1135,(R (R Z5111 u86 86) u120 120),Z1135,Z1135⟩,⟨Z2010,(R Z5546 u42 42),Z2010,Z2010⟩,⟨(R u57 Z3010 57),Z6449,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4548 u62 62),Z7634,(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5218 u91 91) u120 120),Z1329,Z1329⟩,⟨(R Z2238 u111 111),(R (R Z5699 u38 38) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3385,Z6736,Z3385,Z3385⟩⟩,⟨⟨(R u45 (R u14 Z606 14) 45),(R Z4905 u86 86),Z7803,(R u45 (R u14 Z606 14) 45)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5325 u62 62) u91 91),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2623,(R (R Z5788 u42 42) u62 62),Z2623,Z2623⟩,⟨Z3641,Z6885,Z3641,Z3641⟩⟩,⟨⟨Z894,Z5024,Z894,Z894⟩,⟨Z1790,(R (R (R Z5452 u38 38) u62 62) u91 91),Z1790,Z1790⟩,⟨Z2806,(R Z6028 u64 64),Z2806,Z2806⟩,⟨Z3841,Z7084,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4057,Z7131,(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R (R Z5054 u62 62) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5476 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2881 u64 64),Z6129,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4328 u91 91),Z7343,(R u65 Z202 65)⟩,⟨Z1179,(R Z5147 u86 86),Z1179,Z1179⟩,⟨Z2071,(R Z5575 u62 62),Z2071,Z2071⟩,⟨Z3199,Z6534,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u120 120),(R Z7670 u111 111),(R u65 Z430 65)⟩,⟨(R u32 Z1395 32),(R (R Z5256 u38 38) u62 62),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u46 (R u45 Z2297 45) 46),(R Z5722 u124 124),(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,⟨Z3498,Z6773,Z3498,Z3498⟩⟩,⟨⟨Z718,Z4936,(R (R Z7852 u64 64) u111 111),Z718⟩,⟨Z1593,(R Z5373 u42 42),Z1593,Z1593⟩,⟨Z2674,(R (R Z5839 u48 48) u120 120),Z2674,Z2674⟩,⟨Z3725,Z6926,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4165 u86 86),Z7176,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5072 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 (R u45 Z1888 45) 53),(R (R Z5499 u91 91) u120 120),(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u121 Z2932 121),(R Z6224 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4396 u48 48),Z7501,(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z5176 u48 48) u62 62) u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2176,(R (R Z5659 u38 38) u120 120),Z2176,Z2176⟩,⟨Z3259,Z6606,Z3259,Z3259⟩⟩,⟨⟨Z523,(R Z4683 u124 124),(R Z7704 u64 64),Z523⟩,⟨(R Z1472 u61 61),(R Z5282 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u80 Z2500 80),(R (R Z5750 u62 62) u124 124),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3568,(R Z6826 u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z737 80),(R Z4965 u91 91),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5405 u124 124),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R u53 Z2725 53),(R Z5859 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3778,(R Z6981 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4194 u91 91),Z7241,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5096 u86 86) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1972 u110 110),(R (R Z5529 u38 38) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2955 57),Z6358,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z330,(R (R Z4502 u38 38) u124 124),Z7579,Z330⟩,⟨Z1302,Z5199,Z1302,Z1302⟩,⟨Z2207,(R (R Z5678 u38 38) u62 62),Z2207,Z2207⟩,⟨Z3339,Z6714,Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4718 u120 120),(R Z7756 u111 111),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5308 u62 62) u120 120),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨Z2585,(R (R Z5776 u42 42) u124 124),Z2585,Z2585⟩,⟨Z3613,Z6850,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,(R Z5426 u91 91),Z1752,Z1752⟩,⟨(R u117 Z2747 117),Z5962,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3803,(R Z7036 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4250,(R Z7280 u111 111),(R u68 Z163 68)⟩,⟨Z1152,(R (R Z5127 u38 38) u86 86),Z1152,Z1152⟩,⟨(R Z2024 u111 111),(R Z5550 u42 42),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3014 57),Z6458,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4564 u42 42) u48 48),(R Z7640 u111 111),(R u68 Z373 68)⟩,⟨Z1335,(R Z5223 u38 38),Z1335,Z1335⟩,⟨Z2242,(R (R Z5704 u38 38) u120 120),Z2242,Z2242⟩,⟨Z3415,Z6740,Z3415,Z3415⟩⟩,⟨⟨Z639,(R (R Z4911 u42 42) u86 86),(R (R Z7816 u64 64) u111 111),Z639⟩,⟨(R u32 Z1556 32),Z5335,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2644,(R Z5801 u48 48),Z2644,Z2644⟩,⟨Z3647,Z6891,Z3647,Z3647⟩⟩,⟨⟨(R Z913 u86 86),Z5028,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1802,(R (R Z5457 u48 48) u91 91),Z1802,Z1802⟩,⟨(R u53 Z2810 53),Z6040,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3860,Z7098,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,Z7138,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R Z5058 u86 86) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5480 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2885 u64 64),Z6150,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4341 u48 48) u91 91),(R Z7350 u111 111),(R u65 Z212 65)⟩,⟨(R u32 Z1184 32),(R (R (R Z5153 u42 42) u86 86) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2081 u120 120),(R Z5579 u62 62),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3208 u110 110),Z6545,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4653 u48 48),(R Z7677 u64 64),(R Z464 u42 42)⟩,⟨(R u32 Z1407 32),Z5263,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u45 Z2413 45),(R (R Z5734 u48 48) u120 120),(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3505,(R Z6778 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z722,(R Z4948 u120 120),Z722,Z722⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5379 u42 42) u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2684,(R (R Z5844 u48 48) u124 124),Z2684,Z2684⟩,⟨Z3730,(R Z6931 u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4171 u86 86),Z7183,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5078 u42 42) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),Z6253,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z302,(R Z4409 u124 124),(R Z7511 u64 64),Z302⟩,⟨(R u57 Z1242 57),(R Z5182 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u110 110),(R (R (R Z5665 u38 38) u42 42) u48 48),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3293,(R Z6626 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z541,(R Z4693 u120 120),(R Z7715 u111 111),Z541⟩,⟨Z1476,(R (R Z5295 u48 48) u124 124),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5755 u42 42),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3575,Z6830,Z3575,Z3575⟩⟩,⟨⟨Z748,(R Z4975 u120 120),Z748,Z748⟩,⟨(R u65 Z1694 65),Z5411,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),(R (R Z5863 u120 120) u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3786,(R Z6989 u111 111),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4212,Z7246,(R u4 Z148 4)⟩,⟨Z1090,(R (R Z5101 u86 86) u91 91),Z1090,Z1090⟩,⟨Z1977,Z5533,Z1977,Z1977⟩,⟨(R u121 Z2980 121),Z6394,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4520,Z7595,(R u4 Z335 4)⟩,⟨Z1314,(R Z5206 u62 62),Z1314,Z1314⟩,⟨Z2217,(R (R (R Z5690 u38 38) u48 48) u124 124),Z2217,Z2217⟩,⟨Z3353,Z6720,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4723 u62 62) u124 124),(R (R Z7767 u64 64) u111 111),(R u68 Z586 68)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5312 u62 62),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2601,(R (R Z5780 u42 42) u124 124),Z2601,Z2601⟩,⟨Z3617,(R Z6862 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z854 65),(R Z5012 u42 42),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5430 u91 91),Z1762,Z1762⟩,⟨(R u117 Z2752 117),Z5989,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3827,Z7056,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4275 u42 42),(R (R Z7291 u64 64) u111 111),(R u68 Z167 68)⟩,⟨Z1156,(R (R Z5132 u38 38) u86 86),Z1156,Z1156⟩,⟨(R Z2028 u111 111),(R Z5555 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z3039 121),Z6486,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z387,(R (R Z4574 u42 42) u120 120),Z7645,Z387⟩,⟨Z1339,(R Z5228 u48 48),Z1339,Z1339⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5708 u42 42),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3424,Z6746,Z3424,Z3424⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4918 u86 86) u124 124),(R Z7824 u111 111),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),Z5339,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2658,(R Z5805 u62 62),Z2658,Z2658⟩,⟨Z3684,(R Z6900 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z917,(R (R Z5040 u48 48) u62 62),Z917,Z917⟩,⟨Z1813,(R (R Z5461 u91 91) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2820 53),Z6058,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3866,Z7113,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4122 u86 86),(R Z7144 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R (R Z5063 u42 42) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R (R Z5491 u48 48) u91 91) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2920 57),Z6172,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4359 u91 91) u124 124),(R Z7367 u111 111),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R (R Z5158 u48 48) u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2112 121),(R Z5583 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6561,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4664 u48 48) u124 124),(R Z7687 u64 64),(R Z488 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5268 u42 42),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u45 Z2417 45),(R Z5739 u120 120),(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3534,(R Z6805 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4954 u38 38) u91 91),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5386 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R (R Z5850 u48 48) u62 62) u124 124),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3737,(R Z6970 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4177 u86 86) u124 124),Z7221,Z88⟩,⟨(R u53 Z1027 53),(R (R Z5086 u62 62) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1951,(R (R Z5507 u91 91) u124 124),Z1951,Z1951⟩,⟨(R u121 Z2941 121),Z6266,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z315,(R Z4416 u62 62),(R Z7530 u64 64),Z315⟩,⟨(R u121 Z1271 121),(R Z5186 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u110 110),(R (R (R Z5669 u38 38) u42 42) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z6654,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z546,(R Z4699 u124 124),(R Z7724 u111 111),Z546⟩,⟨Z1495,(R Z5299 u120 120),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5760 u42 42),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3581,(R Z6836 u111 111),Z3581,Z3581⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R Z4992 u38 38) u42 42),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨Z1712,(R (R Z5415 u62 62) u124 124),Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z5867 u124 124),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3792,(R Z7006 u111 111),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4230,Z7252,(R u4 Z154 4)⟩,⟨Z1100,(R Z5106 u86 86),Z1100,Z1100⟩,⟨Z1995,(R Z5540 u62 62),Z1995,Z1995⟩,⟨(R u57 Z3000 57),Z6409,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4536,(R Z7622 u64 64),(R u4 Z347 4)⟩,⟨Z1320,(R Z5211 u91 91),Z1320,Z1320⟩,⟨Z2230,(R (R Z5694 u38 38) u120 120),Z2230,Z2230⟩,⟨Z3373,(R Z6728 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R Z4727 u124 124),(R Z7786 u64 64),(R u68 Z592 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5320 u48 48) u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2609,(R (R (R Z5784 u42 42) u62 62) u120 120),Z2609,Z2609⟩,⟨Z3633,(R Z6875 u111 111),Z3633,Z3633⟩⟩,⟨⟨Z885,(R (R Z5018 u42 42) u124 124),Z885,Z885⟩,⟨Z1782,(R (R Z5448 u38 38) u91 91),Z1782,Z1782⟩,⟨(R u53 Z2760 53),Z6010,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3832,(R Z7065 u111 111),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4298 u120 120),Z7332,(R u68 Z171 68)⟩,⟨Z1163,(R (R Z5137 u38 38) u86 86),Z1163,Z1163⟩,⟨Z2040,(R Z5567 u48 48),Z2040,Z2040⟩,⟨(R Z3074 u64 64),Z6494,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4579 u42 42) u124 124),(R Z7651 u64 64),(R u1 Z398 1)⟩,⟨Z1349,(R Z5232 u124 124),Z1349,Z1349⟩,⟨Z2273,(R (R Z5713 u42 42) u120 120),Z2273,Z2273⟩,⟨Z3430,Z6753,Z3430,Z3430⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4922 u91 91),(R Z7832 u64 64),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1564,(R (R Z5356 u38 38) u48 48),Z1564,Z1564⟩,⟨Z2662,(R Z5809 u62 62),Z2662,Z2662⟩,⟨Z3690,Z6908,Z3690,Z3690⟩⟩,⟨⟨Z941,(R Z5044 u124 124),Z941,Z941⟩,⟨Z1817,(R (R (R Z5466 u42 42) u48 48) u91 91),Z1817,Z1817⟩,⟨(R u117 Z2844 117),Z6070,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3881,Z7118,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30294 ok30294)
