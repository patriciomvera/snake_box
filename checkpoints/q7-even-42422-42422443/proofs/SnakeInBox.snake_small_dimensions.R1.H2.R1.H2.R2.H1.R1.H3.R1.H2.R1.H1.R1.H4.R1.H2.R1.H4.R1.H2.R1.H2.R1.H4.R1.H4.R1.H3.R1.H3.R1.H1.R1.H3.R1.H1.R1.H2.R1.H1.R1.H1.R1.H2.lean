import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178785) (lf 7674674287159932289060) (lf 90117)) (node (lf 6509797393) (lf 1144026464464650316) (lf 6509797393) (lf 6509797393)) (node (lf 12819226783) (lf 136347495825460) (lf 12819226783) (lf 12819226783)) (node (lf 811043) (lf 124809335062566) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3457359) (lf 990906280384790596) (lf 1646745)) (node (lf 8560118009301034123428) (lf 927828389891653660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638077641) (lf 126458467762266) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 14764761182) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155303) (lf 7516979228) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 9150611998930776129622) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 693632414249074702) (lf 811059) (lf 811059))) (node (node (lf 50029859676187) (lf 963864887183458348) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954128022) (lf 837764096207568940) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287348761) (lf 1022408384810631188) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980549821) (lf 990900779605344276) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1204359) (lf 3440941) (lf 990896382766727206) (lf 1204359)) (node (lf 55528357437477) (lf 136348368306260) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 963872581281824826) (lf 55531042054213) (lf 55531042054213)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3227993) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 426012) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 136354877866086) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 990873291277369356) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1026907583170379806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 941365585509941392) (lf 1135033558256894048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131093) (lf 990896381156114446) (lf 8121131093) (lf 8121131093))) (node (node (lf 981871590588432522) (lf 119855693643828) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002650) (lf 1022407285433204758) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204511707326) (lf 8559982887014198624278) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1220741) (lf 3277113) (lf 936845485825196080) (lf 1220741)) (node (lf 10846892702916925472774) (lf 119855827910746) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 98531217821732469624815622) (lf 13691125836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 124807186989116) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 918813498284261508) (lf 3514795) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 14630469660) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 981897974907617358) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523751535) (lf 990893082486964236) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256524826167014998022) (lf 8926167068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97318457409680) (lf 7896134291938117009438) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 1022420478901846028) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 7674539170375017906196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 1144016568389681204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913244378) (lf 846761398985261082) (lf 16913244378) (lf 16913244378)) (node (lf 3383707) (lf 936831192174034966) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 3178821) (lf 891816086621175868) (lf 598033)) (node (lf 3288670245) (lf 139646903238752) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 15301640276) (lf 5973286983) (lf 5973286983)) (node (lf 1117020816129425576) (lf 1022435875957178438) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709974640019669132) (lf 1135020364117164060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1135026961187029076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 666610816484802574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5972893719) (lf 963857190602063902) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 981871586628550686) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1022418280012775438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1121530463204868280) (lf 990893083023835156) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 52228882882575) (lf 15436144742) (lf 52228882882575) (lf 52228882882575)) (node (lf 16912982202) (lf 113256140750900) (lf 16912982202) (lf 16912982202)) (node (lf 52232909873183) (lf 1022421580024102948) (lf 52232909873183) (lf 52232909873183)) (node (lf 3326223) (lf 8560136011600552755226) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 286727) (lf 3326241) (lf 7674728330355460833316) (lf 286727)) (node (lf 1297089471254298640) (lf 981897977390645326) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1144019321196232862) (lf 12482936890) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 846773493613166640) (lf 1859747) (lf 1859747))) (node (node (lf 1006739467) (lf 3375445) (lf 972886377472131142) (lf 1006739467)) (node (lf 3959808043) (lf 86867861291036) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 139652607492186) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 127558583386206) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 131404458762415) (lf 1035953265466703900) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412361) (lf 9372081014206750490710) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 990883187016384526) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 927837189676056622) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 1022420479438716948) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 139104664395965) (lf 936830092662407188) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3211569) (lf 990893084902883376) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 117656670437462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 102262098362426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 855787289937690684) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 33538393350157) (lf 126450682724380) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 17046683760) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 990874390789013516) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 1089543) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688749) (lf 10603888670) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 9372081023002843512934) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 936826794127523854) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 139646903238708) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124557991190806554) (lf 117659421818926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733439179) (lf 1022420479572934678) (lf 121510733439179) (lf 121510733439179)) (node (lf 17047716088) (lf 792716004097916950) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 188423) (lf 3391803) (lf 1044956071641022512) (lf 188423)) (node (lf 10847144907794593103878) (lf 1144034161046044762) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118211393151171) (lf 117661569302606) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 936853182742134846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1171471) (lf 3506533) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 917532) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 113257214640206) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 846753702068322316) (lf 7449927759) (lf 7449927759))) (node (node (lf 118207768879251) (lf 139646903238684) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 927828392173748254) (lf 3959857203) (lf 3959857203)) (node (lf 102762974708232082422267924) (lf 1022431474018287628) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13872496543863466164312) (lf 6493992585651732906004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (node (lf 68723570860085) (lf 14362001460) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701915) (lf 1022425977399590938) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 738675007592628250) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187975) (lf 3342661) (lf 8560226102284798001212) (lf 1187975)) (node (lf 7046832169) (lf 1117018060839911524) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 16912449620) (lf 7047028805) (lf 7047028805)) (node (lf 1117020815994978472) (lf 1022435876628267088) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7600842271574581174406) (lf 3457393) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34637904994347) (lf 126450682986524) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644899552838074382) (lf 138546787385428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225344864161882050265136) (lf 6493929531958414721038) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 466969) (lf 86870344859678) (lf 466969) (lf 466969)) (node (lf 93091568025198314593222676) (lf 9371927861033094037534) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 1022424877082640398) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007675) (lf 7969840197942238478356) (lf 1007675) (lf 1007675))) (node (node (lf 105014032031887) (lf 16644087928) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 119853210615860) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 1022431475628900388) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277077) (lf 936833391197290522) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 6789194543922755797030) (lf 548875)) (node (lf 11476967587) (lf 1026933973664432206) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 125356808634426) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 124809335144496) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2885902347) (lf 3490133) (lf 120960238469200) (lf 2885902347)) (node (lf 12550774955) (lf 1134993975837704220) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 16643981408) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 990869992742436876) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 1117019159478976540) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 1135026961187078234) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056371) (lf 7674638246268285353998) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776339) (lf 1116988374025961518) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511308765289616048152) (lf 126455380754476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 1022431474555158548) (lf 136903762043033) (lf 136903762043033)) (node (lf 69826975096895) (lf 1044956069761974292) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 1597603) (lf 3375413) (lf 7674692308155511570480) (lf 1597603)) (node (lf 125905692565667) (lf 1035945571099918422) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 1022425979681292348) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 927843783054671900) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 8412643151291691417676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 693631314737446924) (lf 16980484325) (lf 16980484325))) (node (node (lf 83417800140907063963435012) (lf 3489890311) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 125354929586206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933395) (lf 1022398488668962828) (lf 5704933395) (lf 5704933395)) (node (lf 16980582645) (lf 1044913185855619086) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 963872583764852794) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648923) (lf 136351119769646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820241098) (lf 1022435872735952918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162371) (lf 7674692293861860409366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3522875) (lf 936849883871707192) (lf 1237127)) (node (lf 15503515811) (lf 125353386082400) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 126457662455886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 1044959920871243838) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3457383) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 927853678659469340) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 9150611994532729618510) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 990906276626694156) (lf 7449731119) (lf 7449731119))) (node (node (lf 118208171532435) (lf 10603446277) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824099) (lf 86867861733406) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1044959917515800588) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114393) (lf 738671709057744916) (lf 16712114393) (lf 16712114393))) (node (node (lf 4228112399) (lf 786439) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 15435874356) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690001951) (lf 124804905287706) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195149) (lf 6936804518712649908250) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1187973) (lf 3293511) (lf 1044956072446328892) (lf 1187973)) (node (lf 12416524455) (lf 139646903238768) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 125358687682646) (lf 13490512069) (lf 13490512069)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411))) (node (node (lf 139279) (lf 3424627) (lf 139279) (lf 139279)) (node (lf 34637904994319) (lf 1026938369496236060) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967695) (lf 981902372954128470) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 7969669057857863204878) (lf 974965) (lf 974965))) (node (node (lf 12416393367) (lf 86870344990750) (lf 12416393367) (lf 12416393367)) (node (lf 12819308711) (lf 1144001175227203614) (lf 12819308711) (lf 12819308711)) (node (lf 118761685827734) (lf 1022435872199081998) (lf 118761685827734) (lf 118761685827734)) (node (lf 2056379) (lf 990896381558767636) (lf 2056379) (lf 2056379))) (node (node (lf 104464276209814) (lf 17046683655) (lf 104464276209814) (lf 104464276209814)) (node (lf 69823216607263) (lf 136347495694388) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510338137) (lf 1044959919126413348) (lf 6510338137) (lf 6510338137)) (node (lf 3211543) (lf 1044956070164627482) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 8560081975002093977638) (lf 1204357)) (node (lf 12013887651) (lf 117656670355540) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 138550948364346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022424879901212728) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 11745452171) (lf 94564442800156) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 15301738596) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 6493920523659648335884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 95668115193886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461164236816) (lf 1035953265466703968) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1126034062429536434) (lf 7010609502809062080526) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 120409073901723) (lf 112159112134708) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 963864884700430380) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 124809334915092) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902398014) (lf 7231817313704694988822) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 172037) (lf 3522869) (lf 990896383437815856) (lf 172037)) (node (lf 1026913085091496068) (lf 1135024762768031830) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 1071984270166999206) (lf 1022435875286089788) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318390292645) (lf 13690830876) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1026932871938179148) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 7674638245168773726220) (lf 16980484269) (lf 16980484269))) (node (node (lf 83572884127876) (lf 1089564) (lf 83572884127876) (lf 83572884127876)) (node (lf 97318524526737) (lf 138549069316126) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 675621314274443284) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093878293) (lf 13825531982) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029098) (lf 981880383795314734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020317460381850) (lf 1022407285701640218) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326211) (lf 990896381692985366) (lf 3326211) (lf 3326211)))) (node (node (node (lf 139271) (lf 3309885) (lf 855787289602146364) (lf 139271)) (node (lf 2751782949) (lf 8926396512) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 139651802185806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 124809335308356) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 113810124972175) (lf 3359083) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936768500368374268044) (lf 981897974504865820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784583) (lf 117654187327572) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 5682263785514463297550) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 918821194328277022) (lf 1253401) (lf 1253401)) (node (lf 31339638579221) (lf 963857188119035934) (lf 31339638579221) (lf 31339638579221)) (node (lf 52232641372183) (lf 1130488178395004942) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712016089) (lf 990888684977258516) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636696870935) (lf 15301640199) (lf 34636696870935) (lf 34636696870935)) (node (lf 11658900734476825231388) (lf 17046683700) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 52232909938767) (lf 1022413883442593828) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 7674692296060883664922) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3440973) (lf 120959030509630) (lf 1253521)) (node (lf 15637749925) (lf 86864908501020) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 138552827412566) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 118753900347480) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 1135026961187029020) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936862535504150670) (lf 1135024762163822678) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974947) (lf 6493947546356924235790) (lf 974947) (lf 974947))) (node (node (lf 14564139161) (lf 1144001175831429150) (lf 14564139161) (lf 14564139161)) (node (lf 12819259543) (lf 11543150636) (lf 12819259543) (lf 12819259543)) (node (lf 48934106603593) (lf 1044959917650018318) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436586065756220) (lf 990899680093700116) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2080612369) (lf 963882479369502796) (lf 2080612369) (lf 2080612369)) (node (lf 17114325179) (lf 125351842578484) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 1022424878693253158) (lf 1859683) (lf 1859683)) (node (lf 3162395) (lf 6936768495413189017636) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3211553) (lf 990893084097576996) (lf 155653)) (node (lf 1297053187236364304) (lf 113258623828046) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 17114325167) (lf 1144052852273938484) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 124805710594086) (lf 1876195) (lf 1876195))) (node (node (lf 1646761) (lf 3244369) (lf 8560226106682844512324) (lf 1646761)) (node (lf 1400875) (lf 86867055984668) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 14630649946) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 15235514462) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3473785) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 136347495694364) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9371972927815693402198) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8559982882616152113166) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 94566926254124) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167016493206) (lf 112161729380396) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287332425) (lf 1022413882368851988) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980484317) (lf 891794096388620308) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335431) (lf 3457325) (lf 855775194974240806) (lf 1335431)) (node (lf 55528894341157) (lf 139646903238740) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 981886980865081402) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 124809335210040) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476885643) (lf 3277145) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 5637570588) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 666609716973174796) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 3506559) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 102265185058846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912791199888) (lf 9150621013826612281444) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131061) (lf 855762000834707470) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 8926265396) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665754) (lf 112161863598126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844702937114) (lf 1022408384944848918) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17114833145) (lf 7010510428015306260502) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1351813) (lf 3309881) (lf 990910677089189936) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 1026940570734198874) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848774) (lf 138552156323916) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 1044938474623098940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059277) (lf 786460) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 981897975981359182) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 7010609501709550452748) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517438318590189256710) (lf 8926265372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318457376912) (lf 8043708244528061857822) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 1022421578413490188) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 990876590349172756) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 14362001415) (lf 2080595991) (lf 2080595991)) (node (lf 1548349) (lf 13690830900) (lf 1548349) (lf 1548349)) (node (lf 16913244364) (lf 1022420479841370138) (lf 16913244364) (lf 16913244364)) (node (lf 3178761) (lf 972859989193064470) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598041) (lf 3195205) (lf 7969930291925018607676) (lf 598041)) (node (lf 3825541157) (lf 139647037456480) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 15435874388) (lf 7047028807) (lf 7047028807)) (node (lf 1049465172316979368) (lf 124809335324742) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 3375473) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488437388) (lf 1144027563506122780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 125351037239380) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129454063665) (lf 8559955861018387841038) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 204821) (lf 963857190736281630) (lf 204821) (lf 204821)) (node (lf 33538661720085) (lf 8412697169198452523038) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 846754801915494414) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 828743701605318676) (lf 1024123) (lf 1024123))) (node (node (lf 52231030431767) (lf 917509) (lf 52231030431767) (lf 52231030431767)) (node (lf 138551150198956) (lf 113257214492724) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451359) (lf 1022424878559035428) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178773) (lf 990896381961420826) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548871) (lf 3178789) (lf 990906278237306916) (lf 548871)) (node (lf 1297089471120080912) (lf 981897977524863054) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 4765294659) (lf 117660227125306) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022420481317765168) (lf 1876069) (lf 1876069))) (node (node (lf 1812045835) (lf 3391829) (lf 120959567380550) (lf 1812045835)) (node (lf 3959775243) (lf 1026907583170199580) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 15301640288) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 6493893502061884063756) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 131403519221903) (lf 125351842578460) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192783) (lf 1026940568519573594) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 747675609777618958) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 95666437783598) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1405154423310975000) (lf 119858310889516) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297584074776) (lf 1022424877485293588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104127525053) (lf 990910675210141716) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3244337) (lf 828759094768107568) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 117656804655190) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 125907840311491) (lf 1144016568389992506) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 882808887701962812) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42333143932939) (lf 3440987) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538124849165) (lf 7516618780) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 139654620758136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501005) (lf 675616916227932172) (lf 8389501005) (lf 8389501005))) (node (node (lf 7748434236364146507923) (lf 136348368306183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688721) (lf 117658348077086) (lf 62125695688721) (lf 62125695688721)) (node (lf 5839167571) (lf 138001326563388) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 990910674807488526) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378261) (lf 12483338298) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559987) (lf 119858445107246) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510733439131) (lf 1022424877619511318) (lf 121510733439131) (lf 121510733439131)) (node (lf 2081020) (lf 990893083158052886) (lf 2081020) (lf 2081020)))) (node (node (node (lf 319495) (lf 3440955) (lf 7674692312553558081592) (lf 319495)) (node (lf 11342766243) (lf 1144034161180262490) (lf 11342766243) (lf 11342766243)) (node (lf 127007486173379) (lf 119860592590926) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 1022431477373730878) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 43433863667727) (lf 3359079) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 16643981340) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 1135020364117311566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 8560136003903971360780) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671562903) (lf 774706006252159006) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9298086841542593069086) (lf 1532083) (lf 1532083)) (node (lf 12544308434414017740820) (lf 1022435872064864268) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13872496543863466164280) (lf 6936714443421567451156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2080563215) (lf 14630469639) (lf 2080563215) (lf 2080563215)) (node (lf 33539064438813) (lf 14630469684) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034719) (lf 1022431474957811738) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293449) (lf 6936768489915630878746) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253511) (lf 3162439) (lf 990910677894496316) (lf 1253511)) (node (lf 7046897705) (lf 1144039658604183652) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 17046683732) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 120960238510160) (lf 909421) (lf 909421))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 7516880924) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 1117018059967332436) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 6936651389728249266190) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 729113) (lf 86870479077406) (lf 729113) (lf 729113)) (node (lf 12819308723) (lf 1026907583170740254) (lf 12819308723) (lf 12819308723)) (node (lf 118761685926086) (lf 1022425976594284558) (lf 118761685926086) (lf 118761685926086)) (node (lf 2072827) (lf 990895282047123476) (lf 2072827) (lf 2072827))) (node (node (lf 105014031999119) (lf 16912523388) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 125351037239348) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825364353055) (lf 1022435873675477028) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293461) (lf 990910675612794906) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 6936768496512700645414) (lf 286739)) (node (lf 12013838499) (lf 1117005966212005966) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 126456320278586) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 1044959919931719728) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5033385995) (lf 3539285) (lf 1044956073788506192) (lf 5033385995)) (node (lf 11611234443) (lf 1144001175226662940) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 16912449632) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 639588119208902668) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 131404458746023) (lf 136347495825436) (lf 131404458746023) (lf 131404458746023)) (node (lf 101553310987325458780586000) (lf 1144034160576036954) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 990888684574605326) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 102263507337268) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622825) (lf 11543642156) (lf 16711622825) (lf 16711622825)) (node (lf 136354006221000) (lf 972858890016981012) (lf 136354006221000) (lf 136354006221000)) (node (lf 69826438225983) (lf 6493947550754970746902) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7969840213335401267248) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 117656670568534) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 936852083230507068) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 3277151) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 102260219002908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531337228) (lf 112156629172300) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676941) (lf 6493992581253686394892) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980732527781374738436) (lf 9060122652) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914795094032) (lf 126454441230366) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1022399588180606988) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 6789077440436839301140) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 1116994971095728186) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020867820241050) (lf 124809334931478) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3195139) (lf 7969840199041750106134) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3195197) (lf 972878680890736696) (lf 1368199)) (node (lf 15503581351) (lf 126452763508832) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 13825343566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 1022425980218163268) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723245044590043142) (lf 3211625) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304812884133) (lf 112156629106716) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 9371972923417646891086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 990910674673270796) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429642899) (lf 10604290078) (lf 14429642899) (lf 14429642899)) (node (lf 12550824083) (lf 1116979577060229150) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1022398488803180558) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114361) (lf 7010510426915794632724) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375596047) (lf 1106016) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810925) (lf 917556) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701903) (lf 137999044821018) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 990893083426488346) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3342663) (lf 1044938474623057980) (lf 1253509)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 126458199326806) (lf 14027399367) (lf 14027399367)) (node (lf 909387) (lf 120960775381080) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 3473779) (lf 3288473615) (lf 3288473615)) (node (lf 25841409253391) (lf 1035945568885194780) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 9371927891819419615318) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 990874390923231246) (lf 958563) (lf 958563))) (node (node (lf 14563877015) (lf 1116979577932939294) (lf 14563877015) (lf 14563877015)) (node (lf 12819308695) (lf 8486529181489698734110) (lf 12819308695) (lf 12819308695)) (node (lf 118211594469526) (lf 124809334865934) (lf 118211594469526) (lf 118211594469526)) (node (lf 2072701) (lf 855765299369590804) (lf 2072701) (lf 2072701))) (node (node (lf 104464276209806) (lf 17046757502) (lf 104464276209806) (lf 104464276209806)) (node (lf 1432179320012783646) (lf 138546787385396) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 6510338129) (lf 1022413883576811558) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 1044919782925385754) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 8560118003799113007142) (lf 1335429)) (node (lf 8338730055520019054755) (lf 119855693643860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022425979412856888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 12550758563) (lf 1035922479140667420) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 136354743648356) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 7600842271570151194654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858316945) (lf 125351842578528) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007157) (lf 7674692289463813898254) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 113258623778868) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638710399019) (lf 1035922479812231212) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354006106264) (lf 124804502634516) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544365527102) (lf 7674539171474529533974) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 303109) (lf 3178809) (lf 855780692532379696) (lf 303109)) (node (lf 1026915284114751620) (lf 1144031962022789206) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 13690994764) (lf 56630687948871) (lf 56630687948871)) (node (lf 1044962122311188646) (lf 120958896332860) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112711552835723) (lf 3440993) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511147) (lf 13825064988) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 113256140800078) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 990888684440387596) (lf 15906480301) (lf 15906480301))) (node (node (lf 10000416900) (lf 229383) (lf 10000416900) (lf 10000416900)) (node (lf 797232803100295312) (lf 139648580960286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569923) (lf 1022413881831981068) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 6493947549655459119124) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093878285) (lf 1089620) (lf 4093878285) (lf 4093878285)) (node (lf 9224227824150620029082) (lf 12482723892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766861) (lf 1022408385213284378) (lf 139103053766861) (lf 139103053766861)) (node (lf 3416479) (lf 855766398881218582) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204807) (lf 3277119) (lf 990899682778054716) (lf 204807)) (node (lf 3288670247) (lf 7516979207) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 14362001492) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 124807723860036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 96217938911371) (lf 3391851) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 113256140750876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 1026938369496236116) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 6124985643284297842702) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 927828393583034398) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834773) (lf 8412679154799943008286) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 1022407284896333838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712016057) (lf 6936804515414115024916) (lf 16712016057) (lf 16712016057))) (node (node (lf 52228882915351) (lf 15435874309) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 927853678659469364) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451415) (lf 1022418281489170468) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 7969840201240773361690) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3457357) (lf 1044939574134685758) (lf 1384593)) (node (lf 12416589993) (lf 837756396002066460) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 139652339056726) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 124809066037336) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 1144034160575987740) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1144031961552781398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 7010456380421731205134) (lf 974931) (lf 974931))) (node (node (lf 972878684850667668) (lf 94561490010119) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12013854871) (lf 94564442865708) (lf 12013854871) (lf 12013854871)) (node (lf 66526426882133) (lf 1022399588717477908) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436586065690684) (lf 882786897133862932) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6509813789) (lf 981896877879017548) (lf 6509813789) (lf 6509813789)) (node (lf 105015911243935) (lf 1117018059967332404) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 7231916400593078714404) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3244321) (lf 8560118002699601379364) (lf 90119)) (node (lf 10625756948515482959888) (lf 963883578881130574) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 17114325151) (lf 112162668904506) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579))) (node (node (lf 7379454317793767374980) (lf 3260753) (lf 120959433162820) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 963857187447488540) (lf 3154485291) (lf 3154485291)) (node (lf 8560262142083443769540) (lf 136354072559706) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941707) (lf 16846127198) (lf 1941707) (lf 1941707))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221927) (lf 138546787385372) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412365) (lf 1035945569556414550) (lf 53331750412365) (lf 53331750412365)) (node (lf 111830139851395718072385586) (lf 6936723447322287325198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 11678031918) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954029718) (lf 113261241024556) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526963769429) (lf 1022418280415428628) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980484285) (lf 7969930269934786052116) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597575) (lf 3522861) (lf 990906278371524646) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 981902375437156438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 1026922976333529146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 124806918553656) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624369291) (lf 3342681) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350181) (lf 6442876956) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 16643981424) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 8559955859918876213260) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 3539327) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 112160789856286) (lf 1450033) (lf 1450033)) (node (lf 114912791167120) (lf 9371981942711529554020) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566565) (lf 891790797853736974) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952621706) (lf 6442876935) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124558541550600218) (lf 113261375242286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 1022418280549646358) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17047716088) (lf 6936768487716607623190) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 1613957) (lf 3326265) (lf 972874282844225584) (lf 1613957)) (node (lf 10847144904496058220550) (lf 1035947769988956250) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217821735768159698950) (lf 139651667968076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 1044959920737026108) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 918828891447050372) (lf 3424613) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511141) (lf 15301640220) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 9371927887421373104206) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 7674692288364302270476) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 9060483100) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 97318323159184) (lf 927828391100006430) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544308436063486623812) (lf 1022424876948422668) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 66528440164409) (lf 693635712783958036) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2080595983) (lf 14362402902) (lf 2080595983) (lf 2080595983)) (node (lf 33539064504365) (lf 13825065012) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 1022421579353014298) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211529) (lf 120956346155030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598057) (lf 3260741) (lf 990906279847919676) (lf 598057)) (node (lf 7046766629) (lf 1035953267547095140) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 917588) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 124807858077766) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600770206283894702214) (lf 3408241) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1433647) (lf 6443139100) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 126450683084884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 5682272792713718054926) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410069) (lf 981871589111578654) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 981871587702292510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1022420479036063758) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 7010609506107596963860) (lf 1040507) (lf 1040507))) (node (node (lf 87421577519247) (lf 1089648) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150198956) (lf 6443139124) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1022425978070679588) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 855768597904474138) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 120957285679140) (lf 155659)) (node (lf 2617548835) (lf 113258623926350) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812062219) (lf 3424597) (lf 990910679236673616) (lf 1812062219)) (node (lf 11745468587) (lf 1035914782559158300) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 15435874400) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 6936615359831718608908) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 3391869) (lf 14027202705) (lf 14027202705)) (node (lf 105015105904807) (lf 1117018059967332380) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434513) (lf 1035947767908532314) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 6936768483318561112078) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251090) (lf 963865986695086126) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 11511308765289616048152) (lf 11543511084) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 1022425976996937748) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9335178535360133824700) (lf 972858889681436692) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3260721) (lf 8560118009296671146032) (lf 1335443)) (node (lf 95119098552483) (lf 1026938371710943318) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840344261) (lf 8486529196882861523002) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 1022424880169648188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 24740957921293) (lf 3473755) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 136347495333916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 139654889193596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 6936669403027247153164) (lf 8389500973) (lf 8389500973))) (node (node (lf 1220629) (lf 86870344319004) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 119857371365406) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 127558583541864) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 972855591146553358) (lf 7852564533) (lf 7852564533))) (node (node (lf 1946378253) (lf 918836587491065914) (lf 1946378253) (lf 1946378253)) (node (lf 105016045559979) (lf 11677728814) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 1022425977131155478) (lf 121510733373595) (lf 121510733373595)) (node (lf 2081016) (lf 7010609507207108591638) (lf 2081016) (lf 2081016)))) (node (node (node (lf 581639) (lf 3473723) (lf 855785090578890808) (lf 581639)) (node (lf 11745419427) (lf 125353251864672) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044291) (lf 13825212494) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 104460249186366) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81604190059559036492267526) (lf 3408231) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 16912449564) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 1144027563506270286) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 990896381021896716) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429659287) (lf 783713205506916382) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 9371873817837565493278) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486509076) (lf 124809334849548) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466033208) (lf 7674584206371291693076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228112407) (lf 786437) (lf 4228112407) (lf 4228112407)) (node (lf 68723570860077) (lf 786484) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 1022435873004388378) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326217) (lf 990888685379911706) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384583) (lf 3211591) (lf 972880879913992252) (lf 1384583)) (node (lf 11342766245) (lf 126451354222597) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 119861129461846) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 124809335406672) (lf 893003) (lf 893003))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 138546787287068) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 1117019159478976596) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488242360368) (lf 7010438366023221690382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5973155865) (lf 1026907585385365534) (lf 5973155865) (lf 5973155865)) (node (lf 12416606375) (lf 86868935573534) (lf 12416606375) (lf 12416606375)) (node (lf 118761685926038) (lf 936826794463068174) (lf 118761685926038) (lf 118761685926038)) (node (lf 2089211) (lf 846758100114833428) (lf 2089211) (lf 2089211))) (node (node (lf 855771350710796430) (lf 17046683653) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705583) (lf 126450683084852) (lf 69823216705583) (lf 69823216705583)) (node (lf 105784551419033653416149022) (lf 124809335046180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326229) (lf 972862188216320026) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 990888686185218086) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1144027563976278094) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 12483166266) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 846777891659677752) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9597722763) (lf 3359063) (lf 120960775340120) (lf 9597722763)) (node (lf 11745452195) (lf 94561490010140) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 17046683744) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 5682263784414951669772) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 1144052852273938460) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901283135817486237712) (lf 8486529214475047567450) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 792711606051405838) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776331) (lf 1089588) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622809) (lf 138550008840236) (lf 16711622809) (lf 16711622809)) (node (lf 119311374549144) (lf 1022435872601735188) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902529118) (lf 6936669408524805292054) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3473717) (lf 990895283926171696) (lf 1089541)) (node (lf 774711505958748292) (lf 1117010363385823237) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1026932878448541828) (lf 13690896460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 1022431477239513148) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238057828838834188) (lf 981886979388424220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 963882476886474828) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 990883186882166796) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840616371656237060) (lf 102263507337244) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124826914660876304) (lf 10604118046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698602707) (lf 1022401787203895308) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 7969669061156398088212) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 13691297868) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276699) (lf 139649654702126) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126020867820175514) (lf 124804636852246) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227907) (lf 990895282181341206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1630343) (lf 3244349) (lf 1044956072177893432) (lf 1630343)) (node (lf 8486285992611741450374) (lf 126450683084807) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 136353267253326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 1022431477776384068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431691) (lf 3309929) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 1026932871938015260) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 9371981930616901648462) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 120955675066380) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429708439) (lf 10603446279) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286643) (lf 1134993975838146590) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106488855) (lf 1022399588314824718) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 990883187419037716) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810909) (lf 16643981364) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332689936415) (lf 1044959918455324698) (lf 53332689936415) (lf 53332689936415)) (node (lf 3260685) (lf 828747000140202010) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384581) (lf 3375437) (lf 936853182406590526) (lf 1384581)) (node (lf 11879653541) (lf 774706000279355420) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 14362214486) (lf 14564270279) (lf 14564270279)) (node (lf 909355) (lf 124809335472216) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 3506547) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 1135024762163740700) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405532684431) (lf 1026938369496318038) (lf 131405532684431) (lf 131405532684431)) (node (lf 958547) (lf 675618015739559950) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 1134993976442454046) (lf 12416393365) (lf 12416393365)) (node (lf 12416508055) (lf 9150611968144450551838) (lf 12416508055) (lf 12416508055)) (node (lf 1777753) (lf 124804099981326) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 7674728321559367811092) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 104464276177038) (lf 927853682350473292) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819325103) (lf 139646433230900) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 846767996055027750) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 8560036937906308562980) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 7010609516003201613862) (lf 1597573)) (node (lf 1351717) (lf 125353251864660) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 927843784262795322) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 936849884207251512) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3178841) (lf 10403045515) (lf 10403045515)) (node (lf 12550758539) (lf 94565516541980) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 139653278580836) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 7895990176750040891422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912791199944) (lf 1117018059967332448) (lf 114912791199944) (lf 114912791199944)) (node (lf 8389599349) (lf 990895281644470286) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868939) (lf 8926167092) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638710399003) (lf 9150620983040286703660) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1044959918052671508) (lf 1794139) (lf 1794139)) (node (lf 115457101795695841518534718) (lf 990876590483390486) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 565253) (lf 3211577) (lf 7969930285327948841008) (lf 565253)) (node (lf 1026915284316102788) (lf 1144031962157006934) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 98530627489893313900199942) (lf 125358016593996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 124809335242812) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552868493) (lf 3473761) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 688156) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 963883576398102606) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 792710506539778060) (lf 1957999) (lf 1957999))) (node (node (lf 10201768068) (lf 1105948) (lf 10201768068) (lf 10201768068)) (node (lf 97318457409704) (lf 7600977379558972555294) (lf 97318457409704) (lf 97318457409704)) (node (lf 14698569875) (lf 1022418279878557708) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 6789095454835348815892) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537050976269) (lf 1106004) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 102261024309300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 1022413882771505178) (lf 138553297944780) (lf 138553297944780)) (node (lf 3449251) (lf 891795195900248086) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204817) (lf 3350935) (lf 8560172059089269456956) (lf 204817)) (node (lf 3825541159) (lf 138546787385349) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 14630469716) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899593) (lf 1044959921273897028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955787) (lf 3457387) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707655931444491223180) (lf 1026933971449659420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1035945568885194836) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040714415) (lf 7010429358823966933006) (lf 16040714415) (lf 16040714415))) (node (node (lf 204823) (lf 927828393717252126) (lf 204823) (lf 204823)) (node (lf 33538930286629) (lf 9150548917749667250206) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022408384407977998) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16711884985) (lf 7674674278363839266836) (lf 16711884985) (lf 16711884985))) (node (node (lf 52231030431771) (lf 15436128358) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685099180) (lf 112156629106740) (lf 12685099180) (lf 12685099180)) (node (lf 52232909938719) (lf 846766896543399972) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244303) (lf 990895282449776666) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3490125) (lf 7674737355146901635140) (lf 1646737)) (node (lf 15637815465) (lf 10603446300) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 14630518874) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 118755510960216) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 401425) (lf 3408249) (lf 401425) (lf 401425)) (node (lf 105015240155307) (lf 125351037239324) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656526) (lf 8486529212276024311894) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974899) (lf 7231817309306648477710) (lf 974899) (lf 974899))) (node (node (lf 1269787) (lf 11543814188) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 94565516607532) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348809) (lf 1022401787740766228) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 8560172037099036901396) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509813785) (lf 112159112298572) (lf 6509813785) (lf 6509813785)) (node (lf 140200551866543) (lf 126451354222644) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 936839988602601510) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 990888686051000356) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155655) (lf 3277089) (lf 7674692301558441803812) (lf 155655)) (node (lf 1297089471254331416) (lf 963883579015348302) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140200551768223) (lf 113262180548666) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779))) (node (node (lf 1138699) (lf 3342673) (lf 8560226107782356140102) (lf 1138699)) (node (lf 3959791659) (lf 981871586225405980) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 127558584336488) (lf 1941675) (lf 1941675))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 105015240155279) (lf 139646433230876) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 9150621006130030886998) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 7674593210272011567118) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707979) (lf 918829990421299246) (lf 50031738707979) (lf 50031738707979)) (node (lf 104465551376534) (lf 11543412780) (lf 104465551376534) (lf 104465551376534)) (node (lf 103971162662587912732344344) (lf 846758100450377748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980353213) (lf 990906277163565076) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1204363) (lf 3457327) (lf 936839988267057190) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 117654187327493) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1035930175722487866) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1044959920468590648) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 125351036878876) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 16912449648) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6936651388628737638412) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013756563) (lf 86870344318983) (lf 12013756563) (lf 12013756563)) (node (lf 26941189365801) (lf 113260301500446) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912656949392) (lf 9372081021903331885156) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566549) (lf 990906276760911886) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983751221386) (lf 125351036878855) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178115550791936065562) (lf 11677630510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825607806998102042) (lf 846759199962005526) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17047716088) (lf 990888685111476246) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 122887) (lf 3359035) (lf 120958090985520) (lf 122887)) (node (lf 10847144907794660253702) (lf 1117012563281772634) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023060679) (lf 13825114190) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 1022424880303865918) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891648401540) (lf 3457381) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 15435874332) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 1026933971449806926) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 990895281510252556) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777031044749778950) (lf 136347495137287) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466419) (lf 8486430102297896402974) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1022425976460066828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 66527500640313) (lf 8559982885914686996500) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (node (lf 33539064504349) (lf 688180) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690034767) (lf 1022424877887946778) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 1044917583902130198) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605869320014184452) (lf 3293509) (lf 936852082894962748) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 1035953267681312868) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 16643981396) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129196200) (lf 1044959921408114758) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 125351037141020) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 7516979284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992432) (lf 6124994650483552600078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893717) (lf 981871589245796382) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 9298140884738121613342) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1022421578547707918) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 7674692292762348781588) (lf 1007707) (lf 1007707))) (node (node (lf 105014032031895) (lf 917511) (lf 105014032031895) (lf 105014032031895)) (node (lf 16912982188) (lf 117654187327540) (lf 16912982188) (lf 16912982188)) (node (lf 52232641437727) (lf 936838889090973732) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227925) (lf 990906277566218266) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 1044956070835716132) (lf 286731)) (node (lf 11208532131) (lf 113258758144078) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 12483035194) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 1022431476434206768) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2885804043) (lf 3473749) (lf 972891875030270032) (lf 2885804043)) (node (lf 11611234467) (lf 1116979577059786780) (lf 11611234467) (lf 11611234467)) (node (lf 6107521035) (lf 917600) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 7674485122781442850828) (lf 1859787) (lf 1859787))) (node (node (lf 936845489248256140) (lf 3416479) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015105904783) (lf 126451354222620) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 119854284406874) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056403) (lf 7010555459613533536270) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 1035923580733145134) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1405189058262794264) (lf 125355869110316) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136903762043081) (lf 936830092997951508) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089087) (lf 120956211937300) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3309873) (lf 7010609521500759752752) (lf 1597587)) (node (lf 125905424130211) (lf 1035945570965700694) (lf 125905424130211) (lf 125905424130211)) (node (lf 918844288368394372) (lf 9150611983537613340730) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 891816086956720188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42333143965709) (lf 3490139) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 12482723868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 7896134317226884448332) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315497005) (lf 990876589812301836) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 8925904924) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 10603986974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 1022395190134030348) (lf 5704933443) (lf 5704933443)) (node (lf 7852433461) (lf 120955809284110) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878299) (lf 102263507550266) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559963) (lf 11677859886) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1022431474689376278) (lf 120410684874907) (lf 120410684874907)) (node (lf 2064632) (lf 7305757412386998288406) (lf 2064632) (lf 2064632)))) (node (node (node (lf 1171591) (lf 3506491) (lf 990906279579484216) (lf 1171591)) (node (lf 127005338427555) (lf 125351037239303) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023109831) (lf 125358150811726) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 124807321206846) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370651179753903570950) (lf 3424615) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 17046683676) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 8486529207877977800782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 990900779068473356) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546515) (lf 86870344499230) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 963857187447930910) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 124803965763596) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 990882087907393556) (lf 16712114409) (lf 16712114409))) (node (node (lf 6375596055) (lf 1089632) (lf 6375596055) (lf 6375596055)) (node (lf 68723570860061) (lf 15301640244) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 124809334964250) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178765) (lf 792718203121172506) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646727) (lf 3260743) (lf 120958896291900) (lf 1646727)) (node (lf 11879653543) (lf 1144040758115811430) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 14362083414) (lf 7047159881) (lf 7047159881)) (node (lf 892971) (lf 124808529166416) (lf 892971) (lf 892971))) (node (node (lf 1140973581) (lf 3391859) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 117654187327516) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 136347495825492) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 7305586271203111387150) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 1035914784640122910) (lf 10268893333) (lf 10268893333)) (node (lf 12416606359) (lf 1134993975838244894) (lf 12416606359) (lf 12416606359)) (node (lf 972895731106496662) (lf 1022431474152505358) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056411) (lf 8560136008302017871892) (lf 2056411) (lf 2056411))) (node (node (lf 87421510402190) (lf 17046741118) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823216705567) (lf 7516979252) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 124805576376356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 120956614590490) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 792724800190939174) (lf 1138821)) (node (lf 12013854883) (lf 1144027564110495822) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 130307766132901) (lf 1022420481854636088) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403029131) (lf 3408215) (lf 127558113624158) (lf 10403029131)) (node (lf 12550791339) (lf 11543085084) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 126459138850916) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 94568603549726) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298454544) (lf 9150612001129799385178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 990893082621181966) (lf 1728691) (lf 1728691))) (node (node (lf 120407194820747) (lf 1105972) (lf 120407194820747) (lf 120407194820747)) (node (lf 136351858360472) (lf 139649520484396) (lf 136351858360472) (lf 136351858360472)) (node (lf 136354006220952) (lf 120956211978260) (lf 136354006220952) (lf 136354006220952)) (node (lf 14093884496544902529086) (lf 7010456384819777716246) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 106501) (lf 3506485) (lf 846773493277622320) (lf 106501)) (node (lf 8412490009117514285188) (lf 1117010364258517078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878649892996) (lf 117661435084876) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1071984270166999238) (lf 972880880249536572) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 1144016568389681180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849541) (lf 963882477960216652) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484301) (lf 6936768482219049484300) (lf 16980484301) (lf 16980484301))) (node (node (lf 83572884127876) (lf 229381) (lf 83572884127876) (lf 83572884127876)) (node (lf 97318524526761) (lf 136350046027806) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 990874391325884436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1946329101) (lf 13825515598) (lf 1946329101) (lf 1946329101)) (node (lf 105015911211163) (lf 963865984212058158) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1044959918186889238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 846759199626461206) (lf 3260675) (lf 3260675)))) (node (node (node (lf 57349) (lf 3277117) (lf 1044936275599802424) (lf 57349)) (node (lf 1384489) (lf 7516979205) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 138552290541646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 1022435875822960708) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938927759) (lf 3342697) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812884109) (lf 963883575726948380) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1044956069225103372) (lf 16040911023) (lf 16040911023))) (node (node (lf 7895918115861830975622) (lf 10604306462) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579237) (lf 8043744273325080887326) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470535) (lf 1022401787338113038) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641107641) (lf 6936768486617095995412) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 17044242358287) (lf 15301910628) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570745373) (lf 16912449588) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701855) (lf 1022408385884373028) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 7010609509406131847194) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646725) (lf 3391821) (lf 990910678028714046) (lf 1646725)) (node (lf 12416524453) (lf 783713199668314140) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 136353804124246) (lf 15638012103) (lf 15638012103)) (node (lf 811083) (lf 120960775577688) (lf 811083) (lf 811083))) (node (node (lf 139277) (lf 3539315) (lf 139277) (lf 139277)) (node (lf 91277957943850287122169894) (lf 119853210615836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416656582) (lf 117655261151318) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 958515) (lf 8559964868217642598414) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 1144001175697211422) (lf 14563877013) (lf 14563877013)) (node (lf 12819259559) (lf 9150620975343705309214) (lf 12819259559) (lf 12819259559)) (node (lf 53332287348821) (lf 137998239514638) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 7969876226739257507860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771350710796430) (lf 112159112200268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 1035953265466703924) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457315920) (lf 1022420480646676518) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326231) (lf 6789194542823244169252) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 7674692302657953431590) (lf 1138823)) (node (lf 55528894275619) (lf 126452763508820) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 102261024522298) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3211609) (lf 11476787339) (lf 11476787339)) (node (lf 6862972516324592599178) (lf 11677319196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 15435956326) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 7674512144379207122956) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651726) (lf 10603626526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 941365585509941392) (lf 126451354222688) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131109) (lf 846754801579950094) (lf 8121131109) (lf 8121131109))) (node (node (lf 837756402512576650) (lf 117656670355508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115739) (lf 11677368366) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002698) (lf 1022401787874983958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114718399) (lf 693636812295585814) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1155205) (lf 3227961) (lf 990906279042613296) (lf 1155205)) (node (lf 1368103) (lf 119855693693018) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 126457528238156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 103360737558588) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3490145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460059301) (lf 14362001436) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 963883577471844430) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 6936804511016068513804) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 113258623778844) (lf 1237015) (lf 1237015)) (node (lf 797232803100295312) (lf 918821191845249054) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981902380672499858) (lf 846753702403866636) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 6936669407425293664276) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020865789331144716) (lf 14362001413) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 9224218816401005428890) (lf 102262098051124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832845004) (lf 1022418280818081818) (lf 14832845004) (lf 14832845004)) (node (lf 3514795) (lf 990906277297782806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3547567) (lf 7969885255928744820796) (lf 335889)) (node (lf 7046766631) (lf 138547391594592) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 786516) (lf 5436416071) (lf 5436416071)) (node (lf 1117020816129425608) (lf 1022431477910601798) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 113811198697611) (lf 3506539) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488486540) (lf 113257214492700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1117010363385823316) (lf 52232104501263) (lf 52232104501263)) (node (lf 1144045712428351662) (lf 990873291411587086) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3825410071) (lf 86870344761374) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 9371909846634584522782) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 1022413881966198798) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136904835801273) (lf 7969822183543728963604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696838159) (lf 15435874311) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150198956) (lf 112157702848564) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 1022420480512458788) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 846761398649716762) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3440975) (lf 8560181070686570725444) (lf 1384601)) (node (lf 15637881001) (lf 918821190502694940) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 125358956118106) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 1044959922616074328) (lf 1958125) (lf 1958125))) (node (node (lf 663569) (lf 3424633) (lf 663569) (lf 663569)) (node (lf 97318524510351) (lf 126450683084828) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 1026938370301657174) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 811091) (lf 990876589946519566) (lf 811091) (lf 811091))) (node (node (lf 32437673631771) (lf 918828890909671468) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465954128038) (lf 102266124582956) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769431) (lf 1022407285298987028) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549853) (lf 7674737328758622568468) (lf 16980549853) (lf 16980549853))) (node (node (lf 6509797401) (lf 1026932874152804428) (lf 6509797401) (lf 6509797401)) (node (lf 140200551866527) (lf 1117019159478976564) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075)) (node (lf 3490077) (lf 8560081973902582349860) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p32371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23e4450520190021f6648387d8a3ff08148fec8a123f723e440247d192121f428fcc8890a8d29465268a51010947de0338227101a1f128fac7c711f2220a8f9c4a7187947c60278322a3df041c04241a582f202120d1c1a5004e068a8f6c287079a0e928f5d0a70e4e19b43ba51e9874a47842d351e78a6a105422851e5870e0dfc090817102ad478e3b785b50d161e828f0c85110be22c286fd0df114d22664808898a3bf043404251dd90be2142468c8eb11a1246648c88470f2f1d943cb86fd0741476e872890aa3b31b9c192831aa3af1a0c33f84050f41475629985c50b3d474e3b481850b96168a8e8c0830689473e8b7869890ef21dc8e6c90f1171451e2fe9146a3971cf43638794a39304140725171887618a245fc8bf22e1471e35780b121b9471613d8396a38711f40424189831220043fcc9070ff1470640387c98f92019a850c7710d2e0a6c14e90a0a37f201441fc8f9107d46f613c8666908722d4421455d8a6615728ddc14b01091f063e0881ea27b44f43ca51b98d821e5246ec8dd0cf946063b8871706a20d4c8c085b8a36f14ec01947bb8f7624328dac5070dd546ce1a5914ea27b1d9c48c891d0f821eec48588a9227a19b43bd51b1852e1a628d7d17f0d3146b607084fca3570a448a043fd8ee20ff436d87a0a353246c45351718ece168c2d0867322e11e6e3b2879aa34f113c84e51a58d9a1e6a45fc763123224743e087bb121622a48d247bf8f7e22fa859c7712165449e0339127072146962d185a10cda1bd43ba516d87ee45b28a0c771069645022cbc77106960fdc1dd45938b2602042cb51a38ee20ffc3d0434182aa07c219ec34100f60cf28d0c77107f21e828cfc771033242a28cec155070d466e0aa8570a333127424c8032a32f1d943ba914d23254656227863d0a0213dc188810701c5464e3b2873d0d8e1e5a316c5fd0c59464630286d5089e18f28c7c49122bd4636139826d0c3d462e302860904a923663e088d90cf922be3df88aea3131aac8c3c5df0eca46143ba890b0f82229c48c90d0a30b177c24686cd0eca1bc437a87950a46167a8c1c90f1151460624f8032a2ff125c2498032a2fb1e54291c523115145ee01781a0a2f3029420b8129006545de1ed86b905b545d61808342a2e7233c48f51718df61e528b7c6070c1200ca8b6c77106960f028b5c73f0bca1e528b4c91310f723ac43d51678d46141c24480b1095d45963739163921a243c4725161a146238a8afc6bb222145762458765123a1eec45489190f82242c3ba86f50b3d456e36091598eca1e5a8abc6b30d31455630187350d62187a8a9c0e1052e0fec18f5151852e0c7a8a7c155070145368968918a2970e0438b8572919f240446742f785120bda8a4c28506520bda46dc8db0cf9451e21d862ca28b04241a151438cfa22b447588dca2830fdc1dc513f8306436a89ec7670b3e1bd43bc513b8cde19ec37582eb09c944e6295855aa26b1a2433f9134a26f14d40aa85728f2b1d943ca51358e6a187a899c59f095e21d6453891b10e944c60bc8396a25f229c896c91b1215209e4758826a25703ac074802700f2055a894c38f00ce449e42087c991c21f22892c34f0e3204941c05123881a114a890c0530c620c1412a511f808609b41078238817f00fc16580be840f058c08a8131040e44763f289091005063e29a85b2831b063c006818c823f03dc101411d823e047438c413d808204f288dc04102ea021288cc20f0469445e1078236a22b09bc13682da861b0c341db8215053d444e2388473099544463b882910d31443e36a910d89221a6209bc11b026d442e133838aa213046c0ba8136a20f0a3435d84950d31441602a84770109440e1658344a2031db438c50ff85a243e287ed0f901821aec16d50fb875e067a87cc03f017d2036484880ca1ef003c00082250d5208a2008c011000a0004033843d0f8621ae483886a8efb1f04485877c909f1d8c423884f0f821efc48588af0b42168c37a866d0ef91ef611183d10f7943d62408084a1e723c4480884aa1e3046409d50c78ede431a3dec4230e5602c42fd8615118a1ef44108879216e19ec25850ef80f21652876c52b0aee156a875c6dd0a0143a62c7856aa1cf064c0cb8032a15714d43b790ab0b72127c22950e59236211a871c1e5070d438686585f6a1bf246c45b45238f76247228ec51d00fa148a86ec505091212ba84fd09f0b7142de35790b6a1b71d941f686cf05121e6c85d83a4a1b305542b650d78aee17da30ec6030c3943563f988f90fb9434e3b784950b6d43463b286cd091a1e5437d859ea19f06141d450cd86961c62865d0a3116d43263b78535218f126c2d850c58ede42aa861c7290d5a0f4c3bb50c18ee20d2c1dc50bf8f0e1eaa85ec765217942e63b290b8a17b1e643cd86f10cd61dda85cd0b90f82242c3bc86f10dee1e641d190bb923a21264878848a1731d94423891907461bf43cc50b781620ad285ac349074142ce1a58297077142c628285f6a15f11f433350ad8eca229c45487c10f76242c48e87750cd61e52855c49b215314d42dc48db921e236a853c7670a5a167a852c40d08e21ccc21950a392362462850c5b7213f14ec29e8032a13b181436b82530c79426e2098458a1331734244843b09c1333e35f86c3199d198603c807f0689197e32f80830cc1) (ReplayFast.packedGroup 6 0x199a43fc87f240f22642ad51ed820a03a28f5c28511b913e634584f8a3d3103422a51e58f621ee28eac57b0e91465624590a6a2e31b548ca515d806e488a8a4c76923d144ee368913aa2671d9c899512b809e496a88cc603248d440e1a7923aa1fb48148f250fb8ec647aa103c1ab040d427e3b7909ea1a3010c88c50cf807e43f285ac74122e142ae34f915ca1330154855491b8bbe4342487c769219d242636490988c5717f431549078ee24892480c1b91d5923fe3b490b491f3012490348f78bfa487247ac053242523ce3b2923091db1da48f648eb8ece4752474c6c522912386028912a9197025c87d48c38212440a1d2c769074918462fd8610826300e409846298bfa18a2113c03b044d08a601d8228844b00ec1124427807a109a212c03d084910a601e8428816f00dc05b40b3806e02ca05ac037016902e601b80b8828b01240a241438092050a0a3c049028d05060248140819b011c06640d1808e0342067c047019d034e02380d28487012c121424580960912120c04b048109260258248826b00e409a422b807608aa123c04b048d04ce01c8132887f013421f4441809a110221ec04d0879111602684448887013422147998eca1e62445c90f1115230648788c28f97246c3e548959236232a442c91b11291ede47087b690cb2384432481991c22062407c8e1101d1f5647087d4905b238441647df91c21f7a437c8e11109217e470886e8f6b23e43da481791f2205a3f9c8f90fe51f9e47c87e69073217c41c482590be209244dc8c111352246460889090fb230443e47ff91821ffa46ec8eb11b9235e47588e8918b240447f4833920220ca446c901111921a648088c490bb217443448d590ba235a452c85d1149221e42e888690e7217443948b5916a235242cc8b510b120be45a882e903722d440d4811916a20423d9c9090f65218e484886290a7242442947b1920e1ec2409c90710251c1647b870491bf23d438247cd91e61c123e5c8ed0e0919f646f867c80cf1f3403347c58f96019a3e1c7c500cd1ee63e18066802b1ee400a47b78f6e00523dac7b500291ece3d980149153178c1f7818507461c0c3b283a50cf61bf433a879d123a243c45485a6a34b1d948d243a18ed20e821d4c76907510e8e3b483a2874f1da41d347758ec61dd23bdc7630ef51e763b2879c8b471d9c2d145a78ece169a2cfc7670b3d16863b385a08b4b1d9c2d246138bf6184a30ac5fb0c291ef635787bca393013c8e451e780aa479a890c26f224102fe08480bea31b180c8c6512380aa448a8bbc29122ed454e36e9152a2d71b348b550a98ede42a20c7c76f031d445e1369116861b028c18651098082442209bc041026d497604b90fe84ab014c12a445580aa115222cc05508b1114e02a845288a30154228445780aa115a84dc05521351e863b687a0846f010c11b45b58ede16d22d9c76f0b650f063b883c08b731dbc2dc45b18ede16c22dbc76f0b6d031601f80c4818300fc060421b8c12086a20cc607083104ee020813a81cf013c07340eb809e03aa31ec6050c7943c602090f082af01440ab40e9809e03a2071c04f01c5039602780e4818700fc06140c7807e031a09cc0410271187e301861e8c47180c311463b8c0a18ea31cc6050c7118de3028636846b010c11a423d808608f211cc043047108ee021823a88630114218442f808a10ba21ac045086910ce0228432886f011421b43b98ee20ee21ddc77107750ef63b883bc877f1dc41df50c38ec6430a310c6030c41189630186248f1b1dac3c6524d809e4932011c0430045462e029918aa14b011485247b18f62005292dc0e3013e49660508698a4af329c5d983291729495622a8607082a1c62927c7190256493a929c691053a0a6c38c92518a6e14e4019524f8d22493a2c6c167007a1632927c68f014e45ba315c6c70c55493608384eb01420392925c6a904460aba924c34b07ee4672921d24300aa15c2923c6090d2208e416e5245891214142725239872a48e291ec14d2479490e2b8856d082a114a766cecd036e3dc2920c1ab036e3aba91fc49109f948f62c88570a4774814016812104aa0e1a91cc393010948a67c781b71da9008e036802304713e0e7c48ee109b63e0a8e6cb39192607ec566512d872a052c1c0485190a2217c914477d8ec61df2486d1cd1219211e3b1912c8f831f0442352378e4a1a943bbc7630eed20d641a882391d6208a91ac48d214d1de63b18778a16b0a2485a523385761a62918c5330bb61682896c777123344b448c488191d62202917c5db0f293ab60d581b71d591df63be8846a45b134c4da458d8a861632915c5630e3148a64929192904323144808820a1e743cc382522784b23812906d20d00cd489617f83070781488e033920d0171488603880750675229e453891b116e17da43ac8750951231e47588c6a43f1db43b883070811487636386288f8f23e43e380669013221c102885d1011145e28b91f5a3ea019a90dcb1907da2c8a90cd11f0705485e4628901122148560b88084a4270c0412a52118ace07d28fec20923fa162a907c89d0fdf241c3f748ef921e23bc38251fb840a227e8fd87f28b1b1634099889f0fcb24243f2458d88ce1632906c7d10f89482e402820aa41305a489452078226050a902c05100a60e1a901c72d11e3240447887049143)) (q (ReplayFast.packedGroup 6 0x202428953f582620e2c9f9c8430fd54fc618a93d28487189c12153ef81fe201444182050a26070426b9396a21b10cc21786b322194fb63f78813028209040e082e501c54fae343869709a14fa62408526a7cf06dc09953e5822a06ac09953c989064f2227fc8730fed13e627c84fea7c71b4c3d043318f8a20bc19853cf809600ec10693cf0486204c40587b90ca2089a9f0c10d0a4d4f7e2618526a7bb042c29253db810601fc2ca53d9a77e149a99cc07f26714f5e0a08013048148fe36c923ea7ab19fc34584d0a7a71aec98a53d188de45729e7c03b0c9619048fb53cd8fde23e29e5c08300f614929e4c75f0ccd459634f9164a78f118c3e353c5821a14940418342a7871b5c1298638a7831a1434b82daa77f12d42628698a77b098c01d804902be1f229ddc167022615540a253b99406177c50d4127824e025c1d881a6a76f1fcc0a253b5824e1c629d9c21304714ec6031806100ca089440887eb0fae4ebe098800d01651f560318061001e004c3ea53ad86de1c629d5c37b0e311f5605987d502654ea630d8432a74f12f421753a5822a06c409948b38fbe22ca9d1c09701814e8640887eaa73f10348f4865908654e7635a86990582187a9a4c1312692050a9cdc34f00654e66227866681a3022406847fb822e062c0a187f30ff5091e40d8246a72f025408180e4a72b04fc0be80c903ae07b45444797a14643943cb53938e2a0e0a9c8c7690e02237442689210f2d1c0637c8701271f45649c6d0bb07414e2e24d85b8a71309d411c5165a2ca1dd29c3c277046d4e160e5815d26f2045c3ee87f30285470e02291c28a2f11ac2fa80ff0a2d4e0e30d8436a70314d42b64d1d9a3a15dc6754ce18a6614ac670537fa0da17cc831537d8dfa0e829bdc11702814de604680cea6ef1fcc0a053758a862a8a9b9c46b1ce14dc60d1812aa43f0414183921f22554dbe40887c4a6db36bc2a98e6ea6d715dc2bf8c66a56749442b651738e524aca47bc73d232645cc47b53698e2e15b28f4c47123d14d9e462891ea6cb08341125363858e08da9b0c7130ad94d7e1b18de91bd6378c2fa81b90b194d766ce83631be12dfe5bf83c5078e2a5a5bfcb7f07a22aba9adc77f0e6a10cc265535987aa2a5a9abc11d027543363b890cca6ab05dc09e535385220ef29a8c70b077d4cde1a5933686a70d4c1df534f8aee04bc9a6c52b0a8d4d2e36a82510c794d263f287f0a68f1b5434c5345812e06829a1c103018d4d06367879ca67f04bc1b24cb78a0a32da99ec34b07014cee3c3933aa4ff1c9c93f533b86960fe41dd4be38d4e2f8a3eac7d50fd14ce603c8342a66f0fd414b83c08963122c2585335825e152a998c7c9266116269078588a66704a429f802b03414cc64518588a65f494c1dc532d84a60e1a995c12102ad440e881825500520682994c6fb0ce6167a993c21d08361892992c6d5089e18da396c2230e5a184a990c3f126414c8e1e488fea6431b3c3cd531f8e4e1de298ec34d04a9243e1f58289121d4c6e3378776a6330a3416f5317851a0c7a98ac28d0d314c4e0c283a6a62314b42d04be3884618525efcbdf0a0a2f8a987c3b10e314c360fd8ac8a61720ac41f8390a6130b842638624a60f222c48e52c98daa4b22982c6770b3d4c0e4458896a603025401952ff8d5a1dd2952c729254947ae36891eaa5fb18fc31c52fb87aa1ca43bc52f981961b4417c485590aa1f9c09851c1a382080a97bc08300fe166a97ac69705bd4bce24680cb0da21392978c63f0c3d473e0ce819b076e473a977c07d08614bb603c8526a5d705fc1d152e9875e068a7e1cfc303963cb2973c2d30d314b962eb86cd234a074492252e38fca1f0a970c6b50c494b7e03c859aa5bb1acc21952db8e4e49c48979194a5b319b43ba52d786920e9a96ac6dd0d314b4e2958544a3eb0a441dc4359911a2314478854706b21d3228ac46d04d647d428a52d18e6e1c7485652cf8d4a1c943ba52cd813e03aa965c09921f14af629692bca593113c27b47558daa1c2422786370eaa15aa963c411085d42b6856859f0cda19cc3ba914d0f294b1639788f0a57b1c9c87d90ad0b3e247495e52c38cd61e52960d0a3257f167c95ec6730f294aee31f84390c6d4ae645785a0a56f45343bb52b5842608d2959c12f07aa152c3bb92b191222452957c40d08a14ab63bb91db07454aae43d888ea4d705fc93552a98da618f431b82730cd14a9e8c1859ea54b0f543bb52a38e4e49c2950c42510ba019a94fd12b09f54a7685a8749112a23ea216c6b3085a187294dc8ef12394a6614b8322a4ef1ac493b5297813a038a94ac1790b354a4e13f8662a5231c7c321874aa51f09fc333528d8f8a206c120455b8ab62264455528b905e1f12944c17502714a1e04e80eaa50b047409c43338f8a20bc19952838c86488e3539222a50344bc3bb527f8d5a1dda315c26b04ba18aa87dd1830f7643ea93ec7b30fb549ee0a292798fde1ee293bc7350c3949d624588eaa4e7151444888c8a4e31aac3ba526fa25e1de2484c505121149ae144926aa4cb1aac932926da25e1dd2935c3cf0eee476c1d25269910222b2933c5850bed499629992638916167a930c2672251497e13e8662a4b712342cf5247911a22aa91dc7210b0a1d22918c7c5105e0cd2912c5350b61488e2118610a43b0a241d4521384fa) (ReplayFast.packedGroup 6 0x11b42358e7e86631b8c1984df39be6384c12d8e049be709a412f8df294af53547224a4f8096293c702433581fe36546ce8d83066a05ac52786e31056295c3e3433581fe36746c186e30669536671a8e711b22535e0dc89e6a6e300fc02a86890d1e1c4c38a84fd020602548b780c10b764dc2a6ac1b907b139ee73d8e690be239ba73dc5f50be639eaa69cd950bea36429b8c7ad23421e841b9840526e153460d58dd0a99f06ac6e3458d835604542c654cd91ba21341d354cb80f601e41cb54c98102020c1cb4d079cda34163718e1099fb180c3028cfd1a0e193c6824cef8c92325a676c641194933ae301860519de33ac3208ceca98f19046504c018c823002585c11b0275279e58589e6a98b2ae455e84231589530e5e38bcf08462f0aa60c8010fde0502a5fc4791625346e3018609290d346668d8d190c9e347a68dc6430c92346aa5ec027018152ee2778452a9732aa43218aa6961718145858649158d52de30194b5a23e4e4aa59c15d028552c643287f4a95f01340248daca95b03f491846458c8a52b458787871d0d52b632294ab8e8652a630186050cbd33760b8936099b7180c3028cdd0c86336a587d4a90c06181464f864319312c2e3018605161e190c58554a98c061814324864f192d036606c84fca94f4c3459a54a59cda17cc74154a39cda17d473a46458f0e1912a4ac71529295206301860904f208e2a04d2470a8d30462e285330b412c4e301860708652c46038807b0216043488c4b0d916a1f12198c2ef066124ce3e880b2925f24bc499808495d712f423c843095d307ec59b4ae784e60dfa4efc0412901191632289de94b737c46ce83611c4d279e3018605161a2c4c3208b1093bf1814301865f1942326c52d8ca48c8b529c30186050f46191401f89e5127227bc4eb89dd292e1a7432089de8c8b1e8ca5383db0c89278e0ba813c93c3180c3028aeb15d2190457349d58c0618145558aa90c822a9a428c479021612fc29346458c0618143228bd9193a2b3c6518ca90c823a1ca52875b05a251f47118ded06c204f46cc46458c0618143228ac71592278456246458c0618144288c9f13ce278c64c8c111d0e191432389d49903247442483a293ab0a840ff82012462384416589d5294530464f189e7054218fc3ac94a505a20b2c73a8ded1c2207fc10085f504c248c4736845b08ce042c29384bf1cb12146301860510a2304460989e18d3a1904743875913bf1b0473a85f10bea50248e5485190a21d6473a85f11d052766301860500de01b433148518e0e3a1c42894970ec227566a681b7035a36648848dce90a30f0c301860505420b2c4ef89d513b22f3c64b864b0c9a38440ff82010f8e20ac19783ed10a223fa4efc6410ca2194ca54817d0c0a277c4ed89e103f607fc1008b330f8e20aca458c810b92436c1978e10a9531a3c38986050b6e32040c18dcea94f180c30287871916323464786411d0e2f34561947d18be04f40978d98a94b3a1c3ad94a38e0e525c3b0947d294304f4a4fcd4d036e3662a4ed47d0ec1526e3018607293311ec21954979a9a06dc0d68d9928ba373a613caff0c822c0252dc6411d0d29563018605184e30943208c28949f180c3028a4f14aa190452d53df82164f7a945d28b065d524e0bc808504f6524aa4ac1530705524e13b82dca923042c28f548f84aa0e0aa46c5e51689522e0cb819322dd52262f58cbca90f09dc11c54858a862f92a41ce651cf615546da5481823651fe04b916ea8fb180c302808100fe198aa3dc8b123ba0e8aa3cc48128ef043429254758e6a1e32a39c6c10e6e45622c4c3970e8616240a2510b8f8a210c885431f8cfe1a1c18f5471a23e4344a37c6b50c3951b60b9856708ea1662a35c40d086551a624d84fca8cf15a438c5465821243e2809c2f52025518e1a8829b0771518631282790c39517e35d82e0a8bb05dc09b540d8e3e5032a2dc109021a133aa2cc7530e3107de028804f03ed515e0cc918128a55156a2883bea8a70664a2883c0a3031c5c8c054518d2e0a6c14e909ea89f09dc11e544d8e7e14cc856544b924645aa95bd2b70f2942d62fe90b4a8931dd4897925aa88f1b648d15267914e496a86fd0df24cd51161fc83c08c5318a43a484390aea15aa9e7c265279d510ea1286e4a883140c27b529d8d8617f4324929ca87f1b643d0543d9226235c37251818b7212848c0543b8db243141da87a0a87314d42b5522f8e7e48ba905c7c7241550de35a82dea86b18fc372519fa33e066434b83c0a867193c3a45431812e0ef2887c605221d50be85191caa85b1254854542b83324e2aa14c7d3016520a607c832f01661f444145427a2b219d41d05425918a239aa11c1290a7d508646388ac919321f4464541f8cb21d82a0ec43b22d61794490888109c1506e92d9419915e24543bd5417843a1892a0ac6c10d42143c3725413850e0e82a08c63f064a1b9a460c8c111c9503e327861311fa1d2aa06c64f0c2123f646088fca8171ca41e48776a2c345843ca5409a2c21b92a03c7270ee950162028156a807147429381070a010526016802702924acaa00c0f1038a080a9ffc3610449048e09281230e314ff604a810321f203049cb80e327f7124436e93d28fc321cc3f053f982e6159c0ab44d58cfe1a2c26744cd89aa1a1426653f7899212ec34c480981fe))) (q (q (ReplayFast.packedGroup 6 0x12c10680ff23ed214e0b581631b290f66301911e866b1f243f48132845719141508773149e52a411583351106295c58194f102d253cc4f38e131baa099c07e8c2f1b6e336c1ec885710a620b4401832f2802080c1728d790382345e0818ceb812a038a66dc35f21e23672617c169022e070c5f8d4c104052c0e35c86450c0e180c383878d08660a846c1950121e22fc40d793df16052fc66ea8dc71b3e36f4234804929de1b8c9ef8dca960739147058da91c6a38c4371804929dd295e44187150d22191419a83bf0c0e180c35c87070f1a08ac21994a9149e1a3c1638a571b065404a8193551c8a370c6ef8e2d1c7218343a38c2f0306345c8548d1d1a01295e3228a4f11060b1ca5494f113ce53ec7224883866a52a452786b90e0e19143c6869105c20b7c13a94fd2a0621666e181ad1a810cd632286910d72295c19a82e104ea0b7a19ac6b90d22191452b911504ae01fc03d806d0c0e180c383878d045610cca548a4f29fe1c4c30282a10ee6025c9d189df22de128c26194dd0242166c5f8827529b25094a6a94db01fe012c19a81630f8e220c28984d708a615bc42c8b0329ca06e46758e1697e31c4c302860719b615b422a4a578c0e180c322822b086652a43048a5700a2015403581370b3608e466d4a578c061ae432286910c1253d452b810929cd295e35c8645149e53d430386030e0e1e34115843329521a44a7f82a10ee602140ac9507058e025c9d189df22de130c088812102f6164c2a78bf12972295c7188e2710aa36725f8d3a309860b1c9ba89df279a385ca718bf0a79b4e8c26189df0372269c6ce846d1b212fc67228d891c5a36a471a826b08d22fc402480ff0f7207ec9e655078d72191430186910c12539aa82ce17037634f2a7fc043007e0b82115d4a9149e1ae438386450f1a1a4430186090ee601bc03b807d0102020c22d94ff29ea08aca7394b985420b1c04b89df22de044452b89a710aa389c6ed8363297121560b194e310aa0f6252bce451c2e538ca5c422ba9ea0a8452b8e451c2e09ac0b49505058e025c9d189df1bbe45bc26384c329ba538c0908e2d1c6a36a430680ff009208aaa82c13714d9295ea7a81b9134e04dc52b49a78c060a8416393a313be35fc26384c329ba36746c28d911b16098c1ae860d02d203fc4d3822aa9eb1a44a7a54ff8c8a53fc6c180810279540ea808d830c06181c0dd81af1a6a37541638cfd1b72371c9aa835d0c1a37343a38bfaaa03385c0d78dbea9ff020ca548a4f29fb53c432294a913ce180c3048e45047253ee6f8835d154153e607b94f7811602caa7ac6030c1253a2a79c9e71c8953c64f38e26a9df53bc1338e0b035e36f2a77c16929e206bc70594ef1c5953c60b48dbd1b8e53be01e94aca9db180c3049388a9d705dc2cd54e984720b6aa73c23905c133ae30286030cbe0d7c7228e2d0e8e150c67554e59c4238e41af8d949803101c3d04bff98022ffaa71d4e31b120d746bf54e386be0d846ef54e19bee0d7c6c04a4f8c06181432f8a4ea9bf38d42fa8e38a97b130c06054b98c061814a5c8aaca75f180c3038cfca6df099412f8dd684574dbc1155375807a00ec6f14e3188da11a472a4bf18c0618145f88beb0c862fb26c1cd83037206bc6be4d839b1206ac6e14d7b894e457267fc6030c0e10d266fc0f701fe3522574c7c70f861f4c52ac7e5275d293e35c87070c8a1e3434887150c06181c5278d1b05b60b8413d81090686337c0ba8cfd19fe16ec26187ad0272100c08d8119070e0c0c0f68a5515d239146ea8e71035e360a67fc6b90e0e19143c686911a360b8452782db04f6337c0ba810929792c3e013813895d3279c5878ae899fb131c21a4cdf8c06181ca64839702f205c466d84c70861336e389856f0c06336c6c68d9d1af6362c6ca8d7f0aaa183467e8d010c9233fa66dc7130ade4dd47228e311b5238b471c85550a86336c66f53758372279c72e8e7f26ba4dd2a6ec039007a362a948c10524630c1c1a14d839cce1a2434786050c12095418184fb1af2136c55d4b0393ce164ca6d8ae515de2c0c2bd8e7e94db295c6a081b71b11295e0dc929090b337cc30294d9284a012c42c8d8d1b3a360c313845f13ce1b8c5368d1f03fe52b242cc04b01fe00e40b1885913ce11b40dc8e0b0dc648c242cc163007203fc7338a5708be21643e254d7803e01a40604a4f8d7219143488a4f1a360b6a527c6b90c8a1c1c3c68cdd149e05d48e254bda97a04e29cac4030f41342e73885f51cfd295652a8e451baa36dc6bc81af2729295638a8691077e180c4f38a5529ae38b46e18ddf0c1a060c68554d78c0606bc6e38db9292718346454cdd80aa1a44302860708e611549ef82e105be010c13b810d2926337404254259bee3814a6b8d80a6e302540734a4f8c0a181c52794c908a5293e52783710d121e843d64a4f89ae0154322937129be293a948c1bb1a61293e19283890c0618143d68a4f29b253746ce8e4503722c0c57f8afd16021ce435f92910d3a509437354dd84f61c544f394e11b1206ec0d78d3129ba35f2a70c46d01fe00e40b181b7037206ac6a08df71b86042412f93a30f8e128c4418512a9bf53642f98e891b36535c72054dd807e042404b834322de04842018386a6e31ae438386450f1a1a449b882dea9b7534ca6c85f51c72535c73f54d5a9b2) (ReplayFast.packedGroup 6 0x714322554382ee550c09c55858cfe1a3416d5583905a201aac0c219053d55fe25f9522aafb041c073554f8216553a42cc27d10b155ee05280a30d3154f6085953caaf3103442a5577820e147a0cdd09f033600caabac6ab091612a2ab9d3cd2ae30414895556f891212a2ab6d1630dd555ae30386050e2615acab4c47308a50c863ec87ef019e00340a0431986421a3418c55678d8a0be2ab2c659278551d63589474aac724943cd5555aaaa132aab0c2310435557e96e84d0aabb45bc852840d0e320d4401946159226231c30a555b805600bc29d819f0b6d556604b90f8a53b1d042bd929ca8a71c5ca2955578e3a4ada844c0bb014f0a4c0534f2d9e5a423c26d9088aaab1aec87c84ccaaa7428c8b555518f92228c2c5440f885e548c20784f6aa9f12fc0614247848e21c2586cb0d0cad553622894e308a94ed609493b4aa97022407780b4aa931acc30f554785821a62a8ec4d92a3955161068240a77f4efc0605543804200640bb847f0109550623a8084a9b30234a6c42e3806e03fc0ae81c300920b8aa9fc47309de1142a9ec4bf018154ee3e48807040952f608594bcaa731d4409155378356070c102553586c20e4268ec3611a390b8e3e487f502810b6616c868705c5107e04481b700c21f443f280b5083e4f9aa99c54f028952c627f8440a777150c20593bb296210a2318c6310ccd54c601390f8aa5f52cc44f8208aa5b11f4219552b88ee1152a94c23528de08e2a93c4c7018154960bc875f0906166288ec131223a080aa91c40d08e210baa90c4bf0a3d547e04580b4aa3b117c21e51fb82ba070c8fd8142aa370224a8cc0ef019d545e0918156aa2b080c8df838eaa270de438c551188ea1142a87c09502060302a86c1e52909542e2ac843caa1304640f5815686d70dac38c497792f225dc042550784fe0e5aa81c097219d4f1e02693c6aa0300640108084a9fb005c00f8084a9f7117c26c851294ab1f4452a4135a7e604d2a79c07900fa166aa78c40f08614a86026840b254153be330828d267153a613f8664a9cf073ca5954e5881a47a422894e38daa18e29f2c16327c9537604c809b0d314ede08993b6a9b713740e980cea75311f49d450d184da4342a6cc4db019d535603d8083018600ac217537983ae4de219ac039066952e62058627087d52de0f49296a92b0b3419e5493898233aaa42c173265551fe08190f889d713ac278869899d711fc293488589f2124427b93d50dba33aa2afc73b0a561c843a688fb110a157a27ac411086913ce27984f50d314f3617f830b0d314e9e2aa8142a70b04541b08130856f09741c542ad855a19bc15b535f8c32447a87ac81b048943be03e807b1d2b10cc6c0c03104713476131838a99b705dc09c4c2f80fa43ba613c259041a08a24d3c27f04ee187a497c09f05fe039a480c205223a04ca42cc10d21e9215623c93a68c8b023406643d992023a540d78e9a84571ae4322892f004e08ac1ec458d90b206ec0d78d3487b31a443018609185e030403d810929d108ae49781110d721c1c322822b0e861e343b994b907b216343ad875d1a36215242bc5551b6d215634882e1098e130c42a93850c061814a008c2729a64d7ca6f48558c062154a00947f10ae4d7c0978ddf29be183467148578c06534ca498d7e90ab180c42a8d9d29a635fc6c5860d17d521560dc8cda8b1b048401380210e861a44a7f87150c06181430482a1185e131c05e84c329ba52dc16d8cdd0b1a21543ac947d24be09f4882885308b652bc42b89a71b12336e7168e3929be52124d3c1b91b0a36446bf826319b5215e66e8aa51b02534a42accdd0542347442b93cd134e275442a8e268b1b445447a838087b3009c34886030c121c1c2c682db07b2346c11c9481010601fc3b094950b2916366c18c2f098e02f42c68aa0a97308ac8fbd1f726aa52e2a60cc8b0c823232a5cc70713c61d828fbd47d027924be35c86450e0e1e3411591f70b7624bc34894ff0c0630bc01180bb22dd489e73f85f11d1124be34894ff0d120b6c1708109098e02ec8b7806f00da014c0358df7068604e449781a707f60682497c1091b06163449751f78d72191434894ff0d1e1c4c91391f6a8ff38b46f183631b15489e61792270b71509604e916ea8034d74722538593aa342c5524c27984e2bf29b7c0f127094d966e685f51b95499e5838afd15fe309c47b5227a9ae51fa617c691185d47de35c87070c8a16fc3c64e318a5a499a6fbc04f00d20c8c1a14d81a9be2154581ce1f0bea38822c6c2c70d2253fc389871519ba1d6c2c6805306ea2c0a66ed4e31bb6385c1b18d848b1b347416394e329ba0a84527858d1b3a362c6c08d851afe1834025820d04f61d74113834310a6202c40682e510261f0c12180ff1b1a33746c8458d8e8637dc9ef847f1c620d8c6e18e2d1c7216347204e319bc636e46f58def0b1b17c42c64df7a9c61d0c42b83631b72376c08a875d26bd36a60788d6e9a3b116c9ef8a56985f30bc1704cdb87222f4c5e688410a221f22617d4ed05bd27862a189e097f70d7c0b2813097f3056c089814097ef11fc9f049978c0618145fb4855a9c62154088899722dd2fde5fb8bfb0c922fe2581c12b22dd295e7188e5d08ca39c2527d36f244e37c2441c36326c9215ea6e8e451bbe36247168df71c6a4dbc71881630c1a)) (q (ReplayFast.packedGroup 6 0xe243b056958c1a109ab49c73328c15a463848760ad1f11b43e349a9825e26a2b46c19922d95a2e31f841b0c395a262368512ad0f1c2c3b056858d665662b41c5d924695a0636888dc8a831d242a0940cacff06ac2a3567d80a6015431e567b8d2e0b7240cc24110321fd2b36d66d2c6559e621c862c85f307240e2859f0cf60be2b3bc1992c3159d61078254ace7480410256718d661872b37c6b30c4159b60be9618a88b0a441a59444ac330d2cb0c50c187f24302b35c2912b6d225685a88950dcd58e62fe9638abc30d34af05669893616d2b33c891106d5996283956eacc74ed40cf5661893646b2b2fc401265946ee0aa81ee81af07cc0f880d72375597646484b0acb7224446f56598bfa1b2446e56578a6a1c628eac72123a9595636e849b0d31594e211940caca3025c0d3564f88661332b26c25306fd592e0c19614ac931b7427b51d58e764752b23c0ff23f559169da81a6ac8701fc33456419eae583c74d563f8a0e1b92460c6c30c9e1a742118507281a23043724fd383563f4ab1ec5a52c7719dc47856398e8223c297ec23f25f958de369863887531da445588b111e2477433c83a8ac6b11ec21756338a5a12342d256318d0a1a5c170562f808600fc16c53958db64e52b16c02b005e067a787c1d31e1d58ae208847d085d58a624884d0ac4f00bc0d4562581621abc15956239ed606dc76356218d5e2372b0fc27b06753baeb0f8fb703a63baab0fc1cf03963c7a8dac6c32369587682381cf1f4d586e36c91a0ac330fe41e0868d2341585e46b86eaac2b14b4b0a540f8d3a503a752c1b903763a92b0ac48b0b49584ea6e80c0ac230f6c8d5560f8212031aa10c67f0d16132a308c72b0d3a193c296842309161844a1085a4ac1b193c396560b8d8a1b9a7dac6590c713c7678e81cb1f6942ce1fa90b2a2f700ac8bd560980ce221c28956078c7e087430f56059eb206ac7e64b0d88da2c32b01c055089a00cab00c27104a957fe34585b8abfb042caac4895912a238a94fc68d0d221a5c94f55fb84fa0d12ae7d5cf0b6157e69da81a0abef14b42d255f580a2013c0fa55f3821a0d128cec4170a7d08be8b6819503220d2c1ed86b10e6a180c3b89205219a18c4018853f233a094411751b78e2e0ec42db51358ee20f0438c93b5033a46da4d3c35128620f02318c6b10e6a5184022928f0c061c649da917908221a6429f89a706fe43443189134934f1cd4358928f134e08d41cb9135029a18c41c3528fa8c2020c23e928ea31b463412a528f846a187a860d0c10d1a1e82857c6a305652b9e26684d1008a45fa117c34b240a180c8668ae70a6e010c868803306fe0e1c1178171072d2b9e30f862508fa42bc9478ae6abe30c8caf7c105068957b6a289181078157ae07081f2a8c31894a308234abd30d2c99b8535033a14ec87e824d006546b636e91acabcf0a5c1fd83c0a54f48bc29985db254e2472af2c097018950460b8815686371b5c18d94110c7151560cc9454abc704640ab55e1852a093410d55df8d4a1c9430955dd892a16d2aedc5b30b6a14f4aecc4a10065575e128821aabab14ec24f85b0aba71aec26955d1892a457aae7c7130d3122fe2f18181117d53363b494ccab9b0a1492555cb8d4e17ec111828507a2236440f90b6a3b31b5c9e182530c7e476286cc53521b1572614890c0a293178c0c2879b0f3219d433986fb2291571e84e93c32b8b11dc22855c386960efa9c4c6bb28be4e2416f5431805200b40d04099818a0264a18482587a60a1419490c32496209448b55c1a816476c99152eb86920f1c975541386920f14a0953b782b64eda9ecc10b27b14cbe3b8932ea39f1dc48e751718c0a45c2adcc6932b714c263599308883f058c20f490182c62402950c45d254137de0368df6a9eb1a04a7a541b8b8e506a9fac16527e94d6e35b935aa73b180c9ce539988ee4e6228bc16b0a2d494e3b89252a4ab015492a5133891644caac8c46f2b214b4e39392d2a3f7045c8fd53bb88c24eeaaabc7372aad0b8e08b82e28abf15ec2af553782ba54da0a4c07302915076366941ca79309fc9e447018ce21c0288cc6812231081e01c8206ab471184ad1538582ca4e12a6cc0f529b1536e07a94daa97311a4a5c463184e618c2a72c47129c94e9e0b093a6aab7127caad488384b2220a9f3c16327cd090e12f8242a7ff098c9ff539f88fa4e7a9acc3d326b156a608495a8ab2b11dcaca559384f2564a844c497211154260b7950896231a04588540d8d3a5032a7cc1ad29f142d636490b481a303bc068536384ea4d8a315c73d0c5523e60ad88f891eb09bc47a48c384f6230aa3fc09528fd24be082892ea8d711c4a35537182064dc2adfc405287d4abe23892aea24711c489151178086445aadec6dd01c20c8aaddc6590f5956e69da80a5035156de1fc90c0ab6b06dc7ad52f38bc24bcaad9d1dd122e1de2ad8c1830b4556be2ef85a2ab5b47841d355ab8906166a0d2c27b034956a613a82c70689552621795490865569e23581010f71569608580c6ab47154426c843cab43020c03e8342ab3f01240b087c6ab3b097c306959b841a089aaccc7330c3d565e08280e7125e4962acac63308a54e0e23e9382ab27186c11c559184d605b43e3558f82125562ac6c105252d562e34686970a011f563ea93b0ab13042c26193a2ab0f) (q (ReplayFast.packedGroup 6 0x1b3c2f181810e6e5c4c3ce422f8b4a303c2a08ac30a5a1c841178c6f0af61cec5e6812f0a8e22248d490a32d0631343188c950bb64afa318cfdb288e0604597435791e6148c917422f8b4a303cb7c96c3171a0d2c2a08721179a459c39b822f1916088c64786c106ae503c3ca83890bc6453c597422fadf2273c4e985a5181e5b0c1a585410b3a1dac3a1873524a64cbc1e0822f0c61459e56196f9139e274c2d28c0f179a04bcb618b8d0a8214b42ce87210e863254647943f0d463134b3688ad1156231c43d888d22ce152c61d841b0d6e45c4b068c8aa2e35b0c1a5873524a65184997822f845e269a879d57b034d1d163b38795123e5b6c48e45a58a8214b43b396f90ed6274c5618bcd030604bc1e390f30e8a1cdc39c873b2c66592c2d28c95191a31bc6268c3b090e3f6c30286d3089e56fc35b91710d313f6eb19943f1899240e3c38fda90434e545d64541ad525be44818821191e1504327869d192a303c5e68c6f23ea2e3439688c72e0d240eb7c87691042150463e8c8f192a31bc94e8403175a0a24362864f0d3a17ec8ea8903118e235c46e9653281a1b942438c3b0836140c35b9640a53b4a74410c8212d531e3ca66c7430f592086410854118fa323cb7c8c952e1a5332b20c5bb099520863b48c8f0a821a742fd8c7d2df22b0c64a9395175a0a243628bcd078e0d24a6683e90742213446388dd2ca6121c41054cda87e1e84626868b1182208691285bb18751f2e410924a8e0b14acb54454986f615ca2a0d6410e86322cb7287ad2df231f45e6834915860f1c09787690e6a274c4e7822b0d721dac390874326ae1504a668c6f0b2614ac2bd873b1b261c143e5883911120d9c9938548a99b1cd4115876b0a6a1c641a7834d0f0e57622a0d6f90ed608ac39a9357179a0d2456183c7025e1da46c385410c2631ba2a0cc8f2df231f4a3a85bb18761a845618bcd025e1dac115873526ae0f1c6c383490732274c35c8535272a1c645d6834f069a0a2436296ed215205f41d394cd109612242a08c4d033e1b64abd5641ac825b9663e96f90e862b0c6458c0f0c061cd48fc8c6f0b2615ec5e6812f0f5a303c301873523f231bc3b5970d287e43049ab8c4d2dca3e342f38b2eac830e6463e8c8f2df21dac3a18ac319162e3430187350d620f2c5e683dd025e51d42dd87ad187602c49ab8e9b2c820314a6e83290db62eb294ed43f27c64a72b8bd2510add5b7635b96dc96f70f1c1e58b7aae2b1c242d846138e76184a9c7c3ed0d9e0a249c751f98a6a4332640d57b033d1d2e0bf83ef19024562309c7210a5615ec3e591f88a835be4a3a85bb0e6a2b0c3908833118a2f3409783c706920d9c10e861f0c4a18fca9191d5226e31ba1abc64f0d3a1cdc3908921123e150446388c50c260d5c3a557138a461682b1dc8f11156167a923c547248e167a2a0c64f0bf61cdc3b287211242247c46388c50a8223c21d4c1850ed2243c1d4884b2c76169ab88c7a10d164892b87c1d31e315b8e368848911b149fe1e696e324fd5c361fc8c0ead031234b4050f38a5a04bc390834903060f1c3a285a50cf619dc87983a6ae1703840fa489f913e051a903d207123d5c2634682deae0f240c8ea57058e2e4e6c24f85b8abb35754aec85b08c5b1b1c316570387762c2c7b557018bb62d6296cd1830f764b64afb56ffa166518c12a56fd922a4bea885c289074d237e133910a8e8b0d2439088ab116222bc446883323ba151c1b283a70e8a19e446f56fb879e1de2b7cc7430f5d5bde24a9224ab670f24ad956f5a25e4c4294ec721191e31bc646929d18995bce34e88dcade35a6c48856efa1ca4c4a947d28f2d720212b75c3eb2b812f76b758bdca7370d349cd56ed8d2e127c25094ff00655b960cc96e4add72fbc2838be0add31dbc912818f0d1e1284b3156e795a6108c57e56e5880a1e1c8f156e3a3b623b2b70c5c32191578e0b795e2a2fb45f48ca4cf18bd233c2b6fc1992bcd5b762dd878cadb723c4982d18326091c063b28700adb312540cc85bb0b695b5e2ed92bcadab247c8b5548d8d9e4562a44d4890bd25232a44d48916b13d3e3c38f4eada33d5c3c38f58a84f07d407092428e031c0438288f123ba247ca1347018cf21c02666c52326213306b688ccd0bd6178c6604ccd9a26178466656d383ea07c404e80e6ab6756cc47f56d196e22d842ef8b44ad9f4dc40f751b18eda1b6c8d856cdaaf6598ab65c76d0db6441ab4ed69d07815b261d98698ad8f124426756c5880a1e82b61c3db2b91585e28586c32c2d49e693c8142ac8b55ecb2251f586960fe41ed91f4a2e345c404f8500a1bf142c2e390df2d6d590ead584832c85157e09f83890abd5b063698636a62b1ae41159314a0c7418c3c3908cad7f11ec21b56bd8d621892939c5850e42594c3279273118e1bec4818748ad7714142e388a723295ae602280430c4949ce390842324e6594a96fcceb08fe4b7ab5bc5c724695ad620293e298031b6c60056b3880a53260aa81f4a52b532494a56b1841e0b72b57c49509a15ab62fe86c9091a2372b55c1530a7204aab54c57b23aa5a9eb458544ad4b0d2c1fb916d032a48140c8916ead4705c48e256a18d1e1c62b4fc46f2aa15a7614883e6ad371c9c3b196998a5658e283dc6e320f50c6e09f823f070d093e127831a877b0f9c1de56978aea) (ReplayFast.packedGroup 6 0x7147915099a1325cf485484a12e095e862398454a8c30d2439494608f3b1cfc2f4879caf3f0c9418c51478e82451ab50c76f2d4216e2380c52b0e7e1c02bcec73d0f395e6e29692c4af0b127406e8500a5af0f1c0c192d6ade70ca48da538d8bf65bca3bec77d074d245e8ee89170ef5456614497848967042c9f444ab896619b425546658c0a180c3324847908e456437b938ca2b345643788846ab8b1a7c3bb44138c7a18e420995c4af3309e411b435186a20a6c1e05797a9ba02fa8a3c6c9228d4bc63c292f10dcd5e5624f8418a15b14cc2ed873f215956be24695aeaf271cbc097836686a704ec5858352acaf1aac9525631812e00caaffc76f2cad4bf60f8809d03e9036628d80d891d301f4b6947e7892a14fa3dac6c50d3e1dd44898827065223a497e916480b71f9c3da805b026155d63278643193d4c4e0048224a5f307ec56052f3abfe1e827edc3cf28c123b6201943e9193061498987030b41169eb1884ce8a130f3447691db246d0bee2fd8fdb11c658fa0fec5d507d6061424681fd109a22b42d341fd83fa032c368848d07d60a243b485fb104e2204aba88c925f20bec979869d04b61424a5645a78b4e1c0c90e5451876e5142b1fc6c32c7d47ae23b8452919317ec8f546a78d4e23249114fdb8ed23f6a314c7390c513cae0238f2aa42f485c911526b87d649aabb8c697099533162ea8cc4a5a718fc21c96c0a133436489b8475213124664d58985123224e2958c42325464ac49695653aca6485e90b92a2ac7f193cb1f52c1a3524b02291d6b70a465dc2bc8c585045d47ae35491eaa37f46fc1c553678e6e16949b3871eaf1f41e4bc6c1d11e5d5e2e3678794aadf175c99048c9919255ba9a6c57726995e161f583a48bc31784bc2578987da1e6abc3c29105bd4d2e22796e525924d2c0a99198a6fb1e6c3cc867526f90c6e18d8560aaeb0a24b4052dba59e2444446891310f614b421192db2aea17bc2a25785a50248d2445c88b11715e0e29585770a892dde3208b76a2d31a742119169254521d634e8423091646542878874adaf1cfcb6b57818d821e6aab3c3292acd5dfe2969448a1af190485a490d8a16501c48690d69053190484146538ca620a28b4d1692cc95df62e190c6adeb5bd4a03577ba446485c3bb5779822a44760b1911ca63721243dd931b07495ddeaff96c4aeeb1a7ca035773892a16e2b0ad615225e4a8ab26c70b2c992466367828907da0f3c48c96fa8c5b0134025862caee31b342ef8794aecf1234bb3576f8a1e4382bb6c6d909ed5dae27b976988ea1152936c6ab0df61bc49369262aecf1b3495357658d824a9abb1c49b2e5944ce35780b122655d8628285cd21ad5d7e2e7873f23715d76285869f0bee24343ba575b8e6e1e52a04d6b7025e14b4a0457598b924af2babc5c90f3643ec48e5755842a0e0aba9c15527af038420081f4902f00a401681a68fe71fcc40b93d6aea30224066574f8596563aba6c105068554de3ab85650e3119160e580f12a6e4804322565d82120d1241bd223084659722a0c541106d5d2e3619164a5ab0a5c96a57498a66176492d55dfabbe485c9675747ab4a5982ba2d20d29f15d0e24588dcae834554868863891530fbc454573f87fe515ab7dc7272df55a562349694a20f1dbc88349a78536269ab2ac76f2ca951362e4944c829301ac0a456a98e7e5aa2b9ec76f2c192f8e3958be28c5b1cf431653158ed64c52b52c6912d49488e3959222abaf0d34aeb472d8d521cb2b9dc213290d16260b0858886b31c8c1ac555d80aa5572b9cc48b095d5cde353956eae6b11fc28f4679915622c447891dd0cf20e9ab99c5c503064c42475d18311d51c1644688c50e095cc635896b890ef21dc2fb556f884655ba47ec91310f655ba318c6430c6223f491d572fabca031425090a8ae5b0384875556f8a0a55baa21c6bf0c92510ab95c8b90bed5ca6361850b0dc95c9e35f86e4ad4f1ac439a85850e42223446296a6ae4b106c31f9276a887510c91d572397a62e7c1948b78ad4f5a9c91d534982264d22b90c289074146d635091b4ae3f323c2e48c82ae3b312c2e48c4cae3717245c55719881a10c2b89c50b0dd55c3628786a10dd522463668890ad171dbc30286d7220d143628684e0895b1b94b4584acac43543c27e5433841e564a993c68b09a532c699390b697b71da414386a311b91c7e38f943296fb142c2878cb09557143c5ed4a9d8ed658821e5c3cb16fa0f1c54e43cb878a0f2c55553178dba4c5a8a4c57f0bed22a645490bb22915c1e2e49262adf3192485a563d830658f2858c5d321615b962278572adb7174c28585f6ad531b342f2879cad070a3418e566d85720b2434c5437852250da382c7210e09592e1e89641850a0ca4b1256338b8616c23e0c289079602c419483a10f8242bab10c6dd26295836302965686cb04bc1e38364a8c31df41d0540fac0618f2666c5e3030233343ca52bf8cfe4afaa06c69f0ee94afe9ea84d308f2149295dc12f1f1d4a762248418a507011401f84d2a3eb12542dd97152db94756016819ea2e3122437292bb09c1459e29a85b922ce063a127c295049d459e24a85c29fb70a24b7149d3892a16ec912489189125882318c7212505169639b91b88a8322442a3422f8a822b0c2d2852d181e08bc1f483f507ee5c345d68b2f192a))))) (q (q (q (ReplayFast.packedGroup 6 0x385e70b81b92a0a277c6c25249a49232a2575caeb08de11b47344aeba6e639fa352c6030c0e2baa30ac6a50e4a1854967561f88d211bc72b56039ca618346f255e78c1a37ac2a18d7eab5f35146a585431a61509e0c895e6a84b1e1c1f3419584f657ca0c8c191032a45ba949c6030c0a120494952d989064a3a952d0f11a4935f60db81ad1af94a3e13e86649ffb180c3048ffca3df07ec59d51eb9b3e072c6ab51b384e609528cfcdb91b7a0a9c69a50e9890619926ebc26304ce3762218c4bf086134a630286070ace1152693cdd70c1a37e2692c7150c0a18241c088f5272534261b08dea9a0b05a410091289a07037427e4cd79cbe394c2538d4693e334cc6d784a71b5527b61fa83dc90d31d6c32f416d82da32a430187ab0f5a08ac68d875b193a47bc5cb886917b122566828e8690d3088c6f8416d8c0a180c8d9865f0eb222543a1863f195218243d5822b2f32327465189f113da2e5c5ec869d0d7e088c3968ddb1bb237ac434816d065a099c473912908d61b9266ac6030c0a334e03e807b0cc5333e30186072a59233e302860723d5225630286032366197c31f8ca90d121a3c192827d24be467c03e848108ee0d1427d822b0e26180c30290e9119e34946938cd3199e340c34f8894919f233c6948cd50e4a5d2a467c69d0d7e1b9c47388e5119e1eec9678cd7216a34228d9c7ad19521d0c8d991ef8c06181464e8641194546ce8d991ef1af149265da8329172d47be0238e2723de37c4131803b01e205a4301928f193946ce71391ef1be2098c01d91b30c064924709816901fa32744f8928f98d644a422d842116263972924d12d067947be3048603047646ce11587aaa33f04141a1912d8e2a0c1c181837ea093180c30482c51ffb09d411b4d079a0e3a1a7a8cded0c1a39627a7c4d108693d266a28dc701ee058cba24b91824250924d4d4f3119b11fc2924589935225221a8c4810cc90a7607b8163036e080a14dc29b24920fdc8d9827106a20e5c3d4834b07ee48148d9924902aa05e414e8195032216221a8c29b0f525a9492483f7236609c41a581550ee25bfc1a883b317220e5c0bc88cd03ea15c43c284f2919b02044664b9185361eba466c17924851d5e23f859a8d9711fc8f7429d87ee46cc0ba81790f524924138834b240a05541e083512d560a742c44597845e32422c4c2512c065c5a14dc3f705365b0c46687aa853749241a583f7240a1ea4b5285970e62433429b925322da065429c803304a209340aa912d027a46cc13890d105361b2c8cf87870eba1d6c8aa833d0b122f345bc8b9f17962f4c2e48329208d162619e8589153e2eb45d38bab025e17247c745898a9e1d5c2c48b8f17222e34320971b212d16261948f591ffa3e9c82190490446044c2378589025e2b124ddc5c912532eac1948b8a8eaf2f4c6328ac917263264b8f812f04463d422cbc3e705371ea41a583f7240a46cc0aa859722824cbc14d87090eae15ba365c8cd0f525a941fb91b30696481492486cb2d861cc48689253265e43348b685370a720654019824d04a21e1c3ad9155067a24a45da8ca3195232741948641209124a636583f72d8623345cb46cb8d96233465646cb919a1b2a1a8d5e706a20952474d69d07750a6e0c881950f5249241fb91b304e20ecc14d96032dfd23361fb91b302aa511c60093e30eba23a492146cb87ee46cc0aa8bd918d61b2c384961e8d970d2c1fb919f191214b449487290f525a948d98389249208fc902815524a643348b685370a7205f40ca8033159e0934128812f176a328c36592fb25b22444466888d1066151c99f85750dfa59e42b8492987860f4cae48b968f5324a40aa83f7069602ac9968c0100ee46cca13875d0f5124a649c899506960fdc9029249236609c4b6180ab216601cc1cb8731137624a44be49bb80e601c400d86b1251d24a64dd8041008604bc7a7822313ad02ae1fb9249236609c4039839707ee3d24ae483c32d860a4400d9249236609c412a93e32f5605f41a5919f0ee227244dd893913de26544f596930e1202ac4eb86b52d7102ae494803501561a944da92a50d76242c88791a92b5e26dab49c3f702aa49248d9827123164334b0fc7570ad93d261fb91b31e9226ec49c83f7132a04bc4be83d106960f9cbd697029e93010402289bb12722654097897d07a22614038961f0036010c4f283291eb23d5c7a4878b04465a4c4eb57ad87ee0d2c8cf85c0af570fdc1a057a9a7361c62bbdc6ab0e3a1924a1e9270a117424479784db21155d6e29a8530ae571b642488500a4c75cac8c187bb24c61bd4938572d80de01ac2ca55db8912507293ec6cd2eb5479623a847f09ed46b68d697a12e59104e36b825308264c525f1d5d521ce576a3aac3d52b8918c639c86308a9b1cc4866453180a201542b9452f8eaa47e210fc42322e502be93e80ce815704bcb2b89150ffe06fc05580af1222223448988c70e4e1aac211977b17c645cc2a6826508de087c297853102d64792bd3c34d0e3126f64dd89bd0109550602a9540a5071a5c3439282af4b1ae43c657a389ae1734282851d211d50be854868b0f41416e82d8f6b0a8641aa423c6cf108d4d4635c83db05224d443c650b987de05fc85c531b923a1bdc98d5269a85e242a85cc3cf217113a6246974924d213a2761c1b71d8549963949264ae0b) (ReplayFast.packedGroup 6 0xb4470680831cba0a846fc8d4501f2012ca7b87d30f8e4f1c6948e532976493a031c1451c320594096806301fa03dc0788e0d1a8a35a4a76803f2e9e013c5c88cdd1cb636acb8f81cf2691018e0a28e1903be180c304806306c20d7c6f18e2d0086008c11d911f05a20a846fc8d45067602cc043916f02425a746d5433b8fa61f5c417851683bf180c302825704d63974240866280c7051470c8165105a080c0ef8e4703821814304838b0fa620ac434833b11ea37e403182e52b1a35a40e98e5a867705146f18e1902ca383419d897b2bfa35124bdc039054e02cc52a897b001e4ec43e1433b8d221a0419d82dc90d3180c30494ed1c1a08ec88f82a1162237e419782e505de4a5c6b4438b828a0e2c70c482d828a38644028807105a0ccc6f18517828a3864a768e0d04ce059401c86030c0a182430394810476447c11c8e5d054237e404193c7065e394c177845309de35a21c5c83f2e350cce402883f0483059468e41df83aa396a0a2ce590666383407e838b02c609040ef81450d221a04ac48d4526ea295468d8de305ba0d8ca128e2c86670ccc1c5c24103be06dc6a2833bab123962199c1df2526397412086030c120ccc6a293632e9e378c716836313a90cce07b81450fa20ccc05c84a306750d4618394b68677077c086827b2dfe0d12199c1df05420652120cdc7048235140ef81450fa253e41509375032a3832120cdc7241a077c68d8de30666090413292931cb90cce0ef86050c0e116c030833306a2397469484631b565a4c72987f508a61f7c26b84ef26f235a2199c10b007e395cb0f94e908c239740b88e5304fe4412120c1df0216371c08a81450fca533c0b181311a36378c1b18e2d0482383413d82cb06764cdc1ee424182c6371c01c80fd0f8e1f741208d692b0e0bbc1788df906e2391a120c03902c603f43e388051b8e533c01f81df025a1c4c38a86090c0e013c04a8033025605c472d81c9040a17c472b847f2e95077e0a2880d025a00e438987150c12181c72a886903be37e402582710716383412d8163270e391c19982e505de35a402782410a2e00fc0818095006630c407145178482077c6fc838b1c1a096c0258869007235149ba8f4884830e2c70681df1bf200e40258145101a09c412d81631caa21a49c38e4706660bbc6b482e5048207a4a5b928700fa01e426b85171cae5d2e3ae859a866739541208869066554663c383e2a70f096c02582ed04820cca9bac6030c120a8415393871bc50e2e1c58d692e9635140448145101a077c6fc8271009621a472a87d10072058ca8c81b71bc6552c12c87c7100a1f74bcc81d126ea391abccc0cf0a0a08129bad37506e636aaba5c38b1ad209ec0a2880d03be37e4138804b10d200e4301860926c604246f182592e960b2cba7833b1b8e0b940468163038a1f1c3ee80ccae97182430193631bc6077c6fc8145101a1f94716836311060a84a3280971b8e04540d9816302610e2e0a287e5009e346c6f18163071600fc04a916f022202fc7168363037204c21c5c1df1bf2051440682711a3621a40b1868f0d02133c1c596ff8456170c72c438b9bc60964082827b06760b941c542719caa180c304810101ea03ec7068d691a8a02fc9b196ff1c5a378c150888283bf21a472a82712316077c08080f51c1a0c0c6b4486988b621a20efc1df06ea36ac089815b241a00e4ba5927a83bf09c48c582e506e2391c1ba8dab0c061824bcc87f50fbe5eb470683031ad2077cba880d31a8a135c26d93631ca6378c46782651cb95eb613097ae828b1fc40a2979986ea0dc46d58e4717f2078c72d56939b561814303845b10d253a41a88e5d08c6394c229845509de153c72d8d6903c223e21a8c27f0ebe0d42a74c45b0e2a1c3430287071cae11849b0969290d3180c3028e5508d6295c72b875f29d1090630186050dc621a472e41459bf220540a283732f32397412f97ad04820834bd7cd1b1bc55eb672382e505ea0bb46b48e0d04f65d32bd5c1e5252d5e66301860510d105163f88dab02b6044c0a2974b9cb65c7e2a786050c0e154c2ac8e572ed2394a9bad3751ad2041418394b70386371a9bac1e11cb54a36025825f0f85483602580491bf20dd46d5406382d20e2411f806327250e2e025928c80c7018c1c5804104ba012c028811922de021cb8f920d251b378c9ba820d25194836301860926c6351401b920d2a315c7e11f871507125d2c1bf406384ba180c302845b24be5c7c6d5806300c2116c72e8a5708c60434729852509ae13bc72d8d6903c2034c3f987dc871753b41c5574b81e203dc6b48d4503d60c1c04a80ed01c55d163218e5cae3f180c302845b1a52497c72e4d2988b6587c231883b9a52394a1c5cd8b02ca09746f1820d06c20904409883b07155c6e0b2838aae2f116c9478a56ae070b2c19e56ff812a5192b4ec389047e04fc9c940bf812a02faa8cd0491ffa38b415081bb0165536e04486050c0e536ca8c8e5509ae137cab48e52ad274954729567998fe088c5c54d5f81e203f46af55fb93ae1cb44be4ced8c8633b2a82c1c3038a35528b1c6e722c65712a13c6bf22c947c6a1380530d121a441fd91f1284f1c54a134cd580821824303809d023600ca618c1eb02552c5666a95fa956f2adc1ea83c718612ade58a83c9156d4dce6d18db70c4e36b2967c6412bbd)) (q (ReplayFast.packedGroup 6 0x265c57587d71c36251e026920a908330c407b80370e0e1d844cb80130c06181c4a38cd51b2a2c4c21a946b0102128c7308137278e37343e981ad108133563a38c90999f364409b8dca928f30c407b80370e0e1d844cb801308621a9457581b70fae333c3a389472415333e730826b036e03dc01b8013009a4f1c3e980370f861f9430186090c0e2c4c21a8083094602d48ae800d054204c411b8d089863004c21886a51cf52ffe3eb80128863004ca5f84309733180c3028662916709fc8e14841816a552c0458d71067637323fdcd1b149e37942aa83751b41191e69b8d1b1a7910c600986030c0e1a04218868f1e9d17b613582651c3e346c6f44431802610c42f680ff1cd917b64208e871732180c00987130bda51ac429843110822baca518e751b32398c01c804d1166373c28b856f0ff6191a459c603002617b4a358e63009a366401c8e75086239b45cc8cff0946214c4208aeb29462ffc4598d7327de4f1cac8825f1c460dd470048b3838a22ca323c6030c0a2bcc3238af097ff36cc3fd91fa9733004c2f6860328d621042188b9917fb373c0d58d9897331c4c28b856f144e2e62323c6470c8655425ccce6d1b3206e471e974f112a31d22f6c5ed02792c466e781af1c7902b602880ac8bdb17b40094b0fab060cba577c0fd01ee34ea52ac04d009637ea513c7fb1cc5265e0b581691c4125ee12b918b149d232e07f8da89167136c40448a3845e2f92450c6890d1e13dc9b848579baa39c46db96471cfe215c73348698f0e1eba417c605132e20bc676864f17f9210666780129077128c21a482f8c0a2ffc4cb415b82b64d22416c4d70ba63302415c6030c0a497a3fdce750aaa36ca2a5c52b0a951f5e301946a8bdb020458944318c06181c23c84308b3b3a0c73185591b650e361c68e6f09b639922c5d4830b1615442a98dac8b1739842ac8db08b0f180c3038097098e4bbca93451780a2048413844dd8f0e170208dc11b1626020409c438d89ba137c72f43318c0e004c3018434844b1c4c02880550add077e0279300828b11fc2ca41198986170a056c11922dd018e26195a480472c3c87c40139cb2396c0098d8b00c6008ca2e80ac8047008c38987150e0e5a840a287150e0e1c4cb508dc700c6008c72d80131b16022c112847f02ee16542cd854f0392077c3ae8e1902d2004c6c590f10b8236ac3d187fb0b9205b2112c0631cb602b62f88e5680c7396c01180631cae0cc40098d8b0e261c5438380ad0b3a5a84ac48d45067608946b4438b80fe04da19dc04f19a90cc62a785510442394a112ce5b0c0a181c112956b197a116426f8e52844b396c26b81d329b622cc2f642218c0a181cbd040ad80c6395c0118e5b0026362c38986030c1243c42e082251b5653a42b6822b1a8a0124b8f816101f2289c5778cf51732228c05687c904ae088411b8de280c7008c0098d8b0e261c54383945d2d42004c6c582251a8a05dc23f85950a9e51746e381df01ee47ec0314225898616fa0efc1ad028b16fc2618d448047008c72a85f31cb5008e0098d8b00460574031d0f11b55008e72d8e550046371c0e480ff0026362c1048801100a1fbc45080631cae336c0098d8b022204646d5971f2965018e72a8e5b0026362c23580f92e3e018c08c8daa81f3161cbc8858a80c7396c0098d8b00821a2434786050c0e153cb8f85511b56394c02895e308b2340c8b740238026362c08d80130276362a009c1451c320594011801300c6383407c8d4503be533c07e8e592b12395472d85f3044a391c0ea91bf041108960118013037238b40318e0d01fa051470c94cf01f235140b28225119604440908e5b1b56073cb8f952e844b018c70680fd028a38640118013299e05940e081e7041236ac72d880102265c7c3f794e681f3008c0db801280c7008c0098063036e3512031c0230026533c0dc974f1c59008e0a28e1904ce098c70694ed1bc5004e0118e55028a38640b280131b56044c07c8d4503be04c403181011a4a38320efc1451c32180c304836106be378c71682d1047503e60098dab0226008c72a81451c32059430180fb00c604c41b094b51bc5018e08980491caa051470c81650072181430387e30fd21fbc3e4845b08be394ca9984548027008c72a81451c32059401c860500c603e442087e901fe077c6b480470f8620341128de306c204c4009822915520e34a55974484e31824303803f2c6108960118e5501fe018c0ef8d69028a53b470680471c32059401c86030c12447ca40823b1bf23974150833083bf008c72a80ff01f21fa40318051028a38640b280390c0618240ef8e0d044a378c0218b911b8e0454098835f223e520411d8e2d1bf2397415082d1251a35143e880b2844b03e43f481df1c1a008c72a80ff00c601440a28e1902ca00e41b093850262371c003801317221f0c01f880d1a8a0a9c11241df828a3864a768de3270a371c0f2912d2b1903e60118e55101e03e408080f504e238346b48df9025b09bc181918a81f300e40118e5500c6051470c81650f92012c6fc81451c32180c88f8de306c224c2031c45b08d6117c41d8e56804705140318dc7022a386401181df27e902ce04580f90165008e0318dc7028a38640ef8165025a00e438987150e1a180c30286090c0e1c1c1b0835f1bc638b402194ed04725204011823b223e) (ReplayFast.packedGroup 6 0x3b46ae862704860d4432b88d3101a0654150959c86a309ec34486910e8606541a1822b0646100c3d342439ae235e430186050e0e1d846b087471a4504fe0788091030e35ac00882e30a3235e4304860326c6356c306803f01da181423f8351048635743138a67027d0d4623f8247002203c404881871ad6102c17185191af2182430193631ab600fc076805102e602141378d5d0c4e0d444339695094652421a8c20d00be43d2123c091030e1a2434785008487014c09f418781e2024423993df1ae504fe0d28d24812713bc0c64091812256240278517007e02548b78111012636cc74181cf027d024e28b82e30e2a025409691c903d20e1a048c04f007e02548b782e3025a1464304860326c60164076871506a202448e480e705ca241c049818d029e0444008868f0e2618146cf8da11b4636b49b994bd041a102c1218c130b6e061c40a418d8c0a181cab4409385c60254076809101ce0b941a8804f007e45bc088812d0a321824301936300ba017c6db8e051baa37c40568d9d0356161c09887e310265512048c351009e00fc04a916f02220b8c09685190c12180c9b1805900ba018402f80ed002200f434485f909ae13bc28982471cce36dc7028dd51be234b420580ad0bda07241068d9d0f4239440d5816d0f221e4c2c381310fc61fa443587f90f62203c21e8093012243dc61385570bb62374307818d073e1f322c3cd9d0c12180c9b18df106c6296c4618e44848f1824171860326c6146404a804f007e45bc088835109ae13bc28980ed0b0e07241234587825a004434486910e2a18146dd8db91b3e3724a5c820d0bda189c43887a107823714609881b02da0fb412142478c120b8c30193630a320254027803f22de04441a884d709de144c38a87070e265a84096805f01da004420d86890b3a17b43d0858702da038c17286451a4e580ca5c8627048d19163018b630b922daa2f6c1eb060e038a2ced4bd1b65161e04a804f007e45bc0a781f0830f004401e86030c0a083430687b3030e3452289c7150e0e1c4cb5082e3025a01640768011007a1a4430186051c0637bc6e88db51cca3a2410685130816183431394b916e6345443681eb0f660f040c38c2c8a33120441545138382071c07183071c9d0d461718095009e00fc8b786090c064d8c08894bd06a110c6205843c86a30b8c096805d00be03b46f68e011b9e08340e1813f01ce0b94198c819028104fe09f805d00c2004426b84ef0b3a398c0a1840b0fea217c21e42e381fa03fc6af8aef1c1e0254a5e8e10823704540e289008027117c3e440118026526c00986030c0e54b400984310c06181c67e8010816b180c3048df326c6293a008c0110fae0b8c05a8011023609943eb825704d20d4402f837506610d4668d8dd886631814304825505ca0dc40968d1b1afe34dc6f08da11ab60734ba890d517f10b8e68d8a4e823702d400887d7002610c43528d0b1b3a346c08d4237820a0d4208dc05f0026293c4bd8df106e20b9413083751ca2384c6db81cd025a2fe46bc87f50c8a1f7c6ea97510b0e354205ac0110fae004c21886a50c06181c67e8d1b02ea51ac527813706ea02d411b8d0b1aa2046c42b42379a36293c1ba805f04ca17b469b87fb1b4236e42fa81ad23f502d673f82651bd500463eb801308621a9457586030c0e004473480b519fa05d46a581371b9a0b8c8788db0816b00445ff8e61046e004c21886a51cd203fc73f86030c0e214c6ca8039278e201421a84c7016a352a11bc0130c0651ac3eb83891082191c0088d4b002610c43528e6901fe2bac66d833109462c4c11b8dcd05c633fc6d887d30f8e43c44294237802610c43528aeb002221046a587d70712191c66d8331094639a407f86030c120204041813710a6534c3e181b70fa202e415082371bd60aaca1294de802330c4008420b8f861f4467f40118026180c303883b002610c43528cd50862004c3528aeb0fae251c5ff801119b605ac1c485131a06191c10587c300ce1f444438cff0a3236348848dc88a331a946848d1b02ea2c4c667813700fa020c28c84db1b72355c3718dbd068a04b41a182a11b760b949e74d099b2213646cd420b99b605ac1c4864700ce221c1054d03a75e004a289c43100261a9457587d717fe336c0b586030c0e00e403387c7110e201405a8cfd0417004c3528d491a8e53ec6a740b5836e082a008ccdb02d60e2400986a5008a180c3038b13086a01bc04084c719be191c3e180670fa2221c2898e5f1a9233fc6678dcb036e02d4aa580111ade15545c88dae99ff06b4a8f4647807600dc3234cdb94aa0dd4a57433583560cd266ac0ed1196337c04a9526928f004c301946b002610c43528e7101fe342c0b58aeb0c06181c733804d1082354401b811b0f86019c3e387d1110e201410281c1162610d403e84a3016a552c28980871af2135c072484180264ebc21847d7802610c4301860710821f5c4a38cfd1aa10cd608a8334928f004c21888410fae1c1c3b086a50c06181c21a84c71a96352469e87470bea3242420c84104d209ac1328e0729da376a420ce2704ce098c70994ed1be11f5e6188997002610c43528aeb0fae046c07b80370026180ca3589471ccd046e00981b7035a367408d8dd48faf004c42087d7036e06b46c2811b1b7d1f5e00984310d4a210461880f7006e))) (q (q (ReplayFast.packedGroup 6 0x10f428993950b0e16742ab4587856e100402c8085003a038424885868a27100400e939513f228b428993c304a6571c31f95bd01c20a0c14682970632267c4c089b1064a157e39683c50f95144e00e8513092246b2289ca3b140a174c514443d87e60adc02c80850086011421e89f90d665ae431087330cce1accb5c873308020e5cb26443d80b202141f982b70802007428985cf0bca10f400e8043008a165c39986250d0a1acc8d689f48a27010c022939514021accb5c86210e6629cc28986668aaf28542e68a608a271c2c200909d2c9a4cb421c855e87e70adc2008059010a0074289855707e6038424d8587a35a0b8e12982e287e700749ca95c70b0e28ec5028a2f14660e7c51c86ab0d9a010c022850725465dec48983f3146d161e00e84512b8e128c02093950b3a2854537843b0a4229c428385891efd155e9ca85570bda28ea2abd3950c1e155c5244513856e016404293950a26161c2db85ed0c1f173c2ed8a3e8bdb28942e48a288b6f016404282b70a26007422a97630b6e28b42118a2f145a281425180450a42198c5198507105116de9ca8059010a0adc28985870b3b17942e78a0c8b0f007422a8a3b14de29ac211855714925d8c50a843b142a128c022852114e2141c83e45578b8a2982289c401003a10f612995c701c20b8eade8319051a0d1215bc059010a4e54a7e9501056e144c4bb855705c625842e7896887e71ccc46b94350c450b8e4af83f305c625d21f9d0c9093616ec1cf8a9d12b225b44a5892d0f7a253a171d1a712de43140cf89690d8e257c1718927006a0b941cc90b3078624b498f891312e2235c21e869f040217cc0ff86e507e6193432587c910b5155e4ad85d312d1144e15b8059010a26f49ca85130aae17a42eb8a29234e43244d18a530e5e161c52f8a5903aa10f22c3c49b0b760e7c54e89fd128629343de89828aaf4e5453081fb1291144e28985eb0bae2832289ca150baa298221ec69f232d0e7e39a9730873b0a3435c94fe86a34e544f742e38e5e253a15bc059010a4e544e489ef0bc6254a02cd39500b227ca0dec05300a21c5c1c3405980b206f44dc85e51389090e12189630bca2572121c5e90bd6281a0dec05500a601442b987170a6a0e1c200805b80b6178c2f58a0a80b725742ef896680b30154029804f0dba43ac24d958b0646100402c89670b9225aa02cc5e30bae290202bc107048500265878208800f11c4b8c400580ae002c0048007000a01641b181bd00b650a2123c47309de1492121c47309de1482103d3ff27424e120efcbb503170fbc5d04187838605745f8416f8ed61dc41f0413f8b2e2b9205fc2bd2595024e2e197730b81018601f86090c0e077a02ecc010f550056030801101ee03c4171805d19be34bc28c812d1aa234e40498d470816189c00a8d33017e34d408b81c3027e110427f94b2827f024c6a385591a9d02fe00880931a8e102c19d8d311a9e073c2ac8091a96223e200ac0f700ba0b8c66f85191aa203c4697812d1a72024c6a386270122013c5c88014812300443018605008602fc532401580ba03dc17180f11a5e04b469c8cdf0a3235440498d470c4e013c00887130d221c5430186051a6a0054020816f012235041df8c13073a350c0f595090ad6353c36581c904ea2dcc05fc60d1a6d024602e80f705c603c4697812d1a72337c28c8d510126351c31380110c0618148248d370c1a325a00ac0f700ba34d417180f11a5e04b469c8cdf0a3235440498d470c4e013c07680110c06181404890491a6e183400a8a650bda45bc6a181c7029e2dca00ac05d01ee0b8c0788d2f025a34e469b820d0022337c28c8d511a6204540d580931a8e189c205805900c200f404380bf1a86071c00a87b710e61ff4a5c8441031617646a740bf802214646a88d370c1a34c430181eb06e6353c69e81c906c22c82048cd351a6206ac0968d390a32354434887151a820efc04880bf1a8607ac1b98d4f29da33740e48a78817f18141ce81c7182629ec31380dd031a351a048c12d1a7214646a8804f0c0a17b46a1839d038e24d46098a7b22de189c0a882211a8d017617180ff00ba03b400886030c0a182401f93630122232c05f8de9009e02540968e3522de37fc088813f0c1a39c412183511b96091c05685ed030e364472587eb06c6071c4218207056e387c9e48e7a86a3182430193631bd2277c6c888830542563a123c0ff01220b8c00886090c064d8c6f4813f0c1a39c4465812d009e00fc04a916f01da1c4c38a812b070e09f401f87130c0a181c18388a12a5644140bb856c848703fc048860905c6180c9b18de9119604b46ff820d009e00fc04a916f022202fc02e805f01da202c40787e9030e4fb46d741879c6a00fc121413f81fe1824171860326c602446f488cb025a37fc106804f007e02548b78111017e38d402e813f1016203c3f481871b5e090e28b80ad1b0636441b18130830f017402f80ed27d904fe106805f044e0a84a3240918c120b8c301936301e2004430287070a3202446bc8d5b0c1a061c6b58247027e35c41a8805311ea359c1cf851706ea355c3b08d610486071c3a38cd116ea10ec0aa8d00873f359c6b88d6b00221c4c3018d550ade15549dd81cd1aa62d6c4ef81ec86a303c4048813f030e35ac00882e30a3235e4304860326c6356c306806100be) (ReplayFast.packedGroup 6 0xdfc9f182548abf1e8c05544a5825e16147c543f3803201c4021807505420ca4111833f1ffd02ae05589ee8363193c34e8041008a184441b842303623df210fc48d22865ada055c765003201c402180750d5a1b3c055834313ca0fcc1f689ab22ee087a1f9c6ad01562794367876507e6087e4be828506520e7c4eb801900e201d41a18043132a088c10f8ff907a224e210fc3c30f0a087a1f9c6ad0156273c4f2801900e201d41a180432c5e45dc4ca83c313560adc47f873f0e7a47744e089dd124a5e04ab785c90ba6254c4e489b702aa14d4b7242b786924e3a10fc39f0542006401f8043008a48844ca89d70d52088c2af8ff91d663fec2438787094a48b2055c9eb0d5a169410f82b713ca1b04373832922ca18fc05588250bda1c6c38e83f3148625b4b6b87de8e3b010c022966e8e3717b410f89e5056e10f4990956f0bc628fa2f6c6e713ca02ac412869f0d820ca410f82b70b4a503448988d70dd6140c21e807300e200fc022807500ee125426786870d665a34528956f12d902ae4f2869f0d821b9c194821f056e1694a06891311ae1bac281843d007e011405589a1092a133c4d186872ade5a344a740ab933a279410f82b7087a169400c96d7133e02ac2f6894e8dcf087c2d282e312f917b62f193208a5f0f2437342b78e361c9c39282b714390fce4ce882514390b8e00c8071007e010c03a86bb05220d0c16e421f936a24e44ca89e50d5a087c1f883f32546244c411964b12a617b41f987a912fa0a444e0968d2dae272210fc9e5043e14bc1718a21087a51ca171c21f05c6165a297c71d0e4e288210fc9b5043e24743dd92a3133a595c4a0421f93ca5e048ad91930df61cfc4e085ed0696279400c80ab043e257c4b7852f12ca46243db93250c7e196490b896c8a5f18143b8852f2c1a256c399916912d9087e2f685e30bd6087c50f8a1b14061814297421f843e291450493250c7e196490b8a42843f27742f6834b0ee2279434f86050a5e58344cd87331422087c49f46ad803226122f6c019130a279434f85ed07da1f5a2f6c6ad135e4a8c48590e50bd91b9e1f686e68d5b279434f89ad07da57044cc42e393ca1b0417187eb0b4b1ab44f2869f0032262c4d783ed2b822672171c69f00860114490891d11ae1eecbba89f70a1e49c42d286e50e360b8a3f5c9e50d3e1b0400c975f0fd6261c4c5898d0a1e4a8c489888111ae1b9431f87f90f5225323fcc0190bae4b948e58989264a263a3f5c9e52ebe2704ab7829b12a51f5eae089948dcf0a2442345ed935617b44ca46ad80322462305c3c3263d17b61f693228b6f1c9c3559281232910f68a6940c873b439485185d707de4df21a8cf890bea3e3215bc043008a1acc31240598d821b9a00cc3f3087a0d4403980710086011403a8077132a1cbc00c897d056e275c1cf87330c46189432c89eb13ca1a6c4ee83d30d821cf402c92b6856f25f4111839d13d60adc1f980710086011403b89b50846273c29385ed13c90e764be860b06a201cc038807500ee0f4c91b89131216231c85195fb0c7e01649e191cb13b90ade11183f306a21f8c4e489cf0b920adc1118041008624e41e8812f0f0e3d2a15bc043201900664ca83f3087a0d440388041007e006400b801b008601dc14689e50b6e275c1ce89b50d764e2416e83c3064a1ab44f5876b056e08ac3f189391356069c9fd89c9139e04bc4db85250306142c7a046ad8d3a1b0401f8045246e244c46b86eb0a06133c2488495136e461c4e445b7808601142db439d93ca0fcc020804508461ab44f5839d127204bc3c38f788d5b0fcc90b863f0c824f0c4ee45a58e4a49c221ec43d1216428c2d2443d887a1fac35689e90e3a1ddc1e190b30fad169603a807300e201dc02c835113d216944f247eb92fa27941468351087a27a4039807100ea01dc360869f0ff253fc1e187ea8ff30fcc21e89e90d761ad44eb965313691fae02c9556887b27ac21e87eb13d11f8e35b803f008a1f8a3f5c07300e201d403b89bd06a201cc038807500ee0164bc8936713c91f8e24a85bb09a51f7e3d48a2c8faf430c3bb83cd13251f4624592a68f9b012493d47cba162432c93e47b78f52256a3c9c6fb23711e462e9927c8b3b1674269472d8bf6480a352c69f2835198e34f877a8c9b474c33d88c88c8f1ca41a492ac8c8b51ec2d046218e4e1a7cbbf460f8d3e144a2f6c50f201116de39992e08b3b124429245899d3606b479f458782d23d7a289c5cd121910f61cf89d687e701cc038807500ee26f2171c63f0c46287215bc3db073901669ca8059010a0fcc511843d07e60adc02c80850a260b8c50d85db1431157e2fd88d9103e492a171c0e108020074bb182e308a9144e15b9753087b0fcc02c80850abe4ee402c8085003a0adc200858702aa144c21e913708a64f0c2ab95068b0f157c1f98059010a280c2f28a188abf0fcc02c8085272a288a289c381070a1c5c12984530ae50fce1f982b702aa1004b85950129fa016404282b707e610f40aa8401003a166c2ab8453226e144a2abd3c304a61d7c1c245138f52055420081a703e110f60aa856d24861c5cb2f43f380b2021415b83f3087a144c200801d272a155c50089ff0bb617944fd89f52ec6038422a93c304a618fcade831905060a3414b8325133225fc2af89ac8aaf016404282b707e6)) (q (ReplayFast.packedGroup 6 0x25ee00b954092f3005cbd44977802e57b24bac017213125ce00b8be292e3005ca28496f802e4d2a4b6c017281d25ae00b939a92d3005c8734967802e57624b2c0172e7d258e00b96a492c3005caf4495f802e515a06bc01701ad257600b913492b7005ca2a419b802e066a0d2c0170349256600b955c92a7005ca294859802e21624a7c0172915253600b91809297005c9594949802e4cba4a3c01724a1250e00b91ce9283005c929493f802e446249cc017249d24de00b9178926b005c91c492d802e4282495c0172331249e00b917e924b005c8b74919802e427a019c0170065021600b8084921b1dc43b781a292130b7c1498291033d241e1d783e0920349bc2d048d98a7614d422c48d38db61b4c12a48cb802e11fc8ef48c982be0502119c083097e535411984369143128cbd148918e564b6a009c04d0025221e3b3979a8d53074c3544187822e061a441d5e7002113a62ec84e890e30f24a3045e18e4e1782436c7272efd20a6393926a8d2b1a54414485f93c2004208dc1ab02350bae28382ea90b71dc496a418b87e2062a42bc481173120b63c7882c908f1824bd347558e521d5206cc49101b10d963978364836704540d94451820e1142218c45d086100161558004908714dc94e484181de5d4241dc34f2d550be60e382f887530fac1d448378e72510a415c68b257d20a6343929e904b2c4c886450d8d86143240cc76511210d961a4836490171cbc99f47fd8e5256ca3fdc6852dd91fe63b396808fd71dbcae747e38d1e56e23efc03d25411f5e0298df68f6f1a84b3247a98c6649523d3c2c72b1d004e07f8012879b2ce459183cd162d1e363c68b3b0baa31623c6c5d70ba62c9a289c51307ae0f545bc4775992208bc62f43a18f7621241a4940b0cde0e82392c38706fe0494a08471d8d6e443a38dc72f269d016e027805509f2016a379c17f22b10836398878c80b7016c5318a1712f2175410646318846420202dc9b900b6174c106405b80b618c450746e782d605a43a646ad8eb249da318c96b0bd61aa402780511dea0154792806b00de5d6c51585950aaa3cb202dc05b0c611aa602a805103961a767de84db1f81016e02d820d137118c65318a4b142e171c106c055009e422a103c20d040d06ce0d98bfa8c3347fc07c46118c225e44648857716b918465a88b4f0afe2d4a2f6c017224a46ba2f2c4d309a211e42d2c1070a49157e26b882d1982171c5b4420b806e082a08dc0f102350cce0b281b70666047a289d3591541138e13b87190c3219a2256c03701de1ee2228c4ef01c90fee1c2931d07010fce07086dd07f64a621e9c75327690e7e232846d20fd0bee5958b350d862c9424485070d420bec59d87650bca50748b58b331242220446b8451073e1b5c58c83f322764e341e98b3088a32cd459286a10a0e1b0c59d916b1242235c372863f10f6122459b87a72c7e2cc493b841b09510bee59a8b2b08a20bec597445196562cbc45e976116510bee2e686a105f50fce58c8b2305121da459a8b250d4212243618b3b081217948b583ed1242393446e43d38d42141c24487330d860f4c59d87650bca50748b58b33124224741cf887b1102235c3dd867f0d1a46d489d84ad064a0ca446e80a9162e1bcc16f83db0786571459c43d38d421e8c5978b390a262ca217dc88105f62424599439f8d86235c440850722e10bee287888111ae5ca496982eb89121b0c27042e785e20bbc81042e39e263c241768f208157143c93a85c5235222dc8a440778d460a1419482ae80eb00ac01781a680e31aec14980bb05b9011600b87170a624a740194043926e4702020c161028500fe35c82d905be084411c4035870223d41c1401d802e014490a401b8e4e4a04afb40198cfe1a341704017803a27ac00b89b5003625f400c8985132a00d431f871d13ca20944eb403593ca1ab400b8995003a1b144f589b50e521a7c00d897d07a60ca48b1401b803201c403a8343003a0b8c01f4017808a26dc35689e5006a1a844ca87630e521dd428386a10da212240388077008a128c29080ab002e00640738995003601d4489890b1102235c37586e50c7e01042718d6d08725b8cb6082e704aa3c1a020c5070d42010402182f105d60bbcb718dfd1c92363c6f3837106c238720fec3292b9906c6394940c808b011405540738d3e5baa022c9e5006a50fc4ca8019130a1a7c1f495c107f226aa01fc3e12c5d00d64f5801d803a02ac1cf801900e200fc02180750f460d0c16c807500ee19a400c898513ae26544be89e913ca193c1f9401d8f0e157c03b801d00e200fc02280350a4a13342f64035803201c403a80ab06861e1c3c285a5007e005c02180770db256fc07183dd05ba1a5c94181fc803b16942af80ab073e0064038803f002e0074021807500ee1b4c3c287870f0219a41a192a9006a1144adf80e305f60f7416e928313d20e7c039807100ea01dc4eb89e5127226f44da81b113910bee03880770fc6126c0fec52709f900d603b89ab015601d41cf86692c6e4aa43698071007e011422796c50a4a133401a973d06ee1e8201ac39f006a1ab44eb89e5136e26d434e82fa806b0e7c00c8035132224ac53489b31922284c4b981fd148d17b61cf807300e201d403b89e913ae27744e789bd0c6226d22d2c07500e6157c1cb80ab0032006c03a834b07f2) (q (ReplayFast.packedGroup 6 0x2e42101c15d113e080a5cccc271732074c7d44cdf8eda336e1d5871895a709a41308267199e4012499d5290062083caa6411f8112072c08f8ad310060ca44994cd5999e2f3a668c6090e31333e12b947115bd2f3e131826b1ffd04d61318361026912b65e7864117a1034625687d901a1331602580471dcd32c6801826520a930c64068228985b014c1378084984f2e647744bff8be617d4822458782d6161a504c04f141129963ac87ae94c3298453281d1039a3b925fdd43f0f552fc607b80ff1d712f8e49590ea967b143c2858b3c974303dc07f80f11d1d2e660e581cf1e292e460b4815d1e652dc682385f3207d2dae02781030109287e52d8a1e96d303c407f8f10961f11e458746ef81ee03c474542fb85f62c9a376cb370c9e2cc2335c6ef0cd61bb2587c10b161d16762ce852696c71a0c34984d087231b5cb3e413582ca04d41c849a3965e2c9459c8b2b13462cb25afcb5f0a1e2d862838c4c865f4c2c1974b5f9886577c61e4b5d8eda048ca024b5b82c6080a5abc0471ddd27be15389ee96a71d743d74b519802039a5a7c1d303963f1a5a1c1d303963ce25a0c1cb1d552c860ae816b1e692c3ea7e954e949f2e341948bac90cb041c52746b585da0bc476d461d8216149a212c6b5066b1ccc30e400b82c64f9419a87e9001621942124aef809200e43dc87ef0b2a153c47c47118e220e02575c76d0ed61eaa574c5cb19891f86340868f099d10c626d94d90fc210c256fcadf15d209a412d901a95d32b7c808825f20592b7e12e826b04ce4062569c20324020332539c17312f529c6135968e94df098ca9a44438aaa4e9c27f844294d7040ca3f828f219d25061a5894094d340ac82886e320ad1626296899287b316240dd83d894cf2dfc55045899d5a1622532cf9703963bea530c1c7038a070c776400f85de003a52fc5652a25296e0e281c303923bd252ccaaf14fa0614560430f861e4b32529cb1f179a07ec55048a780f60fea3a2c5c70afe229cba446718ce21d12528cabb15922b0c55f8abd0c1e2b32527c4790a4d29360d397950065156e299855b2e9125f64be885a94971a8446b887b09525c943724a498e5e4cd2523c6030d6a1a62522c6d72629290e13a82c50689086610c87189483117ca854a3f842208d251dc26b007205949e34a39804e053c07140cf80722ba2000c0490642033c00087b8946f131c9d14a33821611e4a904a2f89021492516c5552b4613fca734521821a12042904a298606565a23ec20f2242014c23e861b222e59b449394f0944b044ca734a23894225aa510d6db21961e422a0c349025e1504bc94a1f9df2072c7c94a1daebe4c1c9a64a1b8aee5d7c2e790e0943315dcbaf85cf2edd1e7697590bb0f391f061f687c091df10ec4778897227128560c183a723c223ca509cf7103563f8a508c1c303963bfa506cfd51e8a0d847e44a0b8a1e44ca504c105010927ae97e81a6937327ac4dc8b7119f617746894985850e2612503c05100a60e12502c5650701280e85d97809403014c139808493ff17241b3891d239527f649097808e9b21ec8c1874c93f74384bc049b9937233c45b049b98bc65c024d8c9b9037226c24fcc50f0a0a2b7a4fbcb0115a6141c56d49f59d9206dc7b649f3855627be3068b8e93d727ac2eb85d10b9633ca4f5c9eb16d217145af49eb8b9e17245ab49e983060d5a4f2d4890bae174c2e78b4093c3060c4c9482d905a17242eb8b4293bb3e7c0e58f0093af0c3c926869886cf21248c181832b62168433d83668deb19b437a859e939f18fcb4b49c9878e0ada4e0c5d72f0126f6397940893733b0c7b2474d89161a84287874d0b4526de10c8698936b14d488043a585120fb41d249b3aab2133a4d8c1bb1d3921f643e84a8935f1adc35c89af2b4a1e0c83249af8f063b1a380c72f06921c024d6c08125d926ae350850f2e4d268e355941924e910f621e975e852b094c14a49a1851e55820c4c189040510be25f842e933f53749df47cb8ba61f2a3a6c1ad2e710e861e483a08d9714d436546e789165d92334c6050cd1145607f874d0e921b9c28a46718ce619c4b1d499d8bc616824cdc6030e661c624ccc73d13320a6c59949998e7e265639e8c72932726342e492b892031bc437d89008f3317244c687990f3622bc99447f38d6a5662198c03902c603f43dc400f84b61fcc3ee80cd001a003c198499181de59cc420463d89364324ac49620852b1b5431e844b01c210041918299052a25ac019814f2cbd263e1f69340931b1724491879912461cfc2e49781131a327c8d2879b0d9e314c63a91a7175d2636363979c9317001c27a96bf0ad52626ae08b1e930f32441178b5092df09b4b3a470fa5fa25aa334c6d52cfa4644227932504a209cc4c386cb0e1e251c24e92c90a021204083808522564fa491e86b30cd11b2e992919104e6094422786d52cfa25bc2b596e502a605cc49586cb0a01261e0aa9785128e15ca255c0b110f6208c65884aa930b49d40c195ac93070ca4b0549818ece5d0a4bfc10d28f210b4292487f8e361cbc295965a8d9300dc01e86c8906b025c0cf433f82120cfa364c50f09550d9e38183a6856b0d9c41a82b482cf1dec897974882c31d0421d86c90bb21234299887f09c102b60b081671e6d005e00b80ac8d97005c365497d802e47c20c8c0170321) (ReplayFast.packedGroup 6 0x2844a7191751b19284609587a1142211d42128cfd246236366d082d8808724ec0214a1189f25db49188d72912b11ec2078a5082571b6c1a18d6c80e301c43028a11112a08aca4d868f0e2630bc9ed812b02ee517409c95430126009c6c6412b80e208ac34487a10c0a284444a86072ed21a3c38987151b9611fc9ee85950a0205cc03089070255372e165822b0e261c1c6e585c11a0d28463ac8a10912b01c438987150e0e37cc0bb945d2d4208aca4d86890d1e180c340859508fe479426785bd1d0e39b444a8b7d058a3d426fbcc9b1d0d37ce038822b16a64f6c61786050c0e5da4a4d868f0e2a1a043048daf099e11fc2ca81731b2136be3478ceb0b865db46cc8d4d1cda06dc4fb4b5780922d5a6c8d395291d357e0098d132a75349e0e78f309423120c333807f0b31101e52d8a111f390b4e6858d27080d01c661785930eb21d443d1807105a60b4416182d72746357c34586d9119a36bc6b08d790b5617026b0c47b082255226afc76d0f421a6424a8cc685a70b4c03886db0f42164c697c7a3120d0b4e3b6859300e230bc3a893b50f461d6416986bb1a5e1b64a1f84912af652dc6b086992e561fcc147805528d600cc61984151b961702697c2d3185e164c03887510f46233469787a1075e1aec3b68d5e9a5f4f542e085ab1b950b4e2c980710f46241c1694c7fabaa34ba169cc2f27b6164c1a1876d0ea21d743ac87a127c619fc34682dd18fe11ecb5f8595046246340b9838480e3164c3a8807105a61b6c3cf86d30db24dc40f98d9127b6164c3ae83fa85a7164c3b682d302e654e46bf4d5b950a27e6b0289f90dc632e67c381ab1fcd0b4e2c987a30eba32e2038d3db0b261d443ae8759185e1db4038867f0d1a1b6c3cf834305ba0b4c63fc42519a21c5c1bf8c27841e234a169cc2f0b261b6c36c88cd0f3e1a2c3d1847b0b2a01ac0b981f101d229841694a8595022a0c5428a890c1e2a42169c2fb1aba17044bb83e080e34f6c2c987a3185e1db46f982d308fe33ac46685950d7636f49fd849100d60d0c6b0869900e20a3c545c9190b810b4e2c98df30f460b4c35d84cd099e12542e04407984e073c0e18fce85a7164c3a887a116ba1d646f9842527b61e8c617935505a6101c545834306020c1cb1b8b769517170c63f85b51bde2a2c694d44707c1101e2e18def14a10b4e2c9876d26aa1e8c2e187510f422d743ac8df3084a0b4c1628d61080e126c6f78405151747345458d292c392a2e5418a8914fe2a2c4488a86880f30bc2c993550f46170c3a88b5d0eb2101c6ad8cf305f530ce61984cc99ab0b349194ad399aa2b4c7fb8265205936be3a88dae9be7164c3d1875d08f616540b98cb89bdf49047a181ad1d41379e68181f307f636460b98d909bcb4444b224de38d1229e648387a094ef29dc53d8a790ffa2a4248bcde1079e245c1d14de1964607ec6074dd99d4a3b2c0db8f6e9ba306e40dd8e9e9b9b2b3456292cf158d372e1f08d7d9afa1c5434496a11b930ebc3d04d7d8eda1c6466f83b125e534d61b08a529a6335f469881ab1a69371e303868f08a9371613e8a08961306ec75746519d5206dc79b464b8ca2192c5844dbf8db2500cbb642e785ce0b8a6dec4912ba536ee5998641166136e65608ac3159a498c55c4db7878e0f5460c4db1836e3b3a6bcc0bb017a55526a4cd491af136be3d18dada19a0f826adc9f72c0a1b8c6ad4dab82d2449a61fc50f187d36a6340869105c136869d992189b3f09d49d9911f06fd331e9da83af21e532e664b83e096fb2df46638b7d0a0e32e26cac6810d220b7a6c8c76d2a2d363e5468649151d3636aaa80c09b173d9c0d58fd89aff5b140ab4d79a0e206e47c84d738d0a4bd26b6c67f2e1135a6b1181bb03723a82568c3ff03e927e67f881ab1f2127de4fb89f90a162b426b3c47508ad358615f92e696bb05cc5ae44078f3e1db40f7840701ce0a4c92c4d5faaf64ed4202819e9abb1aec2684d5ba4823e426a5c1b71d2135263719604869b0d342f64c9787f24cf216ac2d52a8d31fe342967a989f4e5420283fa82c3325c6388c4f02c231fa6a3c1632381344e234846320f90d8e3ac8d1286bb0d741b18f6706c2401a6a2c361209d0d761b1835f06ba3d326a1c69f287a1ca4ae24d3d82d254521b1d0011eba0d8c8254d3b84ea57c419e4d39858a0cf2689c48323793346a9493b319a133be843845d21052d5e0268b56967f2cf459f4aab97ba142c5554c9b9a2633bc64d4b9da79657ca327c64f1739115622a976c99ab2b4c66a4bf181fa2fc2699c039007600dc74b4d2f8056589a694cd2919e5349669290929a5b2c641948b169a531b8c685cd0b038607247e34d0b9f42073c7f94a1f94b6287c6858d278dc633ca692c5f3212d30ce23f859c96ef13e423a8cfc93e7004416c8d3b1c16384c4f98dd896eb142c2878c3296e72ddc5ba864916e532c6658826304d6403a5bbc64f16ed348e01c803d1ee934763439770924b04ac4924d15880a07d2689c64f298d342e5a78f029a134e5468195bf1a2d340e081809516a24e5a679ccf3038607247e04cc580923312680cefd03963e6267fc1d31dc933f636c839f89fa13e424c8454802703fc1028805100e1f1c009839e99e73fa40e78f9a96d303f45b44cf1a79a0cf2613cf9303923ea25c8c1c3039a073c7f2489f82c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2cb0742e78a3a37bc4fb8ed11f0e413c199900a85c7402c6a28f8682570b9c171812b2071031e7f781c31f8901c69aa8b4f018e1b64038876d079a05f41ef847f061a2a1461793db0b2629945a9852729261d443d084bd2ce20fa41da9519047a5b3466e8bbb16f2142493f8bd6876b124436c876d07fa0ed41db9297221e4954280430d879a2d3c0638b5f0fc60c32284cc0918d22e1c2848c60861b031c36c83df169e0f345af87a108fe30bc293849100e22a145328c7f290a05f43b685010442553418693d907d20f8c6b48a671e3a29ec5418a9124fe29d21efcb4f079a031c36c876d150a30bc32d85bd0b26299404087510f42586c1ef809d252e0c44b1b8dc72cc5196e1e68b4f018e2d7c32d87e3813a068c0cf8129218d196e36c946903450f7ea3487e309f90f3603880c70db22a143d08b4f079a586c9ca8d1707c60f641ef43cd818e1b641e6847f00e230bc293876d2e5608848d08b5d0db22a143d083e307b24e541efc3e912110f3661780c70db20f340b98d7f005e4e543d0837d147213e45bb847514e651b432d954c879b4e5406386d900e22d3c5428a65185e1e849ed8345079a586c2e1923f07d2345c1ef83d905a629da1e6c0c70db22a140388c2f27b60d145a78a650eda2d7c1e68b3f14a10f36b3482d3079a268a5bec71707052d7eb0d80c696bb4b2c9ec4b4fab7e031a264c4c91d3206ec7ab4b458db207a41ff84fd093a069a59fd47f0db213f491f849d018916f62ca91e5093612442de4a9b8c822a6a542c7a30b25294626693eb092211ec412840d09ed26ce24886b709a1245e0f7804f01ba225438c95810d3118565a78d271ded031e9aa80c6877b3efc82790251e4e0af60af800e818f30bc03880c72ab2031c1de85930ea21e8c038876d0c2a294415e83e902fa35a42e085ab239a29b434f8719068e0ed448b4615880a0ef2264c1b703723ada1fdc4cd293611ec9da8497034e5abcaea92dc877b0fec0638c2f119a4f6cb9680710f4219fc34583bd02e6021423d89b287f701c42c987a3167d0ef62c987a10eba1b6c9ed93e307f5031e2c987a30ea20ef45a280c716ba03a63898092818f2d1403885930f46031c1de879f185e1db407484c921f2024c38994dc81d3164c03887590f460ef43cf8c2f27b60d1446696c50c2a03a41fe83e307b20b4c542461580e2164c3ac87a3077a1e7cb628c2f27b60d144668a1f150a18541ec4b45877a031c2c98751185e23345a28b5d16a3526c4384b4580e2164c3ac87a3185e4f6c1a288cd168a340c0f78a1f185e4f6c1a288cd1ab52d1603885930eb21e8c0638c2f27b60d1446684cd08f6125c58480e5143e37bc5424b0996a207ba24bc4cd0056125caaf43bda7b6164c3a8875d0f424f8c34486db1bce30bc46680c70b261e843d180710db61a3426a847b0b2a05cc0f880e914c20ef454283e307b1031e0388c2f0b261e8c063861516112cfe61780c707ce2c262e18d6914a12a2e5458ec7035a3f72545c1af161129ae7c881b71dad24ce6a58ede924b3aec0db8f5890e31a0434784ca8fcf1a0434784d28c2b58641f142fb9586142c55d42bd875e0f8a0b0ca9706522a7a095c2f5202901c62c9935502560bec05e972d27b61e8c3a8875900e21db40b086d9092250fc1f491e50b2a05cc15e861509861f9ca7a822124625caa3f3c4910d76463c9da86991bca20d414789728c2b1b643b68491273a4f6c05e923f24621f9a15ec6d90eda124435d80bb112a1a6415e86151a1221c244ac7150e262492438c4910a0207bc11093d9231e0a0c8e68a530d3e21c46f08aae8c2b1b643b68491273a02ec91f976d28d624cc6bc8a6b1515058609582fb27b61d440388b3f02c21e7c30a88950fcf4f6c35d876d29ea4ed43f393c12222101441a461582564f6c44a81610256340c17d80bd119a1e8c3a8875900e229446c18b5d03de287c5978b2b16722c9c3078b2882c304ac6818b3f05f602f446693db0f461d443ae875900e21db43d093e30d161b6c8a29585043a309c0b08615098e17042d58cd08c2b35e423d8e9482c34f6c8a280bd03e623342ba816101261c5c1bf416194a235e42da8d490836058430a91cc8fcf08e49d982d5006200b43f38718967f04ac17d972d0ea21d743ac80bb0eda180c21287f3085612e4118939d00661e7c89242fb85f6164a59ed3c109f922569ca914485f730bc67587590256543c060802b01360bec36996c109fa544217dc759025630bc060802b2c6a1094013950f274633ac3d1976909f222540b981ef05f5225644a81ef280a07ca44ac15705f70bec52d8d0b19e634045be860d112904ae9aa812a94232cf459f8507168922565be8b5f2982190461f412ba7b630bc038876d112a11fc67588cd0b2a04ac1a194ef27f653b4a2f412b80e230bc44a8ceb0d760b7c14993db0b2604ac46684911b2a457c3b6875114224ed4b62819e942333ac09588cd092236548af876d27a61e841f487a307b224265578a9f15421ff456648958b2601c461793db02561d443b688950d76284424a84cf293611ec9e986990b2a0d0c149828f00d624649da96c51211284644a859300e21e8c2e08d691aba12445284895985e164c03893db02561e843d187510eba1d6444a8b5d14e636ba44acc2f0b8635a42c993db02561e8444a842514a2) (ReplayFast.packedGroup 6 0x12446bc40d38502034c17d42818b22163c5b58103012a1dac87f8d610502152438c421982a2003c3d6875913f2063c0f982e3042f0fa410b402587560f7416880bd2a92009404283770501054604f885108fe187425a93dd10861e043c2876b001e1ab402885650ace05441bc81f3012a0184019821909d50de60f583790a021a2438c46ad813e4d5400781ef08fe4f74278804f0c3a12d43b58a7528fd192e87881ee813f4d5404f444fa9361f9a171c4f90ace07ba0adc2e302b50d06a4c946b0a6e15ca04fc00f013e0d02207d091208e1b8c84b43ad95862b0456785c92121080e3ac95aa813f027c20287aa82b73e1c0ad8fbe813f07940f5800f03821e1404f80e101ba080a14fc47b081d080e02788950f0a1dac6f7829f14a22fc42a78b7704063efa14fc04f09de13ac2b983ad0e2e251c147829e813f1dac0f583e9009e37bc0c78191042e1e7c3d194f3161200a4013809f01422b9c34c83bd93ee39b210bc575126637fa108cdef15722af45618ac12d762aea0f2c00f2375064608388cc801f003c04e81e503d20644a1f8c0127c6229c0734191801e07940278d010f5a1eac2c787590ed61e1410b858f28ba02740f28211065651fc67782fb01c22944992819086571dac1ed83bc832351746778743009e07041ee8191258e1ab419542fb92660bec84842118ed602740278107119a149c6fd84ef186615cc5898d61128e08442754217832614d486492252baa253c4b387190ae6114c34582170c710cae51d8a9f06560ca454d8bce802713e4087922a801f5174009800f244a1a3caea8535032e1dbc3a88043aeb625e2009d6b30f59003ea6483fb001e2bac00984f90ac6043c9da8719024e010c5a287ac808713e422784490b22010a087c68f0d1213f2021c4f90eb210e40f3889f07d22da40e08a51021e33bcb1a897b04ae241c3d1927724ce3494325804287f71e043a887ae8027532457581e7075e004c3d687af0f3e1e1403a8cc70c0a1c4c2b9847508a5004ea648aeb075e0fec00980972bca0f841deca77034d004e1fd85910eb2163c00794c915d6079c44f83af16d207040878cef00ea27dcb1a8d23077a14e42b181a716ae53f412b80131a4a3e1c6898aef1f7d0ef64fb83af00ea079c0e0857308a6181438c8377077920966678ad287f7003ca648aeb075e2d449da9651001e532457583af07f50afe3b8930e801f11fc00782bf2992079c007847f0ea21d64412807b15b613b469783af0f561dac3c28dfb0b3a2c4cb224adb88fe01ec293849115b619fc2804825801e1d44a6481e7104a13b468a83af0f561dac3c2964504560f72412c00f2992079c3ac93250ae61c5c29c81e7075e10041c182550052069a0c8c77103210afe2cd94f30f5a1ebc03f89ad0f021e14b9584490ac64e6415f8dfb0b390afe36c876d104a2c4caa49101057e4ad256dc47f00f601b42b98717070609b41258d61128e025c2ce41918762064438c46358c6a171c2e98c889377293c4dd9248801f003ca64493395b624cc57185c915b124ce2e385d315f502e65678abb0ba62b0a007c9a908fe4f74281857507d2003c69780b9245224cc6d884df0c6b5c7462c40b9959e2aec56185d31be5003e0f389a90eb21d443a188cd01da147423f93dd279607042a78563031a34541d7807508a6227c25187ab0ed61adc38c8cc70c6a1f8c56f9549256a0a8405c892512661944007811f9d6a06dc7aa40b9817234f408f40b99d763e9c7ac80b9276e1f4a56dcb0715b6177c57b4bcf979e41526ffc2fb1be537f607e8bce947740a475d8a3b01ee34f2528d62927aa1a0c528411f9f563c5c08f8ec0979f099c69e4a3b95be43445e740d38922508427b40d196ae29ac49286ef1d9a09a46d8893308c60bc406980d10fba3b0451d8ea09bf757f41158df98ed64ed404b955907b6069a6f9cac313f62b3a6f3ca3921f1372e34b821b1255371e8488ed5094e42126d8cdb11f0136f69cb8d172a1e51fc2488a9c9b5f181c302868f0d125daa6d0d07520f640ea6cace831a923a149fe4d279a4e3f9a6c6c0ff01fa4102099c16302652f8e19c833701090c7636e958b17c6085c18e437983e60de40f74d5fa0de06bc7f74d5d9aba357c0d78f429abf06e46aecf6b03563f726add03720e61b8c8334d4b9fde06ac7c74d499daa06b47f74d4581e203dc746405b80d233ac02d4d279f9a1b8c7f84b7597062e245c692751715196e5ba865a9a17058c7b04d018f021d443d2429faeaa0a7a67ec3dd017624f40194cf385864d0a677c92514d61b8c63fcf87036e3b4261fd1610dd52dde55c850f15852a6e54d8b8e818f031c0e481cf1f392d86083929696bf120c90949d793ae44aa520d05d094e3b2a26cc4d914811bbe07e86ee96bb48a40e78650969f07240e28f308a0f141c55d44cd88fe133259fd481152333745504a8582f2165253dd3fb293636f253bc22b2769004e009953b1abe33ba310ca91150e2a0c3108a8094eb02ec44a8a3894e72c645918b390ffa2c7a51cc6bb05861a6249cc7070e2a1c4c49c49a3aa0a47aa484c6bb05bd1f8e33f9326877b40fc1de80f31e4d0af607982bc8cb72d8461d41d79e1a3f2c0eb8fa48b7b3ec478d81d71fb1142618391ec877b0ef481f43df84ee4ad21e6c1af03563dba1dac1ad1da10cce13391c0861b)) (q (ReplayFast.packedGroup 6 0x3ca1f83bc801f04fc02d800f09724ba406343bd9352341a063c6890d1e4d541de91e50b3605cc06343bd8c0a180c32f89a916a227e41de44b98c0a180c32f8b731d0d04fe09f805b001e103e29a87ad07f65ba466f971082a31db452f413f827e21443b684b9001e20b402d935502a2103c0d1866719de56ac0bc8173192d199e04b81a107f64ed2207c9f91bde56ac9fe884282a31db49aa94f30f3e0fec3d78785198e27e46f781512c8504fe428805b027e120cad5807f0cce4f8c428813f00b6120cad5807f0cce1b4c0b9876d09720fec3d78785198e031a09fc05b097220b409f840f0b962b02421c17314c11c963928b070bc62bda392c5cb0bae2bea25cc8511086120c007805b2b56590c03f806b0cce1b4c3b6935529e60fec3d7878514fa05446f794312af61c920a8d4dd2c26054487f84b90c49214602d87ac9087003c416805b0f5a1db49aa8843287e1b6499283fb0f5e1e1466389f91512363c6924843801e016c41687ad26aa53cc1fd87af0f0a210c9f1885119de37e44fc485195122a046c7850b2125210e3b6879f198e27e45438a891502171c207482d9086003c02d89a908fe166c0b994f30f5a0fec3d7876d287e1b643c28cc713ae101a2afc55f198220b45a6484388fe016c2cd94f3135205dc4d68491001e016c3d683fb0f5e1db436c943f0d6e05446638def14f91c964a382108d5b1c5c392458782c6161a352c7672d5905960b28a6e8c7b18f4862464d8d46260a310c69f2e5118760b18b20885f11e421745ed84b2566a11ac277046909b61368c268933126442145df940e17b22a4c0f12f3113ae39a92f0898b0fd44b040d78802035a105c0f70415113e2e5864c87071dc44ac437983a6075479042d3af1e07540e78fb8842f2a1c54985c9151106461f78216824f073c0e98ef280b71d7402d40d3835a353202dd35501a6016c2c8800f04060fec5758191012e0b4ca6b80a5024e50c468389470e310b4e5a896f72bf1064602d8aeb07f61644101800f01a6163c1e1818f05a61eac1bc8d27081e07240c8943f07061c5c29c8563002636fc0278d17268633cc495831105a2086a1c1d43f1a0e337c1f0437985a61eac02d8aeb001e034c5a8837927fa48fa1bcc2d30b22080c00780d300b627e40c79397070615941bc438380b62d4416983fb1b590de650f82fb95022a1c54485c70c410b4e069805b001e0b4c2b382fb09f2040c442950e85f71644101805b13f2063c3d182fa85a7003c2c8820300b627e41698a7c8497298453e40d381a6029629a95d52eb616c42d980a50d1e1dbc1fd897884230afc0d140d384220de406983828423084402d859104060f9c3d1824a875b33044168ae8842308441bc83db0707586c3d5437987c2034e2c8820300b6034c3d18cef16ee0eb218eca93150e2a242e48a7f15262a0c5438a8d0d821cf48be42118b22080c069805b001e15d41e1821119de27dc8e68db91572064455e8ac103925852108c3db03460842069d6f700b6294406941a987f61eac9da8dc90351034e18e805b16c6163c24b8b51001e0fecafc80d2863b016c2c887a30406092e67782fa83bf092c1c1419196522c9c5978b39165a14b4352418b83be062c1f58c1a81a33c3c81d405b87f6163c007805b02164f7486480d11bf64ba45fd40d181a2016c007819107ce0b44171ce231b3234d46f6419181a21a242c882030b1e016c9ee93250c3a0fec4289671096a003c6de85010ace268c6dd8e8681a3163c02d93dd2192214430e84b510861314085816f02a21b7427680d10db21eaa068c00f02de4ff41fd87a301a258146a589bb07b642240c8828180a215944bc41918812452a068c00f02de4ff40688565024643344238cfc82a353746f340d1880e29f202dc00f0b22080c2c7816f00b60544293851d00f601a408390c9264a068c1d780d10d12525c8a88a9f220604aa068c00f2192068c1d7943f0f561e14a18859104064c9426b83fb276a0afc49585650ac6216c44f910305c62d74068415180b605bc1fd800f089e4ed40a88191013a43240d04151889e016c1fd815107c2241c15f83b114090546227805b001e0fec2c882030f0a05448648491264a068ca18917b09a60afc1ed83af10b652642b2918d05c62d74696892482a31e14227805b07f61644101858f001e14949e5806902a2068ca1882bf07b624dc11a8d6109a5085e50183a280b7016c069c3e12c321eaa02dc16f001e1e1402d924d0322041c2788ceb089e44ac42d8a7b07b9016e3d1800f1bde05bc1fd8503042e016c28e90c901a60a0453e831d14c1034e347868901a624e210bc7a302de003c1fd8503089e085c864828114fa2984028831d8aca159c0918719063a4eac171c12b153d0a062ba83e90502297c2034281950e2a2454985c90501085e0a88933042e3fbc83c81c714f90a0654489fb1525003e007875d2529086614d81a683cb07cc1b981ee82a34324b7b851c813f51fc16184ea804b325462685df18f9003e04f81e5001e00946948d0281a7159c28040258f56003e9aa81510f021e143b5809f001e009460080d32a1e340c5a884912eda511c36c8a390ace158c48b40d3ad660096007809f02a21e040c787ad0eb227e410c950f16a2034c04f950f16a2163c2c8876b001e063c2b3856303e21c64a3f82fb004a) (ReplayFast.packedGroup 6 0x98412d8ff486831ad47a982ef1db90c7618e8f45035a3a8a18ec1b703563ac2183c5c90a5a19c2180c17923890bfe23d84cc85f70044234845d1ccd037e1f587fc8087010c34780df05f64892173c68f129e42a206fc2e70086181400787a302da327c39e86c701be529c6738d0f16da333458040df85ce1e8c14d80de85f71e1c173415f802200f400a8db30092057c08b927885cf003c64783e100861a2400787ab2346529a166d1dd2ac50aee027805509f10a7e2969246842f1c3c1c040438086003c647404380861e8c10b8043001e0aec14f8c64857714d41fd8d7c853f085c021800f05360aec1fd800f078615d46538c83053e43ec2db943f0db222e46208cdf0bee12442b194408577586c140429f994e320c6299235225e182a140c2810b961754661428196ca171c5a4421780861e8c1f042038ef61bd43bc41a98e522f920d2c7650e7a4a6c8e540e7a30a1de448591a92146246a021c00f00860a6c0734043801e010c073d4a7191d010e3d5876b0f0e0fec06f8535244a128424f804281bf003c1e18c65182a320c5648c8f1952037c4ff80e682b74b0445b41518cb2109209fc6b1282d039e64f815507d2155c60a83ed175d037e29689e0818f42ec4c740a58052475202ec2672411004e2e485f6801f003c009860500ba2d7c3d787870c0618146fb405d801e004c02e8591014a031c186822b067a1d743c380df225a043a06fce6d294227da063c01108361a3c3408787099502960098603001e18142c7925f00ba004420d9049014a0c342e18e871cda35347a891f2814b004420d868f0d021f84265974f114d0176009800f00ba029411587a301cd0296007810d08fe004ca3b805d287e004420d8681120e04fc2ce82cb07cd0176007847f28ee004c086801108361a2434786910d021eac115865f067a30b43c3859d28fe27b4191401382a2017400780130f4650fc20181a880271eb4052805d0e6205443b581a5001e031c36e829f0932004c027810505fe0c0c07080df14861e14ab9828109e615cc38b85391b95004e36e801309f213f438b8055093a25e2063c00f014a0c3402e859126aa054410b90c9034a34e419e83db04064554b5f815b034637bc0638dc71571056e2c78591001e069402e876b02a2085c3989355014a0c3469c833d07b60b34101875d02b6041461682bb09e60554434415ba64a432400984f90ace056c0d18def10a20c720adc4f90ace227c5d08d330a9e070425c8377198a056c5358c7f08da32c43e487f5028e19420adcb7702b5029610b80a482a301743b5800f042e0b9c07381a9059a0b2c1ed93550f5a1b6c3d08c0107f6103c0a89645130e37bc5478a870e4a2a0a173c05d0f4601749aa8731042e003c0d280a5061a0b9c29a975b0b62575451195fe85cf0b9c32d8c7e85cf27dc4999090814b16442c7805d034a003c35b820305ce0b2c16287f301490b9e0d2800f00ba1644101876b0b1e1adc17d91552b524f5417383dd052e43441fa8d3a85f70294a32979700565264a1042e79a720cf43f982cb0149085e3c3805c83534ce4ad0859a814b0d04268405d80ba2fec0d4805d034a003c3d5879f042e0fec27c85630149085e90f8307292906a602e8d290f5502960b78cdb07c101760d2800f00ba06a429a83e7059a0b1416583fb0f56299430f8d7d22ce0294b1685c30b5a526426741a98f5629941fd85c1001e01741e1857503520b9c0a887a10db647b41bc978e82a31424974815083531eac9aa83fb0b82003c02e81a5060206a43d0850902a2085c17d43018db65c0c9ea4217a5d237bc16582172e050b9e19282e70d7a1b0c36283e30f422c6c180963685cf284417341a98f5e163c3d5876d034a003cba78497035105460a8885087c71afc3618b4685cf08445aa821116962d9c4168b6e81cf1984a7991d10b35017602e84930b86003c18681c11a722d4c9aa83e3020a039c04e82e68927069400783e300ba0414ad0937101ce027409f849687c75acc3d543418926593a0d2c00f08fe4f84a3b849107c61dac35b81a509e2335467841a5801e11fca3b93e1092206941f186b70cbe1dac086866310b2232c13a91550f0e0d0426982cb2f2e13b449c466380da0154875834285fb0bf418486988cbf198454e933887c7003c23f947717f6003c23f93e128ee12443d5865f067a085e1fe83e2824f049c7e281cb1e5d084634f956d0cc50696007847f27c251dc248810d00a215940b98567034a232c13a88cd0ed61adc10b943f122e1c640aa834b12720b2c9aa8787219208446f780c714a629645064939867a33c487549178e62166a10bc217067a0f6c32f815508112336466800f08fe2feca3b48cd8ace003c23f93e128ee124410b833d0f56197e3b6879f19a9085e18390ea801f003c3c387ab0cbe1a2453c8216914f42a42e04693969e3752048c45f01211a0e3418693099d2256648822f1965102e205845d0881011627689b7008922162f9820490d32df42b9485194b627740e78cfe9087210c6e981d31ab1210e0e281c91aed20b62e38e308e4b437c540465f8cbe21a4007466790060a7232fc751001e1e1c2e185c10a6a50b415f83e08973484427c43bd8f0e241a10bc00f0f0e04fe2e0942d0b85031e392821680b704849a2400f827e1a3c912813f00b61eb430286030cbe))) (q (q (ReplayFast.packedGroup 6 0xa54651454194ee32a44788c1b17b20d241e38c7b0e621dac0b684e9093631ac54e85770a561cbc2a0871b025e2ed410e888911260a248728839074e0d940be838926ae59a451c8c450a1e1e1c7b4835d185e33aa2d1c7290b451b5614782312611112e35d81970326126c3b786d5221e0a3c4b989690b56112c52684bd09ed29de5ec84e9195a31ec537d2fb14b72444446871b18d523c61488a5b11e1256e4ad8cac91e313a44788291195a2f6463d8c8919521d5448591a912bf45b40be8c108fa340dc0d78fce8dcf1b9c36787d092533f4c7b047d18fa224a4194895e8fa331d43e88c8294bb56d475f47d18fa23102373cbb5175e2ea45d586e71745257e5cb8b890fa22e0a4adc3d517b125361ea8bc8863710ec489831b1221059e4a68c5917b2059c63d494d81ce2f144af8c48863306644a6895a849b578412682c521c60c6244cc12f053d1f7660a8c0d0dce30123becba7018e2f1a381c07528451b865e589c917551a963518329050a0aca33cc3c706921cbc33c457b8af6184c6cb93551ce506962fe81a48bb30a241f693908b2f07d40f9814f2ca1143639f89c887230d2428692fa852b0e4414a45798e7e1d0465143e585ba0f92284c3490a111586830905f0aa63eba286c90b235224443b185332c79031e1e380c68a1304bc30944e99586023e2cb82f3011d0c6e468889906350bce3d18774835319bc94041678a661764537925a811f323c2cb81a92cee511c0e0850902ce33e452e8d1119d2338453b8ccb1a421b0c91a848d0e8210ec45688ab0ab613a444088d1113215e4270850d228e42d42b086e104be567c35287dd011e0bcc066416782ce06a2284c59707fe4f8a0b3c5970d3e59dca23850902cd0c6e18d91468b471ddc48591a90306168c2d0867b0e061df20d4c59709261014adf91d727c6324c0d48cf718522fbc6738d1f06925bc4b7d41a98d3e06a43bb891311a22a0c6108bbd183e3074609822f0a5642d486b8c9122e618fc612841b06692a0e0d4869f0eee24445e68c6f0692317cb4d8c8c82cf31bc63e8167189929de53b8cf8874b0fb41d245978b2e2b0a537c8af2df9165e2cb8c9494b70f6c8a04887923e247498288868cb758041c3459798de323c2cb87ab0cb629bc5e68a830d82296c63e8533245e248448f882311ae22345c683d10d461adc360933722da2944141869700b21bac857924b055e18fc28180a9043a133c8aa841b1492338a541c17d0c3e31f2537c7ab2c22196a496c92d22d9165e32d87ab18be165c4a9c3f712c615340dec1bd12a5257e39490ac83ef06640fb895e91e30a44b46465b981e32545378c9518de1dd454187ab0e62196cb6e83dd0ed608acb4593fb189a5b543b48c5f179a323429583490e5e23c232dca8718be1eac3988a830ed60f745bd8bcd025e30ec5c687bd0162322c301956526ae196cba38e9a950f1eac35c822b15060a34b2a84130cb7323c61d8c4d191a196caed4a8398de2eb439f89c9179928560c18a150cea0d5a33cc7690cf106a639381a8950325a49c54a7f812616ca53dc733283d29de68885d9199529d60d781b91e8d0f361e68fe094df323c3608c7d18de27a460740c787da031c47f4a659bde1e1c1ec4a5b8d82296a52fc3db26a5296e63e8c6f0fa230ea197c267065d29465278c8e94870f6cbd24a418cb6323a392d0bb0e4928ee6cd81b71a9d28e62dd95dc94471c4c4a74a1fa4521e1c4faca1f13e90e96a4690bb0749287e0dd81b91d45085eafa821691e317f447896390e7a33ea4a7c715129e5a82508c2f105ea405a506ca4120d1281e3b786850d161254b0949dd93ba14720d9c03925c606ca502c65b18a6141462047e18022106c3f04a0399363264aba8ca4934731d44d18ca693ef00e401b8e9a93db310c643927518f12786634857718f125864d4850b12c127765ce96cb2789275e04080790a4926deaf9819504fb09f43b049a998ca15dc63a49a398822f4c9328c82930f31e460583c91791260e3b58d731ada08ac98a912a92ff1c1c3b0497b88f24b1a4b0cc470aee31224acc0951a2e093401941df8e2e077a49cc04b008e3c2a48bc5630f55233646681c72e0923367f281d11e01222e4458b911f3e07547cb48a78ea605c4a8b488b838e070c7dd44cd899a31ec2e68c58845b0a3c5b58a01045a086a21acb431dc10c865a08e92810710dc21a80831b01000e39483490ef9000619080010f721f740019376830f03fc0c348699ada37923f9d0470be2410a392c3ed24391c3e21282388ce319c483c43cb87962e041e88bbe8deb125424d851c8d7b25fc28e46b5956e2f041e78c028d071d3c38c46718be241da331d0b3153d197e23c8473083119466458c5f084630ea2dbc5b717a622bc491975e8c3f1b041ab4585a6d6316c2c28c768c172f0c50c8bd28ba70f1c5e245b7979649d45e145ad99a64fa22b1c20d0f59155e44585f68a27302c2bb8c088a13324c56184f187aa2f32268c513159a2e541e88bd6897312e42f885f3211913362e985cf1891132e1478032897342442fa9094893b4eb43b043d799262e341eb8ac2892f41ac2f8906e8927324c60783c91799103e0839734818b17cc83c409ba8fe0314ad2809b09f9100e34184d52c890feeb6281550da6313a1facc150306320a1f1d041204e0bb483a437984d2) (ReplayFast.packedGroup 6 0x26c09f83e11b6e329c27485cd00e22784836413facee321cba4813f11550fce27492fb1222223438d8c6507e60f841e5805909d24bec48988d707aa1734361850b0c420844192863f07aa41bc6ad851d13ae130c3cb43f3879613a497d890b23525d24488888d0e36026cb3b8c5c8797016462b805909d24bec488888d0e36311a04dc09b1792026c5eb809b00b213a45e28bd30c1e2f1a1d2d3070e350d9e2828877238d0d961b285f70c56160c68242cd87da0b34b9042ebaf3e1baa079d75f12461efc49088d7110221ec36685cf0d9250543db82eb248a46d485891c708d2013413480f30b024a2a18fc5570e35059e38d930321d9026e02c84e902ce026c266831f06ce0e9448f891d111a1eec38d92fb18d10e968e5916b18a10d9e266831f0af232b460d8ca30ec60d24322409b82ce36dc04d805909d20d9c6248c7b18f21b349e18c750c7e142c6a1436780b213a41d2836718ae45ac48f813f911a04fa1d2c4e914de32b20b3c09b052e0164b46816686cf1ca497d843d1216554c629416782ce0e941b38c572ece321a1b3c72925f642b448595531895059e0b38c88863f31ec63c8c7324d24bea0b3c95b02ce32b204dc05909d2026c1b38c7b1752302c1f6831e86cf13341e5836725f50f2e6568bb30a1a30621b3c91112162234851871b06ce31aa04dc05909d20d2c1fb88e902fa066404d83a5989231ec63c8c6d129a039a04dc09b182222bc48a892325f6315c8b58cac86cf1cfc8b587950d9e2e9204dcc890136321a02cd5bf00b10c7e63c8c0b0ffa2ea2174cc770e46161444c8c5a856b0d6448f4295911a1c6a111cc2313922ee2070c52b06b1016602c87ac8137173c39f92fb0e52242ca2690a32f162eaa02cc09b01c20164248854109d231d46368bc90b92088c5c483d1056a1eac35b897d181627fc14a8c72856b026c5e4854100b231d40708c6d09d217241118b8907a20cf45d483290f560ad489f8c0a856b088c5c48bc907a21cc43b58bc918b604bc4b193572da1088e5e484910d76088c54e897d18f2302c4c3869f0b45088e5e481c11752088c63c96110c16302a111cba90d761b045e4894d0d3e14bc89e8c0b13321dc4148910e8137088c274854101c201643d586b709220ad44be82e919062f4c60a83cb01350ba62e786c12ebe0ba45e589e917750ba648f888d123a2dfc38d8c0906ce317215ac5cf0e7e0ad46418bd30a664b04444871b18c90ad6baf892110460ad45bc8bcb173e187c0d681af0d490ade2bb8bc6856b5d7c48f888d1242235c41186b70e621c6c5c383d1055b2e9c5c381fd00ee1934b038c60844713a42a080e100b21eac2488a9d0b9e1cfcb0886750dd22f2c5e9873f0b9e14cc960888909222a7436089e917761c6c33a413f8e3631a2070c059027e038402c84910a821eac8fa8a390cba2a744e283c302fa112c6058ba9132a0e92070c05901c204fe3d591f5147206641ee40e189d215042e7873f00b212443d591f51472197454e83c302fa19d43748bbb21b62e7a058cdb717760f3c5eb409b8692285202cc54109d2026c02c8c6d186e31d42e486a10d8202c43cc91b923961bec37c8c732e0e0a544568ba911ae2604174970c816324843a6891c80b30ad4398809b0a8213a42db8059027e2dfc0588c1519062e4c15b8c40816316dc5bf873f0d825d7c05887dd13d2248414386e11872208cb1290b701c2143c20083252cf20c7c255413f8e7e0a840588c1519060fd429988f30cf23192058c5cf0e7e1b04baf87dd1242248c06389e911ae1efc4e389cb18725054b86850f04d217dc2be858104024a2a02cc54109d20ad404d85b70e62584402c8c83172631041e892750d5e02c424588ad10f6208c258841b027e2ebc8a983f3064a434415682232d7a326209fc3d10eca1b3c14295cb216e04fc64c405989d21b04baf8921123a208c46b918316ea1a8c1e8862500b25c3431f8c39254e19ec157924b043a455461e4625864a454c373460b878e44fa15bc34913090ad604d84e90a820ad46368c79186e31d42e490ab24da46e215ac09b09d215042e785b713465d7c48e91830f761d544f6409b8a8213a415b87ab0e62254c1ee809b186e31d45e4850f171202c460582870d46316c5bf8349025e1cbc3de87c1056a26bc6388ba9043a0a54bb191e90c49026e1ee85cf0c161b74b30809b135a1e5e09e89f4856f126c2a084e90f561cc454e865d0c16302c5e48c3718ea2ea462d83c70d820fb414482b7025e1cbc3cb86fb1062222447183650a8e273ca0a460b8e7e173c33a860b0dd3173c39f812f0e361cbc4448a1d214630544c78bae8ceb1df4604465d85220664a1583db0e2e0efa2a0c4e918f619d464485c50a6615045cb8bd907a205b46548a0b188a12443d586b718d61c6c4478889104646a4b998c11183606b442d86a5176910b6399865d085915462a885591f6519d65ec84e918f6150433a8c6b0e362224872888f10462e5c1e88ca912a60f7460d91f506920a1ca098c45074e0fa4b20817d2bd62ed233acb9717b232b452d90c28c8b17f443f8c6a8a8323c453b8c1b17b20d241e38c7b0ed605b42748ca90a82322429985c5030619141b38c1107d2239445688b110f647741d3910b0cde19d433d8bb501c24fec98b8c45064a143c25486e9083618fc2128c9d0c82)) (q (ReplayFast.packedGroup 6 0x25c0d38539276a06342b941df833201643d58787029227d4012c6350049018602c83b507961e1c0a4877f0f061dac0aa883b07b2131c2618499057607bc06e947f00c225e4019828f09e6466c91e875d0b1e077c5b54223844626ec5e9422394a226ec9248c9f0b921cf411143fb9fae06ac7b243b580b20ed43c3829b07c10ed602c814907b205541da81f087eb2f341f9c3c7181d0f3e1e38c150a16301a1e6c15526d2453a1e5c1990f550ed60aa84012d9d0d066e88340857b412c7d89031057a3c6a05bc89f13ee0d0452e846d04d629c43e487d30fea02dc0a38ea6874b06bc79e42f185e23c121a0c3411ecd0636302818c86d3278c09e9355293a4d5a0b3c22b02cd0d9e397812f1492599c1b4418d80aa01d43b5845300fa063404b9559045625e20c6c07508a611cc8918403031a1f8215ec2bd203d0d960d781b91e810d060db8ec4863f29d41e640458db250fc862849b03ce07a427e9381008a1e8c4e992de808b4324a1f90c503d21b6424d84fd03ce4e04280819703265d6c17385350eda1ebcbbe8751098212f402289b485d7228c64842e9a1e24d542b642b5940a290214acfd103563d6a0a4c13d02764d540a440bf817e2f720ccc0592b7e10140aa8c012da610149f195bf02aa01f403d924307f61d74898416785221ae46b68d730d31032683685551f6d031e8098f0c817f2aac5ef409b821202fc9fb4059811e026c063829518ee1e8c0638c7500b23124285816718da171c04d829518ee1cc4361848d17921dac63d8c5b025e5adc29188ad115e1cf4440898d18e6139427083e90c0a032421c935703e64aec0cc8f82852b023c3a18059018e31240b38c6d091a2f242e382e88333562450f4167818e026c274816718ee1e8c0638c5b09d201646248c750136059c63b8731099a31ec0cc96dd12a60f0c28586c3137e2f244e18c0b07ba0d241668ba92d1631cc8e58921123e248c46888330f7e0d920ccc4e9018e31d402c8bc918b604bc624850b02ce026c28e82950f0e031c5e48c5b025e026c63b87310ed60ad41e383d118162e240cc829106a606bc7a042b59c6a4d5c7b342959f0e2c2c09d813d1fce009c03c80c10769059e3a180c7013601645e48c49138a31d428585930b0a316c0b38a2120c631ec1e389651815059e4eb851d027a16ec252413f827e32bc2878cbe827f142c65b40c789d204fc04d80c7052a059c5e59749235222dc3d18bd517a60ab62e682b4852b031c04d87a302ce13a409f85cd26d60a541569749137a46a463288b7056b142c8a442ad8b9a320c62e850b063d0a5663389bd1909059e06384e9027e026c02c87a30b9a164c9b581670a3a28148474167a6d617342dd9094818f031c5ec813f09d22f1c5e980f38a16286a063c13f09d2026c14a80c70b26161407985cd0e36222485182ad0e7e1e44b548167182e0fb421c843b1762427465042ad825e1dac0b68c1b19561da41a483c70c2615ec71b8d930f124d5a079c5850b9a31ac6338c090e7e1e44391877d1242247c46888c50e9218fc9e18c632df23192063c29509d204fc06380f30aee1c6c4de88892aa63222079cc6b18ba302436689e8818f13a409f85cd018e1c6c44490a322d60c7c2858ca8818f031c274813f18d631948b589230f7e5b6a063c09b0e620a54274813f0b9a01642bb851318d61cfc366877d018e03ccb6e83dd135225848b5968b1242318c44088d111ae10eca0e914709ce19b411f80c908020baa079cc3501e6319214ac4e9027e173404d82ad0e8615fc2c982951cfa39e415a9749137a22bca258c6a856b15fc39d8c8918ba45ac29582b4852b5b642bf9611079645ac3e5891f052a30d2156c4e9027e0ab4ba488ab115e2234491871b22d631aa156c13f09d20ab4655836718cd0ab6274813f01360164156834119123174397812f143a320a1a0c1992db20d021b3c3a522d50d062e68a0506820d9a1e5cc6b188a2e5c38d92ab238d0d9e2e6831f186a0d9c5c3434194be0fa418f8c6b13f63192156c7310aee31ac62e81990d9a15dc4d489612ebe248443d882311ae0d0461a86b7092a16ecb6e9351078646dcb6f82ac868312248e386a12e1a12bc5c3832501521ae41ed9786856f3e2c0db8ed2853f2c2c09d853d21a504fe27480590796312c2e28767056e31542bf8bc50e461cec09f809b0ed6311c2c983410e3604bc6038889053e0ffc8d48677182221fc0be83470776258c99d878126ae12921e5c4e900b20adc09f809b2cee301c1a0cbc50692174c3b48c550afe1dac6238593025e15ec2848d931c6e1e242fc9356856f04fc3d1809a827f0164274813f178908060cc892c827f3164623872f025e2874629409b827e2f2409f809b17ad07fe2858744813713a40ff85cd027e08045e887410876026c5e582b70ab5026e09f809b00b213a4b3b83e117760f3c8308d6711b2116422b909b20da197c108c5f520cd0806b5a809a83ff01645e2813f8f5e04fc63c805909d2270c4df8c490e860d046368c750b8e0f5439486c30d3e142cbae886d0422350c2378269040207fc9984341827e31e41ea872900b213a404d8c492cee30041f08c0b175231d41a486d105121a7c28580031fb608440be83e9064a0ca4bbb87a1171214f4ac28d6d0276316c1368d09025e0d0218fc577063d04fe1f984e90796) (q (ReplayFast.packedGroup 6 0x162c9cb885116b10c46a3e813682bf005400886050c0e39d46e78ded1c4636cc2338263277a045c0e187f502be4e9c2a7952b1cc509c626184b28223278c05ac0110e260cac05a949f1cea145c2b68d991d0636cc2a185f10aa6336205ac0b514da0cac3c3868914f21eaa05bc6910d02146442b89d904f2066c1f240b586561d0c38986050c0e0c6428b8e7b0ada187404781112a56116426b810f1b7a345ca8784a30f5650fc18880b5016d044638985170ada39ec00886890d1e180c27b858b272e33d45158cd9197a1074138838d022235bc6ba8d6b1aaa28b46b8432b8e261c5438396a11b0613745fe4319823208ac03143019aae06ac6a942f19bae381a0cdc68f0c12181c0ce819a85d324fc1f342e78272277a05bc2d7002a004420d8a57007a5824734936d016d0b5e02580491b450b1603780690a4d0af60908834856f34646484139804201ac09c42b58c4e28c2036c06f00da1992069c0d31b9d0a560ae81691b4909f60c0817f1819091e59b9791165108f62a187de845b34b459a421b8cb60e020c1c183165908262398208842f16ec14f42158e1651bcb9d421189861472104c4c3292107ae1608a47223d06be0f581af03723cea0f5cf5703563f2a0f4c6050ede126c9a341e7801e01c20ccd11308a5031e51f91570479016602c80c680c3018414a418da9e64e8a0bdd0f126aa4e020b7c75d060104ee3b5822b023f042404d961281b30854b5840bf8c6646ca056c13d027601e4a98409f82d2342a040c10b133d01860dc83a480b30bb41784035a03a40bc1778f18805f4dfc2f88210804b1dc4b64400980120164012922509421a3caea85350ede06643d587ad2eb61cc44bc4025806a00940cc8059005e4d5453283d900861e9201ac0350012065c01280590a6a1dbc1e589d30efe2c2cbad894f0102079c2b9897908921474030408180120f2c02c83f3005e1d7458589d3006a00940aa8217226e07d4224805700c30ad41a04035801201640cc87870f4a010c86c402580120664012950f0b761eaa012c00900b20094bad802f0ea225d402c8009004a5d6c017804306320b9c3a895ff0b1e4f7c3ac875d0a6a0ba40cc81c129920fa40f383770ae610e41e589d30f065cbc9d19523066a01ec08493b30432561431c803500c20d745e88bd917a612b447b406187ea0f3c05f4035856a0af2012c059001206643d289d329ae0b9c01794f327460092017c00921b20162012ca0721510026030819900b20024012802f006a2a2c9aa810b21e215c412381ee806b07ac878864b020e091c2b8402f804a01840cc80591aba07ac0048061004a37bc0858d5d03320164017804f048e51fc04a950f05860b5c16884b502de1eac115809f0ad655f438b894727e2086a017c02523760162012c00900c206643d587ad0ed61cc4012891708061a0435b8d69135a4a12012cb0b00b206643d680430f561e143b5800900c203641ee83890456025cabd818d005e0094914402f89da15c2004c061033200bc0048d5d0f561eb43b58080801300bc004806103321eac3d6891708061dac39886810d7235a43309284805f00240cc80590f561dac3c087ad008600bc01a836914c900d60cc87ad0f561e043b58369001206643d587810f5a0164021802f0e8601842a78c7f006a1d6c535846d02aa05ec0f483af09722e841ee82c506e234cc66282b7023e02b412f955082f70164004803504f605540cc87ab0f024bf40fa832b2bdd00d602c819900121eb402187ab0f0a1dac0bd81e7075e15b440b83890e2e1c4cabd83b5006905ee0cc87ad00b2010c1e6402f8596230c13e965c80130184004802f1ad22c2c545402f87e600bc0cc816f0f5602063988368805f066402c81eb001201841f98743124a31fc017875b14d61b8c0bd402f897201642a78c7f056e11ac2c38bf1038247f2004c19900c200241ff8d5d0f5604ec09e802f005a009c040807f00f2030487c94752f4a08e41b340098332016400481eb80861eb2004c19902de1eac3d6873106d206643d683ff00c200243ad89f902f712e46474009833201841ff87ab0f5a1d0c3988761097224a42c396051972040402c81c10412013ca3f8103012a0a849a8800903d615b44a5857102f61c5c23b822c8013581449482671426325460783ed001108261338587020201642a781c118be27345e68209025e11ac7c543ff80c206641ff84038f56245c35c86b72bc90ffe02c809703321eac14d83888413082440291fd1e561f1a1f9c1990f590e263c0832b07b90d9e9e0935a86cb041c123422386ca362a10cd585167906360aa805881b30a6c02c406180c216fa05bd5512d3e119c8414075807200f47bd406183321eb403080590f561dac3bf818d00ea025c05b93b5043102de344822b01b2556203ac18d00b205549eb866900b206643d687ab0f0e0524030876b0f061dfc0c689f50536205c03a81550922128c2a781c104460a841158869276a59140d38019010e027497e821d04ea23d41a18cc501da146ca2d834108364ea46ec8367016e0e245e68bd90b922f2a1c4c5f307e50d9e02c814903321eac1a0829b07fe2f341a083ff0ed60dac294838907e60d9c62f43ff8be627d2111c33d044613221dac5710c5e5a420efc659066906360cc87ab0efe1e0c3b587ad00c201640aa829b03be) (ReplayFast.packedGroup 6 0x53b4548400ba3ee025400580110836180c304809f04760a8410e80230e0e1d6441280470d020834000807f002200f4301893b158a2af42108e11015a52b204fc001008e008c548409580164d540118609008e1a4434080d3013e130c16f860304763374008841b0e0e002c3ac8825002a00040088603012a2a9c2108aa2813f034c3f0801500160004008841b0d121a3c38686030c121c1c011875914ae209404f823b03d64d5404a8ac90022106c005875914ae011c00a8743007a02dca70804b241102b630186051b99027e008841b00461c1c0058759104a295c3408047002a034c34882db013e337404a409f815a1f8204ac0010e86004401e89d5126236ac713405d854a0aa469b40478016004420d868f0d0202d402e804702ee027c3f3945b0129027e005805d209202d4000830d0eb22fdc00886031cda37b47438d4d0c1a129c56a404780ba02d400580430022106c3478681008e1f9ca2d82cb27b60d12023c0b50c0a181c00580432ed2017402380010eba1d645fb82fb185e4f6c06e9049061a027a06ec22b0689027e00883e7054239b404f8d4d196200546bd405d816a1814303800b00865da43a18011007a398c7088015009a11743ae805d1c4502de70f8e070dc6389a03fc16300fd02d60058043000242fc0388ac880ff05a46c240238eba002e011800b016a0c444bf4023816a008c140897e8047008c00580b5132e25fc008841b0c061a04302807f2946215c240807b04ae16b42ce84a30a2e00549b082211cc639d411e8d9880ff1e1c2e185c11cf6130c05b4023816a25fc0008023290233745524023801602d40008023078625fc31f80010022106c340860500fe140c42b848100f61674afe8aff16022a9411586bf1a862c1203fc0010022106c43882f080471e1c4a280dd0b81002e00080b512fe002c088885704e609e4096801108361a0403d84810b3a01fc01180b512fe044442b8279001600043a180111cea388c6f68d990a8604d2096c2a11c46373c0af8ded1c0243c41038d988223002c000801108360b5a005c00b022202d44bf885704e643c49c94047808e04b452a4111816a0444952800a8223059418094df0d221c541df800114ce02d40b2897f0d221a04a4082da821f045c0e18140801702d44cb897f0002004420d86910c061a0430281652902337400588570a3209c412b85ad05b6128c54a8aa7154624c48cf8421041656ba005c0b512fe520466e801108361a3c3018681021e002c14a410f816a25fc58a80b512fe0c94a408cdd0c7e265c00082a1045604440878011007a0054a6993650336045409887e90fca203c0b68263160505b698987c28223180c3028beb17da2f945f78bf30e56509a005c10f016a25fca408cdd0d221a0400a82db0222002c4d2816c8017005405a80010016534c9b284a3022a44749a181c505d1059638a87070e261e1cb5085c08017044408780010e860044a6993650336002c2a18e21270a4fcc0b242d790e2528c178419b9bd617d46f440b593c602d416b40d380020caa05ac0010eb602d4115878705ce034a074c0110c0635046ef89ef1c89034e301819b158a2af4550888326b902d607483192b121c1c05a80d3136e346c6d440d3863203a405a95890d221a0416f875b05ce000406984d11c7217c472040d38c062b9457e83d71106391205ac5c101a6562405a40e981d20b5e3ad800105ad03a618c80010d221c5438380e904561e1c1df875b136e066c17382e28657004430194c4863339ec180c00115850bc600886032dce2b92174cd6f0bea35c2173c60904690b8e348868105b6299a16bce751d0e217c6cc4295899e530a140c001167d066e71c8e4510be36220b6c8530002004401e920a82230bc46eb82611bb5011e02680471ad5043e008846508ce39a2069c7150e0e1c4cb5086890d220f8448387d7033502d61c982e8802f0fc453e4001802e034c08780b5021e034c000801706325174588410f802e034c0bb800108fe010c2ca40d38002034c5368d832b1238f40dc8d9881a7005c000847f0086034c542949f02162ff492e800905c5034e3c385c1002e010c38380d32e5a288a069c0d3147634c43028607002e010cbb486890d1e378c0b689e50a02013c06ec19b07c1034e18c8000816b51742c6400180024d5400b40958596008a000c0090022106c04a8a57002e1d0c01e87130d221a0430286070002010c298858f0b2229b46c18517002a15cc229810f1a2e040ca3f8b6b066e095c88a950305ae09dc14a91291c2d000600b86891b5e0004536949f1a6228ec4f2816d077a1e82000c0171b5e18143039769012a4e5c3ae80b50a2e00040b693db0e2a18143048d90800352bc14a80150022106c52b89e51cde38947328e891aea36d426d826b0396000205ac0171b5e4e5c30286072ed21c4c38a87072d420c041c680b5137201c41408cc8816b53446cd40958eb2005e05a8017012a0cec088897f01a60e2c42b40d38022106c34787130d0239ec267810f119e15ac04795e30b162d6465e8cb5071a27c40e78d74812b005c38980d30b1a1e1c0494017816a0b9c05a811112fe005c42b827104f243c40af40178e2639ec04a808f0ad615b4467801701ba043a04ac7130656005caf180950ad6043c467432b9cf61a2434787130c0a181c2b6952b09ee))))) (q (q (q (ReplayFast.packedGroup 6 0x49cac484348043007c02a805100d615c416280210bd2174453140219456175c51e401f80aa014403585710382008400f804f10a2067c121806900de149449e805500a201ac2b881fb1456283c0358055009e014479683bd0aaa1aa4792412780a2013c09342438952090a035c4b100d601bcbad85948487070412144b18382008400f804f00a2068442842438486285c2f38a3c886b24f40278051064206dc21a408f811e2cba256c009127912ae3608c3e82b7056c2fb44a987f20d2c90244a5851a0b6c170830900fd127e35588fd280d12763619712890f171c92d447d8a6a1dbc4cd44758d660cd222cc9eb03e102ae55c8acb157e02ac56044578efe16ec29f816e889740dc2f89032851f1aec1478182858b013c02a82bb2e560b12221d32500e21d8221ec05502ca11621e7c72f2d3102c60588acd01620f3c210443ba6be05ba210c0b115411076426892126f9101e2e488ad12421e4c2cf41db83ba076c7d64403909a212c46888c50c510ffe5978de114a60f1c5998b3b13fe2cb21f9c09d1dd50fc6456892112350fb660788a91929072642890f1039106ee7ef81b903763d1475890f1040e21421f2c01106010a668d38668849f4764129909d0dae093c14c844d12da25ac0a9932c872f0e5c38782348417082c1c34147a9e6010c6174015802a05740e085f508d6023c2a78147241e03e21efc15d26f50f5e0048a9e87a7120450043cf87922aba1e5d3a90062564a1dec69d1de90eb61d6855e86bf414c1af8f8c876b0024550431d880e0ebc78e411f86de15b204dc31d25d227d203fc11f013601fa08ec11d25110e964cd87330c4651bc1ef9686873b128c20d95230952121c280886509ed0e362bb81868717175c1f783c9073a0e84485891d2179061e45787bf113630442fb81870ab90e26285882c86ef1cfc91785db0a66481a1b5c21d09d50d9e6a481372451074e14984ca8393072477081c51e8907260e981c91db1037644581d501b9006e0c2872706920f243bb801b121619ecb77435da1e221421a6c09d2af90cee4288a7c819315842a880c8866f58b40b2408185362ac2000c0010101031e00080c6804b0004012409b8002026a08fc001023d0cae00089dc86330004453431780021a0a188c00128b10c06000854c85fb000464042fb80020bf215fc001057d0bc6000961285d70004b6642d580020b52174c0012c890b9e000834c85c700044da42d7800228a2167c00108f90b3600083d2856f000442d42b58002177a155c0012cd90aa600084e2854b00049d64295800257fa140c0012a6d09f6000918e84f700049ab4279800246c2139c001220d09c600096ca84c30004ab842558002257211ec00127f508ee00095d0845f00049e6422b80024ed2112c00125090886000836a84170004a3341238002048a103c00127f907ae00093f0836700049e941af80024fda0cdc00122550476000811c832b0004892418380021a620b7c0010e3105b60c0899c82d71e548e5873f15e505a6378940c82cb00ac018849f1231057e1f08131826226c20abc1212872055a0acc0012a2d050613e8183164504d67e181d3039e3bc206cc0d904a904c60ea89f4825b000424e411b80020f64111831f023e1b8c0d741118392073c7ca40e9a72a29ca06ec88b03922e447cb40d381a6075446640d3919a07240e98efa819f29f41f78aae816f0004a8940b5800247e2056c0012199027e18b8408812b00042d582be80ff0b3cb07406d953e018e1f68aae80bb1b5c8a240038792000a029c6cf0bb1011e36782cc8047013c4ac401582d61862008c53d0989002e2308442800b0fbc3ce4001800a01ac03780010b36008a002c015001600042c994f325ee153c008808508fe00043028603000a4bdc0238e87294a0ada008c011000a011c7438469007a05640bb817902e636647118db3022609ac3e64047800243a2011c225000201b402a805300a200143028e871c02398c51382b4800b0014005c0dd0002180c3028a03244e1dd2002c00500021c4c2c994eb08ea43c42b94005800a008c02380d314da02541158ffd00ba337400086030c0a2a9c5548aad152a002c32180b480bb08ac7fe80010c06181405b816f1cf60adca0082ea808f0004008841b0d121a3c389860525b214649478e7b0fc211dc648822f19ca22542b584f719ae336421d8cba80470014301860926c6008c06e80010022106c30281112b1e018ca3f8d832e2e011c66e8aa715522ab4498864300fd011e6c186910e2a0efc000827b2262299c0234023800a0b2ca1240058d22180c34080dd01a6008c16f8a6d002a027c4f980e900ba2e3c056805d002237c46ce8d5126ba09840028163019e10843ea40238046027c088c22b0129008e06e802301a63374348868105b60004031882f1c263a247228e711be2367415285f303722a62011c0010046027c11587ae8047034c06e80010d221a0416d947f002a008c6c189e71c8a36746ea869326ba5de2011c0970045037600094a881a71e1c04a407f9c8a389c6f88d9d1baa005403f8263036502de1158194816b37c41558d50815b00043018605171e33b43278b9a813f180c304823a812b00043d74047a9be004471c8d891b8635942a1811a804700043488d1b2996433a005c0111bbe18347224001a3ee008c00580470002) (ReplayFast.packedGroup 6 0x564c61781590c2a1fcc30e8135064209a49e8406d89460004036803e80df0f6c030c05d0e621eb202ec4a3000200fc3b596dd0f5a0da402e83e900c20a441a583bf015a46ac0be822b0a520eb40d097810176247404d91830b422b02030c05d0ed6128c000803f0f5a0da43a197a52dba1ae4150806d0012068c1d6840914ca0b9414684a50976130c2638207035e56a4522822300ea0c4c3e88d8d12721b8c18f83630eb601842c3832f24c211ac1af406d87d201ba02ec4a300025b74ae4803f0f5a1dac1b4805d00da01be4999781123a460c0378ac281a724cc0d18a591fc901b600481a3075a0fec0dc8f7280bb57243b584a300021eb41b496dd2f4a0174004818b03460eb453284bb040e2914466830c80bb572401f8063019e2a7cbd2805d0976291414696dd094600044998ac32b9200fc36086b90ed601b40ca965105ce05540b5891d230601be55d8abd2d6e2b02036d7a500ba131c26180bd051a1eb435c876b07260e543ad875d024e11d4242806d05b608546688397223e082c20a802d08ad01b6bd2805d09765724b6e86b90ed608bc2cb405d851a572425180010f5a5e9435c876b05be517c02e81951b3e10b436a956509ba01bc0a5819a80bb0a3435c82df007e1eb4b6e876b00ba053c0aa82a50e06467411781e480bb01743ad839507261ae410687312dba1dac251800106d20c9408d82b9027610b436a847509ba282425b842b03061b7c06995c90332062c004806c8333572436089b112662a7cbc08921123a209c8c1819905ee08fc1c38347098205b40be908883332ad455892351565034e3ad87312dba1dac251800106d20fa411083710a5218ec95782bb211205f40cc91ab075a026c069419987d2102400480d28277046c02e875d0eb60e4c39896dd0ed6128c0008369290e447cb9d8031005a05bc1c3853f252204ecad093c5033218e421984d483335684921413b8d721dac859830908020ba4532833a80bb1d6c1c9876b0e62128c00083690d720834b42805c82371d6c1c9876b0e62128c00083690d72083426395a924ee017608d819900ba04ea08dd6dd0d721dac8bb93c12b0a0b6417481b309864dc408d8933153e018c6d081ef081104eeb6e86b9033202ec09d914506160c2418290b3070e0d3c0d381ed14c20c320ccd6dd0d721dac170801905220a3449782e92b4206645328433082208840f6824a83371b7c18483050709017635c805d027506669e291450b4d05b639284e682cf36541ae8d4a81c714ac2fe874111dd035624a955b0a6a066405b856e8003000401fcacf001232548f78ace80030004248876b047a00fc148871d0f5a0d2c1ed8291077e05f4b6183e922821ae43b587312dba08ac0d080bb02ce0b8499c95a104ea0154a2d841b01aa140459740d5860214a41f480d301aa317c07197812326178c68640e3923e24744469183149205b45f440d58a520fa44c989c118ba247c4468a491795034e5618993158100fe000876b047a1eb439883ff0812062c10b8a9f158629f4ab785d705e20f0cb6e803f03461d6c06a80d301c6041428d8da0807f1dac11e84090e62065424886b92f4a5b740d180d506860a4c34681d3033612f4215840d0d2a13ec03d8261007d066eb63819b01a50a4e248876b047a1ae438e82928687081c069429385c20b7c13a896f1b3e0d0c1bf945b0856130206ac76b047a1ae405d908905260354170898304ea5d3210bc7310ed614142dd82172ab63b3405d84c102de14f40cf8a128a0b1cc43b581a30a0a0da41fd8a53078e3782282c7310ed61e1c1b481a314250ffe00080090ed608f454f80630f5a1cc45578aa107fe2b042dd90c92dba2af455f83c30e010ffe1a48ac30eca172455e872f0a5a0c1c1cfc1a50e7e2b1c14c8abe861b0ffc53e42f1923a212455788ff15410b0e2df8a4280032ae43d687310d721dac28685bf122e290c004827b034637bc186950f05860b4428986dd2d06578400082f104a6141403e883b073d144e204818b1425143661a8ab90f5a1cc461d8c450ed6126c54e800904f62f0c097872f143a30dc86490c5016a1e1c11588350812062c4d84509ae2a5e92282c0851539114e2298477025914065968589165113f62fd842310fa19f2091c401024607c21c0c8d710f61a8425786eb01520c9498c418b8316486c59d40c5818a41d21afc35f20d90c56245850f14950b9e200838503da0e04388831505cd13de0aa965e89e7585c48944ed862e11dc3a786330ad249520cdc68d0d0e041c0cd44eb803e2a7a273c6cf2f11139614883db2b8501be03781b2849f1adc17e8a38803f007c12743e5803e0f92100c01f0401074e00f81d2866f007c19b4165803e0592271c01f1501137600f8be285cf007c17344d1803e22ca267c01f1195133600f89768997007c4b944c5803e25c2260c01f12d512ce00f87fa8963007c4b444ad803e259a254c01f1281004600f801081af007c06b4255803e095221ac01f10b10ef600f91c2858b007c4a442bb803e251a121c01f128504e600f8936824f007c49a4085803e24aa037c01f124d01ae00f891880d3007c88d4033803e00ca02ac01f010901465ff903c809f2ffc820402180122ce40048021272a2c64a1f869f07d2586c4c48b2280430024593401f895a255c010801f0576013c02888510272)) (q (ReplayFast.packedGroup 6 0x200440a804b21e2361c01c817301b617fca868dc1035604543d9808b1a7e049c0e08e3f025a0514719412d81fe2212093cd2b040d046e30085fd012e37d4122881d10e617fc2a78567023638fc7178e432a3a11142418e3309ae137c2d28d62812f0df471490f106ea38546c38173012e04f409a8e2b08f604b471f81d516b62004402886b107e09046ee811b024d04b60b98147025a166209ac173027a025c1ba8e1506fa38a48788d87007238ec09d81471a7a04d43a1804d28da38ba0a3c1c1038e4cac6e04135827a036c09a91c108d2390a09ec0ff01fa38cc704826f099d04ee8788d870072036c2b38e3f1c5e0754026845d238203fc07b8e331a7e026623f93de812f43c41be837b1b0e00240d581b71b8238ec69f8121290a0af404b93f90aca0ee4a3195c9013200cc34b84c7083104d62418a010b3203b4096c7431a79049ea198e42824734ac12e826b04c637d47218ddd06f610ea08dc5ff0bfa153c2b38e2f08c6110206dc16302ba361c8788da681af4d546c340b7848a37d2051cc6f008717a464a403f8eea1e8c01f943f07d220846498043181e1ff45e6404381ae323ca1f90c9218a1b2c36c87a30a6a1db4561943b076e0ebc23e831702f6170ca6081af1bb100fe06a882101ae00fc561804302f60fe429a82e5250e317c59787a127c61a34adb8d7d0e661d3c6478c4d179a5304065812f1dc5010e06a882105ca035c01f92870a6a2cbc051856d0086124c77540a381ae035401f80a5066e20841728535165e2b0c8788121057a067c25680a30b8602dc06d815e816f14d43b680b727c604c402184532871036e561873302f6241c9c48a51067a132206bc2f31926323c34f882101aa2cbc5618c5f1052303cb0d8c8f01aa2cbc34f8ac318be31f462684f10bc103560048ac2814302842dc40cf82c22b2205cc913124205a48dc4007800e128c2e18007159a001c55d85070946147455e876309121b0c3509169254639ac489887b11ae23743db84af0dca1bac151841b0c7e1ebc5628425152d001e55d8507000e02e40678ac51586122436186a1149622f455e9791106e17dc2ea8a7d01a75ad45634007800e1eb2067c8c1157902e60038aca80a7437c55e400795861cc455d84890d86141c0038ac50f462b3c05c8a4b01b6248455791cb09ce2b1cab28a9e800f1e8c0038731157612243618507159e02e406a8aaf019e0a1c144828b00a6035c1cd89fc819f1d9435084fd1579014e56784890d422abc0298a9f05060a1c14580d7124210748b591cb07d2033c55f80d3158d035e24486a110f6235c25794150ca6127206ac7650bf6122436186a101b621ec46b938d01aa12bc24e83db05462a5a06ac0d501ae2a5a06dc921080e45ac56080b5157d035e24486c31102235c1c0913b153d035606a82850cc5001e55d86b90d622a5c56285fb0f462b3c05c80d5050e0a145578a9f000e1e2c85940079586128c28e86b1158a19fc55d8507157a1a9c318863f0c82001c31b8ac681ab1d9424486c30d42206446d892111ca45acbc091cb2de62afc1f484eb158d034e36b8253213a13dc191844d01b61302062c6b70ed6124435183c30f0e26cc05482b30d4a0a0c54f86dd030502f636c827c81771d9c10f409f8a5a292204dc731058501d655e800918be07ec594406f8d82122c18a840680db002455e406389220ada030c5c90bc62cba02ed0c521921dfc3c182ea807f14d43d18a7e801f01843c384a3000200fc03696c300de026c04f876b001e1eb402e8155079a116416681f080bb01bc561800f0972140c3c084a3007e000403696c300ba018c54f809b013e24cc36086b90ed6104c0b58ac712421cf446888d70c5a01d419286bd0cd612ac320866d15ba507457840758972275c3d68225038224cc3f980bb017a165c16893dd096a12fc51781eb06f2116c03a80fd1a8e3e3a05dd3cb051a0b7405d81f301ae048c2f2842d090211e48ce8cd08177205c11582e90e0608e422c87e30c3604b2007c06f094600fc000806d2d8601740318a9f0136027c499800f0b26003c0e08ac32d861dac3a187310eb21d740ca8459029602ec06282cb05fe1372062ca691bfa2dc205dc14b028901762518001007e01b4b61806f1586026c04f81c112661eb43a1873100ba1e1c06286712796275c267875d207637f4826409f819e034a04dcac32d861ae43b585bb092a142451c85b12baa14f40e987eb0136033c41a8671028e20aa04dd5d5013e065c25884c1049901be2518001007e002403696c300de068c2dd84950b625bdc14f853d13ca20d450f406f894600040048a39075a01bc6a587870efe0172037c4a30002002403690f101ba2cbc3d6873100ba04f49aa8787017501b62518001007e01bc03680090136068c1d680d500ba1dfc6af40d580120eb40d190bf0012352c0b39355027a2cbc05dc9d70971026e00484090d721dac2dd84950f5a5a2c13985630b6a1cc411588352d5e20ac4eb814701aa27941b3406d80de128c00086b90ed601b42dd85630136102404fc4952bba5754265819303a60a3c36f95d705a208c426990ef1055026e35c84a3000200fc0368495158601bc3b5828d04e6100453e82fb013e0c4c2eb89390b760a7c24a85b5014a128c35c82a10ed61eb42d896f70e6214f441a96af09a620ac37782dd13ae) (q (ReplayFast.packedGroup 6 0x4340d687b30f6238243ed87c30f9e02cc193884080bf00340118e370246361c2ff85fb08ce109c251804b003a369c09b8dc1022e17f426b800b1c5e015c6b18e3f0aa64dba026ce1501e23772011c023009700740188da68047012c719847f004638540bc974a804738ec2ff85fb001a013469f80230946109c22e8e2f009638cc9aa8d87003a369c089829d1006107c1b28d62804703dc0258e33003a369c9aa8d87022600f4011845d1c5e015c6b1841f0ccd013602580991c65008e011801d1b4e012406d833317ee3822025c03d003a369c02480db0bfa17ec0258e1501fe01343a187591c8609ac586404d801a17fc2fd8465084e128c2538d3f009a06346e0404da6aa361c2c981ab003a369c07f854f23f617cc71f404b82f2012c72184830ebe166a025c0ff0bfe17ec0068465084e129c69f93551b0e00f400e8da70092036c2fe804b0e862c3413482651c1256a46ee404b894600746d381130092036c30085ff2a1e358c0e594f301824e8c0438dc10f6606ac40187db0a9100c60e78e3e801b00f400e8da710ce218440d87d9001a116c032846708ca11a422e8e371c66390c717804b1c1201346c3805f020e042c6b18d3f03962104a8d82e505de135c6fa9595006202fa026c7ef003a369c02486010bfe044c02687b10382072c04384511ac5017e30085fd02ee280405b404b801a117471784691c861194719845b10c21f6400e8e3b28f24f7c1b284d71a7e358c775951a801b012c6c3800d26aa38da025c03d10ba012c43087ef009b00745fc8da6809700746d3804901b6070c0e581cd1b82358c71482371c1203f4033826704b638541b88df4801b21743f6801d1b4e34ac0068d870226150c09993e7004634fc0048e33040e17d46b181cb165d00362fe801d1b4e218443580971c5e00f442e804b1b821fbc3ec8867116a204402480db009a01e40ba8e15010a390c02f806704c609741338ddd1bea38241078633017e23d417283031c52358c0e688c9001a033204bc5550815017e30085fb00be03f407b8e091a7e55643d382a1044e3772026c861009604dc6e0404b8fde00746d380db021d008e0db81ab1a7e3704ac48e3a803b036c04b8e37004637d4080817106e638a40268e2b21e2361c00e825704be096c7218e09077a10d408281091c66358c69f85f5036e074417a8990803b43c46c38039009a38ac08080231bea012c04b8e3701b618042fe8245103603b413b811b1c120074719846b01fe1f1200ec479021a007208dc10101da09dc30085fd004637d41228813100243c46c38039009a38ac1b98e290096025c71b80db2b4e38cc23c801d0216041c69f8d6303a20a72076c6010bfa008c6fa8245102a20340268e2b020205c404b8e370bf637742f682a101da11ac2378e331c8610d413f8e09161e0a9c69f40ed8c0217f40118df5048a205440685fb1bba17b408090f1103a235440d8d870072013471581710096036c3e280ed09a2390c32b86550e860cb4b518e08809b046c04b8e3708ce04041b98e2902e2008c6fa80db0c0217fc2fe8543009a219c430885d103621ac3f682450492097c12d82e505ea390c7048d631b8a041423b97ab1c5e370421f93a509ae4dc469f4101804637d404b8e370c0217f470a825d048a205443190f11b0e0404715812388ce0132080ce15004637d412e86010bfa091440a80971c6e207446a80851c8643c46c3880d01e20f2c6ee40f18c0217ec1b08228810b17f42fd874704d611bc32b402386ea385404b8e3701b617f42fd80231c861d1c135846f0cae2354422838e809b17fc2fd85430851008e1ba8e1506f634ac30085fb010a04941bd8d2b0e1203c409680231c1202141ba8e15012e38dc06d804d08c2049c7198101024638ac20893a91bba43c401d8d8706c2237a093c0fd024638acb1580fb897a38ea078c0231c12021404b8e370bfe17f42a785691c5e0134230844110d643c41988d86804703c40a98155029a10d471981350ad214dc717812701ea03ec6b180231a7d04d604283751c2a0dec69586010bf60492078c08506ea38541bd8d2b0c0217ec078812582de4d7c8788ddd1b0e0d84114880d107a0902078c37b1a561c2409280f1024e04b671784770f5103c607880ff1c6503c607683d3029603dc0788d3f1ac60c0c68b4127812e38dc230804d010a0dd470a80db1a5618042fd81231c560b3c6ee90f10076361c3e183611861048e04b8e3708c2013406d85ff0bf600f4033885d0852150c08dd0f11b0d02161ba8e151a56048c1318267024a3774704820f22420214093811b21a1049e04b8e37029a38fc21a8e330bde1dd2042c3751c2a098c6ee8123024a34ac1338e09059e38ac10791210e120df4714837b09da38bc86882c905720aac08d82b5027202142a78dc10a420b5c71f81dd1c6610c46b1411b855612cc8ce40979a5605cc04b811b1bea0dd470a812304d6098c1338709024a15947218ddd1c12120c500911f21a2083c16785990672185c0ef918c8237025c695825d04b2097c08d8e151bba390c2b2836f0502120c154411b84ba097c70a95251c85025e8788d87007205cc06d86010bfa025c6fa804b048a204c08d81271ac603c43dc845b0b3204b4719846508be11b47158e2f273e390a096c1730289049e08d86010bfa025c6fa82451026) (ReplayFast.packedGroup 6 0x2ca400f8021004a2c9c59789d30b761e8c59586110b26173484a4025892a1b6401b86b723ea009451c403796721c9c05e8b170db212543b887a107fa2cd41f484c516321b1469687b5030645943598dba8043007c5948021008e00dc01d8b29165e2cb4b5b88af122a012c59c97751669012e594801f0042011c3d18037965a2cbc59d8061006e2c9c246804b167229f40a48b1f25761cbc09788990aea0d441088a1e80975adc457898d07d2245439380e725fe0f0cae48b16806f14b43d58b3b00c21cc4025873d166612a401b404b8d6e018c59a8b1914fa2cec96091b9103e238c48e91830b42167c0be867b0cda139458b8d2d0c9a18fc9928dbb2d0a087403b81b50561011e5948b2d0a5a2cbc00f84a312aa254459b82470e42011c59d806125a21cdc0ad92c11672148c44488fb0a8a145491d841b0c7e49dc3764047965e2cdc59a90df0077586c593402196522cb4597801f165615dc2e28b3500422cdc2c981ff164e1eb405e83fd067a34b48224021966a2cbc5968b2b0b8a15dc2968021164e124401d8b3b0d8201541ab873f257a056c21c817d1672140c27c96491b7a139419e8d2d14fa06b475e403b80422c9c5978b2d165617142bb852d073202f458b86a30f462ce4393977521f65bd4488890b117222348d485f70a8e59fc853851102c60454247818880432cbc595860f01e62ce43d18b3a803f2cd45978b2900422cec00f8b2b2ebe247c4468a7d0e362c7a00fc02116761b045918b2f16522c7c397834900762cb42968061003a069400f86f916662ce40078b170d460a1c1e280bb008e2c9c8d38b188077008401d804b167100ee01086b70b76015c2b1401f8d821a7c05c97572eb2235c1f4803b0e7a007c5994021965e2ca40108079010a01fc596408596721a7c5918495215205f40428003163d02161438289162e09c458c407f96725dd448591a90a5a121c593943f07d203a203ccb290042274c59686b70eda2c8c5978a7d007a068c3d18b37048e437c03c8b2729e6079c9aa84910db23574532818300fe130c6de92cb0582086203ccfeb120629f41e38b1e804300845978b2b0aee01c403c8b2d007a068c2e28fec80f31db459784950b7642542e68a390b622c9c09486d9049d00865978b2b1672183c0108a7c80d31c5c08f4067819200342b88b1c80cb04fc67b405fa52e4a1c5b0807d08a901760e08843037606ac0e44057801e0f7202ac5770e7e17248768377112e19cc475404da26e1124271404b8ee61eaa022c6d90eda011402e4049a04640ec1778f228083243417e403d8282296201dc78f031500e64a983e4806f1dac38e4031869e00b4090821a80571d0418d40238a5a221a00ec767060d00563848717058a0eec2d59332801b00347db8fdf03b24162006c1db1fae078c7ca400b809600746d380231b0e044c0158e3700be01043f8800d1c5600542fe803109ae002c7178e3f007255fc69f40318bfe180400e8da70046361c089803700921ecc0068e2b002a11e45198d3f011238ec6b184bd2aed00ae00a80310056358c0068e2b01f6103a018c03b1c5e00746d380231b0e17fc2fe84d71c7e156422288730fee2892015c01d1b4e00dc0118d87022600ac69f803b1c5e38fc07784df006100ee0068e2b002a55e471d4031809200c201cc01d1b4e008c6c38113006e005402484d709de358c077803181120784018402b801a38ac00a842f00560054006953d1c55008e9aa8015001a38ac00e8da701b638dc02f8e3b2af238bc230802310d6227402b80f8806f003471580150072361c01d8ddd006e34fc01e8e37021612fc2fe89db08f200746d3957f046625ec21b93831c5e01a42b78e430aaa385453d8747146900f6085847902ee08cc02a4015802a38dc01e803901ad00f671980ff002a38dc0068e2b003a369c06d85ff007a34fc0258e3f0be601946c38113036e08144008803100e21ac3f7880d10de1364a598e2f0a9e0132032c08500f100f603c800d1c5600f40818a371c75013620692af2a46135c25188092d12019472193a92a4a013201ec0791c6600746d38d63039602146c38113007a022469f8e3b1c660034715801d1b4e131ca918e2f00ce156471f4085802a517471b40799c6600746d38dc1022e070c03c8d63011a00f203ccdc1010a021c0458d3f0206003403c8e2a810b00746d381c3022e012430085ff0f661fc41ef4079aa4e38ea033c5ff0bfa024202fc01d1b4e154c71f403d81ea0034715801d1b4e012406d86010bfe1ecc01887f109ae136c0a18e2f0a9e4aba018c6010bfe02ba00ace3308d600746d385f5002a361c71f8553039e00746d388f90fee036c45280f8802b00746d38031002a38ca011c5ff0bfa155422040158bea03fc235801d1b4e2cbc62f9791192200542ba800d1c5600746d38d2b0a9e155471791e928d6429408e8a7a801b00746d385ff0bf600340118e3708ce109c2518e3b007a38cc2538d3f2a1e358c0e585f50b7e2cbc9c084e8807b00340118e37007a17ec2ff8467084e128c4d640578be238fa01ec0231c6e00340918d87003a369c2fe81371b82045c0258057007a38ba02bd3a709fe025a01ec05f001a008c71b81231b0e17fc2fd8467084e128c71d804b003a369c09b8dc1022e00f402480db0c02015c23982091ac6147c69f8d45011a)))) (q (q (ReplayFast.packedGroup 6 0x2b3c5608ac90d822af42df852d00c62a7c009800f003e005c067956f131a162449088af104e0be2002c00500022b0c01b8acf1582172456486c1005a2abc1a48039157e1cfc9178023157900e601b800115922b0c56785c91d0200e41a4975305322a7c5638abd09ce1cf40114039959e1b0455d8007091a0fc40078bdb152d00b60028001158600dc5678ac11592004e2e486c105362afc39f922f008e2af2002c005003e00045618037159e2b042e48ac90d821cc47f781c7038a00f44c6879b148622bc4908a97104e01d4296859f0cf64cdcab38a9e800b007c0008ac3006e2b3c56085c90e621dac0be822b03422af404e978d0b110006004801f03f6002400f8037192a323c3b286c1000a00041e183d1171a0a44007801318be0d4c0978053009631bc39f852b0f2a247c4468a490836194493b81510eb632341e783551ec5004e01b8c8f00020f445c6800f01360012000c037191e325436089cd13a2002400f8013000231f42f1818100ea1cbc09793110a5a333445586fd111a20cc04f854710165e4c233826303f24822000c037191e001439880b500b2317c01b8c95191a002400f804b239624844688823118e31bc64780050d821cc43b5812f007202b413d8bad000201c45c68a4f067a0a140168f568003323464594c103fa435c9118b8d0002313202cc037191e001464a86c10012007c398876b00b2012c637873f0f2a248448f8823111a317c397812f0a5601ac1a3816f00222eb40368c8b03fa2e34038ca430b561392036c6b103be106c2a5406b906632543b29793043a1cb464595bb22a9016601b8c8f000a014e39880b4800b32543608009003e0fd41f68c0f18fa0d240bf874b000a064439e8c6f0bd632343658c4c8097028c2e885d718f500de1798037003e004c3d181fb159500de00980090f462b2a009c0130012533401b80d515922abcb3b95bf00a62b0201bc01300122b0c3918013299a0d240368769001256fc01b800915762b2400390df13a62b0201bd5bf2f222aec55f85cd01c6034a009c7430eea012ca538055299a00dc00994cd0096529c02a872325f2172c9ca8a9f0d8a014c14c961b158e2abc39c86490692243c1d48529080500de4e98037000d014e0298aba8097529ca6680710026015455f857f0e761744025805916ee452445d8abd1cf239f407040598e7615fca538055299a16ec02c8e731cee2aec55e82ad0a560d6445d40598ed61b64863853d2342093a025c01300aa2afc2e894cd0e86529c39180ab0d6e2b0439d857f0ed6061c0ff890515761c7c3a486d909222b1431f864903061cd45638abd2e82012c148803c806f00dc864877f05c5001e0038ab8805b1a8c1e1882311ae0dac1574027805a009c115806a80930b1c19f403580b200d2001c69f00050086010804880f3002455d407781a207540e88f1480df0cf40678b9880af21440f78a7c80ab07ec00f404b98221c144554047871a248a005c3c500162f6a022c3d90986088a01dc4a1006500865088f0b05da3c5200fcb2f0027008459c801f164a2ca459a9775122621ec0098577165600ec0228b3111225cdc59686cb164d011601d804516522cbc0098577165615d40108b39166a5dd448591a9003e196499287ab164e1db4b6096b72a46111c59691e7074900ee01080470f55004e594802116722cbc59a9775122a1efc48590a3003e2c9428785f700962cec3c6975f002600ec595404b9652008459c8b2f166a5dd448a87bf003e2c9448591a9122621ec022804700962c9c24f96b72e6e5d8420d8b2d16622cac0ef85350d0a58ca025cb2900422ce45978b35003e2c9402393e300962cc444892b1165a1b2c595404b8da6011439986591f6a0dc42214047808a2ca40108b39165e2cd4bba891311ae21ec00f8b250a1e1aac59989ab0d7e18fc6dd970d008e2c9c36c839d084a4e546964047965e007c5928b2900422ce4bba891311ae2ccc35f970d135636ec31f887b008a1aac3b1849f09124374b2c841b0546109458b404580421eba01dd6e11659009600880ac80432cbc5948021165615dc295801f164a2cd4350850f14322cec03888a1164e1b643d18b370e7649cc59896a710f2239c1ce92770c7e1b949ca86c51631008600f8b25165229f459a850f163e04bc0108149004a16fc95d8f870f4626b42f887571f150096012851d0dea011436c90c9218a50fc3c18242804b3e1c01285f10f461e1c7c28223031a0d0201bd43b008900967c48a1f0a3a1b6431e4021965229f458f812f003e2c9459a850f0ed62cec0108b2d02f600943588735006e1e3428e8f88806f29f486286cb09362ccc115803716320adc36e8040806f1cf44e480b516450096594812f003e2c9459a850f0ed62cc493984230f7a2cdc58b87310d72262c7ba8f791ef614743c385f1218a12647bb822b2b122fdc0e982de8043007c5928b2900de018443a8b30803f2ca45978021003e2cec01285bb14fa0a7c58f812f2dee3e3c2e78b2a804b1eac00fc03716722ca400f8021004a2c9c597803b0d361aec59a83fd2eea34b4279403b965e2ca401b8b39003e00840128b27092a09e458c86d100762cd434f97750c1e142c48989151656235c3ff96f721521884375817d14fa0c946968b1f07aa08ec09786d3037e36ec0548733012a50da01dc7af006f) (ReplayFast.packedGroup 6 0x294401c8b8b170a00743949722804750fc02c802300120ed406a80790032013c5604023800e1e84346867f287e0b941a59619008a016c16e826d002204aa003c0590046518c0f38029000e0b94a1f801f2cee2b44abe80d5002212e2011c00700461e84a1f805905ca007cb3b92fd2da655f403d80d500f2234c28583e30b8e00245604023800e2b4400f40078046001c99e82e527c65802003c0370382269c003933c8047008c00a80270046005402881cf0041009e0e681d105da3b9a011c2e503820374a1f9286802b005417281c107f20d2cb0d804500ed005600a801f01aa59dcadf8059076a008c1488025876a002434f83990362244c48588d72352127456c808112be2b5a011d359002200b481a4015803e002400c40138536016400a8027004a004c011403ba50e00ea02ec3b514a5016602c801f00122b2202cd30d191d01261f780488037061400d83c9069219bc33683a723c257da029c0531e3e074482c40578696325c10d8007134d014e0ea970e80a33e8c1778eec809f1ca400e404d8ef21dec37892c280972afc00b8ac915860134476801900962aea026c019155e013453e8a9f00e62a82026d5bf15762b0c00c8ac90097183c55e4049874224741e4937d23b642f2023d1830f76080a022c045250e0f02022c2972599004e2bb8388800f004c003804507ee06f2022c0130ea602b2000c0010841010600086b48073000492b403580024732019c001176500be0008c92804f000457c402580022bd2011c00115d900660008acc802b0004570401180021702003c76f0026001c00a83ab06220dcc00f8001075e0f9c42880110b8608ec3cf90be802316d4b3484a1002203aa00ac76f0026001c3a984cd057e14d418c83b30762095404a95d50b5e007c01286ad04a200541e18022802b000402f87aa802700041f08006801b00041f040078002001caea87530ede0474006804101621d743ad849718be416caa48471287203543ae8319019231ba003c3950002010405880170ea61dbc08e80270b8600343ae80150a6a14f429d85ab005e140c08c8007157e4e540098373287e35fc9e28019019e112a009c01300ad005600080410162005c3a9876f023a009c3ae800101621dbc11082a5287e00cc00080b10126005400f403398025ddc0fa834d005d009e3b78753007e2b0c06a8319011e00541ec8111040e017200ac76f04560fcc0cf400d800200343d54013aa7e0322006c0010ede1d4c006822b04ee0104058875d0eb6004c2d5910906224ad410a836d04420a9403494e501922afc00488350262007a009c001001a0104058875d0026005411a4013808200343b7875304561d7400985af0966084c1884013800202c40099487002b029424b80d4802716c438b92252baa074c13b876f0462291c26588d30f3e43f2006c0010f56000400696690b6a063c3ad868b0b6600e41078639213614f494484a10d0a1c5caee804101621d748f186f506e6101406480131342020c82d8c5a802709dca278335258e01f41a280e501864e541ec806f002500360008277008202c43b787530eba1d6c3d58015256a0c4414a85a9004e0c64006879f018e170a006c0010162003400f4027a89e059420287a10cfe0cd442a8044802b00043d580410ea61d743ad80350f3e5b1400080b10f560dcc3cf801502ca1dbc013938b093614f415581d30065009e0008277004e4a4418780339212170a013c00106e64e040b280b10ede011c01385b90556029c0e980331212291c107851d09ea58dc46c80c9186e283400f81d70b7a1b8c03240478ede16a411040158ede0b5424d86f51a063bac0178014806b00043d58277008202c43b7875d285e50fc9f187a1087a19fc346868b0db609b42dc80471a06012401a83d70632019a023d42f05be0cac3568045805e0352009c013165d010600090c10f5500f600085c2807723840758535014100e620b853d007500de00087ae805b00041f34023863a0b4a00ed40d1226235c440869f0b8e142ca24913b0dfe1fe200bc0010f55004e1168012802b07bc5974013809e17c40284007808a3572000c0010012001a007c3f51585002e5fa85e917cd00060008aa0800f0004529400586920fbc1d14001806e1eb40008037159e00140058ac91586003c55d80072dee2afc0798abc801f000401b8acf000a002c5648ac30e621dac8648abf2ebe248448f8823111a003c00986f7068e0d240b78aaf157a00445218a1b14324d34067833d152e2ae4281835b018a40d2009c001157a00045618ac9006e2b3c002800b21922afcbaf891f111a1d943978a1b079e5e0c2818b77158e106c68e86b703d1003e0008ac3159200dc56780050016432455f975f123e1cfc2e787650402431c5578abd1d0214a41a492c480172b2456187310ed61e0c2dd8ab9000e2af450c849b157e0a540138347218a05f429a8ac30ed602d44238aaf0016007c02085d70dba05b454f400b8a6a0132002c001006e2b3c5618ac10b92004c5578349000a2af4397852d073e0072002c00100262abc0028787158200dc5678ac90d822aec003848d07e2002c0078a96802700143c38001158600dc5678ac10b922b2436080171576123428583f12ece220455f8abd09c25adc4168439115e15d44c6856b00260fa400a4017800a1e0c0008ac3006e)) (q (ReplayFast.packedGroup 4 0x24001805480030024001801f002a22fc457891525f600040094015802a0024001801f03f630aa00acbd900120104001801f03021ca400a85cb109e4b5c0d4844e802b000c00f801b18bd002602c80191542000c00f8aaf15860e2c5678aa1155e000c00f8073272a2a7a001c009155e012c1da8019002a14d400b8c01153e0a24bbb805902fa000a00ac0091582005c1da800900321ca46008a9f00320164adf8abb003a2b0a009c061008e2474026400787fa004cb3b8007153e015400a4013800e2a7c00a81fb002656fc00f4015800e2eb2009c00700262eb40038bab00b21a7c0038ba50b8e21b45d34013800e00ca008c6db00222a7c01983d5173d00460e086d9250e014a003c00705ca0cf4a228007064a0b9419e8291002256fcb3b80d500b2009406a80092cee56fc009401187f2001c172833d267200dc02c801503ce0b2ca1f87a127c64f1402b8031265600fc25c803d002216ac26a819d0706055a00ac00705ca59ac19e400787f250fc003801505ca008c0fb84cd0076007c01390c10762008462681fb1575008600f87a10cfe4f8ca1f8059004200fc5618bcd005e31bc6468c5f0eaa179c295802a8043032c17280590a16175479480212f1e08449e580d8804f01641728a5103f60582011d43f00b2005419482e50046) (q (ReplayFast.packedGroup 3 0x16434f800107d2191c02e4001800a003c0068003003e0024607817f00023f7c3d0905907d60042002c00300120004002801f181e012464a4005803e2ef485c8bf48003003c00080090006007c005803f000a2ef45f48bf502fe17ac1f78be10d962fb439e86c723264c6c3a540058016003c0048003181e007c0bf803f25f6242c87280051929002e00780090006007c00a800b25f6242c87280430026308200acbcd0006007c60780df1041004e0bf80050de6006467d40018006007c0008013007e00542ee8be71842037c00cd395176d0056009800f0006007c00481811202000401f805d1bc231bc39483908027) (ReplayFast.packedGroup 0 0x8007002d00060048003003e07ec01a8003003e0024607817f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32371 : (runProg 6 (evenMask 217) (s32371,get4 s32371 0) p32371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h90 h91 h96 h106 h111 h112 h120 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3469,Z7516,(R u1 Z4 1)⟩,⟨(R u16 Z773 16),Z4510,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u91 Z1596 91),(R (R Z5412 u90 90) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6434 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3684,(R Z7804 u46 46),(R u68 Z172 68)⟩,⟨Z1018,(R Z4740 u78 78),Z1018,Z1018⟩,⟨(R u68 Z1863 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),(R (R Z6689 u46 46) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3861,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1160,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1160,Z1160⟩,⟨(R Z2029 u111 111),Z5804,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2927 57),(R Z6929 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z603,Z4154,Z603,Z603⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5111 u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2249,Z6118,Z2249,Z2249⟩,⟨(R u128 Z3197 128),(R Z7154 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7601 u46 46),(R u65 Z25 65)⟩,⟨Z877,(R Z4578 u106 106),Z877,Z877⟩,⟨Z1726,(R Z5552 u112 112),Z1726,Z1726⟩,⟨Z2609,Z6514,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3727,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1076,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1917 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z6744 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1180,(R Z4946 u90 90),Z1180,Z1180⟩,⟨(R Z2079 u120 120),(R Z5845 u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2949 57),(R Z7005 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4282 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1469,(R (R Z5222 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2318 u46 46),Z6178,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3263 u111 111) u123 123),Z7186,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3585,(R Z7675 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z938 u27 27),(R Z4624 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1789,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1789,Z1789⟩,⟨Z2667,(R Z6558 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R Z276 u78 78),Z3763,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1108,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1964,(R Z5725 u112 112),Z1964,Z1964⟩,⟨(R u53 Z2808 53),(R Z6835 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4010 u78 78) u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5003,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2138,Z5990,Z2138,Z2138⟩,⟨(R u57 Z3013 57),Z7062,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z705,(R (R Z4434 u32 32) u96 96),Z705,Z705⟩,⟨Z1499,(R Z5339 u90 90),Z1499,Z1499⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6253,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3341,(R Z7280 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,(R Z7751 u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R Z4670 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2714 u120 120),Z6634,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z327,Z3823,Z327,Z327⟩,⟨Z1127,(R Z4857 u78 78),Z1127,Z1127⟩,⟨Z1998,(R Z5766 u106 106),Z1998,Z1998⟩,⟨Z2871,(R Z6898 u111 111),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z555 4),Z4086,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,(R Z5029 u112 112),Z1302,Z1302⟩,⟨Z2215,Z6058,Z2215,Z2215⟩,⟨(R Z3102 u123 123),(R Z7124 u46 46),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z723,(R (R Z4452 u32 32) u96 96),Z723,Z723⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5366 u90 90) u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2416,Z6366,Z2416,Z2416⟩,⟨Z3390,Z7360,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3475,Z7540,(R u1 Z10 1)⟩,⟨(R (R u16 Z783 16) u32 32),Z4522,(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R Z1603 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6453,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),Z3707,(R Z7824 u111 111),(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),(R (R Z4744 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R (R Z5631 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),(R Z6702 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1164,(R Z4889 u78 78),Z1164,Z1164⟩,⟨Z2035,Z5816,Z2035,Z2035⟩,⟨(R u121 Z2933 121),(R Z6967 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z620,Z4210,Z620,Z620⟩,⟨Z1394,(R (R Z5118 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2266,Z6130,Z2266,Z2266⟩,⟨Z3203,(R Z7160 u111 111),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R Z7639 u46 46),(R u65 Z29 65)⟩,⟨Z888,(R Z4594 u112 112),Z888,Z888⟩,⟨Z1736,(R (R Z5568 u112 112) u120 120),Z1736,Z1736⟩,⟨Z2634,Z6533,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3735,Z228,Z228⟩,⟨Z1090,(R (R Z4794 u78 78) u90 90),Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R (R (R Z5649 u32 32) u96 96) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),(R Z6760 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3923 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1186,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1186,Z1186⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z7024 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z651,(R Z4310 u90 90),Z651,Z651⟩,⟨Z1473,(R (R Z5238 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2326,Z6194,Z2326,Z2326⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),(R Z7235 u111 111),(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3591,(R Z7683 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z943 u27 27),Z4646,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1802,(R (R Z5599 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2671,Z6577,Z2671,Z2671⟩⟩,⟨⟨Z281,Z3782,Z281,Z281⟩,⟨Z1115,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z1115,Z1115⟩,⟨Z1970,(R (R Z5734 u112 112) u120 120),Z1970,Z1970⟩,⟨(R u53 Z2818 53),(R Z6845 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z523,(R Z4046 u78 78),Z523,Z523⟩,⟨(R u57 Z1242 57),(R Z5008 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2160,Z6006,Z2160,Z2160⟩,⟨(R Z3073 u64 64),Z7083,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u16 Z709 16),(R (R Z4438 u32 32) u96 96),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1507,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,⟨Z3355,(R Z7317 u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3641,Z7757,(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4682,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2718 u120 120),Z6654,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z332,Z3829,Z332,Z332⟩,⟨Z1131,(R (R Z4863 u78 78) u106 106),Z1131,Z1131⟩,⟨Z2003,(R (R Z5772 u106 106) u112 112),Z2003,Z2003⟩,⟨Z2882,Z6905,Z2882,Z2882⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4094 u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1314,Z5035,Z1314,Z1314⟩,⟨Z2230,Z6070,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7132,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z745,(R (R Z4458 u32 32) u96 96),Z745,Z745⟩,⟨Z1553,(R (R Z5390 u90 90) u112 112),Z1553,Z1553⟩,⟨Z2420,Z6378,Z2420,Z2420⟩,⟨Z3417,(R Z7385 u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7567,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z4530,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R (R Z5515 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,(R Z6478 u46 46),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z192 1),Z3713,(R (R Z7837 u46 46) u111 111),(R u1 Z192 1)⟩,⟨(R u117 Z1058 117),(R Z4749 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),(R Z6727 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨Z1172,(R Z4895 u78 78),Z1172,Z1172⟩,⟨Z2050,(R Z5821 u112 112),Z2050,Z2050⟩,⟨(R u121 Z2941 121),Z6976,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z637,Z4242,Z637,Z637⟩,⟨(R Z1420 u32 32),(R (R Z5122 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z6146,Z2278,Z2278⟩,⟨Z3230,(R Z7168 u46 46),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,Z7646,(R u65 Z33 65)⟩,⟨Z897,Z4604,Z897,Z897⟩,⟨Z1761,Z5586,Z1761,Z1761⟩,⟨Z2646,Z6542,Z2646,Z2646⟩⟩,⟨⟨Z248,Z3741,Z248,Z248⟩,⟨Z1099,(R Z4815 u78 78),Z1099,Z1099⟩,⟨(R Z1949 u46 46),Z5657,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6776 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z461,(R (R Z3987 u78 78) u90 90),Z461,Z461⟩,⟨Z1205,(R (R Z4985 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u57 Z2093 57),Z5958,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2973 121),(R Z7034 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,Z4386,Z657,Z657⟩,⟨Z1479,(R (R Z5244 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2342 u111 111),Z6214,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3317,Z7251,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R Z7720 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z958 91),(R Z4652 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1813,(R (R Z5603 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2678,Z6594,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3789,Z304,Z304⟩,⟨Z1119,(R Z4838 u78 78),Z1119,Z1119⟩,⟨Z1974,Z5740,Z1974,Z1974⟩,⟨(R u53 Z2822 53),(R Z6870 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z532,(R (R Z4069 u32 32) u96 96),Z532,Z532⟩,⟨(R u121 Z1279 121),(R (R Z5014 u106 106) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6022,Z2194,Z2194⟩,⟨(R u128 Z3090 128),(R Z7092 u111 111),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u16 Z713 16),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1517,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1517,Z1517⟩,⟨Z2408,(R Z6282 u111 111),Z2408,Z2408⟩,⟨Z3373,Z7343,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R Z7764 u46 46),(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R Z4718 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),(R (R Z5619 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3837,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1137,(R Z4870 u78 78),Z1137,Z1137⟩,⟨Z2013,(R Z5789 u112 112),Z2013,Z2013⟩,⟨(R u57 Z2914 57),Z6912,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4106 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1372 91),(R Z5041 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6082,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4467 u32 32) u96 96),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1573,(R (R Z5400 u90 90) u112 112),Z1573,Z1573⟩,⟨(R u16 Z2461 16),Z6394,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3424,(R Z7393 u46 46),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7576,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4554 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R (R Z5519 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2601,Z6502,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z207 65),Z3719,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),(R (R Z4761 u78 78) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),Z6736,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1176,(R (R Z4924 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2056,(R Z5838 u112 112),Z2056,Z2056⟩,⟨(R (R u121 Z2945 121) u123 123),Z6992,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z641,(R Z4266 u90 90),Z641,Z641⟩,⟨Z1447,(R Z5158 u112 112),Z1447,Z1447⟩,⟨(R Z2292 u106 106),(R Z6154 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3234 u64 64),Z7180,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3570,(R Z7656 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z914 u90 90),Z4614,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1765,(R (R Z5590 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2661 u123 123),Z6550,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z254,Z3759,Z254,Z254⟩,⟨Z1103,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨Z1957,(R Z5687 u112 112),Z1957,Z1957⟩,⟨(R u117 Z2788 117),Z6823,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1211,(R (R Z4989 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3001 57),(R Z7050 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4428 u32 32) u96 96),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1495,(R Z5288 u120 120),Z1495,Z1495⟩,⟨(R Z2347 u111 111),Z6238,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3327,(R Z7261 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3603,(R Z7738 u111 111),(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R (R Z4658 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,(R (R Z5607 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2694,(R Z6614 u46 46),Z2694,Z2694⟩⟩,⟨⟨Z316,Z3801,Z316,Z316⟩,⟨Z1123,(R Z4851 u78 78),Z1123,Z1123⟩,⟨Z1982,(R (R Z5754 u106 106) u112 112),Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z6885,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,Z4074,Z546,Z546⟩,⟨Z1291,(R Z5022 u112 112),Z1291,Z1291⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,⟨(R u128 Z3095 128),(R Z7114 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z717,(R (R Z4447 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1526 u32 32),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2412,Z6354,Z2412,Z2412⟩,⟨Z3382,Z7356,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,(R (R Z7791 u46 46) u111 111),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R (R Z4735 u78 78) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),(R Z6677 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R Z4881 u78 78),Z1153,Z1153⟩,⟨(R Z2025 u111 111),(R Z5800 u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2920 57),Z6920,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4120,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1379 91),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2244,Z6094,Z2244,Z2244⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7148 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z760 16),Z4478,(R u16 Z760 16),(R u16 Z760 16)⟩,⟨(R u91 Z1592 91),(R (R Z5404 u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2507,Z6418,Z2507,Z2507⟩,⟨Z3441,Z7502,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3470,(R Z7518 u46 46),(R u1 Z5 1)⟩,⟨(R (R u16 Z779 16) u32 32),(R Z4514 u106 106),(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u91 Z1597 91),(R Z5417 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6438 u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3691,Z7806,(R u68 Z173 68)⟩,⟨Z1023,(R (R Z4741 u78 78) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),(R (R Z6690 u46 46) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3862,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,(R (R Z4886 u78 78) u112 112),Z1161,Z1161⟩,⟨Z2030,Z5806,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6930,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z609,(R Z4162 u112 112),Z609,Z609⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5115 u32 32) u96 96),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2253,Z6122,Z2253,Z2253⟩,⟨(R u128 Z3198 128),(R Z7155 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3531,(R Z7602 u111 111),(R u65 Z26 65)⟩,⟨Z882,(R Z4586 u106 106),Z882,Z882⟩,⟨Z1729,(R Z5562 u120 120),Z1729,Z1729⟩,⟨Z2610,(R Z6518 u46 46),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z218 65),Z3729,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1079,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1079,Z1079⟩,⟨Z1924,(R (R Z5646 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2757 53),(R Z6745 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1181,(R (R Z4966 u32 32) u96 96),Z1181,Z1181⟩,⟨(R (R Z2080 u112 112) u120 120),Z5854,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2950 57),(R Z7006 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4286 u90 90) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1470,(R (R Z5235 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2319 u46 46),Z6182,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 Z3291 128),Z7218,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3586,(R Z7678 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,Z4626,Z940,Z940⟩,⟨Z1790,(R (R Z5596 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2668,Z6561,Z2668,Z2668⟩⟩,⟨⟨Z277,Z3776,Z277,Z277⟩,⟨Z1110,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z1110,Z1110⟩,⟨Z1965,(R Z5728 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2809 53),Z6839,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z515,(R (R Z4022 u78 78) u112 112),Z515,Z515⟩,⟨(R (R Z1233 u96 96) u120 120),Z5004,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2151,Z5994,Z2151,Z2151⟩,⟨Z3052,(R Z7064 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4435 u32 32) u96 96),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1500,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6254,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3351,(R Z7284 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,Z7754,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R Z4672 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2715 u120 120),(R Z6638 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z328,Z3826,Z328,Z328⟩,⟨Z1128,(R Z4858 u78 78),Z1128,Z1128⟩,⟨Z2000,(R (R Z5768 u106 106) u112 112),Z2000,Z2000⟩,⟨Z2878,Z6899,Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z4088,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1305,Z5030,Z1305,Z1305⟩,⟨Z2217,Z6061,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7125 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z724,(R (R (R Z4453 u32 32) u96 96) u120 120),Z724,Z724⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5369 u90 90) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2417,Z6370,Z2417,Z2417⟩,⟨Z3412,(R Z7366 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3488,(R Z7553 u46 46),(R u1 Z11 1)⟩,⟨(R (R u16 Z784 16) u32 32),Z4524,(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5512 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6454,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z180 1),Z3708,(R (R Z7827 u46 46) u111 111),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R Z4745 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6719,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1165,(R (R Z4890 u78 78) u120 120),Z1165,Z1165⟩,⟨Z2038,(R Z5817 u112 112),Z2038,Z2038⟩,⟨(R u121 Z2934 121),(R Z6968 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z621,(R Z4214 u106 106),Z621,Z621⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5119 u32 32) u96 96),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2267,Z6138,Z2267,Z2267⟩,⟨Z3204,(R Z7163 u46 46),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7640 u111 111),(R u65 Z30 65)⟩,⟨Z890,(R Z4596 u112 112),Z890,Z890⟩,⟨Z1744,(R Z5571 u112 112),Z1744,Z1744⟩,⟨Z2635,Z6537,Z2635,Z2635⟩⟩,⟨⟨Z237,Z3737,Z237,Z237⟩,⟨Z1093,(R (R (R Z4795 u78 78) u90 90) u120 120),Z1093,Z1093⟩,⟨(R Z1946 u46 46),(R (R Z5651 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2761 53),(R Z6761 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z436,Z3963,Z436,Z436⟩,⟨Z1192,(R (R Z4982 u32 32) u96 96),Z1192,Z1192⟩,⟨(R u57 Z2086 57),Z5914,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R Z7027 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4370 u32 32) u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1474,(R (R Z5239 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2328,Z6202,Z2328,Z2328⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7244 u46 46),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3593,Z7691,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z945 91),Z4648,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1803,(R (R Z5600 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2672,Z6578,Z2672,Z2672⟩⟩,⟨⟨Z301,Z3784,Z301,Z301⟩,⟨Z1116,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨Z1971,(R Z5736 u112 112),Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z6846,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z525 91),Z4050,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5010,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2161 u46 46),Z6010,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3074 u64 64),Z7085,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u16 Z710 16),(R (R Z4439 u32 32) u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1508,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1508,Z1508⟩,⟨Z2405,Z6270,Z2405,Z2405⟩,⟨Z3357,Z7333,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3642,(R Z7759 u46 46),(R u68 Z161 68)⟩,⟨(R u4 Z990 4),Z4690,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R Z6657 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z333,Z3830,Z333,Z333⟩,⟨Z1132,(R (R (R Z4864 u78 78) u106 106) u120 120),Z1132,Z1132⟩,⟨Z2007,(R Z5776 u106 106),Z2007,Z2007⟩,⟨(R Z2883 u64 64),Z6907,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4096 u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1368 91),(R Z5036 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2236 u111 111) u123 123),Z6074,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7133 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z748,(R (R Z4462 u32 32) u96 96),Z748,Z748⟩,⟨Z1567,(R (R Z5397 u90 90) u112 112),Z1567,Z1567⟩,⟨Z2421,Z6382,Z2421,Z2421⟩,⟨Z3418,(R Z7388 u46 46),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7568,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4542,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6486,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z193 1),Z3715,(R Z7838 u46 46),(R u1 Z193 1)⟩,⟨(R u117 Z1059 117),(R Z4750 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6728 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1173,(R (R Z4898 u78 78) u120 120),Z1173,Z1173⟩,⟨Z2052,(R Z5822 u112 112),Z2052,Z2052⟩,⟨(R u121 Z2942 121),(R Z6978 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z638,(R Z4258 u90 90),Z638,Z638⟩,⟨(R u91 Z1429 91),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6149,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3231,Z7176,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7647,(R u65 Z34 65)⟩,⟨Z903,(R Z4606 u120 120),Z903,Z903⟩,⟨(R Z1762 u106 106),(R (R Z5587 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,Z6545,Z2649,Z2649⟩⟩,⟨⟨Z249,Z3754,Z249,Z249⟩,⟨Z1100,(R (R Z4816 u78 78) u106 106),Z1100,Z1100⟩,⟨(R Z1950 u46 46),(R (R Z5665 u106 106) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2785 117),Z6794,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z462,(R (R Z3988 u78 78) u90 90),Z462,Z462⟩,⟨(R Z1207 u32 32),(R (R Z4986 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2974 121),Z7042,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,Z4410,Z658,Z658⟩,⟨Z1481,(R (R Z5245 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2344 u111 111),(R Z6218 u46 46),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3319,Z7252,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3599,(R Z7724 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z961 91),(R Z4654 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1814,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1814,Z1814⟩,⟨Z2679,Z6602,Z2679,Z2679⟩⟩,⟨⟨Z306,Z3794,Z306,Z306⟩,⟨Z1120,(R (R Z4842 u78 78) u112 112),Z1120,Z1120⟩,⟨Z1975,Z5742,Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z6874 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4070 u32 32) u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 Z1280 121),(R Z5018 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6030,Z2196,Z2196⟩,⟨(R u128 Z3091 128),Z7098,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u16 Z714 16),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1518,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),Z1518,Z1518⟩,⟨Z2409,(R Z6284 u111 111),Z2409,Z2409⟩,⟨Z3375,(R Z7349 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R Z7766 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2728 53),(R Z6673 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3839,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1141,(R Z4871 u78 78),Z1141,Z1141⟩,⟨Z2016,Z5795,Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z6913 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4110,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1373 91),Z5042,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z6086 u46 46),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3158,(R Z7142 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4468 u32 32) u96 96),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5401 u90 90) u112 112),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u16 Z2463 16),Z6402,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3425,(R Z7395 u111 111),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7586,(R u65 Z22 65)⟩,⟨Z859,(R Z4558 u106 106),Z859,Z859⟩,⟨Z1712,(R (R Z5520 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2602,Z6506,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z208 65),Z3722,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),(R Z4763 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z4926,Z1177,Z1177⟩,⟨Z2060,(R (R Z5839 u112 112) u120 120),Z2060,Z2060⟩,⟨Z2946,Z6995,Z2946,Z2946⟩⟩,⟨⟨Z644,(R Z4270 u90 90),Z644,Z644⟩,⟨Z1449,(R Z5183 u120 120),Z1449,Z1449⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6158 u111 111),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3235 u64 64),Z7182,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3581,(R Z7657 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z915 u90 90),Z4618,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1782,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1782,Z1782⟩,⟨(R Z2663 u123 123),(R Z6553 u46 46),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z264,Z3760,Z264,Z264⟩,⟨Z1104,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1959,(R (R Z5710 u106 106) u112 112),Z1959,Z1959⟩,⟨(R u117 Z2789 117),(R Z6825 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1229 u96 96),(R (R Z4990 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2126 121),Z5982,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3002 57),Z7056,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u16 Z666 16),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1496,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1496,Z1496⟩,⟨Z2382,Z6242,Z2382,Z2382⟩,⟨Z3331,(R Z7262 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3610,(R Z7744 u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z976 4),(R (R Z4659 u112 112) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨Z2701,(R Z6618 u111 111),Z2701,Z2701⟩⟩,⟨⟨Z321,Z3803,Z321,Z321⟩,⟨Z1124,(R (R Z4852 u78 78) u112 112),Z1124,Z1124⟩,⟨Z1984,(R Z5755 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z6888,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4078,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1294,Z5023,Z1294,Z1294⟩,⟨Z2210,Z6046,Z2210,Z2210⟩,⟨(R u128 Z3096 128),Z7118,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z718,(R (R Z4449 u32 32) u96 96),Z718,Z718⟩,⟨Z1535,(R Z5352 u90 90),Z1535,Z1535⟩,⟨Z2413,Z6358,Z2413,Z2413⟩,⟨Z3384,Z7357,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,(R Z7794 u111 111),(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z4737 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z6678 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3858,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1155,(R Z4882 u78 78),Z1155,Z1155⟩,⟨Z2026,(R Z5801 u112 112),Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z6923,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4127 u90 90),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u91 Z1381 91),(R (R Z5081 u90 90) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2245,Z6102,Z2245,Z2245⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7149 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u16 Z762 16),Z4482,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1593,(R Z5405 u90 90),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,Z7504,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3471,Z7520,(R u1 Z8 1)⟩,⟨(R u16 Z780 16),Z4518,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1598 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3692,(R (R Z7812 u46 46) u111 111),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R Z4742 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1865,(R (R Z5629 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2740 117),(R (R Z6692 u46 46) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3863,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1162,(R (R Z4887 u78 78) u112 112),Z1162,Z1162⟩,⟨Z2032,(R Z5807 u120 120),Z2032,Z2032⟩,⟨(R u57 Z2929 57),Z6961,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z615,(R (R Z4202 u32 32) u96 96),Z615,Z615⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5116 u32 32) u96 96),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2254,Z6126,Z2254,Z2254⟩,⟨(R u128 Z3199 128),Z7158,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,(R Z7619 u46 46),(R u65 Z27 65)⟩,⟨Z885,Z4590,Z885,Z885⟩,⟨Z1734,(R Z5566 u112 112),Z1734,Z1734⟩,⟨Z2611,(R Z6522 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z219 65),Z3732,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1087,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1087,Z1087⟩,⟨Z1931,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1931,Z1931⟩,⟨(R u53 Z2758 53),Z6746,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R (R Z4979 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2081 u112 112) u120 120),Z5856,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z7019 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4287 u90 90) u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1471,(R (R Z5236 u32 32) u96 96),Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6190,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),Z7228,(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3587,(R Z7679 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z941 u27 27),Z4630,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1791,(R (R Z5597 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2669,Z6562,Z2669,Z2669⟩⟩,⟨⟨(R Z279 u78 78),Z3778,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1113,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1966,Z5731,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z6842,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4024 u78 78) u112 112),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5005 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2157 u46 46),Z5998,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3062,(R Z7065 u111 111),Z3062,Z3062⟩⟩,⟨⟨(R u16 Z707 16),(R (R Z4436 u32 32) u96 96),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1505,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1505,Z1505⟩,⟨Z2402,Z6258,Z2402,Z2402⟩,⟨Z3352,(R (R Z7287 u46 46) u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R Z7755 u46 46),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),Z4674,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,(R Z6642 u111 111),Z2716,Z2716⟩⟩,⟨⟨Z329,Z3827,Z329,Z329⟩,⟨Z1129,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1129,Z1129⟩,⟨Z2001,(R (R Z5769 u106 106) u112 112),Z2001,Z2001⟩,⟨(R Z2880 u64 64),Z6901,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4090,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1311,(R Z5032 u120 120),Z1311,Z1311⟩,⟨Z2219,Z6062,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7128,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z742,(R (R (R Z4454 u32 32) u96 96) u120 120),Z742,Z742⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R (R Z5375 u90 90) u106 106) u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2418,Z6374,Z2418,Z2418⟩,⟨Z3413,(R Z7367 u111 111),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z7561 u46 46) u111 111),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4526 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6462,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z186 1),Z3710,(R Z7833 u46 46),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),(R Z4746 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6721,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1166,(R Z4891 u78 78),Z1166,Z1166⟩,⟨Z2040,(R Z5818 u112 112),Z2040,Z2040⟩,⟨(R u121 Z2939 121),Z6972,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z622,Z4218,Z622,Z622⟩,⟨(R Z1418 u27 27),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2268,Z6142,Z2268,Z2268⟩,⟨Z3209,(R Z7164 u111 111),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,Z7641,(R u65 Z31 65)⟩,⟨Z891,Z4598,Z891,Z891⟩,⟨Z1750,Z5572,Z1750,Z1750⟩,⟨Z2639,Z6538,Z2639,Z2639⟩⟩,⟨⟨Z242,Z3738,Z242,Z242⟩,⟨Z1097,(R (R Z4796 u78 78) u90 90),Z1097,Z1097⟩,⟨Z1947,(R (R Z5652 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u53 Z2762 53),Z6769,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z440,(R Z3974 u78 78),Z440,Z440⟩,⟨Z1198,(R (R Z4983 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2089 57),Z5947,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),(R Z7028 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z654 16),Z4374,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1475,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨Z2330,Z6206,Z2330,Z2330⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z7248,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3594,(R Z7702 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u91 Z954 91),(R Z4650 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1805,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1805,Z1805⟩,⟨Z2673,(R Z6589 u111 111),Z2673,Z2673⟩⟩,⟨⟨Z302,Z3786,Z302,Z302⟩,⟨Z1117,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z1972,(R Z5737 u112 112),Z1972,Z1972⟩,⟨(R u53 Z2820 53),(R Z6852 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z529 91),Z4054,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5011,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2162 u46 46),(R Z6014 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3075 u64 64),Z7089,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 Z711 16),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1509,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2406,Z6274,Z2406,Z2406⟩,⟨Z3359,(R Z7339 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3644,(R Z7760 u111 111),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R Z4693 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R (R Z5617 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),(R Z6658 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨Z1134,(R (R Z4866 u78 78) u106 106),Z1134,Z1134⟩,⟨Z2009,(R Z5780 u106 106),Z2009,Z2009⟩,⟨(R Z2884 u64 64),Z6908,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4098,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1369 91),(R (R Z5038 u112 112) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2238 u111 111) u123 123),Z6077,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7134 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z752 u80 80),(R (R Z4465 u32 32) u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1568,(R (R Z5398 u90 90) u112 112),Z1568,Z1568⟩,⟨Z2423,(R Z6386 u46 46),Z2423,Z2423⟩,⟨Z3420,(R Z7389 u111 111),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R Z7574 u46 46),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4550,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6493,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z202 65),Z3716,(R (R Z7843 u46 46) u111 111),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),(R (R Z4752 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6732,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1174,(R Z4903 u78 78),Z1174,Z1174⟩,⟨Z2053,Z5823,Z2053,Z2053⟩,⟨(R u121 Z2943 121),(R Z6979 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,(R (R (R Z4262 u32 32) u90 90) u96 96),Z639,Z639⟩,⟨(R u91 Z1430 91),(R (R Z5125 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6150,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),Z7178,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3568,(R Z7648 u46 46),Z35⟩,⟨(R Z911 u90 90),Z4609,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1763 u106 106),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z6546,Z2658,Z2658⟩⟩,⟨⟨Z250,Z3756,Z250,Z250⟩,⟨Z1101,(R Z4818 u78 78),Z1101,Z1101⟩,⟨Z1954,(R Z5673 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R Z6814 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z466,(R Z3994 u78 78),Z466,Z466⟩,⟨(R Z1208 u32 32),(R (R (R Z4987 u32 32) u96 96) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2121 121),Z5966,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),Z7048,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,(R (R Z4422 u32 32) u96 96),Z660,Z660⟩,⟨Z1485,(R (R Z5246 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2345 u111 111),(R Z6222 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3321,(R Z7253 u46 46),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3601,(R Z7728 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z4655 u112 112),Z966,Z966⟩,⟨Z1815,(R (R Z5605 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2689,Z6606,Z2689,Z2689⟩⟩,⟨⟨Z311,Z3799,Z311,Z311⟩,⟨Z1121,(R Z4843 u78 78),Z1121,Z1121⟩,⟨Z1976,Z5746,Z1976,Z1976⟩,⟨(R u117 Z2844 117),(R (R Z6878 u46 46) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u91 Z538 91),(R (R Z4071 u32 32) u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1289,(R Z5019 u106 106),Z1289,Z1289⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨Z3092,(R Z7103 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4445 u32 32) u96 96),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1519,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1519,Z1519⟩,⟨Z2410,Z6286,Z2410,Z2410⟩,⟨Z3376,(R Z7350 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R Z7784 u111 111),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),(R Z4733 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2729 53),(R Z6674 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3840,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,(R Z4874 u78 78),Z1146,Z1146⟩,⟨Z2022,(R Z5796 u112 112),Z2022,Z2022⟩,⟨(R u57 Z2917 57),(R Z6914 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4114,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1375 91),Z5044,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2242,(R Z6090 u111 111),Z2242,Z2242⟩,⟨(R (R Z3179 u46 46) u64 64),Z7146,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4470,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u91 Z1590 91),(R (R Z5402 u90 90) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2472 16),Z6409,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3427,Z7499,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,Z7588,(R u65 Z23 65)⟩,⟨Z864,(R Z4566 u106 106),Z864,Z864⟩,⟨Z1720,(R Z5535 u112 112),Z1720,Z1720⟩,⟨Z2607,Z6509,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3725,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R (R Z4764 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z6739,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1178,Z4928,Z1178,Z1178⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5840 u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2947 57),(R Z6997 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,(R (R Z4274 u90 90) u106 106),Z645,Z645⟩,⟨Z1450,Z5184,Z1450,Z1450⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨Z3237,(R Z7184 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3582,Z7673,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z916 u90 90),Z4620,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1787,(R (R Z5592 u32 32) u96 96),Z1787,Z1787⟩,⟨(R Z2665 u123 123),(R Z6554 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z270,Z3761,Z270,Z270⟩,⟨Z1105,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1105,Z1105⟩,⟨Z1961,(R Z5718 u112 112),Z1961,Z1961⟩,⟨Z2806,(R Z6826 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1230 u96 96) u120 120),Z4991,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z5986,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z7057,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z669,(R (R (R Z4432 u32 32) u96 96) u106 106),Z669,Z669⟩,⟨Z1497,(R (R Z5333 u90 90) u112 112),Z1497,Z1497⟩,⟨(R (R Z2395 u106 106) u112 112),Z6246,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3333,(R Z7275 u111 111),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,Z7746,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4665 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2706,Z6622,Z2706,Z2706⟩⟩,⟨⟨Z322,Z3806,Z322,Z322⟩,⟨Z1125,(R Z4853 u78 78),Z1125,Z1125⟩,⟨Z1986,(R Z5756 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2848 117),Z6892,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4080,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1299,Z5026,Z1299,Z1299⟩,⟨Z2212,Z6050,Z2212,Z2212⟩,⟨(R u128 Z3097 128),Z7122,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z721,(R (R Z4450 u32 32) u96 96),Z721,Z721⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5356 u90 90) u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2414,Z6361,Z2414,Z2414⟩,⟨Z3385,(R Z7358 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3677,Z7797,(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R Z6679 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3859,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1157,(R (R Z4883 u78 78) u112 112),Z1157,Z1157⟩,⟨(R Z2027 u111 111),Z5802,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2922 57),Z6924,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z599,(R (R Z4138 u32 32) u96 96),Z599,Z599⟩,⟨(R u91 Z1384 91),(R (R Z5084 u90 90) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2247,Z6106,Z2247,Z2247⟩,⟨(R Z3183 u46 46),Z7150,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u16 Z765 16),(R Z4486 u112 112),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1594,(R (R Z5408 u90 90) u120 120),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6425,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R Z7508 u46 46),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3472,Z7525,(R u1 Z9 1)⟩,⟨(R (R u16 Z781 16) u32 32),Z4520,(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨Z1599,(R (R Z5510 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z175,Z3696,Z7821,Z175⟩,⟨(R u53 Z1032 53),(R Z4743 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R (R Z5630 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R Z6694 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3866,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1163,(R (R Z4888 u78 78) u112 112),Z1163,Z1163⟩,⟨Z2033,Z5808,Z2033,Z2033⟩,⟨(R u121 Z2932 121),Z6965,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z619,Z4206,Z619,Z619⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2264,Z6129,Z2264,Z2264⟩,⟨(R u128 Z3200 128),(R Z7159 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7620 u111 111),(R u65 Z28 65)⟩,⟨Z887,(R Z4593 u112 112),Z887,Z887⟩,⟨Z1735,(R Z5567 u112 112),Z1735,Z1735⟩,⟨Z2623,Z6526,Z2623,Z2623⟩⟩,⟨⟨Z225,Z3733,Z225,Z225⟩,⟨Z1088,(R (R Z4793 u78 78) u90 90),Z1088,Z1088⟩,⟨Z1937,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2759 53),Z6754,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3899,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1183,(R (R Z4980 u32 32) u96 96),Z1183,Z1183⟩,⟨(R (R Z2082 u112 112) u120 120),Z5862,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2952 57),(R Z7023 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4291 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1472,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1472,Z1472⟩,⟨Z2321,Z6193,Z2321,Z2321⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7234 u46 46),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3589,(R (R Z7682 u46 46) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u27 27),Z4638,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1799,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1799,Z1799⟩,⟨Z2670,Z6570,Z2670,Z2670⟩⟩,⟨⟨(R Z280 u78 78),Z3780,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1114,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1968,(R Z5732 u112 112),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z6844 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4039 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1235,Z5007,Z1235,Z1235⟩,⟨(R Z2159 u46 46),Z6002,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3072,Z7066,Z3072,Z3072⟩⟩,⟨⟨(R u16 Z708 16),(R (R Z4437 u32 32) u96 96),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1506,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1506,Z1506⟩,⟨Z2403,Z6262,Z2403,Z2403⟩,⟨Z3353,(R Z7290 u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3639,(R Z7756 u111 111),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4676,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2717 u120 120),Z6646,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z330,Z3828,Z330,Z330⟩,⟨Z1130,(R (R Z4862 u78 78) u106 106),Z1130,Z1130⟩,⟨Z2002,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2002,Z2002⟩,⟨(R Z2881 u64 64),Z6904,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4092,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1313,Z5034,Z1313,Z1313⟩,⟨Z2224,Z6066,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7131,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z743,(R (R (R Z4455 u32 32) u96 96) u120 120),Z743,Z743⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5383 u90 90) u112 112),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2419,Z6377,Z2419,Z2419⟩,⟨Z3415,(R Z7384 u46 46),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,(R Z7562 u46 46),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4528 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,Z6470,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z187 1),Z3712,(R Z7834 u111 111),(R u1 Z187 1)⟩,⟨(R u117 Z1056 117),(R Z4748 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1891 53),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),Z6725,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z384 u80 80),Z3875,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1169,(R (R Z4894 u78 78) u120 120),Z1169,Z1169⟩,⟨Z2044,(R (R Z5819 u112 112) u120 120),Z2044,Z2044⟩,⟨(R u121 Z2940 121),Z6973,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z623,Z4234,Z623,Z623⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5121 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2276,Z6145,Z2276,Z2276⟩,⟨Z3211,(R (R Z7167 u46 46) u111 111),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3550,Z7643,(R u65 Z32 65)⟩,⟨Z894,Z4602,Z894,Z894⟩,⟨(R Z1760 u106 106),Z5574,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2645,Z6541,Z2645,Z2645⟩⟩,⟨⟨Z243,Z3739,Z243,Z243⟩,⟨Z1098,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨(R Z1948 u46 46),Z5654,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6775 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z459,(R (R Z3986 u78 78) u90 90),Z459,Z459⟩,⟨(R Z1203 u32 32),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2091 57),Z5954,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2956 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4382 u106 106),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1476,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1476,Z1476⟩,⟨Z2339,Z6210,Z2339,Z2339⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z7250,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z7719 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4651 u112 112),Z956,Z956⟩,⟨Z1808,(R (R Z5602 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2677,(R Z6590 u111 111),Z2677,Z2677⟩⟩,⟨⟨Z303,Z3787,Z303,Z303⟩,⟨Z1118,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z6865 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4058 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5012 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2189,(R Z6018 u111 111),Z2189,Z2189⟩,⟨(R u128 Z3089 128),(R Z7091 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u16 Z712 16),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1510,(R (R (R Z5346 u32 32) u90 90) u96 96),Z1510,Z1510⟩,⟨Z2407,(R Z6278 u46 46),Z2407,Z2407⟩,⟨Z3372,(R Z7340 u111 111),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R (R Z7763 u46 46) u111 111),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z4706,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2725 53),(R Z6662 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3835,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R (R Z4869 u78 78) u112 112),Z1135,Z1135⟩,⟨Z2010,(R (R Z5783 u106 106) u120 120),Z2010,Z2010⟩,⟨(R Z2885 u64 64),Z6910,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4102,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1370 91),(R Z5040 u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2239 u123 123),Z6078,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7135,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4466 u32 32) u96 96),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1569,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1569,Z1569⟩,⟨Z2459,(R Z6390 u111 111),Z2459,Z2459⟩,⟨Z3422,(R (R Z7392 u46 46) u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z7575 u111 111),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4552,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R Z5518 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2599,Z6494,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z206 65),Z3718,(R (R Z7849 u46 46) u111 111),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3879,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,(R (R Z4908 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2055,Z5825,Z2055,Z2055⟩,⟨(R u121 Z2944 121),(R Z6988 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z640,(R (R (R Z4264 u32 32) u90 90) u96 96),Z640,Z640⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z5126 u32 32) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6153 u46 46),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3233 u64 64),Z7179,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3569,(R Z7649 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,Z4610,Z913,Z913⟩,⟨(R Z1764 u106 106),(R (R Z5589 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2660 u123 123),Z6549,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z251,Z3758,Z251,Z251⟩,⟨Z1102,(R Z4825 u78 78),Z1102,Z1102⟩,⟨Z1955,(R Z5676 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2787 117),Z6819,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1209,(R (R Z4988 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3000 57),(R Z7049 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4426 u32 32) u96 96),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1487,(R Z5278 u112 112),Z1487,Z1487⟩,⟨Z2346,Z6226,Z2346,Z2346⟩,⟨Z3323,(R Z7254 u111 111),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3602,(R Z7730 u111 111),(R u4 Z143 4)⟩,⟨Z970,(R (R Z4657 u112 112) u120 120),Z970,Z970⟩,⟨Z1816,(R (R Z5606 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2690,Z6610,Z2690,Z2690⟩⟩,⟨⟨Z315,Z3800,Z315,Z315⟩,⟨Z1122,(R Z4850 u78 78),Z1122,Z1122⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u117 Z2845 117),(R Z6879 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z541,(R (R Z4072 u32 32) u96 96),Z541,Z541⟩,⟨Z1290,Z5021,Z1290,Z1290⟩,⟨Z2200,Z6038,Z2200,Z2200⟩,⟨Z3094,Z7108,Z3094,Z3094⟩⟩,⟨⟨Z716,(R (R Z4446 u32 32) u96 96),Z716,Z716⟩,⟨Z1520,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1520,Z1520⟩,⟨Z2411,Z6350,Z2411,Z2411⟩,⟨Z3378,Z7353,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3672,(R Z7787 u46 46),(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R Z4734 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2731 53),(R Z6675 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3841,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1151,(R (R Z4876 u78 78) u112 112),Z1151,Z1151⟩,⟨(R Z2024 u111 111),(R (R Z5798 u112 112) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2918 57),Z6915,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4118,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1378 91),Z5048,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,(R Z6092 u111 111),Z2243,Z2243⟩,⟨(R Z3180 u64 64),Z7147,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4474 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u91 Z1591 91),(R Z5403 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6410,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3430,Z7501,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z7591,(R u65 Z24 65)⟩,⟨Z873,(R Z4570 u106 106),Z873,Z873⟩,⟨Z1723,(R (R Z5544 u106 106) u112 112),Z1723,Z1723⟩,⟨Z2608,Z6510,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3726,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1070,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1914 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6742,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1179,(R (R (R Z4939 u32 32) u90 90) u96 96),Z1179,Z1179⟩,⟨(R Z2078 u112 112),(R (R Z5843 u112 112) u120 120),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2948 57),(R Z6998 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4278 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1459,(R (R (R Z5195 u32 32) u90 90) u96 96),Z1459,Z1459⟩,⟨(R Z2316 u46 46),Z6170,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 Z3246 128),(R Z7185 u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3583,(R Z7674 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4622 u112 112),Z917,Z917⟩,⟨Z1788,(R (R Z5593 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2666,(R Z6557 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3762,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1107,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨Z1963,(R Z5721 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z6829,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,(R Z4006 u78 78),Z493,Z493⟩,⟨(R Z1231 u120 120),(R Z4995 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2131 u106 106),Z5989,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),Z7058,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4433 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1498,(R (R Z5336 u90 90) u120 120),Z1498,Z1498⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6250,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3337,(R Z7279 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,Z7749,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z4666 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2713 u120 120),Z6630,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z323,Z3808,Z323,Z323⟩,⟨Z1126,(R (R Z4855 u78 78) u120 120),Z1126,Z1126⟩,⟨Z1995,(R Z5758 u106 106),Z1995,Z1995⟩,⟨(R Z2857 u120 120),(R Z6897 u46 46),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4082 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,Z5028,Z1300,Z1300⟩,⟨Z2213,Z6054,Z2213,Z2213⟩,⟨Z3098,Z7123,Z3098,Z3098⟩⟩,⟨⟨Z722,(R (R Z4451 u32 32) u96 96),Z722,Z722⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5359 u90 90) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2415,Z6362,Z2415,Z2415⟩,⟨Z3386,(R Z7359 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3683,Z7801,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z4739 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6682,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3860,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1158,(R (R Z4884 u78 78) u112 112),Z1158,Z1158⟩,⟨(R Z2028 u111 111),(R Z5803 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2926 57),(R Z6928 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z602,Z4142,Z602,Z602⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5102 u32 32) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨(R u128 Z3196 128),Z7152,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u16 Z771 16),Z4490,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1595,(R Z5409 u90 90),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3456,Z7510,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32371 ok32371)
