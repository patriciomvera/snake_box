import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36944 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260721) (lf 7010555464011580047382) (lf 90117)) (node (lf 8486322021408760414342) (lf 1144039658738401380) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630151028807) (lf 8486430115492035936310) (lf 56630151028807) (lf 56630151028807)) (node (lf 1049465172316979368) (lf 1022420480646676518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646761) (lf 3277151) (lf 846777889042399264) (lf 1646761)) (node (lf 3288703017) (lf 1026915279752036396) (lf 3288703017) (lf 3288703017)) (node (lf 114912724033677) (lf 9298194943326812946490) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1022435875822960708) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 981879285827190828) (lf 846767995585265702) (lf 12013723795)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 1135024762163740756) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 1044936278015410188) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111115) (lf 981884783385329718) (lf 1153030368606601272) (lf 14698111115)) (node (lf 8389107765) (lf 837768492375031860) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605901) (lf 846754801915494414) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 140753058775054) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1153029266813255702) (lf 1597575)) (node (lf 12416589993) (lf 117659287601196) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 981884782378696758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 124806381666352) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3457387) (lf 104459779162144) (lf 13624369291)) (node (lf 3959857203) (lf 9371927868729675431980) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300615) (lf 1080976068271833164) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419314353) (lf 15234482268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 13691297868) (lf 7969840213335401267248) (lf 1237015)) (node (lf 9076653869361651925158) (lf 14362001492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 8412697199984778100822) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440164409) (lf 6124994650483552600078) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12751945878) (lf 1135009369739460666) (lf 891816086486958140) (lf 12751945878)) (node (lf 8523341883) (lf 7896134304032744914996) (lf 8523341883) (lf 8523341883)) (node (lf 17181638864) (lf 140752723279892) (lf 17181638864) (lf 17181638864)) (node (lf 3195149) (lf 7231862348601457147924) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122887) (lf 3260743) (lf 7010555466210603302938) (lf 122887)) (node (lf 33538393350181) (lf 9297969755648862617644) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 8855355991966666555450) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 101161714303032) (lf 7584194661) (lf 7584194661))) (node (node (lf 9961593089371192508422) (lf 3424633) (lf 140751447654432) (lf 9961593089371192508422)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 9371981929517390020684) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 7674512144379207122956) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 16107217008) (lf 936845485690978352) (lf 3825410071)) (node (lf 101717040857256) (lf 126458467762266) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076770979996205891734) (lf 9298185953719744233562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347548) (lf 1153011674090078222) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 29140078370853) (lf 963883579015348302) (lf 140750239793214) (lf 29140078370853)) (node (lf 4094042145) (lf 9298122882434240004148) (lf 4094042145) (lf 4094042145)) (node (lf 130307766132901) (lf 1022418280818081818) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 828743701471100948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598041) (lf 3424599) (lf 90166127788064) (lf 598041)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504331) (lf 1144016568389894202) (lf 14698504331) (lf 14698504331)) (node (lf 15906676909) (lf 103360737542204) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 3441023) (lf 846766896073637924) (lf 9731956877)) (node (lf 101716973625493) (lf 138550679928886) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 8412697195586731589710) (lf 16174948497) (lf 16174948497)) (node (lf 2007157) (lf 76971988221964) (lf 2007157) (lf 2007157))) (node (node (lf 1270046982567772170) (lf 98964972666932) (lf 1044938479991488568) (lf 1270046982567772170)) (node (lf 105016045559963) (lf 139654083887216) (lf 105016045559963) (lf 105016045559963)) (node (lf 52233044189211) (lf 1135039055815180400) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902398014) (lf 1153025967741452302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 139646903238740) (lf 140750776680518) (lf 8412490009117514285188)) (node (lf 1613893) (lf 837769591886659638) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 124807857881120) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326241) (lf 891795194289324054) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3375413) (lf 1153018271696814102) (lf 155659)) (node (lf 3288670247) (lf 139646433427463) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 981884780365381686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 124805710594086) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3375461) (lf 936849882931986464) (lf 1812045835)) (node (lf 7583703057) (lf 1144008871808499756) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027697804) (lf 9372080998813587701818) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510795824) (lf 140752723673156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1144008871808172039) (lf 6936804530807277813808) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 13691191372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076821) (lf 1135026961187029076) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 1153025967607234572) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845197) (lf 1135007169977434119) (lf 972878680756518968) (lf 12684845197)) (node (lf 12685107381) (lf 8855274923874838855732) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 140752723230734) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 6493947549655459119124) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1044949472826228758) (lf 1335443)) (node (lf 3020251171) (lf 131952938975276) (lf 3020251171) (lf 3020251171)) (node (lf 5973286983) (lf 8855473083357955145782) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 140754334122032) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 891820483057057824) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 9371981911925203976236) (lf 3959840787) (lf 3959840787)) (node (lf 131405666967695) (lf 8412679180088710447180) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107210014896) (lf 17180680286) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777044238889312262) (lf 13825531982) (lf 1153024870511509552) (lf 10256777044238889312262)) (node (lf 9076653868811560468630) (lf 16107044948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 9371927891819419615318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264353848) (lf 1153003977508569102) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1335331) (lf 963882479503720524) (lf 972880879779774524) (lf 1335331)) (node (lf 140200551866551) (lf 927840487338524724) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 1022418280549646358) (lf 811075) (lf 811075)) (node (lf 3326221) (lf 6789194534027151147028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1171591) (lf 3457357) (lf 828747000005984282) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 8043600165833586163756) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 7896134307331279798330) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 140752723574840) (lf 8389501029) (lf 8389501029))) (node (node (lf 927820697673220230) (lf 3187075) (lf 15570026528) (lf 927820697673220230)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448525) (lf 9372081008709192351820) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 675616912067182604) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 16912449541) (lf 972874282710007856) (lf 5972893717)) (node (lf 101716906541208) (lf 139652607492186) (lf 101716906541208) (lf 101716906541208)) (node (lf 48934106603593) (lf 9372026973210245202010) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852565098911132447113276) (lf 7674638246268285353998) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 1135020364117164037) (lf 1044953873959813188) (lf 88253503491431971867082756)) (node (lf 1441185969645944864) (lf 981883682867068980) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134705543946405) (lf 1022425977399590938) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277079) (lf 1153024868632461332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3277145) (lf 936839987327189024) (lf 1253511)) (node (lf 130304007577741) (lf 8043699245025388494892) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 9298122885732774887482) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 124807186989116) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 11543085061) (lf 7674728330355460833316) (lf 14026940557)) (node (lf 134702322458773) (lf 12482936890) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107603027) (lf 8855464089352839921742) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 1044925282898968588) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269907) (lf 981883680853491717) (lf 855785090578890808) (lf 1269907)) (node (lf 9224227824150620029082) (lf 6863008549512073887796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 15571116155) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953151) (lf 1044943974731137038) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1368103) (lf 1026938371845161046) (lf 127557308219472) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 9371783759039157452854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 15234482208) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260709) (lf 127553415413782) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 7969822184643240591382) (lf 548883)) (node (lf 3825606697) (lf 1144052852273938439) (lf 3825606697) (lf 3825606697)) (node (lf 127007486189767) (lf 8043744286519220420662) (lf 127007486189767) (lf 127007486189767)) (node (lf 909411) (lf 846773493613166640) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3506533) (lf 140749836845088) (lf 9597722763)) (node (lf 97318323159184) (lf 8855401020266358947884) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232238784583) (lf 8486430127586663841868) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419363505) (lf 124807858077766) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10182836929063844724740) (lf 12080021511) (lf 7674674293757002055728) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 117661569302606) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 1144039658134208596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 140753058758668) (lf 7986798647) (lf 7986798647))) (node (node (lf 12617728140) (lf 918836587491065914) (lf 140749837140024) (lf 12617728140)) (node (lf 16980091067) (lf 918833285667848244) (lf 16980091067) (lf 16980091067)) (node (lf 1576329145188302926) (lf 1022413882368851988) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3383707) (lf 846758097832902676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106501) (lf 3195205) (lf 140747555438614) (lf 106501)) (node (lf 10994520700901422022666) (lf 6715425585324827770924) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13490512069) (lf 9372026953419035902006) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1022421581366280248) (lf 1958059) (lf 1958059))) (node (node (lf 11610988683) (lf 3359091) (lf 127556502716448) (lf 11610988683)) (node (lf 12148170915) (lf 9372080991117006307372) (lf 12148170915) (lf 12148170915)) (node (lf 936862535504150670) (lf 8855419052257054507084) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9445818463007429755056) (lf 6493893502061884063756) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12282159251) (lf 14362402902) (lf 1044939578966261808) (lf 12282159251)) (node (lf 66524279136309) (lf 119861129461846) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804250415303) (lf 9298194958719975735382) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 846754799298019342) (lf 1007707) (lf 1007707))) (node (node (lf 3422904355) (lf 1035940073407561804) (lf 140750105591868) (lf 3422904355)) (node (lf 4228358201) (lf 981883680853753908) (lf 4228358201) (lf 4228358201)) (node (lf 1859779) (lf 1022425977131155478) (lf 1859779) (lf 1859779)) (node (lf 3260687) (lf 792714904452071444) (lf 3260687) (lf 3260687)))) (node (node (node (lf 139271) (lf 3211601) (lf 1153024869035114522) (lf 139271)) (node (lf 90673421238059478307602444) (lf 9371765739143089799212) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 927843785873408058) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 882808887701962812) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3416479) (lf 7674638258362913259556) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 113261912113206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16174948559) (lf 113257751412814) (lf 16174948559) (lf 16174948559)) (node (lf 2023635) (lf 1153003977374351372) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 17046683653) (lf 140749300285488) (lf 12416393367)) (node (lf 34638576050203) (lf 138553766936676) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 9298194966416557129828) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606975676) (lf 6936804512115580141582) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 99517413499043) (lf 117656804573268) (lf 936857580318883910) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 1026919679140855860) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074083391570215076) (lf 124805710135328) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195163) (lf 1044949472692011028) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253509) (lf 3440987) (lf 855780690384781344) (lf 1253509)) (node (lf 130304812884109) (lf 918828890037256236) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140365) (lf 8855419042361449857082) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735143) (lf 140752723607612) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812111379) (lf 810742499986800684) (lf 936838888755429412) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 126456320278586) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698602707) (lf 9371981930616901648462) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 7010555458514021908492) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 98964972961844) (lf 7969876246530466807864) (lf 12550627475)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 846753702403866636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061709118619838) (lf 1044949472289357838) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 88859811120682653817520134) (lf 1026940570868416602) (lf 140753059315792) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 8412634131997808754742) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 846766896543399972) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 7231862349700968775702) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1153022669743390742) (lf 1597573)) (node (lf 15637749927) (lf 102266124582956) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 9371909859828724056118) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3424615) (lf 103360401735712) (lf 10403045515)) (node (lf 131953274978448) (lf 8486484153190006341676) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232104501263) (lf 963882476215369804) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419347153) (lf 124809066037336) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 12214919222) (lf 1153022671488221232) (lf 10268876947)) (node (lf 105015642742935) (lf 131955220676686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 1144046255204073556) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 1044916486940033038) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819062935) (lf 102263641767994) (lf 1153025970828460092) (lf 12819062935)) (node (lf 16980091053) (lf 918833288083767348) (lf 16980091053) (lf 16980091053)) (node (lf 1769680) (lf 1022424877485293588) (lf 1769680) (lf 1769680)) (node (lf 3260681) (lf 81370034733076) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1155205) (lf 3342661) (lf 936833390257373210) (lf 1155205)) (node (lf 12550758563) (lf 810742496564248620) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 7600977394952135344186) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1022431476971077688) (lf 2056363) (lf 2056363))) (node (node (lf 13758734477) (lf 3539315) (lf 127556636950560) (lf 13758734477)) (node (lf 12282388627) (lf 113261777895476) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1026932873280389196) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 666609712812425228) (lf 1007735) (lf 1007735))) (node (node (lf 7896026202252887867526) (lf 15301927012) (lf 1044942877501194288) (lf 7896026202252887867526)) (node (lf 8120639513) (lf 14362280022) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 9372081014206750490710) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 127552878542862) (lf 2056411) (lf 2056411))) (node (node (lf 12013854883) (lf 1135019265344110668) (lf 891817185998585918) (lf 12013854883)) (node (lf 4228325409) (lf 98964100251700) (lf 4228325409) (lf 4228325409)) (node (lf 13134604257418382426180) (lf 124804636852246) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3195157) (lf 7010591491709087449108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3391829) (lf 846766893925957664) (lf 204817)) (node (lf 103915460059301) (lf 7896044227642150830124) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 1026922976333430842) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 936852083230507068) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 3539325) (lf 7231952429390097743908) (lf 5435957261)) (node (lf 99517816152213) (lf 125356540198966) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 8412679181188222074958) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 828739301008474124) (lf 1859795) (lf 1859795))) (node (node (lf 14564139161) (lf 819754097153851444) (lf 7305757431078695960632) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 138553901154406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 9372081021903331885156) (lf 14564384921) (lf 14564384921)) (node (lf 69826975096895) (lf 828740403070435342) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 125905692598437) (lf 131950455947348) (lf 108857960136774) (lf 125905692598437)) (node (lf 13624729795) (lf 1144013269855305780) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 103360737280032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 6493947550754970746902) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384593) (lf 3195229) (lf 96763197653024) (lf 1384593)) (node (lf 8707709976289488486540) (lf 927836089292013612) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 8855464078357723643962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114734831) (lf 127558584090686) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 918828891043889196) (lf 1044931881713664038) (lf 10403094675)) (node (lf 34638441930803) (lf 139650460008506) (lf 34638441930803) (lf 34638441930803)) (node (lf 14698569875) (lf 9372081009808703979598) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 1044931879968833548) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 918834388467810358) (lf 1153029269094957112) (lf 14698373275)) (node (lf 33539064504365) (lf 9297978767246163886132) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 127558583681036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067261) (lf 78071634558990) (lf 17249067261) (lf 17249067261))) (node (node (lf 127005875314855) (lf 1135026961925505114) (lf 17181769822) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 9371864823832450269238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 1022431475628900388) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375405) (lf 1044925283570057238) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3309873) (lf 7231916392896497319958) (lf 155653)) (node (lf 1035927981128999046) (lf 1144046255204073479) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 56630151012419) (lf 8855364996966898057270) (lf 56630151012419) (lf 56630151012419)) (node (lf 1080992019110232232) (lf 1022424878693253158) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454317793767374980) (lf 3318163) (lf 855785088431357984) (lf 7379454317793767374980)) (node (lf 3288702993) (lf 1080958476085788716) (lf 3288702993) (lf 3288702993)) (node (lf 1062963875027697860) (lf 9372026955618059157562) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1974385) (lf 124807723843652) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1080958476085460997) (lf 1153024869840420902) (lf 14161207443)) (node (lf 34638307680295) (lf 125358016593996) (lf 34638307680295) (lf 34638307680295)) (node (lf 51132995625029) (lf 1144031961552699476) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 1153022669072302092) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 100064484589622) (lf 936849883871707192) (lf 14698373275)) (node (lf 8389107757) (lf 7896044232040197341236) (lf 8389107757) (lf 8389107757)) (node (lf 68725718556749) (lf 1022424877082640398) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195139) (lf 675621310113693716) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3350935) (lf 891795195900248086) (lf 1204363)) (node (lf 15637815465) (lf 119858310889516) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 9298140897932261146678) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 124806381682736) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3539307) (lf 104459913379872) (lf 7453250302387237781643)) (node (lf 3557187619) (lf 8855464070661142249516) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300559) (lf 112158239785036) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 15571116124) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256632912558071889926) (lf 13690830855) (lf 846773493143404592) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 14630469716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 8855419057754612645974) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583256) (lf 6789077437138304417806) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12751945870) (lf 1144016568860000314) (lf 1153030368875036732) (lf 12751945870)) (node (lf 8523341879) (lf 8043708256622689763380) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 124804636344342) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 7305649324896429572116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3293511) (lf 7674638252865355120666) (lf 188423)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 918836586618650682) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 124806918553656) (lf 8389533805) (lf 8389533805))) (node (node (lf 1216014781417381894) (lf 3449251) (lf 6308986912) (lf 1216014781417381894)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 9372026965513663807564) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 7969660049559096819724) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 16107233392) (lf 936845485825196080) (lf 5972893719)) (node (lf 101717040857240) (lf 131956025983066) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108004270018969750) (lf 9371972930014716657754) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020088513050675347516) (lf 6789149494732342476814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528357437477) (lf 981897977524863054) (lf 140750239809598) (lf 55528357437477)) (node (lf 3825606689) (lf 9371909858729212428340) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644037) (lf 846761398985261082) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162391) (lf 1044936278552281108) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3473751) (lf 140748494503968) (lf 598057)) (node (lf 130304007577765) (lf 7600977387255553949740) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 8043744288718243676218) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484301) (lf 124807186972732) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 3473791) (lf 1153024869706203172) (lf 11879456911)) (node (lf 134702591025317) (lf 139650191573046) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 8486484171881704013902) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389599349) (lf 127552744325132) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270064574753816586) (lf 98961684070407) (lf 1153024871048380472) (lf 1270064574753816586)) (node (lf 103916399648939) (lf 16912449656) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398278171) (lf 9372081028500401651824) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544365527102) (lf 1044942875219492878) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 139647037456468) (lf 140753059233862) (lf 8412526037914533249156)) (node (lf 55531042021443) (lf 8043618185729653817398) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 124808529051680) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178789) (lf 936831191234117654) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3391797) (lf 6936804516513626652694) (lf 286731)) (node (lf 3825541159) (lf 139647037456504) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 100063611879478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007725) (lf 127558583894054) (lf 1007725) (lf 1007725))) (node (node (lf 1812062219) (lf 3391845) (lf 101161244229664) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 8043744281021662281772) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1062962225558880396) (lf 927853679062138956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792527724592) (lf 1022431477910601798) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1220629) (lf 1144008872412823596) (lf 7010591507102250238000) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 138552156323916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1144034160575987796) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1044942875085275148) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684796045) (lf 1135007170716205110) (lf 972878680890736696) (lf 12684796045)) (node (lf 139100906021045) (lf 9297996781644673400884) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 140754333843470) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 738671705165398036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1153035863883120662) (lf 1597587)) (node (lf 3959791659) (lf 11543707692) (lf 3959791659) (lf 3959791659)) (node (lf 5436416069) (lf 1035927977907241014) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 846777891659677752) (lf 1958115) (lf 1958115))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 936856480001851424) (lf 81000834017446539126980612)) (node (lf 92484965266054652776169490) (lf 9372026947921477763116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 9371909871923351961676) (lf 113813078204559) (lf 113813078204559)) (node (lf 8892402629997261095088) (lf 17181769827) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12282175639) (lf 688133) (lf 7674701315354766327856) (lf 12282175639)) (node (lf 1515577) (lf 983124) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1026938370838528086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988130136120) (lf 1153006176531857422) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 2617548835) (lf 981896877879017548) (lf 1153040264479834172) (lf 2617548835)) (node (lf 17114325179) (lf 9298086853637220974644) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 846759199962005526) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 6936768486617095995412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3490125) (lf 828747000140202010) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 8486322023603420708908) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302214723) (lf 8043708259921224646714) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 140749837393976) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3219847) (lf 17180639264) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 139650057355316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178595533) (lf 963883575726997582) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 6051207673089068548108) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 16912523388) (lf 1153040263674527792) (lf 3825475609)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 1135026961187274842) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020088509751603462204) (lf 792711606051405838) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88255274378863047984037892) (lf 1135020364855738446) (lf 107758448508996) (lf 88255274378863047984037892)) (node (lf 1441185969377509408) (lf 9298140896832749518900) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003074085041039229124) (lf 124804905287706) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293463) (lf 1044939577087213588) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3342681) (lf 140748628738080) (lf 1384583)) (node (lf 103915460010125) (lf 8412634126500250615852) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 9371909862027747311674) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211047) (lf 127555966099516) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027202705) (lf 11543814188) (lf 882795693092667428) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 117660227125306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 1026933972792016974) (lf 6107619411) (lf 6107619411)) (node (lf 8389566565) (lf 1153011673955860492) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269899) (lf 981883680853491719) (lf 1044939579503132728) (lf 1269899)) (node (lf 9224227824150619963546) (lf 7527091336166825705524) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 124803965255692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358887615) (lf 1153030365788028942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 56628540153895) (lf 1080981567373705302) (lf 140751447752784) (lf 56628540153895)) (node (lf 97926681079912863791333380) (lf 7600977392753112088630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 15571116064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309861) (lf 140747554947094) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 828744800982728726) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 8486466144289054965814) (lf 127008023060679) (lf 127008023060679)) (node (lf 1007727) (lf 1022420481317765168) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 3539301) (lf 855787287454646304) (lf 10403029131)) (node (lf 131953275011240) (lf 963864886311043116) (lf 131953275011240) (lf 131953275011240)) (node (lf 44535523106831) (lf 8855365009061525962828) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 127558584156230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10182981044251920580612) (lf 12214255621) (lf 828759094633889840) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 119860592590926) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632852) (lf 1135033558256894036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986667575) (lf 666610812324053006) (lf 7986667575) (lf 7986667575))) (node (node (lf 103364428988556) (lf 918836587625283642) (lf 140749837156408) (lf 103364428988556)) (node (lf 12685058221) (lf 8043699249423435006004) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188270158) (lf 1022418280415428628) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3178761) (lf 891794094777696276) (lf 3178761) (lf 3178761)))) (node (node (node (lf 172037) (lf 3227973) (lf 792718200034033690) (lf 172037)) (node (lf 11611234467) (lf 6862999537914772619308) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 1135007169977974838) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 1130507972423172152) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 3391859) (lf 140750642249760) (lf 13758472331)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074416656526) (lf 981896877006602316) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974965) (lf 6789041407241773760524) (lf 974965) (lf 974965))) (node (node (lf 14429642899) (lf 14630821978) (lf 1153025970023153712) (lf 14429642899)) (node (lf 8120639543) (lf 125358687682646) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 9371981935014948159574) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 882783596853854222) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 140753059151932) (lf 11208532131)) (node (lf 4228358193) (lf 1026919677798547508) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 1022431474689376278) (lf 1859747) (lf 1859747)) (node (lf 3293455) (lf 792714904586289172) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204807) (lf 3244369) (lf 7674737332057157451802) (lf 204807)) (node (lf 97318390292645) (lf 7527109346167288709164) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 9298086856935755857978) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 1022424880169648188) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 3441021) (lf 792723700545093668) (lf 5435957263)) (node (lf 101716973740197) (lf 12214501430) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 1135020364117213262) (lf 14027448465) (lf 14027448465)) (node (lf 2023603) (lf 738667307118886924) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 17046741118) (lf 140753059053616) (lf 14563877015)) (node (lf 32439015923739) (lf 139653278580836) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691760790363645214744) (lf 9372026978707803340900) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606910140) (lf 7010591488410552565774) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125905692565667) (lf 119855827861588) (lf 1044949476047454278) (lf 125905692565667)) (node (lf 13356277955) (lf 9371972909123995729972) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 124806381305888) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 127553281687572) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1384581) (lf 3473755) (lf 882802288551657504) (lf 1384581)) (node (lf 6936768500368374268044) (lf 9371864818334892130348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 981886981401952314) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 140754334220348) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 819749699107340332) (lf 1153035864822644772) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 131953878499386) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 9372026966613175435342) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 7231916387398939181068) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 1135006071070359604) (lf 882806688208945208) (lf 14698111123)) (node (lf 4094124085) (lf 8043600170231632674868) (lf 4094124085) (lf 4094124085)) (node (lf 137453652033738) (lf 1022420478901846028) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153061709118554302) (lf 1153035863346249742) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10847144912192639614982) (lf 1080983766396960858) (lf 15570026588) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 8855355989767643299894) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 1022420480512458788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260711) (lf 7305649325995941199894) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 846759199492243478) (lf 1138823)) (node (lf 11879653541) (lf 112161729380396) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 8412697182392592056374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1007659) (lf 1022425978875985968) (lf 1007659) (lf 1007659))) (node (node (lf 11476787339) (lf 3457383) (lf 127555965780000) (lf 11476787339)) (node (lf 1080961228892078224) (lf 8855419034664868462636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 100949364644900102929465414) (lf 981896874993287244) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347121) (lf 127558584303704) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147925139) (lf 12483338298) (lf 7010609521500759752752) (lf 12147925139)) (node (lf 135802505322647) (lf 13825409102) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587159) (lf 138546787582036) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1153002877996924942) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819062927) (lf 963872583764852794) (lf 7969876248729490063420) (lf 12819062927)) (node (lf 1135011022429913260) (lf 9298077846437966217268) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2097368) (lf 1022431474555158548) (lf 2097368) (lf 2097368)) (node (lf 3293449) (lf 127553281196052) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1220741) (lf 3162439) (lf 127553683849242) (lf 1220741)) (node (lf 12550758539) (lf 8043591158634331406380) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 918836584202731578) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 101161714286648) (lf 1663147) (lf 1663147))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 114355383959584) (lf 7527046280383705464964)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434573) (lf 9298185946023162839116) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 6493920523659648335884) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 15435874309) (lf 1153029268558086192) (lf 1253401)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068102) (lf 8486529214475047567450) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 140747018076174) (lf 2056379) (lf 2056379))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 936853182272372798) (lf 12013887651)) (node (lf 4228259873) (lf 1135006070466052148) (lf 4228259873) (lf 4228259873)) (node (lf 13134604257418382426148) (lf 127558583762966) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227925) (lf 7231952420594004721684) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3424597) (lf 882795691481792544) (lf 335889)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 1080966172667183162) (lf 14698537163) (lf 14698537163)) (node (lf 16175177901) (lf 1022431477239513148) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 3359103) (lf 828752497564123172) (lf 3288604689)) (node (lf 103916265447589) (lf 126456051843126) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 8855401038958056620110) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 855760899175350284) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 837768495663366196) (lf 7674692312553558081592) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 139653412798566) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374549144) (lf 1135033558257041510) (lf 119311374549144) (lf 119311374549144)) (node (lf 69826438225983) (lf 1044936278149627918) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125906229469349) (lf 9060679764) (lf 127556637130822) (lf 125906229469349)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 124807186710560) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 792716001010778134) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646737) (lf 3162463) (lf 96763331870752) (lf 1646737)) (node (lf 8707709974640019669132) (lf 9371873825534146887724) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1026922977675739194) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194319) (lf 140752723623998) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 927836090298646572) (lf 1153018272770555942) (lf 12013707411)) (node (lf 31339772796967) (lf 113263388508236) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380672499858) (lf 981902372551442516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443547829) (lf 1153018271025725452) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627475) (lf 918834388602028086) (lf 7674737348549831868472) (lf 12550627475)) (node (lf 68723570860085) (lf 9371765743541136310324) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 140752723214348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067249) (lf 140747018567694) (lf 17249067249) (lf 17249067249))) (node (node (lf 127005875298467) (lf 1144034161046044762) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 927841584434233398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992019110461640) (lf 127558583877668) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440941) (lf 6789149499130388987926) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 7674638250666331865110) (lf 155655)) (node (lf 1384489) (lf 1144046255808168048) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 927841586850152502) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992018976014504) (lf 1022425978204897318) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1138699) (lf 3342687) (lf 882806686598234144) (lf 1138699)) (node (lf 7583703085) (lf 94566053740588) (lf 7583703085) (lf 7583703085)) (node (lf 936861435992506508) (lf 1135009369001230394) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792662171728) (lf 124807723860036) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013756563) (lf 94567060668460) (lf 1044943976341749798) (lf 12013756563)) (node (lf 34638307581975) (lf 126457528238156) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995624981) (lf 1026940568519524436) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 1153024868095590412) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094669) (lf 100064618807350) (lf 1044949475107930168) (lf 10403094669)) (node (lf 68723570810925) (lf 8043618184630142189620) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846287667276) (lf 1022431474152505358) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3227907) (lf 6789077440436839301140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1044943975268007958) (lf 1335435)) (node (lf 15637881001) (lf 125355869110316) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 9371927874227233570870) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 127558583975984) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 3285391) (lf 127556100014112) (lf 1155085)) (node (lf 3959873587) (lf 9371972904725949218860) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967751) (lf 1135019264605585484) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419117745) (lf 17180680284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10256777027746147745798) (lf 13691314252) (lf 846773493277622320) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 15301640276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 981902374564741206) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988264583224) (lf 7305586271203111387150) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12751913102) (lf 1144016568994218042) (lf 936852082760745020) (lf 12751913102)) (node (lf 69823216705591) (lf 8412643138097551884340) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491)) (node (lf 3260685) (lf 738671708923527188) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3342663) (lf 1153018271965249562) (lf 319495)) (node (lf 33538393350157) (lf 6863008545114027376684) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 9298077849736501100602) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 127558584041528) (lf 7584194637) (lf 7584194637))) (node (node (lf 13892722831) (lf 3473785) (lf 15570010144) (lf 13892722831)) (node (lf 33538930286613) (lf 131953475846196) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396716465226540187664) (lf 1135019264605880396) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 1044916486805815308) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797333) (lf 1089656) (lf 1044949474571059248) (lf 2214797333)) (node (lf 833265998702641304) (lf 14630715482) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108003719927611542) (lf 1035947769116541018) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020088513050675216444) (lf 7305658328797149446158) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 55528894308389) (lf 1080977169327194190) (lf 1044943978355015748) (lf 55528894308389)) (node (lf 1441185969646010416) (lf 8412697181293080428596) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644005) (lf 1022420479841370138) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211543) (lf 1153022669609173012) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 828753594659684384) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 918828887621337132) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 8412679170193105797178) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 138001326506044) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 3506559) (lf 1044939578160955428) (lf 14026940559)) (node (lf 134702591025301) (lf 112162668904506) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 981897976518230094) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 140746883858444) (lf 8121131109) (lf 8121131109))) (node (node (lf 1270064576834265106) (lf 963869285229969460) (lf 7674701319752812838968) (lf 1270064576834265106)) (node (lf 105015911276699) (lf 17046683768) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398212635) (lf 1144052852273938552) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457101795695841518534718) (lf 1153029266276384782) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113556504708) (lf 981902375437156438) (lf 972891875030270032) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 837769594302578742) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 124809065988128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195173) (lf 82469546360854) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 7231952421693516349462) (lf 548875)) (node (lf 3288670245) (lf 1144052852273938437) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768159698950) (lf 1135007169977679926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893003) (lf 828759095103651888) (lf 893003) (lf 893003))) (node (node (lf 2885902347) (lf 3424613) (lf 101161378447392) (lf 2885902347)) (node (lf 132503030833321) (lf 8412679162496524402732) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062963875027648652) (lf 8043708269816829296716) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419363561) (lf 1022435875957178438) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801122323) (lf 12080021509) (lf 7231952435987167510576) (lf 46732801122323)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045637) (lf 125352379449428) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523800631) (lf 1153035863212032012) (lf 8523800631) (lf 8523800631))) (node (node (lf 10335977612) (lf 1144014369836744758) (lf 1153040264211398712) (lf 10335977612)) (node (lf 12685107373) (lf 9371783757939645825076) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 124804502126612) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 792714901499150356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3490115) (lf 82469681070102) (lf 1597603)) (node (lf 3959775267) (lf 138550008840236) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 9298194941127789690934) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 1022420481854636088) (lf 2056431) (lf 2056431))) (node (node (lf 9887797121270329483268) (lf 3457393) (lf 107758314094624) (lf 9887797121270329483268)) (node (lf 12282405043) (lf 1135001672419835948) (lf 12282405043) (lf 12282405043)) (node (lf 131405532684431) (lf 8412697194487219961932) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107209818288) (lf 17181769955) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14429659287) (lf 1089620) (lf 855780692398161968) (lf 14429659287)) (node (lf 3825655861) (lf 16912449620) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9298185951520720978006) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 792711602964267022) (lf 1024123) (lf 1024123))) (node (node (lf 3422855203) (lf 981896878013235276) (lf 127555966042172) (lf 3422855203)) (node (lf 17114325175) (lf 9371873829932193398836) (lf 17114325175) (lf 17114325175)) (node (lf 1876195) (lf 1022420479572934678) (lf 1876195) (lf 1876195)) (node (lf 3211535) (lf 7010555462912068419604) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3457359) (lf 1153022670011826202) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 819749698234925100) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 8486430117691059191866) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 855787289937690684) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140973581) (lf 3375485) (lf 6936768495413189017636) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 102266795671606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 981897974504915022) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007219) (lf 6789077436038792790028) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 16912449543) (lf 127555160735792) (lf 5972959257)) (node (lf 33539064422427) (lf 131956697071716) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882121) (lf 1144034160576233562) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975724) (lf 1044931880103051278) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414891845003001860) (lf 1144027564110495822) (lf 140750642446404) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 9371927873127721943092) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229092) (lf 127558583795738) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 7674728321559367811092) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3359067) (lf 828759092217905184) (lf 1646727)) (node (lf 130304812884133) (lf 8486421102795223040044) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 8412697184591615311930) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 127558584074300) (lf 8523751535) (lf 8523751535))) (node (node (lf 1204243) (lf 11543830572) (lf 891802892347424804) (lf 1204243)) (node (lf 9002857885867424759972) (lf 119859250413626) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586627) (lf 9298185947122674466894) (lf 6107586627) (lf 6107586627)) (node (lf 8389566549) (lf 6789149493632830849036) (lf 8389566549) (lf 8389566549))) (node (node (lf 1532059) (lf 981883683873701940) (lf 1153025970560024632) (lf 1532059)) (node (lf 9224218816401005428890) (lf 7600878312461798129716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608357357895706) (lf 1022413881831981068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619886) (lf 936826793993306126) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10846928731713944436742) (lf 117656804851798) (lf 127557308235856) (lf 10846928731713944436742)) (node (lf 97926681115941660810297348) (lf 7896125297933001785398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 17181728800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162407) (lf 6789140491931134230550) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 828744801116946454) (lf 1138821)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 8855401025763917086774) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 855780692867924016) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3359079) (lf 936852081955274784) (lf 11476770955)) (node (lf 1080961228892078224) (lf 9371909854331165917228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 61029271347279) (lf 927853681478058060) (lf 61029271347279) (lf 61029271347279)) (node (lf 141303419347177) (lf 127558584238160) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840614172431630340) (lf 12214902838) (lf 828759094768107568) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 125358150811726) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974708232082422267924) (lf 1144040757645852756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 6493920524759159963662) (lf 17114783975) (lf 17114783975))) (node (node (lf 12617678988) (lf 927843786880041018) (lf 140753059119160) (lf 12617678988)) (node (lf 139100905971885) (lf 8412634130898297126964) (lf 139100905971885) (lf 139100905971885)) (node (lf 17248755921) (lf 846758100450377748) (lf 17248755921) (lf 17248755921)) (node (lf 3211529) (lf 936830091722489876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 303109) (lf 3260741) (lf 882790193923620890) (lf 303109)) (node (lf 12550774955) (lf 7527082324569524437036) (lf 12550774955) (lf 12550774955)) (node (lf 14564270279) (lf 1144014369366933558) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 1022424879901212728) (lf 1859755) (lf 1859755))) (node (node (lf 11611021453) (lf 3424627) (lf 936857579513495584) (lf 11611021453)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 1071971074416623758) (lf 9371927886321861476428) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958547) (lf 7674485122781442850828) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 14630838362) (lf 7674728336952530599984) (lf 118209782145171)) (node (lf 8120639541) (lf 126458199326806) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 1135024762164019286) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 936826793187606542) (lf 2072827) (lf 2072827))) (node (node (lf 12013838499) (lf 1080976069815566412) (lf 882809986743828542) (lf 12013838499)) (node (lf 4228358177) (lf 1035926877187506228) (lf 4228358177) (lf 4228358177)) (node (lf 1876069) (lf 1022435872735952918) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 1153018271562596372) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335879) (lf 3260753) (lf 1044949473094664218) (lf 335879)) (node (lf 103915728511147) (lf 7600896322462261133356) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 9371873833230728282170) (lf 14698520779) (lf 14698520779)) (node (lf 16175177957) (lf 891816086956720188) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 3473789) (lf 1044931881579446308) (lf 2214731789)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178595473) (lf 1144027563506171982) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056403) (lf 747674506507845644) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 17046683655) (lf 7010609525898806263864) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 131956831289446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 1135032458745413732) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054703804) (lf 7305739393590442262542) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229436579) (lf 125353251864660) (lf 1153035867104346182) (lf 125906229436579)) (node (lf 13624713411) (lf 9372026952319524274228) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 101161713991712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3277083) (lf 140747421220884) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1646725) (lf 3490139) (lf 891809487940616224) (lf 1646725)) (node (lf 8707709976289488486564) (lf 927836086876094508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 9298140900131284402234) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 1022431477373730878) (lf 8523735119) (lf 8523735119))) (node (node (lf 3422773267) (lf 819749699241558060) (lf 140748494962724) (lf 3422773267)) (node (lf 9002857885867424645268) (lf 12483231802) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1135020364117508174) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7674638245168773726220) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 1144013270325116980) (lf 882806688343162936) (lf 12550627467)) (node (lf 4094124077) (lf 8486322028001467220020) (lf 4094124077) (lf 4094124077)) (node (lf 137453652033690) (lf 1022424876948422668) (lf 137453652033690) (lf 137453652033690)) (node (lf 1148555360443678910) (lf 972855591146553358) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 100616656707747) (lf 119855828107354) (lf 17180639324) (lf 100616656707747)) (node (lf 918844288368394372) (lf 918834387595395126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404841) (lf 1022424878559035428) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 7674584207470803320854) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1153024868766679062) (lf 1204359)) (node (lf 12416524453) (lf 113261241024556) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 8486484158687564480566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3359083) (lf 140750105313312) (lf 13624270987)) (node (lf 1466419) (lf 981879284820557868) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1026932871938080844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 140751984681048) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147957909) (lf 12482723847) (lf 7231970450385677025328) (lf 12147957909)) (node (lf 135801968320663) (lf 138552290541646) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 139646433427540) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 675618011578810382) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819030159) (lf 963872583899070522) (lf 882808887232200764) (lf 12819030159)) (node (lf 1564735) (lf 9371864822732938641460) (lf 1564735) (lf 1564735)) (node (lf 2097360) (lf 1022435872601735188) (lf 2097360) (lf 2097360)) (node (lf 3326217) (lf 140747420729364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3211591) (lf 6789194537325686030362) (lf 1351813)) (node (lf 837764100167843978) (lf 8855247897879028072492) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638012101) (lf 8043699252721969889338) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 124806918537272) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3375481) (lf 114355518177312) (lf 1171471)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 62127843434569) (lf 9371972922318135263308) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 6789068428839538032652) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 15436128358) (lf 891809489551409200) (lf 1677910037)) (node (lf 101717107974297) (lf 139652339056726) (lf 101717107974297) (lf 101717107974297)) (node (lf 972895731106496662) (lf 8855464095949909688410) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 6789140487533087719438) (lf 2072701) (lf 2072701))) (node (node (lf 8338730055520019054755) (lf 1144026464598868044) (lf 1044949475510583358) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 1144013269855010868) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 124804904779802) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 7674674278363839266836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3473749) (lf 891802890870751264) (lf 598033)) (node (lf 103915460059277) (lf 837764096744439852) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 102262635135034) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 972880880249536572) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436088337) (lf 3383707) (lf 1044936279626022948) (lf 5436088337)) (node (lf 103916265447573) (lf 131953610063926) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027432081) (lf 963883578008715342) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 882782497342226444) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 837768495797583924) (lf 846777891189915704) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 16107110512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 1144040757646000230) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 1153022669206519822) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 138547391594580) (lf 140750776664134) (lf 125906229502117)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 124807320944672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 828744798566613014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384601) (lf 3211615) (lf 127555160375328) (lf 1384601)) (node (lf 8707709976289488437388) (lf 963864884029325356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 9298185936127558189114) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 1022425980218163268) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 94567060373548) (lf 1044936279760240678) (lf 14161191059)) (node (lf 34638441930791) (lf 13690896460) (lf 34638441930791) (lf 34638441930791)) (node (lf 51133264076883) (lf 1026938369496236116) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908639412) (lf 7010591487311040937996) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14698111123) (lf 100064618512438) (lf 7969885253729721565240) (lf 14698111123)) (node (lf 68723570860077) (lf 7527109350565335220276) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294605) (lf 124804099473422) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050865) (lf 127552879050766) (lf 17249050865) (lf 17249050865))) (node (node (lf 819747502366670982) (lf 1144034161180262490) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026932878649892996) (lf 7896134305132256542774) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461608) (lf 140752723410980) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548871) (lf 3277107) (lf 792716003963699222) (lf 548871)) (node (lf 2751782949) (lf 138547525812344) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 9298086854736732602422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1022431475763118118) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3514795) (lf 891813885987192864) (lf 1006739467)) (node (lf 7583703081) (lf 1135001672419541036) (lf 7583703081) (lf 7583703081)) (node (lf 8707800064226900869260) (lf 1144016568390189114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171696) (lf 127558584139844) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161240211) (lf 1144008872278605868) (lf 140748629180454) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 131955086458956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133264076869) (lf 119854821228628) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 855760901188861964) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845205) (lf 1135007169977434117) (lf 1153035866164822072) (lf 12684845205)) (node (lf 103916399665325) (lf 8412553066105004310580) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938767) (lf 127558583697422) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260675) (lf 1044917586854330388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3408193) (lf 936831192174034966) (lf 1597579)) (node (lf 1400875) (lf 126455380754476) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 9371972910223507357750) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 140752723509296) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 140750239547424) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 1035922480349102124) (lf 3959840803) (lf 3959840803)) (node (lf 114912858267791) (lf 1144026463994544204) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107210014928) (lf 15571116126) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 84023517546404981246148614) (lf 13825515598) (lf 1044938479454617648) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 15435874388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 9298140915524447191126) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466033208) (lf 675618015739559950) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 158331889188880) (lf 112159246417996) (lf 1153035866433257532) (lf 158331889188880)) (node (lf 12819325111) (lf 8855364995867386429492) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875)) (node (lf 3293453) (lf 1044925283435839508) (lf 3293453) (lf 3293453)))) (node (node (node (lf 581639) (lf 3375437) (lf 6936804518712649908250) (lf 581639)) (node (lf 33538124849165) (lf 7527091331768779194412) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 9371864826031473524794) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 140749837197368) (lf 7584194605) (lf 7584194605))) (node (node (lf 13892706443) (lf 3539321) (lf 17180622880) (lf 13892706443)) (node (lf 31339638464533) (lf 12080578612) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 1144026463994839116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023669) (lf 1153002877862707212) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 1106040) (lf 1153035865627951152) (lf 3825410069)) (node (lf 101717040758936) (lf 138553095848026) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777753) (lf 9298194960918998990938) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 1153012773601722382) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 55528894341157) (lf 113258758340686) (lf 1044949475913236548) (lf 55528894341157)) (node (lf 1441185969646010400) (lf 8855419039062914973748) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 128108474179749) (lf 1022424877887946778) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227927) (lf 846758099980615700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3227993) (lf 882796790993436704) (lf 1187975)) (node (lf 130304812916909) (lf 7896125292435443646508) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140427) (lf 8855401027962940342330) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906480301) (lf 103360737558588) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 3539327) (lf 7305793448880598712356) (lf 11879456909)) (node (lf 103915996881045) (lf 113262180548666) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 9298140911126400680014) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 7674584201973245181964) (lf 8121131093) (lf 8121131093))) (node (node (lf 1270064576834265098) (lf 963869285364187188) (lf 855785090444673080) (lf 1270064576834265098)) (node (lf 9224227824150620029098) (lf 139654889193596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909840411) (lf 138001326563388) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358953199) (lf 891790797719519246) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412526040113757855876) (lf 981902375571374166) (lf 114355518275664) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 9297996782744185028662) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 15234465824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227941) (lf 82469680578582) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 7674674279463350894614) (lf 286739)) (node (lf 3825541157) (lf 1144052852743716988) (lf 3825541157) (lf 3825541157)) (node (lf 118211393167559) (lf 1144014369366638646) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971))) (node (node (lf 5033385995) (lf 3457381) (lf 127555697311776) (lf 5033385995)) (node (lf 132503030833297) (lf 8486466138791496826924) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695823) (lf 8412643151291691417676) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 124807858061382) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 46732801155093) (lf 12080685108) (lf 7305739412282139934768) (lf 46732801155093)) (node (lf 105015777091751) (lf 13825114190) (lf 105015777091751) (lf 105015777091751)) (node (lf 51132995510293) (lf 1135032458745249876) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 140746884349964) (lf 7986798679) (lf 7986798679))) (node (node (lf 12617728148) (lf 1144014369970962486) (lf 101161378742328) (lf 12617728148)) (node (lf 139100906021037) (lf 7600977391653600460852) (lf 139100906021037) (lf 139100906021037)) (node (lf 1576312102422495310) (lf 1022407285298987028) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3547567) (lf 828743699054985236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 127553415905302) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 139649520484396) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 9371981917422762115126) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 855785090914435128) (lf 1958091) (lf 1958091))) (node (node (lf 9731940491) (lf 3482023) (lf 107758448312352) (lf 9731940491)) (node (lf 12550840499) (lf 1144008871808794668) (lf 12550840499) (lf 12550840499)) (node (lf 1071971074416656582) (lf 8486484170782192386124) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445818464106941382832) (lf 639588115048153100) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 118209782161559) (lf 14362386518) (lf 855780692532379696) (lf 118209782161559)) (node (lf 31339772813353) (lf 17046683732) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 9371972927815693402198) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 828740400520101902) (lf 1040507) (lf 1040507))) (node (node (lf 3422871587) (lf 1026932874152804428) (lf 140750105575484) (lf 3422871587)) (node (lf 139650796044470) (lf 963869282075836468) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 1022424877619511318) (lf 1892579) (lf 1892579)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3178833) (lf 846761398515499034) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 9297978762848117375020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521091) (lf 8855364999165921312826) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 1022421581634715708) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3391869) (lf 7231916400593078714404) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 112162400469046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027448521) (lf 1026933971449708622) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 1044917586317459468) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 16912539772) (lf 140749300269104) (lf 10268893333)) (node (lf 34638576115739) (lf 15301804132) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865737) (lf 9372081016405773746266) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445872513900345131196) (lf 1153018271159943182) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517145063587) (lf 117656670355540) (lf 140753059217476) (lf 99517145063587)) (node (lf 4765294659) (lf 8855464075059188760628) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 124805575901216) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162395) (lf 882786897133862932) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3391835) (lf 846773490995822624) (lf 1187973)) (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625501773) (lf 8486484160886587736122) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 140750105632828) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 810742499852582956) (lf 936838888621211684) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 125356808634426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107586579) (lf 9371972923417646891086) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 6789194529629104635916) (lf 8389566517) (lf 8389566517))) (node (node (lf 1794203) (lf 1080962875676033076) (lf 7674728341350577111096) (lf 1794203)) (node (lf 9224227823600260169882) (lf 819754093865517108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584816600607743361050) (lf 1022418279878557708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099734106302) (lf 936826794127523854) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144904496058220550) (lf 1135024762902249558) (lf 140751447769168) (lf 10847144904496058220550)) (node (lf 125907571876035) (lf 8043699250522946633782) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 1022418281489170468) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 6936714444521079078934) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1044936278686498838) (lf 1204357)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 9298122883533751631926) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1022421580829409328) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3408231) (lf 103360267517984) (lf 13624254603)) (node (lf 131953275011216) (lf 8412697176895033917484) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232238784527) (lf 9298086866831360507980) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856721) (lf 140752723771472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645284720644) (lf 12214255623) (lf 1044936280431329328) (lf 10182981059645284720644)) (node (lf 100617327796375) (lf 126457662455886) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 131949449314388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 7231790287708884205582) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111055) (lf 102263507550266) (lf 855787289467928636) (lf 10403111055)) (node (lf 16980091061) (lf 8855355988668131672116) (lf 16980091061) (lf 16980091061)) (node (lf 17181638864) (lf 1022420479438716948) (lf 17181638864) (lf 17181638864)) (node (lf 3227913) (lf 972858889278324756) (lf 3227913) (lf 3227913)))) (node (node (node (lf 565253) (lf 3293509) (lf 891797393312579610) (lf 565253)) (node (lf 11611234443) (lf 7600869300864496861228) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 9372080996614564446262) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 1022425979412856888) (lf 2056395) (lf 2056395))) (node (node (lf 13758505101) (lf 3473779) (lf 108857959956512) (lf 13758505101)) (node (lf 12282388643) (lf 112162266251316) (lf 12282388643) (lf 12282388643)) (node (lf 1071970524325265550) (lf 8855464088253328293964) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958515) (lf 1152999579327774732) (lf 958515) (lf 958515))) (node (node (lf 14429905047) (lf 15301910628) (lf 882802290162434096) (lf 14429905047)) (node (lf 8120639529) (lf 131955757547606) (lf 8120639529) (lf 8120639529)) (node (lf 118211661586583) (lf 1144031961552978006) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 78071634067470) (lf 2089211) (lf 2089211))) (node (node (lf 11476983971) (lf 112159246712908) (lf 1044942878440718398) (lf 11476983971)) (node (lf 4228325425) (lf 1080962874132299828) (lf 4228325425) (lf 4228325425)) (node (lf 64328208785445) (lf 124804636835862) (lf 64328208785445) (lf 64328208785445)) (node (lf 3178773) (lf 6936804515414115024916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598023) (lf 3342673) (lf 828752495148040224) (lf 598023)) (node (lf 97318390292621) (lf 837764094328520748) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 981886979388637242) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 1022425979681292348) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 3506557) (lf 1153018272636338212) (lf 3288473613)) (node (lf 103915996995733) (lf 119858981978166) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432137) (lf 8043744299713359953998) (lf 14027432137) (lf 14027432137)) (node (lf 2056371) (lf 792710503452639244) (lf 2056371) (lf 2056371))) (node (node (lf 14563877013) (lf 17046757502) (lf 7231970454783723536440) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 15436021862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1144039658134372452) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7674674275065304383502) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 126452897726548) (lf 972886377472131142) (lf 99517413531813)) (node (lf 14161584323) (lf 1135006070466347060) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 124806918242336) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178785) (lf 127553281703956) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253521) (lf 3539291) (lf 936845484885409824) (lf 1253521)) (node (lf 8707655931444491223180) (lf 8412643133699505373228) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 9371927876426256826426) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 138001460723774) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 918828890909671468) (lf 7674638259462424887334) (lf 10134659219)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 1144027563506466894) (lf 14698569923) (lf 14698569923)) (node (lf 16980549861) (lf 792710506405560332) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 1144013270459334708) (lf 1044942878038065208) (lf 14698111115)) (node (lf 8389107771) (lf 8855256909476329340980) (lf 8389107771) (lf 8389107771)) (node (lf 137453651968154) (lf 1022431474018287628) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304359002353) (lf 1153040261392826382) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 127004935774371) (lf 1135026961187028997) (lf 17181769820) (lf 127004935774371)) (node (lf 8412634141899923931268) (lf 9298077847537477845046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 1022425978070679588) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162411) (lf 738672808435154966) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1153025968278323222) (lf 1335431)) (node (lf 15637749925) (lf 11543412780) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 8855419040162426601526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3391851) (lf 936853181466918944) (lf 11476885643)) (node (lf 3691421747) (lf 9298140892434703007788) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1035940071327039564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314385) (lf 140752723837016) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 810731505810817156) (lf 12483354682) (lf 7674692308155511570480) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 139651802185806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65427317923927) (lf 1144052852273938516) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577650871) (lf 6051207674188580175886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10335993998) (lf 981886982408585274) (lf 1153029269363392572) (lf 10335993998)) (node (lf 4228341815) (lf 927840484922605620) (lf 4228341815) (lf 4228341815)) (node (lf 17181638864) (lf 127558583746580) (lf 17181638864) (lf 17181638864)) (node (lf 3178765) (lf 6493992585651732906004) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3227975) (lf 6936768489915630878746) (lf 1613957)) (node (lf 1417261) (lf 810742498980167724) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 8412634134196832010298) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 101163324899384) (lf 1941613) (lf 1941613))) (node (node (lf 1215980696489771014) (lf 3408249) (lf 127557308121120) (lf 1215980696489771014)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 1035940072535146572) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 15435874311) (lf 1153030368069730352) (lf 2214797335)) (node (lf 833265998702641304) (lf 125358956118106) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108004270019068054) (lf 1026940569861783642) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 68727329366077) (lf 1044925283033186318) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1351717) (lf 113258758045774) (lf 104459913625662) (lf 1351717)) (node (lf 4094107681) (lf 8043744285419708792884) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132933) (lf 1022413882771505178) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293461) (lf 7969822183543728963604) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335897) (lf 3490133) (lf 936838887815544864) (lf 335897)) (node (lf 103915728511141) (lf 9297996777246626889772) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504387) (lf 1135009369000935482) (lf 14698504387) (lf 14698504387)) (node (lf 15906676941) (lf 1022435875286089788) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 3408255) (lf 1153022670682914852) (lf 5436219409)) (node (lf 134702859493557) (lf 12214796342) (lf 134702859493557) (lf 134702859493557)) (node (lf 16174948553) (lf 9298122896727891165262) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056518695862450) (lf 936825693675978764) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707979) (lf 918833288956182580) (lf 846777891324133432) (lf 50031738707979)) (node (lf 105016045559987) (lf 138554572243056) (lf 105016045559987) (lf 105016045559987)) (node (lf 52233044189267) (lf 9372081023002843512934) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902529086) (lf 1153024868229808142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6641602578041397330052) (lf 138547525812308) (lf 127556637147206) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 7600896327959819272246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 124807723647008) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293473) (lf 882787994900365334) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1646745) (lf 3244383) (lf 140749299908640) (lf 1646745)) (node (lf 1450033) (lf 981879282807242796) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 9371972912422530613306) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 1022431477776384068) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 963864887317676076) (lf 1153022670817132582) (lf 10403111059)) (node (lf 34638441930775) (lf 117661435084876) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972369477) (lf 1035945568885194836) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 7674674273965792755724) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 981884783251111990) (lf 891813887597920312) (lf 12550627467)) (node (lf 4094074925) (lf 7600896326860307644468) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605909) (lf 1022413881966198798) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304291885296) (lf 140747018584078) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 1035920284480454790) (lf 1144039658604183652) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 8043708257722201391158) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 846767996055027750) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522861) (lf 6789194535126662774806) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p36944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d8633b85eaa6bf48dc412535d86e20f129adc38d04f54d66457888ea6af19c42ea479791761e5c032535590ae069c41187e0a65f13149978064a663019499881c8a6a71bac32485a505e20bbc0df83710b761d0c9a8c88d1186234a9a7c15101054d3629981a4a69721943e1c8c90f8522ce46888b30d891e663cc8064a693069c99dd33b0f8d1ee646587b8a68f4cdc3ca47a181de04920b3c1670f414d162708082a6870e845b34815918620529a0c6f3267f230c45ac8b50d89202e468880aa67b1f5c3d5c8c90f55219e433933b91761f6a991d33b2646349a99dc5890b1a339a99cc3a107462f9a431c70f0a52218c2ea533791961e8299ac13706494cce05a827899b316242c58cd8a6631f943ca47998f32044c45287bca4ef019493b8868a65f1e5c45d8852a65b088414847e791761f9a995c0e501054ca62be8d0ea64f48141e2532582b2020a991c58b19bd4c86115837d06b14c7e90386ed0c1a1d0298ec4f107b6106a98dc7390d02116c3ba86d10ae54c3639c85770aea18bc986531982da48361c6920ca62f0af415d92b2a62b1cdc38a867d0edd4c4e115822d039121864618860a62303ac04148219056208244dc8af11354a1639983a52509236e46d88170ebf1cbc3af86bf06a94c3e91b88cca61b1b443ba530b8c4a18841d691fca6131ccc1cf9284a60f1c24338875ca60b18cc36c8578a60710142ea51fba3f64c061108348a5ff114424152fd887a020a95bc73b23fe0db490082bb057a4ada97dc7d70f9f23243e752f9a4ee01928ffc73b0c7608e411d91fea5ef13ac29552f58bc618023c8c7910ff14bce32c86a6a5e319b43ae48a19142187a977c6790ed94bb63a886cb0ae54bae38b876ca56b1cb438587608af71cec36e82bb057a4ad42bd48cf8e7605e42bb85750c761b741b7478b8f16233a974c2b525214b9e32d92e589b61222971c73d0efd4b860b692d0a5bb199c96e52df846a0e3496ec0b904f121b646e886c8ec71cbc3b152db8cea1d8a916c73b24594b6633c8772a5af0f2496ac8cf11a2209a969c70d0ec14a2639d82b525114b4639d82b5074e0da2967c73b07561dd214bc22305210a4e14b80790525150e38f8137065114f62a186d10a794b3622e8459005d4b2e397874125934a3c963c72f0e1219c43af45d98b4e1762962c5af0cfe106438d85eea537114494d52c38dda2ee23a5c64f0dda1d2a960c2190426173244ec791113a187a43ac5af0b6607fa3c6c78d10e94afe3278581257b162c39792bb0e8223343c8886d11b620a295dc58b089a19d439786b30d6a1d749198568a573234443752b788c24ad622f802ea567115c229802ea5631d74919d23310dd4abe05083dd020e00ba956c2850d0d4aae44c88e0a55316c42d9802ea54f1c2c2c6875c909322bc42452a58cc61d4a951c17b02fe00ba950c687253f233c46888a8a53b480c453529b8cce496a94cc4e90afa15a2941c6270b5e4a0c2e684110d8e17a294bc66d252b1cbc3af52838c4e114422c9282a52716b4330925aa5231c7c09b8322a51f49ec46d528d8dba151244cc8c311310d0e1a1861e90c7226c4578862a517039c14c5289874e0d9a943c0b904f54a161528354a5070fd42e7475d8e5e1d72940c4b90d09211e43688dd108d49fe0ac8348a4fb21b493dc8dd119949e607b811e83fb01340fe5277914a1e622eec04d0bba07fa17ac03d042606cc0f142eb85d61b3417a5275809a08540fe52738f72059e46587d882cb13c42ba40fd82ce00240b240fb81fa03ec36f5271855e0d9a937c2ad064549b683e8211211d49ae01d8155010549a62f1843724a517962d785e50c79499e0d981e0a4cb013c1ec84510835498e026823303fd42d6858842b217d42a68548427084a42aa854d0b5085642a2930c65f0cb217fa92fd0b9084a42c292ec1b70479496e39d82350c794966228863ca4af0034000850f07d1494e0269252a4ab013410b8082a4a70804016841ea4a3013c21b8082a49f099414d524d8b5e1cdc38a86dea4971a841a3807f0c054926220869f0c051f9646587e4a48b084c9225247801600040e4864d0399491602681b30401490e0268215040520ee464883aa483135c041523f8e6a197437b874ea47b1104041523ba43e1d2491cc8cd0f22205c45883550c321b1290fc6090c1e1b141aa88b51186206a0c0c739243d05f60be8181005d48de46e8816a46b1cbc152870d06ba486c3af52338f16237a90ac5a50de6193490a5231865a0f1a917c1370a7d172e2d685caa45b0da41b586cd0c521d52915c71f0dbd48a60df827f0495489e13f824c90531cbc33a844d0eba1af42b4478f8f1e20a2912c7470c1e0d52911c3f1005d488639c84f1243f116c2b9521d8dde19441c28742a42f1cbc90e48198e5e485c3c888cd242620643c588df243b1d843b186b30c0e1d0a909c3570d6e484a90dc8df2433234440c52178e5e205c46d83570d7e1d8290ac1c70b79484e1ac860f0e85484621e8602a41f1cbc436886f0f221e2c46688df0e82181c3ae520d846a0daa44fc61f11be0d0e468889e86830d0c03e8340a4171b8c3278742a4131ba419a8726a40f1cc4274857f0ad14816412920391ba236a900c5790dba0db28ffc57909ee13e401751fd8e321dd28fdc07700fa0a6a2fec22b145517ee2fd80810bf9) (ReplayFast.packedGroup 6 0x12ba9e5c5b90a22217c44853c98c9e1d029d6c64f0b024d9c93e8740a7071a0497553818cc61d329b3c4eb0b024d5e2248568a6a70ffc2ea53218c5e1db298fc21b03cd4c4e11185fea60713a4976c44d0ad14b4e288885b10e14a662788572a50f0f9c2dc52838c921d22927c2230c05492e340876c8a53218429444b18c5e12c291dc3d3083d48d63c08786a45f152c391488b8892222a912c03126cd487e3969352a4271cb491d52018e5a4892431c5a710c52376396931e8c17182c90f48d18e5a484a465c70f2605232639c92ec918719fc94148c18442492a45dc73b240120a62c5882891730e9491a48b78b4e4eb2458c71f245d22be39b93828f43010c3d048ad8b4e4d5a452c72f2701228e01a931291431ccc99048958cce4a1a446c72f25a5222e3989298910f039c92743598e660d622dcc5a50b71044601981108bab169c2ea41cb806a072a0e6c0350399072601a81c887d700dc1f543e9806e0fa21f6c03707d902ae01880aa814f00c405340a9806202a2056c0310159049e0218126824b010c0924129808604a2091c043024504560198114817f010405f40c180820302061c041018507be02281ee83e301140f841ed808a07b20f9c04503e5045e0198116822700cc0894409808e1022205c0470815101e0238406881b011c20647618e5e1d8242cc8d110b12216468888a8f3b23743ce485591ba2252009c8a5002520d645288348fe722943f947e9914a1fa23d2c8a50f49200645288008f6322943d84841914a215241fc8a510811e1645d8784906722ec41947f191761fc23e3c8bb0f8d1eee45d87ba905722ec41f4811905620423ffc82b0ffd0f4644383d090bf221c42f484b910e212a441c8af114121ee45788ac90f3230c460480d9186203242dc8c310b521ae461888c9047208c4424839904620e242bc82310d5211641188569063208c42248039106200a3fac8830fe91fae44187ea8f07232c3c1482d919621e2403c8cb10611f4646587d08f3723243cd4231919208c23c0c8c90f012016464887a8fdb23243f646c591721b123fbc8b70d891e7645886c48c3f228c30f43d1905a0f42155c80705551e6e40282aa84631fdc11840658f3a01923cac79b00c91e4e3ca80648f0f1e4c03240138f0e004a3c4c78900251e163c280128f071e0c00953c787ce192c3788479014a09ec9e2c1bf0b794f0e33585d78b4e175a437c8df11a221bc2b852db8e5e4b6a1aac73306a90d76399835c86af1ccc1ab435b8e660d6a3a0c72d0e811d2639687488e8f1cb43a3520b8e5a482a3b2c72f0ec915b6398856c8ae31cc42b845698e6215a22b5c7310ad515be398856e8b7716942dd45bd8b4a16f2250c04f09414e762d8939c8edf1cdc3b753618b5e4d829ccc4cb27314e4e32c9392a5bf199c96f538d8cb24e3298ec04f2639483639d920ca6331cec98c52d98e6e4b62977c73725dd4bae39b92ea8bbb08542ee53c1842607f2960c5ad258149e601d9278a54b1cd495252a78cea4a9a0b2c73902c949c639d9270a4cf084c9335269843249a2924c225249107fe02681fe84030134100441f809e107a20ec04f0839106e027841a8843013c21047718e6e1dc23b9c7370ee51db639b876c8eeb1cdc3ba51fd8e6e47f2101c04d0405078601e81e08aef1ce42bb45758e7215d21b7c73b06dd15ce39c85728af31ce42bc47518e6a1d420dec5b303790f7e2d883de8193012406445ef8b5e17ba09cc04b027102ee01c80ba823f00ec08f45cd8b5a17322f6c5af0bd917ae2d785ea8bd316bc2f441df807a077a0f3c03d03cd078e01e81e283cb00f40f243f7807e0fda1fac03f07e90fee01f83fa87f300fc1fc43fd807e0ff21b3c73b06cd0da639d836886d71cec1b5436d8e760db290ec72d2439173e2d685ce8ba316b42e847558e6a1d523a9c7350ea51d3e39a874e8e9b1cd43a653ab8e5a4eaa9d2c72d27494e5e01e9396a60b1ce49824875809a21d29dfc24504823baa3c0c7810025027604e863ca77b0ccc8ca53bb96be0a1451653b9883e16c41ed86dea76f18d411d82390dbe4ed627984f5005d028e31a863301464aa29d9d09d22c60f0c89453b18056008c23153af832a063c04980baa75b19c42eb44a189420f6420e53ab8e621ccc63a53a98c9a071c12553a7856a0e9c2a153a58e621cbc6a753a3809e14f26a8c5a50b4e35428c9d1930786432a9d0c67116b14e7e22e80c701454e7621a843b07bd4e6e0ac833ea73319ec22884b2a72f01ac00f81e2a72b012c0268328a72719ec26586aca4f7480c44449918e5a49ea40bc9910b06265a3c8c791102d4e4637586490e871cb43a1538f901e1ff645787fca71b00e401f84db09194e2e2269206a71319ec26884b4a40b48141e347458e5a1d1212ac2550c794e1e33d84d10d594e1633b86a8a7070ea43b7538189d616242b5527b8e86236e93d88da909b22bc426537f8742246a9bec5890eb94dee46c878f07894b2639692c90e854de629686dea6ef0a84165535b807200f49ad5375807600f4157838905e54dce165888f911e22bc407537184560dd4984536f911a230c3fd50d9a19e0f0c86c536d853e0cb4184536b8c621ab245ac8c309ca22d29b4c2071c154d1e9a38064a6cf01949a380aca6cb19ec26886a6a6b708d49ad476f8cf21dba9b1c63104ed)) (q (ReplayFast.packedGroup 6 0x1e72ac6c66d07425452ac5c3a10456544224dc84d09355626199839f26e24d7e9af83c4ab0f1cdc38c9585855a1b7aac1c285078956061158354aad319b43809569252955fe26492fea7db238c470935910f216ec39281bf27d955f636982ecaaf755bc4714885910a22a2abcd4fd11c155de2dd87252aeb221445f549fa6b2527aab9d203252955c6159811b05dd55be43d8686aadb480c3ae556b8dde0dec3a1492592422494a268b00a78b0f849e2546d8cc251b2ab4d29d0d09559e3768740aacb0eb409c553baa760fd2ab1c2c7039120c609c81018206040436f47b5880e123641887b4890b12343138484a6ab03749aa84c2aac30aec11c836caabf10941e781132a9a0fa21a2c151042e0c4c1a2525987f20fd432f92588b7f1f0c091447f8b7e11fc1fb555d8c5218ec244555b85c2047aaacc4430c02174430186550c01555e37d85d0896b20c43e644b1896212d2aaac67d0ee9200e3ca88030515554e04094c8a95701f4a5555518246003c0f6554f8c4218bc244554d90721f02aa5c825078d55263f281caa543190c950554781020a62918d23125aa551632186ef07021d0a946c71f026e4a342a155438c4e18ec13a55418cca0c9e37c8754863f0c9c369831eaa7f0894a4d553d8042020aa80c0e12a011eee3dd87aeaa77132420d4105820a1b7aa9cc0e5094e0322a9bc0ef02251efe0da81e28f4f17140f1406180c2017403181c90fd61efc3d381110012029aa9ac06100ba002c00780a7295e044aa99c5c707f154c60788112aa5f1ec4440552d81360322a95c7c50f72044aa94c0090151549e07781130f6e1f0c3d05525839a548e0f895218fda1f8aa8fc7eb0f7d54660439518aa3b4cdc3d6551b8cc218f412d85cca9770444a5d8124aa330304a8c87ac8fa703cc0b181250f8e1f4aa8cd33701511d7e90192370ebd545e36d86cf06495456399951311062074471875eaa271aec3609511a52a543e90d8354aa1b116c2bc550b846a4f941c682af057609e413d95098436078a950d2a10e8152e696694b8aa0f0a7c19682caa5fb00fc97e55058b8e0ff2520cb8b06ea2902a81c37f06e6297aa80c091017553fe228941c90b3216445f54fd90f21c92a1ac589286953ee37886f30dca2ee2a7cc4eb09ce3422a7bc607252953d63ce88bca9e70a9490954f1a6a216e2a77c6bf06a953b62658598a9d703cc09154e981a2033c83b54e782aa0b741a454e581160302a71c0dd01a63cb27d0c033006e00d47d054e182aa0bcaa6fc22129bb02e414854db8fd61e52a6cc31129af05441a354d58ca21bb43a154d3a9a62f6437a8d1ca9a71b9c3748bbca9a3208c3e654cf8e124b1c95588aca99b1b7429f54cb821200baa64c07f068d48ee218923aa98f21e447054c583560722a61c26103c153060718290951b19243288a8c94670e0c1bb8381146552fe11a836aa97b0444a5dc7b90f8952e633f863ca96f203416654b58c520db2a59c2c71db152c637187448b7b192c2de54af8f4a1ef2a56c2a106e60d5aa55c077053152a62248478a94f1c043b054a58c9e1d1aa51c32d053e0c2a46bc8e511ae1d8c3b086070d661d02a50c63106dd527e0df85baa93b19fc38d84190bd1526e2218604a933071c37985baa92f0a7c99f54958c3a0d72a49c6ed0e89524637c874ea91f0cac191548d8e064cfaa45c2b703fd52263078748a90f1bec36f548581aa02b2a41c1c7059551ae327946a954719243288aa28b7b0f9c2de548183ba0bcaa32c38928c948c61c09230a8ff0ccc393547da59a18f29eec6fb27b951ee3a0928f0ec151e62648451284b19fca1254778df6172aa34c6ef0ca251a2a3ac091005d51ce3288740a8e3152c288546f8c9e4f62a36c1dd0b9951ae3288a6ea8d30e143a454678b4e1c4499f5465855e0da2a31c8790e4d51863dd8110a8bf09fc96f545d854a0d5aa2dc8110d89516615782eea7cb0e349f2545784da18f2a2ac7b90f25514e0ee94518cc21742a27c38b0ea951360bc92b6a8971154a0e544982f250eaa23c665288b0e643aa544386ea08ac1ac544190f2206aa1fc4e70a2150f611a8366a87711542bc5439855e1b7aa1bc78d11ca1d82a1ac7010dc6483aa19c8df0f161d02a18c6490dd61d02a17c23524e150b60e88274a85713a4a05542988aa15caa13c4b9284b1064257542387ae0fd2a10c7150cfa1db2a0fc0a5049d507633380b90911506e32883830e85483e90785690c1a18543a0928f0eb9502e376857f11ba483c2b488df281550664158852a82f1d04a0ac6070eb9504e9018569281718543ae5181a302148c80c52c18bd217b431092c1281607f2a08c5470e45503e9478742a81b217c46b540b83661732a04c3d30835501e3a1930f06ad50161f3851108ea500e424885ca8031b94275854b25a54ffe33e8715086a4ff622185e8a7f715fc32492bca7f308640fe53f7a57215a29fac65d0dee1d329f9c6e50b71232e46593f18e46215642a88bca7df197c1f985caa7db0cac17652d387ce4b4a9f5c78b117d4fa6269859ea7cf1b9439253e5846a0db29f1c2250c054f8643c8870a7bf0e241b652878c964a1a969c57d25a6222a9eec1dd05d94f6e46f92b911154f6693e8748a7af0f9c8e648dda5721e2c46e53d58f061eb29e9c1270f861e1a9e8c6270e994f3e26493cd88a2) (q (ReplayFast.packedGroup 6 0x514b5156b58e2e59dab49c85310a220ac99b96932d67109c20356b1827e4d2409256af844a020ab1fc13d2a5658fab56c4972a315aae04396a9819a0302b53c159068d5a9621a841aad4703bcb2956a188d60fa2b4fc3cf2d3b149c203569b843e4942b4cc7190ee15a5e3408772ad2b08941a45693801a02a2b48c017003a020a171c1b5057d005600a801b01050b4e17182d30dbd5a3e213849109855a3623980a8ad170f541fb568985a6078ab43c2250c015a1608f82d505ca1b7ab41c3d32476106c33f85eaaa630514a984095812a025c31e56818b8e0fdab3fc497018154ce21e9532acfb124c060479980661e62b3dc4a3095218f2b3cc425079e101c1f48807107959de3408774aceb0eb40fe56738dc61d0ab38c3a104561d7ab37c70d07460cb49939294aa830e54aa0566d87ae0feab35c65526c912b625584ad0c7959a6078850f2abd11ee074847b012e02ea128c0f1058e0442055c24301550926124860f04a1599e2848867834e219c2a956658b8a0bd2b31c07d01020fe4015811eacc300b401483f900fe047ab2fc07b00f20fe401681e2acbb04fc07993490245215e42b8112acb7081c0d581ccacb3089410e85ccaa4f04f4a93565780ee01ec2ad56558cb2122ab29c1a724e6044a91ec0eb2479594604580beac9f148c6dd564d87760ed4709564bac96384c1e18e2cac970efc1e08e0eac930264954564780960134a8b4d8f9b1e37bc71682c91b2536160678d84ac8b480c3b04d8d9b1a05246f254458cca1b24a22564388da03640565641827a58fe0778122ac7b3a1c2158e94a6d34da46fd563b85925312b1cc6a10bf558de0a681451b3958d601e803904f558ce04480a69b2f16b42d995089b1f58cc6cb82c31b1d58ce16282c71be553861a094e1068d4cc60d59330ac63531c963562dac5a1e4ab17c0d501ba35dab16c7b9022d58ae3cb87af018158a604880c8ac4f38941048e0aac4b1f24092562380f201dc1a4562180fe02041a455698c8255a29a5c1430a4204949a5855292c714744b1561f81aa0224b0ec0a72c37059c0d356198b5a16bc112860100fe0d22b00c5ad0b665802b0bd2371011585609f8124ac27110c3005611818a12cab07c5ad0b66087c0f153cb8c960f9c9e54e9f9d12142c74f560d8b5a16c41fc55f9807657e2b05cdfb1b3e0b1c722560991be581e90c8356ac0b39141e18e24ac07379c71e83c31c41580610e81e29c4f37b472483c31c4d36e67488e990a4636e2affc21503fd57e607c8093255157d63bb92eea9af0e64a36c6f70ea94bd634091fca4ef19b438092949ec31beca3640078086001c7944d8ba4ee154a4b1c42f0922101ca0c84c282070bd4afa80578cc2172a029c1530a6604e2003c0471ed6040c0038f610df601147a3804725ea3daa003c0471ed6001c6c48f76800f49e478d80451e8e001c1898f5d0206011c7b580570a163d94218805280af01147a38963058e3d0417a85c51f01014e081804700a63daa003c103008e3daca6b80071eca014eafb85c31f01001eafc8f1b008e3dac6c585331eee14640228f470a16014c4b180070b6a0bd47a082c7068a3d72029c50b0a32001402980570582045442bc7c110ae154aafcd4d7008e3dac08180451e8e49e437d92f59f02086497a55f787a60fe2a6bc0471ed63d8621b8f80800f001c02980570aa60fb4434c83510d1362e0228f47008e57e47b54103808e3dac0818d8982a6179e29981b9886a156a081cf3b008a3d1c0238f6b1b1636240dc92752bee040c18c83131ec20ee47ae4103808e3dac6c481b91b1601147a385e70dbe0f6c0809275020604e47ae807f0786106c2cf8f4f09a252aa93ac5370a721b7a0dcc0451e8e57fc18b81b924ea535c7ae5275878649d47a755ff842a085cafecf4f07863d72afdc7d90f720442081c151068a04e415981030dbd57de0228f47008e3dac6c595f72bf349a47c055f780960c7418b93b90866167a93cc14f24f157d60d981deabe71bbc3758ac0abe30aec11c8366a7f317bc9fc85e8abdf174410f85caabdb197c1f885d0abd3199c13d457b830615ecaf455eb88aa15daaf4c18323fe0dba2bdc6dd0af5579e0ad95e589d615c2a31c3a3111a0ccca3188e0abc70ea48fe559587ce5652a05c4e90b16502aaf0c70d2529577e22884cb284955b6ab688bcabbb1ec43ea546f8ae21e3447292a6a6cf4d9c2c0946ea8b7503c3ae46b1838e516a357c6b10c421abaaedc65909b61a9aaecd27d0add575e3a0927d25d9575634092ceaba7506c94f92acaba31d04ae7d3eb0e45573689783b52249572e2ea872307fe151c29d509fa0ee427c1db9088919719bc2d388caab934fac39355c791aa21ec342457b8af211842bd55c589e214eaae1c4190e3614ea9bec70b26f957063c58742ab7f238443c8722ab7b20844739294ab77193419a81c72aed56e61d19294ab6f19ac95655b584360a42ad9c1370a7956c6156871f064556beaba8722ab5b1c8c42a85d4ab574a5430b8354ab53203443c933f059a140439355a78e4a569643c88aaab470a141255377866a4ddaad0c2b506cd4ab632392acab3f18641a988b2ab3b19d4a8a559b8cf24baaaccd4c72529541e19a82a1116622fc392545baa0e0a7ca2d5597a6b221caacac5b908ea564e4258890ab2310f41fe558f853e) (ReplayFast.packedGroup 6 0xc1c18487132d615ed632d84db0172225424481d125655ecebd7817d0aea15dc27c8461005d5ec60fd81bcaf5f13dc22f8572af5b115405c866709155d5e3839756af4b08d4157889503a25e92bd5c03d00e600ec038834705d55e9611a92df112a199c10d8299007a019cbad971a83ef4934bd581f72f4a5e9abd5c073007a5ea6a7082ec83ef07440de82ed03ee5382bd3c02f009e5d7abd2c02d07b65d7abd1c1d103795e8636c863caf3f0ebcbcec16d2f370abc9f253c589b602e4aae8485278a2252920c4dd24815e66320935910f64fcc2358684af2f117c230817d005e5e5608d818eaf275e4c36e8572af2715dc2b986cb09ee0bb40e8817caf2355ec38083bd2f195e3e33d84b2af1b55e493b578b8dca1bac68d5789aac24f940f0557b8cda1904abd9276ac2f0dcc0e395812c2e4dda3c8c3730c82568c3c89580af0f19b41bf82852cdd5e16196839f22a9568e0e3822b2b455e0e1bb8743119a48dc1d0870d2612185ca075781a81e5d4e46686172ea55dfe11a95a0aefb10dc20d577b899253fabbcc6f32ed95dde2789428aa13199caf4950904f15dd6325864d14c923263a986271191569ead38686aee71934379976d2aea5262bb8d4c724ed503ea079294a68b137c9a2558185420de4ac0576f80261f540b1576d86625dae3838724a97316bca5c489f8e5e227aa19c64328655d663219758aa7b00fca9e572f828a5cba2a9c42d0aa5599e0a69666ad270364b49568582aa5a12a31c70128c5594e0a29652aa7710cca9d55bb8de656eaa8dc5ad2a354ede39d93b6a773013c9dc52858e1a4a12ba8c3932ea15ab606a96aca87f1bb4a1f57138c865c4ab38c3752ce15b9607996e4ad6303ccb58552f811654ba8ebc70123ad567e09f81a68c37186cacf5559844a5562a89c6112a254b4e37892d2aec30a94bb0575f8cfa5d7aaf0c66d2bc15cc60a39730ae5710e4b954251828e0942055c0d7015559f6069967cacff034cb3f54878b5a521ab41c4312d0558ee103963aaed304fcb0f5767828a044aa8cc0cd2a31558e107956291bb15fc46e53e78e064f9a1e8c5a907a1535e32f94d6ae97039cba5574782a65d1a434c21f10d15ce621b9738ae6b087cb9a447f888211fa252c43709490c9e1cb8326a4e30e2c93847a7843e1e9ab44c21d2d114e6e112939aad0310f4b4056cb84325b2aa62c20729894fce32093f2aecb1974a6b555b82aa556aa61c21b298553a606994e8a9c7037ca71546b8c8651aa551c643154522de38488b68f4304f43d048ad8e1222b2443c221110d22be38c88ae800f010400355f7886257dabb1c0e12c514bd61d692f4ab7b10ecb0655558e2a5552a29c6fb28a550262189408894310cc25053c183664f02933c03d24cd4a161d295bd25095d8611583a506a95d7e38a93f8913f169c44f92c6aebb0ea4ad05433a8665782b93c2b32e4d5d6e959931702e20db2bacd40f2bc15d5e1998724a6ef1ba49bb48578292215abaac3990ea55d4e91b8354a7df17dc9f757518df6077444a95ed046e08cc01782b302360bcaa48c39529215d3eb5e85e88adb162c2b655118c0e183ca88574d8e3a17ba992c22126495d2e10d826105355d2610d81deae8f14d409c574587ea5bbc1fc5743885e037c3c35741887e156ab9fc6630ea921a621e8868ae7b020403f81fd005204e2a3bc1df28ee0782b9dc1ab039554b607180c92a5a0272b9cc5e30839541621e9504ae6f0884a558346ae6b171c0f1553d89b61384a9e83f4ae67196c3555731858e045ab97c50f2ca55cb6310863104e91f7e3f587deae5700fc0748481010600841fb480190021f720ddc1bb047948f607280c8820f03a408345db844648f204fc0a1013e18f2252c5db094a1072b94c4812d795b4e3f296d2ae4f0ac4017429581d60a52b92c02d03c15c8e33d84510cb218f2b90c64f0892160423a45538aa60fa2a1cc73b28715c7e1c0833527224fac9f3558986ea5622b8ec2b105664b32b8dd3e524b65c660ba971782e24aa2a1fc583287d5c562238474ae270a14a0d929fa53e1a22b88c5b10b5e1b64367853b2e1f10cc20e5703ae060fd2b86c0cf0f5e030a35cc6810cfa2c5a30fc6bb0d72187ab85c3a728c95c262d3866b113951b632e946ca4e349c437c97078c521d52b82c8e70ec55c0eaae9258ae03074c0de56ff8d9a0c8a465c70f0a96232a8f2c6432ad5475e371945a9eeb3dd48f2849323ad5bf690192a6adf7071c8664863880a218ab1fc0ef2c7d5be621583cf09225a72a9bc13d2a6d5a4eb4784912d255bde258923b2d7a499433f84b2adeb0fd4b5e83d5095d041e24080ba820b041c08256f388e25bc604380cd01515bbe32f85ccaddb096c31e56eb89225acab74c1ab03d95b9e01b842b25f15b9606796b0adc7007400b8157087e020ab70c43501055b7e2b09124ac37586c05456dd8866129c20d56db887212041fa56d9a5f25b5e3ee81a6adab11941fa427d8fae069a139c2730c5209f2b69c7d9034d5b4628c855aad9f1c7430056cd8a1e5ada434c5c70c01154e4348552ad97178c10055fbabf6069ab4ac1592d295b2621e83f8ad8f10dc20f56c583be015c0f156c38876156ab60c1592d7f110c2ad5487855a521ab5ec3d308620fd2a97c0d3092e1584060952f0b215aee06c846d01515ae604480a8ad6f)))) (q (q (ReplayFast.packedGroup 6 0x2c2cc1f8b5128a63d84c1a96bd07de00b4baf93e32eae5ecc71588bf2fb62d1a0fbc77903ee2b82be2c5a70e065f6a0fbc7790ef62d7c921834d06e2056c3bc894f12965f145a381f72f655f164a5894f0dce1ccc274980f16a2514cba898352d7a2c2c016975f2eae19142248b592e1222f2921c7793076490cc1d86e72f8a2b82bd1c2b12f4560ee1cf8ae0a4870dc43bc8ae10ef2253c4a59855168e5ecc0b781f7804a00a4158823303a215d4c1d81bd0d9607dc92158559296253c38382a50dce13a4c07985516a26044ba88b0ab0cf19f438a85eab0cb1de457b4c818dce0eb497a82ad2aaa314c64088cb18d2618e2a1929103d20cacbf258618a96144ac2fc6e730ad186ec2d87070dce186cc2ec8bf2ead616e1b986e7073e5f12c2cc81b30af21e4bab58558e6621c443b933f1042614e30c835cb0a349e40c655a98dce56a2c27c43b07e960462be9810b09b5d44bee584b816206428b9c3932f7941061c9811d30353eee8208fbb22e56126226856eb0570e4cc2497b32f260744c159846abd3199c318954f2bd258d40eb9240b0930ab4110830f053201bc03397b32f4708ccbd158478c4e18ec13d581988a26062c22c3d730695f762d6866128a65f74c1a5843850a5622c20c03d007209cac1fc6e707ce5d5cc1ed57527e5603e2d28733054a603a234c4690d1160ceaab98330b9960ee1c985772f660744aa15487a8a63d84a43983987ae60cac1bc4d707f160d6a298f61306710f41fa4cbb8c8a190465d5831899260be2288488a9031beca40582d84e660ae0c282eab05351dc2e758278c4e1aaac12c4450add525e3839496b0471c6c9b0582180fa01dc1484d579aae1dec3be8b66b03f039c05d522d8ca6220a896c389055e44b40b6836d0c5218c411d932d031e064408e80bb068e136c11286aa9f7f074413d4d57a45a3efc6ab581d830a0b84139517187aa118a820d1730a12143c8b84fbf875641027ddcfbb0a0e3efac0dc0b90329410698c9040b0270e1ca1750418ef24eec82057d7889a15c2820c16d208144b603c8077068d41061d59040a217442c5eb832d1865442e19997d6a0830a4ca3287792fce233c1a0910b302641048965819899212cac0bc5750aee1b74c0ac63b06d9488e37d9222b0272f2c19a8d4aa0830eac89785612081355e6ab838f0efd60462749810871f08d41c786650eaa1b340b6836caaef1904abb5811889215ba841d15522160f04841580f8e0e53d4bab580d912a597e10d974b0532597c0758484b0171904c0493f2a19b15f48665809910a1a1ac03cb0d0afa2d226abcd570efd5f761ea863caf9f1884b6fc62f0905534e1ea83fa9aaf5f3c1498d56a56f08841a350cd8de2190427483e7089243342dc4d5782da355a866d5970add355e1c898090722355ca69837f17aa25d44bb8285256e2f3496883412efe40f681e903fa226158488a4d57872255840f294d31aae2f546a981c7231243326abc285207e448c8668d5712ea25dc95b96df1799355e14281c71aae0cd488492d10681534ea698aa51216241c5218aaf0b4a4adc55092d114a2601c383829f2fb9602615786f92e0f5c1c1b65807955e5d5c5285805866a5d5c14f88bf10160b32be7d7cf28da1dfa9d7c19501ce4eba911c65f0b96488c2e6580383aa00bac00c3d507e95fe6032884509855f66663833517395f4e382854b0e4d46268c48a2eaf9f0e443bf577fafe62f641968c34a45b0e74be997f9245a1de4be78235285e5dfcbec57ff8cca1d52916d7f9245a2d9abfec157023d5bee1bf96faaff702042ad53fd8ab606e49fe522d82da0e7491657f9afa60e44bfc838d2ff55f661ce95551aa22d645b18b5f0e0619ac37397d9118a22fc44d85d72ffa060c5a397db06070c0c57057fd86de0a7436986dd2fb61dd45a3862f0af15fee1ce97fb2fcf05b4bf397c8aff70e241a0839d27760a4caaa85fb20fa0ee488b57f987222d9abfbc6412b6e2214a4c57f5850a28babd0c223053546261428b60a2fb5e842b94e3f9c7e38ec3ce5011a3164044293917ca2e746247e0850b22e55f4ebf697d2afe70cd41998b7aafe313a42b74d37809601240d2485990b21c8a1eec3dd09f533de6a68cf70b0e34dabf7d62301915fb61c8946cabdf57bc30185caafa70e7498c97d32f9d5fae0b6836aaf9f0e743bf95552b422d7c5b18b590dce1c0cbf597cf14595fae1ce82af2fd305b41b455a1ab425f9e31891fcafcb1c0c33585d710aa1c92bf1c64704995f862428489007e4acabefd2ad2b4a5d5abeed7db117d5f3e33597cf2fb15f4e1c697d2afb71cc427488b2afb35d5c39297d7866a2de2be9c77f073a5554be6838902da068c0d093bb16b22d7c93c97d32fab5d8c0c657d38cd60e74b5a95d50dfe5f4c5168b630c8e1b9c19995a6afa719ac6198a4f182e1b9c323854b0d0e5f46ad2872291971b9c46557cfab4a4ab2be6d5e30c625f2e0b697c8a447075491157c9856a0e9c1b757c7874657829fbd37d09d616249fb88deaf8b5d5ca20945caf874ab444e88a6a93f1b94320957b24ee09fc471949f04e95f0632d86acaafb1b1cabe542d846650b2bdfc0c509615ef605c8190af771c349019237252a185c9845407a722233491b92030dd61924a0383590d7e185c94a57b98e021c3460557b78c921bac2dd4307878e) (q (ReplayFast.packedGroup 6 0x2b941c48acf2b430ea4ad0583b91a621e4a40c6ed2ead4846908983b307e5204c2acacd0dda190c2bf874111a621e455a83352fa62bac0ad83ad200d520637686430afe1d0446982f706822ad438383330e5a0e0414f9480b07f056c1d5920cb0771bb4321857f0e82233443688d330222b9411a838d2eba615c567521187261bb4321857f0e82234c43c88d526b21cdcc1d815b2f362b94a9f8aef0df619849089757159960ee37686430afe1d04466886d30222b944698879046a5d74bab8aceb01b115433380b92f5a507426e84d728525eccbd783f90d9608cc0e982770b9a088c14c47898fea1e22c04c45b0aed5f46378864530124a1ab81c16f2f6607542bb862730655a46378845fa6b24a1a0fbc46108be5c9c01781d105d9064e0fb819316c9598e0858512a7df1bec9f756238c9a4d643fe9623049a0f840528484acbf151c2cc56238c9a16e2af6d85926e1564e1cf945cab13564c30d4c81900a164a0c9c1f703263204a54c77d16c15206373880d10f256a416687270a1238ea9c7c16f0ae945262a388b0a247196cb9984df2f660fd40e985ce990307dc5b34a7b8ce6227230dc57d295107061c986fb28a63d840ee948127ba596421e8273016a49aa0c9ca7b1902186c0fb91230382064a803c1370341254615c802e918f1b9c80341c18d061dfc33182f70e6a1b9c8a4829315960cd4150837312ae25444aa8a2f0c8e08ac8668b530b5a1bdc9c781bf0ba257b41f99589118e070488955898c8e1fec455824d255a1a2c05286690cde12e4b818b1ea71f08ac1b9824b271e4dda9afd7d12559452633183992eca02e4c1d965f29566034c23955d3036122c21c84dd023e598cb484193a24629ec640861b03ee1a0c3bf8acb066a2c344a9895706e60a8434186e7032628bc149935f219a0e745a986f70cba56245a4857d22265884b11965924d6020c7d881592292152c2858b3d226e508c45841938cca0e64bb2875516a61b2c425880f163e064c0c08b48ada75b4c0e643598ade18741ac57d38dce5f4a891c1f70d061dfc891827f14f660ec8c448c78dce231abe2c6e72f8960f632085a50e664d6444193f3045a08bc1f283e32469203e373880f059a1424287983d0e55203e373880eb077198c1cc976501724b74139863b0466122cc0d966303c560963378884afbf142cb8a48c7901a21e416685090e55204630e835a901f203c4089359118e4fcc283872aaa7f0f9c9f9512383ee1a0c891877ea51b1c1439251fb86e64dda891c68323122c3433283992eca1d545a986cb10962c7c0c08b490afa064a53dc1f70d061dfcc078a7aa2431fb40f6511d87f2121242cd55707c2216253dc1f70c3632048fd928d0d061dfc1cb8a7aa0f3056c2bb4a7b855a1be488e82ed037e51b434186e7052629ec83c83752fbe2d4a88ec6f928da1a0c1498a7b20f20dd489395912a7e4474283912094f729ec1ba9122a3f707dc341877f23f6603e3318326a3f70a140fb928d0d0647ec3bf839714f56016aab82f107c251c6085851694f729cca368aa507ce212c9f98a7b1122217ca388193154151c6373818124421394a388a94a45f0ef41e1909aa3f70a14341877f0df255041cb907890b31b9c178810b10b141e6373973f28da29cc552857d07ce212c55093f314f64d6491088c5152a401e382922e83831a0cb10962323f659649358fb10692043c086815102b241e480391490a96153c2858127226e1f24c0292f9038245342e390d2b00b037406a914109023bdabf9c07d0c095f7e32385bb112621ac3ff88ab0496185c343485990b21452866c647038e55dc2dd86bf26e5221625d8684909719bc32083e709764fcc44286848327190427486e708920f9c86693f302b62244425885f08f2145c052810b0325484615694531ec2521c9ee96590e3a484230dc1f70c362b8abe1c16f2bd556260b797c2a6bf0dd49af95809aaf6094244461bab1207dcbef8d5706e23204c218a4330b6617c0ad881b2612186c27484e71542059454a57c38342068c93c9773aa0206326abd7df06820cccac481f70d061dfc3738d572f861bdcbb9984314862a941b9980f300a14148ae577394c22e34bb98c7eafbf56240fb86830efe355c37c83972f875cfcbe1984328da29ccc1f8aa4af875cfc623983f28da31faac4c1f715c607dc341877f07323204ac481f71aae0e7c1a097f3075e45541b98acaab1307dc946c6832a821dfa640cd5715f207de6ab87790ef607dc6408b6316be4a341a0910b2b125f0abc2c3732f095f0e1cd8a5f17160dfc1428293221132065b18b5f2fbe0eb497a8c8123fa55543348b590e66169c5168b1d0c8e08acbe188cb089a111c59d8b472eee2c2abefcaf72b134eec570958914594d4e33597de83ef1de45b187790ef62d7c6ab877903ee4d4c946c3ad25ea47f4aaa866916b21b9c3818ac9163a0cd446597e50e4a4a3459d53538ef2355c0fb8af715922b841b9985b30be056c40d93090c3613942748575168d4a360f488c5251a226c9a941f78ef261940fb8b62aebf514cc26975104665af49fc55e99b1212c20fbc77b0ef22d7c0fb83ad2aaa0ab497a86e70ef22c745ac88cb30c62cea9f1c1e906560c82921c16f26190fbe05c90412bd107de3bd8779248607dc5708b5f054a056c4a5894f0e0e0ccc37383932f7a) (ReplayFast.packedGroup 6 0x19f4af18ad691f308d432196732a8a0dc4bae898116e60fbcbd248eda8364b54ac1436786ce190c376985b2ce6506c1b888ec8e4305e4af543678dda1c84c2d86432ce655141b8836716822afc33e97a48e43190c335983b118a21eca2f868686cf08d4333873708aa50a48be86dd0ed60d9a118c0f503261c8447c86430dda08c457286ed123a60ec57886430b061d0446a93592a7e2b34576891b15de247cbd98233056e074cbd848f98c861bb4523856b11a6236443c878f307623d41ce955511f20e74aaa8adb2bc6289c33486b909765c4a47ad583142e0ea4aaa896291e70dc4ad08a4911e623d4a26456b8dda1d042c1856a948f190c376823512f2234c43c983b148e299e56783a92aaa2c12523c643046a25e446a93592a7e1bb446988793076203443d88490e4a1afc3958a472bc619a444286b8948f160c11a86430e6e1bb456d8ad915ae19f494997dd08b62acc5688381059a12ecbef49b18cc2173a4bcc6ed2ce61d041b885832eba2fbc4bc897b28991c8639089b0846308c44d9c6ed0e82506c2c18a529363064c48e94810325247632186ed117e1e2c3a0858315c91c8607a81930c861bb4390891d30bd258e4678a9891db23b4475944d1445247632186ed0b0615ac46988d910f21e3cbe9983b123a560c5348a67124b05e40b2472181ea064c32186ed0e42617a48ec39d2aaa23e665789b3136215ea427c4c101aa1a2430a84768f3705e4c0b47218b060e34492456bace6506c1b888f711f25134534456781820aae99e81a6836304fc9aa40f58326291c232921101ea06c42b383390dda15fc27486430e82234c46c878f119a21b443c88d510f6226c3fe8a1907060a142b5856f05562bc4aaa839d07921a2cbf1861725591a2e04480d52c3515ae30a92ac8acf06c407a81930dda190c2bf8741046323643c788d310f260ecc2c41b181ea4844523846503261bb4321857f0e822334469887911aa226c27481b1055608c2227c3b707864282118c15b17da5cdc56d41b18dda190c2bf8741119a21b446a887b09d215bc2b58615089e11344b186b92bc606b69568a1681eb484452381931c7e08c492d8339066e0cd419586ed09d2190c2bf8741119a235444d887b11a621e4155823f08ca23643c7886d10b64d643968af1123a19f4aaa839d0ace1a1c34586150c2219bc90381b101ba0f241b8884f284e1c843ce829d01ea4f7457797b730aa06b43cd87e2a84f1bb4288851307c2042ca2982eb037e5edc577484faef62dfa35dd4bd0245159e19c8337066a1bb427486430afe1d0446688d510f6234c43c823f08ca21b414488c703624c0c2b484450c2a1a14575942715cd06c637686430afe1d044698879118e13a442d88d510f606c42a785110a2610ac342866f0ace21fc2c9456781e251820d8c5670dda190c2bf874111a621e446384e910b660fc46a9359119a1cb43c3806525f21e5441c87bd0fd6213c3908c810cde61540d885a907d61aec28b41b18f3a227407a81b10f35615639685a52f6e1e740d681c8909f1bb4321857f0e82234c42d84e90a261aee07881108463064c37684e90c8615fc3a088cd11aa226c43d88d310f2496c155885b307e119443697d30e4a1cac35d854f0aa208c498185690c2a4a8434282870512130c429891d0f2d08c611f81930dda15fc27486430e82234c42d983f11b21e3c46a887b119a1cb42b3884f0cde4a84342889d050e023448e97430f9e08c40078160909f190cc2a884f0d15615648e8287051232043c355fb81e20514afd5273a4e6069ac1fc033006e145aa38c6670172122c1f0947103193136429883307d5213e232884f01ba0f2c1ce95552ef6313292dc4650dda190c2bf8741119a21b4469885b11aa21ec274856f0ad61854226983f24b61c1439092a10d0a1444144842b109d496e2bf84e908ca1bb43218741119a21b42b78615089a15ac469887911aa21ec46392a10d0a496c391583f8dda1194321874111a621e446a887b2fa64a84342872b24b70a242a7884e9c7f291c90881930dda190c2bf8741119a234c43c88d5113613a492d815b2f360aac71f833517da2dd4b9bc67d0e2a4b3a71fc15b1c7e1bfc5f68adb0cfa4b3a71fc15b0dda190c2bf8741119a13a411a838d25be38fcbae973685571cb42d3866b0e06175cc1d879d035e0cd419b80f503da1fcc155525b948e199c908846503261bb4321857f0e82233443684e90ade15ac2228615089e113492d89638c861d04469887911aa21ec44d87030baa4a8434287230512258a92dc6b92bc6496c2d78adab0771c0c3925211b0c6064a81fc285142938fe9f2829d1c7d213e2618593100a213a61ccae715d652745784beba90e2bba523c193242260fc523986330aa056c1498beb17db0ad41d494a12bc52fae1a08a1717d60cd45594beb850a40fa523c6ed0c8615fc3a088d90f1e233443688d510f613a4c08856f0c2a1134c1d8a470e3261945be8a5318720cd4b3b839d2b05291e46c878f11a621e45b58a4717d60cd4be9958317da0e74b5a586587521c64b3b92ad14c560fe908983f30c6619456686ed0c8615fc3a088d510f628641d691fd0cd24ab2c32c15b07565192c31c6ed0c8615fcc2fc74130b7615c46958599432560c1ce955515e1560e1c19582b07f1bb4321857f0e82233443698113076))) (q (ReplayFast.packedGroup 6 0x48dc46c878f17d6235443d8dd50359266e3358686889f113c1bb86ed0c861d0c469881510f2233491b88d90f1e2fac46a887b2aaa266c4b18c1c933755541bb86ed0c861d0c469881510f2233491b88d90f1e2fac46a887b11364c340ad88a11336292a227c3770dda190c3a188d3102a21e4466923711b21e3c5f588d510f6113c0d6c7750cd206b2227d5550afe0ddc37686430e86234c40a8879119a48dc46c878f17d61c5c463844e97d70ccc38382a5073e564cbe983c7078a0c2c14496b08dff213c0c986ed01ea0ddc321874311a621e437f839f1c1a2fac3ba8717248638fa706c57f073e1bb41bb86430e86234c43c95551baa1dd43348adb30760edc9504dd5873e1bb41bb86430e86234c43c8dd4889f304c335983b089e4a8237fc84f032603d437f86ed06ee190c3a18c6f11a621e47068beb8c5e2fac94c8ad69c1b1bb41bb86430e8631bc7064e3f918e304237fc84f03261bb407a83770c861d0c466886d11a6216c2bf84e914ce1bfc71f862f0d022b44567903d9366056ca384e3f8dda299c32187431c1b234c43c87751bab1c5c5f5c8c715a91bfe37683770afe13a453386430e86233443688d510f6604422486ff0cd21a044428ad08dff5554321872d0eea1bfc90983531ba9213e0c986ed01ea0ddc3218743073a2fac7068c6f109e38fc56b484f8dda0ddc321874318de160c4278a169c1b0e7437683770c861d0c46c878f119a48dc46a87fd0afe13a45338a1704560a1447697e3109e510c1e483390d15213e37683770c861d0c46692372b0223549ac953f06ee190c3a188d90f1e233491b88d510f61ff4424822b050a23b41aa83c90496213c19b8339054e5b4a3efc7df03992fae1ce81930dda03d41bb86430e86235443d8beb18de383471f816f0aee116cc128ad09c7f05bcaf58ace9c1b1bb41bb86430e860e7456b8c6f919a48dc4698879102a0ccc38382a52b264c24be98727061608bc2a887d297d708fc3b58769073a064c37683770c861d0c46c878f119a48dc43688d3101a216c46a87370e5a15fc274983f14ce2fac337844d1366056c0ae89171c1a31bc5594e0d87263834bde8ad910962b3a5f5c6ed06ee15fc2748a670c861d0c46988cd10da48dc11f88d90f1e21e440688d526b21cb4568977b159e54fc224888b15b238345f58ab29c1b246448a984d2ebe089c6ead70915b531be19a82a126ee0f1c1e28355059a0a1c144822d028a069cc1e95490fb12fae19a82a126ee5f4c1e283550b260a1c116887f0fce072a533c70729e503d607a8b5d01ea2bcc07a81930ad60eac4678a6697bb0cccbe94a6787561cb45338bdd11a62a64bf3816d06820a4c71f8c6f1baa2fac5e38c1f1c1a08c271fc33506662dda6eac29318de40f45f5cac5077637545f54c6f9c5e2b145f5c23115b92f76376941b0e8a15fc54d4a6794ce2a660b6946494cf0e041c18a3c936713a4c2442318e0e08c24bcc0db100525761c6879a84630a7cad440f5832603d411848f982ae06e2118caf50462135e1d588ce846308c4321856b075623e4466886d12ba2d142bf84e909ad257632188f911a62d1437684e9123a5554196872d12ba0be41b3495d94560e0c1498ac70712446a48ec285145523e63768741283615fc54e456b87564c62118c2310ad6233c376839d11da28aa2b5c56b046123ce0f493c28ad725144a383a9871a5132118cb4504620ea226bcadf0e322fb4b3b815b30922c6a1d4c3ab2aaa15fc37686430e82235443d8a2b2b6e2d5a1b3d46716ad08c6118931907522b7a118c57f0dda190c3a0823111a613a43968ac7053e519c1d5955516ad08c61d5981281eb064c07a823106560cd42b5836715da5ddc26b86ed14322baca0d885991a6205e43c88c689af50a436e84e50d965ebc33384552f5a507447c803f09ae1c142a5980d07f225740ee885886cf15ac19983350c861bb41b3881711aa23ca40bc56b0e42205a47ac1b303fd205e19a833306ce24722ebc66b0e06175a1b3c72106cd15ae19983350656190c376856b102e26cc46a88d3113621ec43c88f513362bc4aaa83ad159923d62b58aec902f190c37688f512f22354b39874106e2160c40b899317ba2df4bd997932f4607440fa98472a86291e05a829892f31cdc9ac8acd0e322b9455a953f17d523d632187370dda30f45c28be30b061c643a0948711aa31b49ac953e8ad70ccc19a864311ea15ac46a8979148e233a4cdc66b0e0617549568723118e0ffc2a3899b1441291e1d48919156624541c4944c92f30ccc48ec87b123a258e33592ad144523d619983350656190c11a897911aa234c9ac889b10f223d44b188cf0752299c559953f055e0e1c9ee8ad892c71bb433587030baa1c8c46383ff0a8e258cc098abd13371c5cae249638ed20ea4ae28ad491eb0ccc19a8367957e2b5c1d49812846303d40c9823106ce23d4be186ed14b6506c47688d3073a21e4c1d955518dd23d61b38aed285213e447c88f52b4a5f4a47ac6432f5e1154333873711ea2bc433e917d046e08cc48f891b005d23e6bbb899d1336603247ac66b0d0a12e4a0e436786ce190c37688f911ea0e7447988d310f260ec467839d2aaa5f3460e48f3ace6506c47948f58c861bb447688f30e86234c46c88790f1e60ec47a48f986ce1c8437688f911a621e4c1d891d9682) (q (ReplayFast.packedGroup 6 0x23643c788d32efe13a439683c7078a0d04bbf8e3b15c5355e0ad81891aad44b69c684db06e20e044c18977046a4b74a0e8895051a4c5cbad81d302da5e22126c1930dda15fc07a877b285e1d1446a87fd07121ae49c6865909b605b45259427044e5574328912d014a425c8ae83c3049950be35c938d0cb2136c1c1816d284f242c1c484e90afe1bb452595610c7608ec241818f07c2042c08d8517005e216c1f888d328622a920d6c0f50ef62c3407a877b169203d43bd8af9032603d43bd93c3284e06b40c980f50ef650baa30cacb066a401ca2fd7d3167950be5b286ed0c9e1d04466886d11a621e4a178335159550bec08815b2fa62cf41d39006a84f03d43bd8b0d01ea1dec5a4819301ea1dec9e181ad15f21bb43278741119a21b4c08815b2e154f7e7b086a103814f762a793dc835b03d43bd81ad03264f0c9ef80f50ef65dfc57181930dda1d14469887901ea1decbb58b649c77036c5b28e3b10f25f4ca4b96b12bf6404c93c8fc0a7bf5dfc9e186ed07022f645bd8b9d0e0e193c3a087f3a9fa234a0d6c19301ea1dec9e186ed035a321c6238be90c9e617a0d6c19301ea1dec9e186ed035a1d1446988790fe6331cbab8bf8a7bb1544b6c47f383261bb407a877b278606b43a288d50ffa0e24327816d2f36292c8968ae3044e1dec8ae8191212e0ccc05283c3049a2aba0d6c19301ea1dec3f9819307060e2407a877b27861bb4327874111a6233443c886d035a5e6c5258aaf14a208ec19987070e4e151c2cc819109c202ea0d6c15b302206b29e1c5830afe32d299ec489306e122a986c3770e5a0e7c15287130c1648e43a152e38c661b7a81ec1bf044e199c05c903ca5ab13242cc52a18346068493c97d4a4b705bc2ba86cb2bd63834bd789572e062d4a918c10b0319484e33f85e8a4230e4c9ee5197873e2b8a8bec14b0d151b0630c86c106a9448625c8598a07b09fc13b4e3f8b0e4e2a70ac80710a1383601c803b031937562bf97f094970abc9ef498587ce5c524c1c3810706290a4b1c90b2899250e0c197c891db0f842e54885865a23b23f9c38107062e7453986b9af3e604a282c0b905250a1e2cc818f0a8e598a07ac19301ea4b8a0d6c37107020e0c5e68aa12f3e50ba07ac19301ea06b41438b5d073e0e741bb86ed0e5a1ae43a288d3119a21b4282839d2aaa13a456e87192cee2d5458c85a70e0626cc1a7933e8d7315fc282d24316850a1e1438b5c86a34c3ca0d42878dda0a1c1a88b430a0a28a4a0d88cd246e1ae4a214505850e0d444a1894116860ddcc0697b3160e160c90588cd246e141435cc15b075a4c32282c943128252b456283932f4607448279197061e60acc16435186ee1bb41a8874518de2b721a8c58306a20d9e1bb86ed06ce31bc307967286cf0ddc37683330e0e0a949848c6f103659cc43c860b09fa1c9a1a8cc1f2f862fca143c3770dda15fc3a288cd10da0a1c1d692f516324c0c4d9858702b6401c59b42878dda0ddc2bf84e914ce2b720d6c19301ea0ddc0d68287073e0e7437686430e862334aaa8adf0e3259dc58d8b5706ce21b4321872d0afe26cc22683512e110c1e24885d4850f0a1c18383ad06cf490c5a243078dda0ddc3218743119a21b42bf83ad25ea2c6c98189b30b0e056c8038b38850f1bb41bb86430e86233491b88d3050e0c1c1b3850524863082282c3770dda1fca1b3d555101a0ddc376872d0b061ae415293712b26056c9868d45153a1414a3343078dda0ddc321874311a613a456f95550e5a0a941b34287850e0c1c56f82870dda0ddc3218743119a48dc3f9d59302b60a945a2857502ca139459c871324250c1e2c183068d73260c4c28c2117ea57acc06815b11422932282c4e50a0a15d465991731792175e19682cc860f2d14be18b08850f1dac37683770c861d0c46684e911aa48dc46c878f11a6205440693590e5a2b7c15293712b264c24a338a2b02b6089c11685d7158e48c419682cd028a0f141438289060e069c0f787f30fb9175e4a389450dda1cdc8b9984d16124a1c5a744ff8e4613fc9f941af837e09fc1138274835b064c37680f506ee190c3a188d90f1e233491b886d11a621e440a88d510f62fac0d68885035e0e7432186ed23fa55544b186690afe292c35c89b30bae4c0a0d7c39d11a621e446a887b0c861bb40d7839d23fa55543348a4b24862d02525d83b076e1a1a0d7c8d310b6235443d889b0dda15fc274983f035e13a4466886d11a6216c8fe95550c5e3752442c1ad01ea064c1bb86ed0c861d0c469881510f2233491b88d90f1e2fac46a887b149622147068963aaaa490c4b18b409c1b1bb41bb86430e86234c42d88d510f6226c396857f09d260fc0d7829323fa555433486b9144e113411582851c2a220a442c3770dda190c3a188d510f647f43348e0d110a490c3348b0101724a04aa748858e3259dc9218885162538368fe862f2aaa0ddc37686430e86234c40a8879119a48dc46c878f17d621b442d88d510f6226c2bf84e9307e06bc6eac6b91baa40f45824dd5b022222c2ebc15b200e161c59a41af8bae01140d74a4b875a06b2427c04d009e17ba37fc63b04ed113e0f687f30f9106be43c86430e5a169c33587033076175c99f872325421a1419b8339035e4484ba141ad81ea064c42786ff089e0ddc37686430e86234c40a8879119a) (ReplayFast.packedGroup 6 0x57169ed8760ab5319dcad452b1a562222a93dd27724f654faadbc5f1293950062c49400ab5317c4ba785caab4b05b49f255a18b164c0aac7c67b09961aaaac1c7010dce55cebed985c8d8b1cbc3625549aa225e0aa0fc4e7283d551e1b38c6f0e8954b61c892e0aa27591445e541fa83e4b4e399921925a550de2c4942a914b1624a1b88a4a6c31c749b054ff8cda190ca0754fda7e6141c39154f5aae623328bad5f722e953ce91992eca9c30e84380872f066a0a841b994812b52523640d948c8d8b5204362933f1042523647095aaa90f4b1cbe288dea9031864a89547f8afe1d02a38c1a50342519e04c80c8a8cb19441c1940ea8c305a4084545f8a7e14f4279841ca8970634a17d763033d509e10a829094f7169c2268a7aa83f22fcbe953cd8e2e1dc29bbc07b2a8d4d7e1c88752a3ff05e48ff53178e320eb43b752d38d8222ca967c5f10d554a2638b92cea4b71964265982e8897112cbb752358996114424351138242444a908c4cb29fd465e1c982af046a5c6c44a81d12eb544b621c83fca2470eb48fe5113865649ba35dc0ef027a1aea827d65929c1383670681daa0930dd451d43e3866a0f8a706c8bd18ab1c1cac74a678e660a9438394f503b5268e156811d067a0bba4b1c67d0bd11cf621d83fc8d1f19ac381935e8c371bdc32e85d08b9b00fc01e85d087c70dfc866430fb00660ca0fbc3ab1531076e383947e832713a4969410f875a04dc0d240f581ea043c3bd8b64821f043cbe181928387019c01741ad89ce61820c9c0f50ef62c340c980f50ef606b41bb810f038605940ed86ed061e234c43c945f11aa4d64943925b2511076e586837702ca076c1f188d526b20cd419586ed0aee5ebc2ba8e0d0d9613e49438acb072660d450081f687c70ccc195920b27225f645fc8cbd055a48420edc1db11a621e4a2f41db86ee482c58641c382de043a0d6c10f01ea1dec0c986ed035a136c0ed81c3061e234c43c8af902f2605c0b283890c35076ebd7868f09a2136c34f86a509721dec376895d03b6268c4d28c550b06193c22391230e8231fc46a83e7109211d20d6c10f01ea1dec0c986ed035a2be44ab8953145e05e4a26941b02ca0e244698b3d251221e4be9430fa836482c53941c386e20e0c530890712c506b6087944b021e03d43bd81930dda070c0d681db2416234c43c83e3066a0c3a1f1cb8d12ea25dc1d4430facbe1caa0edcc47137626f41d441ad872606b20e1c10f01ea1dec0c98371070206b45c6897512ee51320d6c10f01ea1dec0b7895d0aee05942ba98091c1a063c0c88599134a5e5c36584f9023a5d8c2ad97a303ee068c0cf830f2e79043e07a877b169203d43bd8b65032606b407a810f0ef6070c376857f06ee1d1432c84db06961cf489681db0736413c376857f09d238ec8cb8ae283b71bb41bb857f0e8a234c42d84e909b602e482484848387064c37681ad0afe0ddc3a280f5021e196426d877b225a45cc0e14135826a13d408441c38dda0ddc2bf87450cb2136c89688d310f223543fe81db145e08ac32881c316a61bec1f185f116b61664381941087c7196447685cd2a9e06fca0f41c38dda0ddc2bf874511a621e426d942712aa194411586ed0afe13a41bb874511a6216cc1f88cd246e21b443c88d526b20d641aa815d02be1afc15397b70b72588c39281c307c60f9414183392469076e376857f2225043e07a877b169203d43bd8b6503b6299c0c981ad01ea1dec08786ed06ee4f0c3a288cd10da465cc088b0ca32f1bb41bb8745119a48dc469887902b62b2c19a8a2f2fa6465cac0410fa7862c3437683770e8a2334436981102b6193c4698879021e0e74a30461ba512517a087c8cd10da6044224823f11b21e3c469880d11aa2124565937705420cd41668955078e0f14087961f01b6069c106861b08ee5b9c3ee41db81ea1dec0ed8b64a453169ca4648ed8caa1aac91485cc83b74c5c533819301ea1dec9e18b0d09d2064c37681ad06ee1d14466886d11a621e446a884901ea1dec396864f089260440ad93cd0df623b40ed9427873a401c4638b3c91db195425c869f11da5c820edc8cd246e1b0437d8655055a234c43c885b11aa1ff4517822b06aa220c35f86690fe60cacc0281bf03b60754125827f0d5617c446381ff167a4cd638f9334a79b1bb41bb874511aa4d649438b52a62f064c07a877b278606b41c98b0d03261bb41bb8745119a13a443688d51092193c224981102b64c5c9cac4b908ee02940c8531782b6064c37683770e8a234c42d8286a32f0e748038b3c94cf03d43bd8b6501ea1dec0c981ad2786299a889c4e915c638ee1bb8e3a94cf0ddc37684e9232e299c5714e3b873e299a126c3a702da401a0d6c1ad01ea1dec5a441ad835a03d43bd8af8835b09340d649838d9e0ad41d397c902fe4e54b8b424d89d2064c2bf80f50cb2136c3bd86ed049a38ec4c1874511a644b442d97c90c76444a944cacb066a2d924c1c371130608d4944512d919a21b4469885b09d215fc376815b0ade1114889c48320930f842cc85470a2138ee1268d5787124b82126c0f50e7613a40c9857f0cb2136c3bd86ed049a0d04bbf912d0e8a457446988cd10f221b46ab90491c760e7471e80f50cb2136c3bd8b652fa6422c59e83bb222616640d181a10d2254b40998053279938ee376857f0e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6cc454a8186160e9405a9277061238bc594435da5320e9405a92771a7a2a6c37295ec86170c2c15283a5016a1c1c94a861115020d74ac18b4686bb0c2c54086e7016a0e9438392950c2e0d7422d987286bb41e41ae4a8186162cb24eed3510e8102d6470887902ee237c90c937113ba02d4184946d10061b94540504f8dc25d5a717c6570efa1d4a4eec0b50cca0c2440186e10ea9200ec2b88e0816b02d4185c377100505ce11981fc816b237c90c88e110f2205418483a50eae1c1c152817313ba38bc199937106160484a4a84eb0b125f4c82789df150e056cbde818f0322047405a98570dca343c7b0945325fa5af439482250bf21dfc8c0549591c221e40bb8d0087ef0f4c1fb504fa4324ae4a4a49dd854a1c1c1d288e1102a237c90c887906120ccc9b8830b024238bc0bb83330e0e0bdc4ee89df150e5d5c37086e51a1e0774ba894530cc260d4b5e872907ae151c2a086d3209e55f2717c3a5054a1c1c199817311be1d5c1a582f70682621437397db075e38bac42cbbb2ebf238443c88b882e7238443c81732532349c19997d31a114a66184875706960bdc1d7975e82e7238443c81731a1205de373975682e70e9446f921909e25ddc0b2929902ee5ebc0ad81730c4e253c5858b2d295a117c564830f16a1111e33a8446a59f19dc96754f7917e22f43c5920329ed51f633d947ca92b52542b8587fa52a61e633a8b12b09318bc24558178df21d42bb6c6e5054a0cc40e3958106f2612440d55938a8e166a45cc6e92ed922d6399822b0c8e220a1aec3a5054a1ccc1ae88b90ae6206c30888b4a9e71b94391548d90f25232a48c65909b6110c21d96df2bb54f6e9ed8764a8ab62042c594f297d715f44ef445daa02607c22e84b2952313442ce49f7ae7a61e24e4c6652921240e199830a904b2084473881f0f1a13ac2c487650c2a15c21cac4bb19a50c261ca830906e22cb4401c70710050456a2a811490071b8caa44395872a1ba418483971575140632b877d270d0e561b883a5054a1c1cc2b948c86130dc41d28707054a1b9cc3f839506665eec362948d104a22f42748815078e0f140ed830b0612082406d80430a0227dc9ee45018dce0dc41d297bb117a076c15287070666523440a830b008620941e383c501b60c2410486c509ce13941ca987f2d620604ac9882111ce4a5433a89c927b90e563738371074a1c1c15283950d8a605c2748397157d0e561ca86e706e20e9438382a531190e56c4486e706e20e9438382a510061b14c0b84e90a022afc1ca8a22900762243738371074a1c1c15283332f761b14a469817104a22f427284e7102a0f1c1e281db06160c2409f820901b6153c0219885072a1404548882111ce49dc4818802952351740ad816517d62a42280d84304564a1433a8b1889fb1b9c0ed84fd0a02621c16e8fd4b10b0e94383988511be4864c485863a432618c0b2560782b6581ac48d45d311f056c2ba5889872e6222c46c6c509ca0602c44c77d06e26222c45c4190a89622617b83410dce0e9438382a50d8a523443c98878dce0ccc0ed84fd2321621693b9295310719d45d358818cea162c3b2587f8e0e55229e8c5750aee1b2c9e8587d8cea16343b2587b82ae0632aa4c2a5074a5522c3cc16f30ea166c0ab818eb0ef61d40ac859ab0eb166cba0859c84c7094c131863c88bf1b9c22f88e2b0e719d458e587181f25ff2209c5f30e3619dc20985e8b0df136c2ce586da4f2067a9cac16902660682143d395050d448639186850a8e448222bc0b308ae1222c34c65f256661a40175779aa7e55d4bbc586b829e04e2bafc16f2ebd61a61f88482b0cb1954187c6fb061d618e0ad945cb0c35444a07584d89d261322e5c71b0b9560aec15874cb0bf19dc38d85f10bd1616e9479430a9fb1b9ca7e5837803a60dac2cc65b0d5161561aa930f0e9161362bf94f4afb3047c03e81e2a9eb5f64304861129ea1d02ad7c6e707ce56babacc66d2eb1612640682ca835b1b9c0d6583d8c861d02c1bc069023d60ce110926ab05b10541ef57c5807e00e424554b7a96e234a960d7c5117e60ea2e5c5cb2d7a4b02c15c6cb0ae5605e19883a5054a1c04399948d290208c2c06c583300b4f2494792a6b0070be43925489a4321e2ca448354afe305bcc0457eb82a204e2bf3c66d28655f7e2b0835cab5f56bc9f9522d87225faa223c44724595f7610c8202afb31cb4459933f11be234ca7b57d58cea1d72978c70125e15f36919937caf6319b49be57a58b5e17ec7565797a6de4ea2909c71d24255e4e99f88710ad113fe2d287010e5e1b9c47188e126b221e427f933eaf1348dc44457818df20e5c3a745298a522382bb7c63104f15dae32a85caa9ef53dc3a0575f83226024bb181a2ab57480c91b95aa82ef05dc2308578a8235044ae145d98ce21762baec2a12a225e04ab555f1abe207faba7c37d29a92a8e5518740ae8705e49f249518b064f2215bc2b712a15cf60b78164ae6f033c0d3571786ce1d1240cc3a11031466e1f3854b23355c5694c862f25d55346a68858eae1759c43fc57098cae1ddc3a656238cea5192329c6532c455c0e01f803b1f750c3e2e6830eada710e42575663a4321b041a15645807a00ec17956238cea111ca8a561f8ca25e0ab0dd2372b011ae63ab86b8abc70c2c090853ea7f3106438d867f27f1) (ReplayFast.packedGroup 6 0x50ac9838b3f11be1e2c4a89429160560d656c8d5715dd574638193f1116d444e38186432ba114ae37086c710c221e429591130e4d60ae33a858b0eb956e622695b8b02f0eac3b8580b8df61be45a854fd91c623849ac887929f95e9632097a4adfb5bf445e57df987e05dc5f855798e0255e497857a58d0e602c455850710f253cabc5c6f916595de63ab80f498fb31d462f8c7d03263112a7ec70129f94c7e8a7931f21e95db634084aeaeab10d420f53338cb64ccaa57d4af2a6d5abe19a83c4ad331104b5755e3866a1ba439255b98cea4fdaac4c3ad2d314eb62c393acaaa316249d6544d8e021d72998c6570e99392e38695b89c8f081c99847c78f8e1fc4aa84e0d810e02fa635c0d52db12a561188bbc93770eec8b64115829203c408a48098cb2136c35543a9a50e0f9cac4423184620ea4acd839115f108c607a83a906e21b9c17b83410666566c5b3872d1c8e20244dd8b8d18d608c4469920b0e8a311c2bf977718ed26ee1998e470e5a0dc4373838d137608c4469941b0e8a2a542bf8925154126ee1998bc3124a5d52404c72d0dce0ccc2a584e72fa6383445f8b8d0f160e34a0d8a428eef151c2858776875326ec07a86e705ee0d04199959b0e0e392c8b18e47289a0a7c1c0837f1912283c5098ab1046a0ea46a784e92fb6525c7068c55102621c42a3854b101234e4af18cc9112a46440df8509059d578ec08815b27ca483436986dd073a578aa26c9bb17b625dc4ba959b171a0bdc1a0833301ea5134baacbcd0afe46424ddc2f706820cccacd89bb2eaa2e344ba897723fe2f342be80f523215d564dd82f7068203d491f83332b365d543a986290cae22ec641977918fd5d5607a975525822a841bf9162aeab15f48c849bb8dce566c383976d01ea5d5491f8c47137626f465e944d2582169465a8a730e6213a4358c37f0d615db65ce975581ea4a928ffd1ff11755c5e00987d502c1542e05c86672a1605c41c6823525ba225410d97b50f7e5692979c4cb0cf64bcab44c42d085e5c82913c0a5244d581e2c39366abeb4e3c6a755ed81de1e62acdc0b502ee2cba984c37726110d461a89370ab071124441557d8dc6076c45f9309a4321e2c984860f0e8555d62d697a494f71cc453d52cf8caa4b3aab9c70b30f916f637885bc8bb31c242ec49518dda254291ac6592469260e31a8982a50f1bc49434cbb8c8632eaaa3c6f12f1552663269498a8bf1de4a2f48c9836a5a2245dc39102f20db436688c9117552ee9288083009212c29f6c6e527d94dce3269499038e4dcaa4ad57527cd5226a3880e30349517ea2f874d30561b1c990545f8c42189c3b686d10ae551762bf85831961507e67785871a5d500e3178572a7a305bc9e852c18cca5d524b1c71512c54a6626d8489090a553c22996c92bb5412626d98210d5d3aa626584ae9d4b12e42444e9d89921672425c07f109538ee33e8715278217aa69ec397302d31be3bc93f488f3500c23c45cd8cba1732533c5f10b9d23263138754909701dc271480f8ef6566a3bbc4750972167a1aec10b031d0c2e09e8366861305bc0cf4177901e0d74152870706660e7c69e8177061202d407a959b0eee1b9c637884b0616349a425c35d073e1b9cb8b480f816a03d40bb83090cf23aa4407876d0da24e3a407c37506ee0dcc0bb8309016a03d4acd877706661b9c5e58a9f1a4e53e42a58a670b4a391c74e8d412d823d823bbc177061213f63bb86570e9a1b1cafa436781de52ea184c367061202d407a86e706150d9e184835d016a2d22184c0b506ee2d9c07a8e3a82ef1b9c05a80f502ee0c24185c39f0e0e0a94185921925a65174272988e861305dc1ae839f06121b9caa38b4682ef1ccc152830906ce02d407a837709fa1c1c0bb88bf0dce203c45984e5271d203e2d3880e89fb0ddc05a80f506ce0c2419982a5168e13f4407d42116b113f637392c086cf203c2ae83090efe13f41cf83330dce02d438382a506ce358c67c98431562212c69e830b30c634e2425c37106e62f6c5098a0f2f5e5ecc11981d1112a3324c1a884b1ab1203e184877f016a203c1b38d4e901f0c243bf8ea486130c241cf83330dce02d415282f701ea232440793d12c0e0c2a540c53d0866517a464c37111922a0271dc37106e60dd43a987510cca1be4521435d816a03d4274839f0dce1c1c152835c89fb412475484fd08b602d407a839f06661b9c1528367244260242b9815b09ca1b449258d392fa6152c45f8a672432614a27ecea920920e7c37384fd06ee551a27ec0b501ea1b9c6a793832842349c6a394f90a96169c5334367873e0ccc37382a505ee0ddc1b38e3b291246448d788bf09fa0d02754c0b501ea3a961cf86e70e0e0a940bb88bf24325f6c30c8ea52fbe3aa2824c39f0dce02d438382a501ea203c0c088c909ca0dc4969985c9a7b1b9ca0f480f861202d407a82f706662a041b893f5073e0a941cc83970682464469e9843152e203c51d4d3d9a7a2a6cbb68bc695031d4c3a886650df20d048b1837320910c2627480b501ea0e7c19986e70e0e0a9417b830906e20d76969830b917e564c0ed4309a54a1d4c3a886650df20d048c891630afa0dcc1ba8a34816b0c241858e2f15021b9c1d28707016a4a5430882a52ae64a641d280b524ee2a04a708bc706160c24a36954106b90a1e0ad8286a0f3)) (q (ReplayFast.packedGroup 6 0x1c4440187010dc20b7c3249885188a0b9438886e128c61bec36586c70a8e141c284853b2bee3f3a865d0bd0b2a432a622c71110060b7c32487010df61b8436586c707460ccca31947b0a8e141c8ba853a90071c4437088031889543637c8b3a988b1be46228ae0a82745243914c458e2231141d094a711c221e4bc587010df21b843658723118e452459d54018dc21b34365988e98fb1be457b4c458df2355c57b4bf798a602d46034bef816a30b2527c5fb088619fcbf993fc928721b4a09444797de621c38882df0df21b2c6228c7d0306543452784471aae2fda223c70130e61d74471872f0b4a2b8458e8943044e111a527c1832f36355c5274c7d988a2fbcc4386f918fa355c6064c7d8e222fbcc43870105be1be463e8bf71846222ca0092b110e2305c338867510f230b449c8c0698fb355c622cbef310e1c4416f86fb0df21b2c535988b30862f9c6228c7518fa50042a388b118d1610e37c8bef0e2229acc4583a116161c04c21588fa5220cac8a48726b1175e2c5f7c6cb271e621c5f78ad31aae622a5f7d88b0e22621c380942b311a355c5f7588d85be2a8e5518950b1170b7c38897830c921c04370988b28562bb2c45cc57311630eabc1c7012f05622e380858128f662261d08ae8b10f1c4437088038746200ca535885874651eabccd79927ed0e561ca8ca4b0fb2c7459d947916b1618ea7e92f0b0af10542574c3d987a31c49e28a5ab0a719d457353e390f2226438882df0d9a1b1c45b93e327cd14ae2958710b08757145a3452b8a96139c295578386ee4e4446692032f0560d63368b28b0170e2411a8895278a00f44ec83eeaf070e843b0574f87462232aebd2c71a8950ee1d094ee8eef114433d84db0cb25d3a388c2df2bae192438886e12f061ddc47188df26b21e2c9c8943128360dc42bf97df278a2a123bbc77728762bd2903c3a3258e2bc246bc57f240e1e3446b543ba876355c56f543baf0650ec38683a3111a6204963858916721c44365894516362d5c26895c3083252742ac85572f7e17d4a5d578394d62d12a1dd80b16c91ddec0582df2bae192438886e106ee50ecbc18d1d01ea35342bf874911aa234c424885b09d261bc663844907ce145c3bb8510af07575c1bb82df0c921b8436583a12f064b249c888cd240648dca778b4515be2d5c5958d610b162ce45468b1aa9df1d8c3b0861729dd50eec05943b07422d92a1dd5d706ee602c16f86490dc21b2c5b28b2b280e056ca1d8a971611602e38886c72f695f7e2bf858119454e2e9c5857f27b15ee626d85a0af6b1dec977574f895e57dc24155f18c021abaaefc0b909b65ef4aae81692f69145e27483e70afa145aa5ec6cb0d8e1512a1bc0ef027a52f295ec58b25b51c465358710a51f0e84a034d178bf647e2388c711168923ce36581808e231be45b182df165615fca18871115462c22388d28f1a2e1c445958b5d05be15fca1888cd240651e446a889b0d9a5f1c95e839d15be2d5c2a1870911e54af616f857f28f2192437092cb16ad4a3e3888b2b167235863859436916b16941be88b511aa4e4268bc6f905be1c4468b928f09d20e842d292bd1ac233d4337858b089a4b6c47188df116a4ae4556888b0ae233140ad9172a57b1be416f8711257a4a3e1d08d1b19a20ddc2c592db251e4e4268bc7110df21b84aef8d1b1a2e334462e866f257e328c6ab816d18165ee48b983a328ca2a12aefc71105be4af4aebc6f916c54af6324857f257a2c6aa39c66d0ec5504607a924aa32f1b1c674c0f50ed932a6274857f2bad323e0ad857095475a4446a4a978b064a1c9a887488e232d943888a7781ea2caa388c2df0df61be437086c72496605ca10876d2b1217ec3348b1b16ba2d8c3208af515be2d5c3889309112e22a48fc8307860e1a12535c6cb271d0b7e16f86fb169d0ba6386954885bf1bec59282e9119a480c4698879232e1c0416f86fb0d9629ac94a87610cea2c5449c8b330b124e3c59f4a6b87460e84c1a49398dc21b2ca0842e98d964e3c49c91970e02602c16f86fb0dc229ac1c982e894d729ac636974f152d0ba649c980b232e254438082df0df61b843658a770afe50aca0585890e82190c17497df191e32a4546c13720f10ba637d977b0172606c67482e9308e4b9a53bc6fb167d24e6bce893887df199c1f749398dc21becc05919712a21c0416f8a6b283624e454b4a6b92a215fca15940b0b121d04a398aa314ee2a34aef8a6aa32f0b7c8cb944981ea5082a01d811260f49f44a851978df62d4a1f7c3ef232d24e636686cb12712c0e1de868692735d0ca248a6a8bb310542a2457ba7d6254217ec0b90cce4a6216fc6fb05be2d4c07a82fd2b122b6222dc6cb0d8e500c3b642fd8df61b1c0bb981715dd0b7ec0586fb0d962d2c98382fd167e15fc2c58b1508b60e7416f445b8dc24b2c327865116065dec51242df8df61b2cc058b4b260e0bf459f858916660b7c1d18ad885bf1bec36692910a860cec16f95f107422bba17ec6cb0df6602c49c89370dc250a4581864f0b064b2c1ce82fd0a8e152c599857b1162610a17ec6cb260e50a4581895111a621e446a889b0b061b8432792cb073a1c0436686c722261c9c5a6832b30a62c54268845b0cf612bc1ff85d903d20bf41908ad8b0a724e449b858d166615ec948984395de05dc56c53078e02) (q (ReplayFast.packedGroup 6 0x13a41f28cc9280e15f49e591491a710f9617283e501ea61ba4aac2e501ea0f94c37895511460b94c468d5717f1255645182e505be25545518377188d255616f864905ca1c4437086cb152e2c0c5fc8cc12ce61c0c4698879118e1c8c8a48caa91471c440bb83e505ca0b7c37c86cb1146231445f93590f164a1ca09942909b625545b383e50d961be416f82e5250e504c32c86e10d9a19249c885b906e20f84241816d30292556644852b18ed228e827871087cb0b9438882df0df21b8436583e512aa228cbab8c3092ab41e4172871105be1b2c49a8955117e1e2c60e852b28522d224aac6e10e225d5c1f282e515c50f964fd82e5167a0b941f28b609147231445f93590f164a1c6b143e5826e1b2c388914905be41e432482e505821b843638cb511aa234c466935910f621e491b93f30b761c8ca06872b006e0f9435f832b24de0e741078af912aa0ddc19c83550c2e228c34387e505121e4a65ac2df0e2241e449a82e50d96307465a9078a81b1b8436686cb0d8e452409b83a7291e1caa4fdc2e50df22d9c36586f905be1c441729407118e22fc3c59413281a1b84295939106e250a461289fd13f605dc63b83ef28362a82a09cc1d1991503637c871105ca231c45f878b16ce32d636582f705ca0b7ca18939106ee32d26b1cd63198614aca148d48a80f0b7c943889110be0f9c17287110df21b84365854b09ce50fc9e5857d2be94fc61bb8c60a7c703d459753c58d961b1c2ac812d0a7d4d4622a865909b6120a8cbcc8902ee30da8bac0e3284d41e637c82e516cd32d62bf942918ee355c6124c1d8a564e3c65a4bef85ca03d2581c2e5161a2bf433e82e5232d24e60fd982290b31c0442c42e594d60b9222fc45f258d23ce5f78af08df7152c4bf452b8afe50c2181cc75016a308a172c3030a560b7c32487110df60b9449c86e10d96452436381370a8a0ffc4798b030e020ddc1d09879281d2c0e365813720f22d0249cc2e50df61c4429582df0c920c0c05a87010dc20ddc1d092c92722503c60e88d30cea21e449c8bfe85cb1bec29582e506050be63248a9685cb0b7c324871105f215fca1888d310f202d438086e10d962c0c16f871105f213a42bf943111a6216c172858b016a1b843658ad1229204dc1bb83a1280e144c0ad810b28952c0e49c9413160531f632c957e96072b6c1bb83a125911bee17286fb160631f4890c58b162131f637d8b030e2214ac16f864906061c043708cd70cea31161bb83a1281d2c0e1728589160525fe1f38951281a50fa42cd77129e51bee37d871105f214ac16f830306ee21649c846fb8e2214ac18182f905be1bec1d08b310afe25fca18866d11aa2cdc9ac8777250e2bfa295c2e50df214ac2c48b3b0a563114172858b0df22c72479c70111e531163888c45026e52f41ff86cb22921be437090790e024e84ad68b58988b1c4418180b50df22b82295c6f9168d0c0e37c852b06062d1a61ec3a32c625d5a181c52b05ca1be42c58589060630f4c3e8b0a987b14ac172858b0df22c7462282f90afa0c0c29584e905be1be461e8b58988b14ac17285892a190c0e2958c7d05ca162437c8b3b188a0b7c38882f90e02169437c86e10e46574445f88bd03d25f6c90193a706064b1a622c67105be1c4417c87010b4a1be437086cb0d8e151c8a4853b07fe175444b889911365f6c47088c515c21c04c0192c6987b1b8436595c30a8e4f2a60fcb3116071634589452b8a562c0c6ab871105be0be42bf943111a621e446a935905ca162c3708a8b0df64a1cbab8acf15a21ddc56e4b038e220b7c17c857f2862234c43c82e50b121c0437086cb15d61c8cbab9149159914ae57686e105be1c4417c8a8b1aae14aa545c6490e0219b4524943127225e941d99790949319b438088d511a6233443d887924061a1c39283b724ed24d6a9f935112a114ae16f82f90a562a8c580452b926a233490187110e021bec29549e58746588a295cad7074614acc3f493585be1b84a0d939106e25eac49a8b432bbe288a4bfc7010afe616c94a48f3a7e222b2401c8c522410be6bc582f906ee0e0c574979d143d0be640182f905be5e2c324871105ca1c04370939111a621e45918589164224e459392c92eae0e749f18ad2900723cc17cca6b05ca0be458744478cf612ba17cc58b16450b96388870105be200c1729783088e4e4446692030ec20e8c17c444785be1c4440182e52f061c041c184470ec20e7450f981315d1111e401838306e20b7c22382e512fe1924471935905be1b849e28a1e92ff111c17282df1006192438886e1306a475c1bb87010eba237c3c588e326b219248eb8649283625fcbc883b12af125fe62d980b150513fe43d8b0285f32ba46ab8ad285cb1c44380880305ca50ac22386cb28522b5c22387110e02200c17c8761073a1d7433a92f128560b7c27f88d327221b2ca1486fb1aae14ac1bb8c4a8a571ddc5a144ff8d9650a438888790a56500459842f98d96111c38882df1006237c3c594292862618c9c8837111c64d64172870128561b8417c84651aae4e441b886492f06506c61e42f992fe260460f95df28362922172c71110060b7c37082e525e219b427f986328660be4abc42e58d96111ca1482e50e2202d4401870128561bec37083a328c6529c2a588df13ce27946318d230f16542ca0d8a8a85cb) (ReplayFast.packedGroup 6 0x86c36d86c91a32591c7248aa105e2561c31a862304ee0e6c4c18d59126a374c1dc83a71bb9260e4838982a5cb03d45444aa1ab0e18cc31a86230076062c0be960304ee532c5588aa10b024b9453954cbac06389c31986231ab224d47128d6d0d3e122470e847119924f0c6534935878624d46e754278db218d436d86230b6616c413b818b01620624a654e499a32509c7248deb0d4237b2724d605077e39143508e48a84f3464a13821b12a6572aa13d5170436591c36786db0d92509c1cd84cd05e2061c08d818b014645d40ce8320a84f18d4be496470d9e1b6c1b09719064201bca1356059cda1a847384a7b8b5a2ac453d8bda9c1f08640ff4d599c1e37bc1218d6e94f732246ac969a8437086c6cb960f2c09086e01e86cf0db629ec10d88752ee20c8253dd5870b5a16ccabe839314f65816b028deaaf1700f431a862304f2075c0748082aefb16bc2d88533083d5dc62d785b32bfe545cb2386cf0db616b43648d972afa530c17780f7033a40f40515753847e0a42ba6c5af0b6657faae5d6470d9e1b6c146826510ea572c1905713887258324ffc5ad140227fc31586330db6188c1bb971b18fd4dee9bd9390adc35c641b655178b5e16ccaff9516ab971b3c31a86db0c4609dcb70828d064a572c098819d01455b8631a862304ee0a3443a569b86f237ca6accd59038e2ac2940c87b250102ce3198623016505f62d985b102f927764ee85b8ac97188c364874cac4703d468e4d198b5a16bc2fd8d188bff16b42d7807b00f217faafac66b2ba555d607a8d1e92ab16bc2d889549a3355d407a86232c4657d436487550b5a16bc1cb8d18a60b03d4688417d82fa4c12b24d60d1d0d58c66818cd50b0e342ab11d4452beb1dfc75655cb8d9e1b6c2d785b303fe40f2ac3d64b1bb6375c1de8dd2aafb16b42d9825f2af3086c0f0553f866a2d72a87c6330b5a188c2d8843909120feaa86c0092ecd542e07f96489bbb38c470b83c31bb952de16282c721c1523e2208bee847718a431886a882ff08ec0bf97c8a65710fc995547b8ca259ca9d3d3a7229d34665de8d1515123464bfb8d10a74f47041dd90c6a5d301c49d383a725d2085c6ab8348a89b0a144a0543fa96e1d22a1ac3770e8d50c616e833ea4570adc915533189d650d28f7c6c70d96319a8f3d33109c53de68f38f79092647628eacf7309324752889c6e3222547868f791e109263dfaa15c7030e4550a633a944ca827071c19a90dea81b19f438a884ea80f01a4036855a949310d421f84ae89ff1b8c321866d0e02292427f83b10766569a27fca490dc6190c336870124ee5e3427f88e29493190c3718a492ce54fce01e969aa7ab10d402985330056106a9b6c70d07464db2633c04b009e15120c1d3f316c2319c0c1892530122cdc2c68b1899074f540604c67a7e6320cbf88c4f0b1a5cf463353f3a4860eac5794567810e159a971c4712557125ca8c526f87820eec8cc5231860207c2914c04f2dc1483e31d86292f8941e61d09580904b1c2c412504f8b024f2281ec32103320c92754c0a5246122de96392ab116d358e219841e9a2f0a84377985499831adc3a14cb58e724b8c2bc44f789ce1c2c36241fb83f65d32187c4f709f2189c1874c57ab02486cab940b38166122a30fc61f31012fbe2d785ad0c012f86115837d074226464c88be10d6e543a5f0d2950d662642581c6430e852a5e2c0874890ef1e344728877104250ea2f5c5ef0bd60f64bbe4a7b843e07824fdc2bb04720dba4ccc8df0dea5f6a49ac2431ad522d627585890e16483a2b6c44d0ad9218e049802e8ee308ac1ba83548d6b1b0c35e86b506ee1c461d086f9aa226184ba987428ce7068404c81a4899b0b7c01e803b05e11186266961088ab05b4525430f88c21154187445b85be448c3159586838319840e043e58ce6218a1c3c4511d510b7e1f286c7070e4bbc1c382df0ee20f9445a87110d8e2b740bb981715e50e1e5f788b486a705dc57642e586a6305a16fc2df0e221dc445a83e505ca1be436380f515c205dcc0b8af686a705dc63442df916a0f9417280f508b61b8438882df07ca22d449a835305ca03d44cc866f2ba619043b886c719d22b5c511870702ee0ccc57695772b4e0e1c0df89fa93331b1c92586cb13310d4e45a82e501ea0b7c45a852b119a21b446988790afe13a439687110c821dc41f286e10d8e492cbab981728422b4456d8acd136629ec1a992288ee30f941d68770948f01147234999962650a457d4771916a0b9407a86c70ee20f924cbc3772af922d616f978b0c922c0c1f287110dc21b2c3638a97116a32d44cc899718ae50a4bda8c3b18b612ec337982519825c4c455967314ae21ac43c83712f6e5d5c2b981bf17c25eccc2395432f4607d45234cb58d8e1c441f2978b06ee0b7c3249673196a330646a887b116a5e2c54b82df0c921b2cc128b2328522bf245aca970e225e2c16f8b0307ca1b1c57488b5196b5ed459448b58b4a1cb432483772ce6235443d9359089a19bc45a98252f6e1a1c4418a1f207a2bf254bcb0315d25e2c1f2871105be1b84587864925ea0ddc54b96729957508468b4c1d8d8615c2581c1f707c92a5e46988792eae2b4a4fdc27f2e590f9617283e5165d255621b841c91471c0cae543e585ca1be436589552bea228c37c82e512aa30dc16f86e10d96)))) (q (q (ReplayFast.packedGroup 6 0x9044c6898f1cda241e1bb8d5917d10d4652881c716f50b6e01d85b30b62026407c802e848309041a8890707120b6a483c351071a09021a8c90716ce16b45a986eb02fa090405783af15f238c41968acb06a20e4c517490784820e5ca2282db815e16b42d981e505b637bc2ff8b53038e28ba2ffca9517b10cfe2ff97a085b705f4bbf427b8b5e16cc10c8200848309ec727824102fa0eba120c27b015e38b412082db065a25d46ac42db8db618d41b68e2d04821334b8c424180960134120427b815e16b413d82db003a01a49cb8977023e363a16dc27b016302c4a2282db12ea290c1ba8d5917190b6e1bf8373120e356453040b18162283c5ed83731ab23222058c381016109ee4ab86db0c6a09ec1b682db06ee2be216dc6c90c460b6a13dc6c90c4609ec16dc75516cd09ee05786db099a0ddcb8c8af8848336b41808e00838727fc7124115a32e347a057c0af02fa554cb0640b192ea0e0c1bb8934815f09ec685817d0c56188c75680af02b24adc2ca86aa815f05f405894c9015d02c668586350c4608741108dfb1c4a02c47368275048228ba058cd0b042e382c02282211c4a08746fd82051d0e3a6c21680370b5a02c40e18d9f0a16344454481c70506090c08a8d79031237320e1c2171c1601141108e25043a37ec102842d05ba49e40c58dbb1bd635e4751814301b6090c23992248163342c74d8e870c6a188c110821d04ee342c653818b1b3d02be6858e871d3610b401b827b0d0605f42d785b30402382c0228aa9015e08fc4ab80b106e2070c19f943105820b6c6cf8dfb0292142c72389e10196020a0e1c045085a00dc685832b02fa16b42d7813b02aa05446f58d9f1b76142c6888d15181e347c0f5830512f24dea058c17d1a16255c31a86231cda58d405881551b3e142c68f8d5927e102c619f86230c6a58d43158083051e5cccbc58274815f2aa4685817d1a3a0554a18833f1cda00ec2d985ad03c202bc04180b1142502be01d80671ab2046c0e180af155d34766858e9b1d0e367c653c50b165d2aa66858ead0efa09ea4d2cc61181e566c68e427b934a188c36487550efe09ea4d2c27b0efe05f41cb834084f7342c75640b186e218d4311838306ee2aa44d28ca7016209ea554c6350db6188c1b6818515510be637882f89ab318d436d96e09a3305f431a86db0b6616c44a98ae312ae0e7c57c92a306dd342e2d7817d044a16b4a648600954b5264bc4958082fb05f468c877d154929ee2218a7a954b592c0be46a98c56188c35486ad1c4e0894a474a7b84462fba4ffc5ad0b6655e2243cd7508e239fa13ccdd30482376a0bec2792aea3ab413c817d1a3216b42d782250c02523c22184872c721682243c225291e18ac31195750d590fee1b98c8884f309e40be8d19090e0fea4c1c38106ee2e32243c32b0b5a16bc4c182252c321804a4794e700da02c4685862b0c46121c35649838d9e18ac36c86db0c4616bc2d886c91306020403582212bf21aac35480f50b2a134420e8cb50a7658c4753498382aa18d436d94e7069239b41bb80b1134a06141b640b1807218d436d95f906da329c058811b25510fee1fd898306e205f419584871d59260e13c80390db616b42d986c91cda0e041bb8383126a0bcca618e25078237aa49ac62b0c661b6c3118b8d12ee5c6c52143fb82fa089419585ad0b5e0fec1b88601291e110c2d084878b5a16bc07a8aa487f705f413c8d19044a0cac31586db0b5a188c2d785b30d925864a4782f3037e530c35680f51a2234546ac8d1c84f305f431a85ad0c4616bc2d9893514f60cec1fd82e103c20b6c13c898310d2121a4c1cb670b6616b40be893514f60cec1fd81e105b606fc19585af1cda0ddc4ff8af11ab2321a243c5ad0b5e1804a4796390886260a1fdc17d126a29ec19d86330b5a188c2d78da107f6539c5578601291e10f42438d7b1562322466483751ae6394c2368e5a9af718cc31184870b5a16bc6538df31ae6394c72d846d14e6090c7098d0bac7239c2653c37707062982557cd791bf639b41238ab106ee29821fdc17d126a29ec31986d90db616b431185af0b621b241798aaf1af603d42ca84890ae6342c1fd9575194e1604aac8ea29af716bc3648d7b2ab23ab26bdc5ad0b5e10ecb438eac955f2abca87960c955f0dc40be832b0b5a16bc55780f52aea2a966888d151a3a2a949c84aaf926a29ec0be833b1306523c75649838c66188c2438e971af63a2455789829b4324d453d86350c460e4c13d4aaf9d3e368253dc17d05ee18d431196012c32588453d827b04ee088498094e702b205446cf8e9b1b7658fc285964894f70e6c53d8a331cd924d60be832b0b5a16bc49a8b530c9a2d9c5ad8b6507062aba6acd4952f6d2abeb398aa5a7d64f9a4c1c46d194d070e2d985b100de070a49ac935071a260a49ac17d0db618d41b68d190c66188c0bc8aa504f658d449a97191d464b9c50989fd0b0226f2554c27b154b242c4839718926b16b42d7803d2e3201b4b43421b9b7e37041e18dbc82fb392410d96471a321b6c2d686c915420bc449a803902fa580c6ac8aa517b6290c5e680b90b022e72552c5ad04363924ac386db0d923464b238aa105e224d46ac80390b6616c45529427016204c40174aa58b5a16bc5528aa915622abc381971e9ab32b2c5b3921d11aa4d64a4c8b52926b) (q (ReplayFast.packedGroup 6 0x38124eece9508e235e24c6d7790efd227e155965090c703746c247b38c5618cc25797628f5b3a6cb278e928b7338741e18e38800b0014b8995bd0b31121e112926a848305a4120446f827a57b2233c7f50f650d462b085270fa50d362d685af0d464c4a16dcea11d1e149c6db427b8dd619244ee40a39b72028c28e85211b61028e74685271b69018602580ff10c500166ef8e850146371c13d8d83000a36640678187030a394c6ba8061010e16e408cd51d014d028e05181191d0609ec6c18e850ac20b6c36c863302b615e404580051b3218ac31185af1cfe120c259967f092e54bc3d68c8d19c619c43e881a3031611bc23380fd073a394c1a6889e85b73a0c6ba827b02b60d446c1808b1d0a15842dc95dd02c509ee742827b1cfe2a242438daf131a01240028d9905b6371cb588dde890f09ec73f8049000a36640518e83007603dc9548e85010a02446ba848701b202a43d488452d1e39f421bc4352ef909ee05181198b2a3a22051c0051b3200ec2d985b11bbe028c0c58e5304f636bc54a80db019e38646c18049012200bc1df811902364c0471a427b800a3664051803b009603dc95480911b06377c0678aa11b8e3a040a681a70fae1eaca72848f0b323a14b88849904f5028e5508ddf000a366401d8d7501aa2a546d780f7014616640028d9915421b646ef8d7501aa2a546d786331b8e15e4741863501ee3a0401d804925523a149cf84370ac25c445984a959542371c2cc8ddf1d022a54b584aa19d02377c0a680051b321d3c0c381851b06394c6ba80cf00c2021cb0e4a958a32148c13d49ff81aa5ac22a0c6cf0db2012c027854092f301ac0368bee92af0124a3a487581ee4aa242bc69f0bf51d3e02482da886f146428e827b9cfa09162d785b11ac5018611f8247048a37d44ff8e18800b001421b8e35021608441078e1912ae37d2002c061086e38d40a380051b5e03bc3a78d7510ae044454a827a90af10dc71a85ad0b660b0416382c51bea394c13581e48e9f00146d780ef00c239fc21b8e35028e036413d811105822fe213dc0ef008639fc21b8e35028e00cc2d785b10f6e1ef43e192f9084658f42138e7d083e146409382f7060209ec701400580c239fc21b8e35028e00cc025874f10ae1ef454480051b0601043c9933712f237d416382510222371c076887510c716cc2d8803910c525e60308e7f151200cc3a784371c6a051c0028d8300821e4c99b88570f7a012c2d985b1007a2fa4160811101da03c40178dc7012621d66ba8aa12de1001642b87bd009610dc71a8147000a37d401e950b1b8e03c408882c117d1001642b87bd10ea38640308e7f15121d3c02584371c6a051c01982c704a204446e38005001e542c3c980390fca35d412181c890eb10dc71a810b12ae37d412881971b8d215e0308a9500c239fc3a784371c6a051c01992f9008a380c42b808110e9215e01980611cfe1d3c21b8e35028e4be40238e7d000a16bc2d8841f2efa146474088570a123a0a3a7c423085e109c4bc8e8080c310dc08586db0d92018417889571c3238d41e18dde80c310dc71a8ddf0e9e01846e380f1086e38d40a38c0f02221ef43f4810b12ae37d42d785b31d121a94aff82931c0608fca624c0f886e38d45fcc2c71bea2fa6b078e8680c3377c21b8e35028e042c03080db01aa033c70c8d751b06255c01c81890092542c6c78e851b5e26341b34061886e38d40a380330b5e16cc1df83c31d12394c70c86a52afa0624aff8df51aea380c16381ab052608fc0308a4697b3021c0534aaf88e202b2554c2c90221241e319862304ca241a550c4871d052a5673f8a8981ba377a530c0cd1c1929461d18adc886f10dc7434a0f81ba069a21bce850d9e18ac74486330db216b42d792492d0e39fc21b84431cfa12bc29d8e810a3a1244588498d8a3216bc2d885210a4e3a04baa8e7c92f35df473e49578db61b24abe82ef1b2d241e24195008e9f0f0c70c45b9810e16bc2d8967f2d5239fc24784992e1e39f21a8c0ed1b8e03c40798d991b5e00ec051c04b01450cfe12394c4848305ac95441c387462b320bec0cf01b635fa058cda701ee3642057c0af073a3462057c0af016205f40e18e2682fb02c40be8241131a263c31186c906e21d3c4838c36838702c473880b102fa16b41208c272afa39ec6fe8351075d02c60be85af048230bc2d68c270162070c1b885b9186e19249c888d510f60cfc13f86a1133630c249acd930786364219fc6350c4605f42d68241184e16e461b81c306e24e4446a93592f6e06fc19f8277015e18cc36c80b90312580c2bc93c3181d0cfe0be85ad0482309c2dc8c370162070c1b8939111aa4d64bdb81bf0dd616bc617898f015e1b6c3648a51067e57d4a4c8c3116f62a8417845b9a88a09040be8a51038616bc61785ad184e30d438195bb12690cfe350833e838705f4120898d131e188c3648755186e35645f48377075e393a058c17d048216b46138e790b7230dca228a510162070c6fd81c7126b0e5c5bd41c3a88a16b42d981e507160eba058c0af1c8a05f4120898f0db61b2473680b1077a070c17645b982fa09042d68c270c921bac49a8371272223549ac97b70b7206fc4ab817d0b5a309c05786db0d92582c90f8b7a92af0f840be86330c46062c7518d79091611cc5fc435187120e341a8493582fa) (ReplayFast.packedGroup 6 0x24cc6b48d1113aa246cb0f8914926735a468889d5007e24b448d891511d60a9438683a5309a5eb449949d58dc21bb43758ce313a935a615a86831a22347c336892d122a23ac376870d0746519268fc06f007200f40398667046a0a6413b4d119ad20ad43368921125a1bb44a88583119a480c6889433252e24543858d1e9a230e744908d691ada4ba44678d109adb0ad4490892d12a2233490197c7122935a6490937f056a24b44a888cd240635a26b5c701281d35a693b89449a230ad4336892f110e24ca533c7010e4d0ad615a892c93571bb42c5938a8867195453342b59282344448a82b5128a1bb43808d63055a10cc26689ab065623ac3f9941a9ac7246ca70890e9357246ca708393121d23de1c98432856b0ad46b58433099a0dc419588f7119a480c4d5894491ef1bb4a0d88f6935735a46b1892691ef2544a49857f271a26acba188f69ad701cc0388349128a243c38083351ad2249c6b188e110f248242a397029ad300e401f92351242254446988792fa6347a6b1d2a71a3f4ba44974d1d8cb64d6a688c9411a2200fc4a283a306664d4449085830161299e01e803f14cd3446688893307461c34376984d053e243a688cd111236346616f93749a231bb465a47f7853e1fda685d307111534262bf86ed0c9e4f644454ce3807a00fc32f85d0996b1c341bb9548994f4c9c3b14c098cda1a1a554c66d255911be021846e954319b4956929d2f8d255e32a85ce920f11b48c348c18b124d9a443c4490b024fda441c04327a5218e32a85d08fef16949a047eb8c861d1a3e5c46d2de11ede21997aa8f67415c16490808eb70cd47dd4119810e033408c8e0c8eb31b94ad646f7a7d61caa2e6c6f1279516dea4c83792f2d15ee2bd88c68b470f9c90a45258dee1732219c2df055a5912218c0e508650fde21883f6886710cc25384e286cf558ca8f8250869f06340c7827101750d3638c924a8483192caca41c9816a2e02058c7010dda53dc392405980b201440658241016207246f180d31afa0d346f54279972615fc5c841c980a20724058c0590482061402886db0c6a062c1b686230d921d546f380051ba6034406f8d7d1bc602c408d82790a0e37942ca8dec84f3376c31a8623069e09d46e7827914722a1c1bd8a56869f583c6f5424180b200e4028834f06ce374c0688d7d009209021b3c05106ce14921a7c05900a21b6436d8109016235f406980d1069e378a292cd7d01a607246f1436780b200e436c86db009202c41208108816300e42d985b112ad016602c83670161122e319862309150d9e06b8051069f374c0e4c1c91bd502c602c80d900a2378a02ccd6b00a3035405880512c5e07246bc405181620374065800507c20144431890700920244ba68e5b1c0e01642928367033a0d3a292c5b30b5a530c6fc800507c218cc31195f91b3658ec11f848301750d9e06e805101623a5443180490072024495480cb0db21b6c1a68108869f0ed473a434d844600e436786d90b5e16c43d996c724a2055c29f405981ba014400285b3016216b4a618df91d2a218cba68e07009200e404892a901da0f84483805901961b3c31a86db0b5e1f8c3f487bd069e36cc2df834d05ee0c0473a8e391182066c064924b06da0eba1a7ce5b007221d45548d9a869b016418285be85b71484092417d80b201740be4051816207240678d8700a2028e253808c80a302c40288189009257e403081c90b6616b4a6180591b7637ec7538d9f1cda3a4c29382c906cd014604880cb00a20322046c5af0b625c3a028c0a3009200e404892a901da02c4ba681c90b6616b4a61805100b2017402d8005006e1b3c31585a3091e129c7538e931b76382c6e68dfb1ad20f3c43a819d0356367c3ba8e79015e1d643ad8ead0d4a0b6c08887b70f7a20ec3e787810fd2101c047808d248e596c2928589110616dc07e834f0fed0b6e6cf85b30b5a530c6fd82c92c16221c73641c988820d32051c0b10122012401c92a90db21b6c0908109031616cc2d694c301da0b6cba6805900ba032c00280c9091e129c0518e091c0a0f3c293817d82fa0492051c6d90db6048408480ed0162016406581c92c2a048c05183012dc6088472185271c6d0726058805d00b61f2c3e287c90fd61f4441f8aa118123a446fb8e570ac206ac07e837506e60722604c121000a0f3c203852701463a9c21f834c954300146e5969f1b9115e600683e885b7032c16d80c8889f113c09142db8242016402e8005091e129c16d8e8f024a0f3c0bec7c9107e101a058c0db1c42036c0be8aa101ba387405880490072024495480ed00b200142bc850f1b2257e46df8c09091e129c7118e1b0ac2149ca68812498132a840be80cb2c5115e606d817d154202c409080490072024495486330db21b6c31186c91812385c0cd8dbf021215e471185610316046c3aa8e1317620e046844c09ac9a30240c58d909813048436c86db02165182058c0490072024495486cf0db21b6c36480b11b4e01846df8cb51c46329ca9887b70f9e38842b080fd02620674604839f1c2d329e024803901224aa405880050a1e388242bc5ad0b5e215a054d3370f7254340544c8981e2594a61bc42725f1303e2d685b32c4e530c9b44bf981e21e620f6c00b03d92fa611292fc90eb012c43a4aa181b603546b64a958a46362a544c047008a))) (q (ReplayFast.packedGroup 6 0x373e00b95de87df005c1f74dcb802e47fa6e4c0172975371e00b947c9b83005cc3442b7802e0ada6dfc017244536f600b93ae9b73005c9204db7802e5e9a6dac0172f6536c600b93449b5f005cbad4da7802e5c726d0c0172ea1366e00b97269b33005c99245db802e176a6cbc0172971364600b93b49b1f005c9db4d85802e4aba6c1c017259935fe00b92b29187005c4614d7d802e4aa26bdc01724a900be00b802e8107005c0414a9582862a523dbcd7b0f6e450423691368f6f11cc3db4d7b9dee3bd42358ef29ab33c1412190e288c702842314c37802e356461b4d758dd64a0a6b9c8b912c222f26b6c0170dae0af415d823528f935a61ee84fb07b612ba459c5a50de60a7c4594d638cfa07fa68fc017087e4c42493c047124d02ae10680aa815303540544d1d81aa567a68bc37b1a2d291e01a8a46930b192c4c24ce98eae33a2481c707120532a63768ca89a331bb49c549758c9a25d22f5c62f0bd5118622884609a231d5ca2445178de2145a1d4c64b0751341e3728956822304f40884ce3870651ea037c43500dd13ce10396e8857313ccc164135857204d24d1c2df1345315616f9458986f0b7ca1c4aa585be55c2176c2df05d90bce16f82f285df0b7c17746fd85be1bf23d3c2df0f4d2a2e16f93ec939f196494c49bb8dda61324d7c65527bd264637490cc92eb0dccad14973ac1a49624b8c2df243d259632a95a887c71ba41f149618dd231524afc3933039256e374949692b31b94abb49578e025e324a9c3a32f75252e26f953c928b0f4ca9d49418ef661ba088c0ef022124f61eb96c8926f0b7cb32492d802e0984a61809330d2607a493c0dd186d030609e80ef0a4e0304b124921a13a0ee48b1491b8f164864150956b0c1e0d52388c70b0e21245628780ef027a557a487cee1217611b485649078cba0c9a47bc14d02961c9a477d0230926409a475c04f009242f479b8493216d22be4459597250d227e97993930446132c32c867b08a2496c24180e707c2001494d829085e30b7c178483f802e0adc2a147b18bea4e123b7c0172d311d0629396b08157090c055800b0395101e067889e81831ec441f80c1001a101a33bc3cf084a0fb2169c21d0dbe0b4c3d385c50c0a5a1c33b81fa8d2f0f3c28796a08ba301ec03c8602863f0c7ca4583228b6f5574aa7848504ee171cb99456f8dc61bb468345258dc61bbc96144cd81aa5ae2219c42b23890de63798379045616dc9b983b715490ad615a90a7076e424215ac3c3137501d640f88210f1a23642b7860d0e8d01ce00b804b269d01c60698493018501be29980530056107a01fd1bb1e0e11b48da403b8dda15fc9ec8dd48073014c9ea84a701fe068a00bc017126e00ec4a24017928a2a2c3758017122a00e448d803da612617200bc071151600e448d8377002e0ab4266894506561b8c01d89372722234c4668879246e01bc49683550d7e1c9201dca8b00e200e448d8377002e00f401f955728a618fc32a8991125a00ecb3940718072246c15a8017007a00fc1cf891500e224dc985955680e32a2c00b803912360e7c48a8945055a133419582b5073a0ddc9c888d310f24f9caaa893c80df23dc00b403b802e233446c92370f1e0d541e2829d0656133201ccd19002f01bc0398017053200ec219890f0a4a00e401e894b1282249c49086ef0cde574c4758667241e09da01dc433124e005c4a084bb00de01d4219846509c6243c038803b007a00fc03985d121d23f34163834922dd174600b8941097619bc292894b0c9e01bc03a843308ca138c48795c70c9e1bbc3a1874108e600ec01c803d1d820b2477342b5856a254a219c2b512a6251448784330a4a252caa288d310f24bd445c89148867250400bc01712e2005c219895b0a4a25cc1bb85d12ce6258400b88d310f20ad44ba88c7101e25922e8c525002e25cc327938d12bd10ce292801712e61b8c15a89750866234c43c975712b21dec4574433802e14944b9941b1a3a23ba00bc2b5002e254a00cc4eb0add005e0398071069225140398075002e16d400c83350ef6465200bc03d007e005c4ab8017066a19e401c803f0ef6576c8bc8f03135e11cc8c84017866a01cc03a86970ef6203c00b80198c021c54bda401780763f1401f917900e2005c00c803d00ea10cc2e8855b083e1b1c8c6876f0a1655948c089ce8d2f00e401f86590caa1a5434b89af22f2241c7814a8b8a4a252a4f0c8790dd20cd494649d5a2523bec12390d693235134475492f8de6520a496c22b11d5149615a85250ef203d44f045258a4a01c401e80731a7a4b041a48937128a243ca0988ea8f6f11c489a42b5925a1edc15a894b072e24b615a894b121e24bc4a08657125a26441bf88ea93230dc4b1a823506e6246a496c92f12820ad44a58525126e00fc4c8892d0efa467c1f392a51241264615a894b072224b46b18944925f24b4341890f056a252c292893700de00ec01e803f00e60a6449788eb038e24ce14290cf1f3e143c869492f80de01cc3418299056a252c1cc9840856b0ad4341866d1a2227544978d1f2ba623aa497c991126634444ea82b50c8619b401f892d123623ac545893719c6514c4a2890f0e0247941bd940f11a60e7443c892e951724b468889d5056a2a2c4a24991856a190c336891b06fa08ac9bf8990925f5004463892e9267) (q (ReplayFast.packedGroup 6 0x13410a80829da73fbc7f682c920153b36a598ed29d9712e485a84272d0642e23d9c7b3058a0b1c82c45679f86083c7d340a9815212f476582c71e02159c7ad4ecb9dd2159c79f40a981523b2cb5190169d97083c197963f1ff102a6019846f01520b1c8098f231d9a5bcc0209346815311bc0198ecb1e3e3fdc238804101521e4a7f7c2c5058e3fba7efc0411e393f3e06c80cd1ee53c5e019962c9dab3afc78b8fcf1bdb021cb3f446da002045c3de8fdf08da41a47f18ded211111b641a87a508565b9c2368ed49fbf3f7c8428ded20cd401606e925087bf10841ef5001828e051409e8fdc9fff10ac1f64fb39f663eba786cf0d17b23dca7d5d643014e021c7b24fa99fbe3b748748f329def3ea41df8faa8af3012477b446d88da15e4b5d4015802a02ea7f3d07f22520efc88c4fb3a22240146f690f69deb3ecc06a80dd1de93ece76b80d920ed3ac67588f2d019a3b5a75aceb51f6603640698eae9f673b7c0668f349d6b035406e80cf1d693c5678a8fa89f6344441dc912a9f5b445c1dc91309f1b3ffc1dc90009e2b0ee47d64ebb9f623ebc75d8f8d1e2a3ecc7f2c4712d593b267648fe525c63f9a3ddcedf1fc629843dd81109f0b052c09f8f84a4ab149cb3c40e1809203840414f899f123ec47d78f152a5e3eca928c0cf1ee53d26a7494e31e9140ce0cf81010345041e21c81069d6303540678eb09fb340cc7c490431fb2538cb5b5249a23241fc1dc9132a48f0a14511410781d2041a920c6250c6e1222807d3910dd653c27dec28514393bfe7de8eff1eae43a4807518784fe4ecc1e083bd212143068c383c3218148ae1428a2b1436288c3718e18a453180ca068082a4470a14512521f89025a02817c0f326953b3e011813882031cdcab2876902012abe7678aaf205d3e1e06d8fd31f0e3b147d38471241e059c68e50299fa25adc8144fcb9f360eec7e5520f848602b2792c0411e49481606880d71d5d049e0778126a40305149398116952b010c54a50e9810e43a2083c015020d47fe2d986230db651dc17851e5876642027cec3bd21293e5e07f81389d873e5c7ca85951f393b067638ec10b2a3b0a8b0c3c122c1465e38c82ad064146367cd846f1fd131de57683a515ad309663b839f18494606235966886370c6cba35099a11a41ec1de9098a2f30b7c16c86dea1fb0984c0f50d3841e084486950f9a1f245e410490fca2f3445c87cc20b042243e287fd0ff041244628b7c3112fd53b5676a820b1db14506aa68676a26b054c6ee46f78dc60e0419a86f72ce53fee10482111ff543a6a5780a69ab3051c3cc40c189320302660d1e1092e12447b549d593aa4efc6ac437d86fa08ac3288cc106a9433e1428a1ea19b393c94a48b38e1a22cc46f50bd8756265c57450bb85be16bc38e9584a16716b4330863c9bcb01246f240c1819a0302855c46b08560364261885310a220cc99b92572d19415e213969c90cf053443348c98b8e232449e86de989b10ac62684c28bbb039402481590edd110607586a30882138a131c1b30bba013421e85c724ce098c6bf968aa05703742388d1d0fae1f643e193372a525852813c0ef2c291c4615083730dde1c42811c8792bc52a0ea708a829f9b0b7ca2745bd838e4ea49b785bc9f3f16244454f37a15611cc76f4f0796d60a945be4dc9af7e372277bc0e301053b9e33698829dcb013410c808287ef0fdcb6983fc9dc319b45144ed18cde19ac58b44d389d613a453e44cf89a6133c04144b78c4e1884024804f096d3a8637886f517a5223e497888f24293a7e015802d057d3a5e7e582c722d52f8e5c2829f17c53a4633893f69d1f0b7c157838b2e0d0ba6377837b05d13a3638095e29d13195c3be97809d0f13442cf4e8585420dcc1aa449b893621ca741d209288252b21bcc2a106f105ee15e817b06d13a06372886b10f216ec3928e7f837e0cac176433186621c1c3934e7d8ea21d4c36694b488d319b4115828507420dd4b388e1b2a2a229c2344e7b87461c341bb82a51cf3254ca8888cd286913de37a82a109ed39d6815846d1da139c677290b308da4302736c21f044a0bc272dc6711bf5395e2f8976a9ca70e8494a921b29592f46a7d8bd10dea3432727c6710cda2d52724c2332e01391e38f871d2475390e01880d725f138e61d192052e9d38de1b695610db60af46e3491b86f6246a71ac4490cda4df4bcc88e29c63185430897928f8f03cc0b1444f855a0bb2005c2090f8e1ebc05f80090016113a16dc0f305b538b606682ab14c1389e36183569c3708ac33682852e165f8a5adce1b0b162d6a712c15b0075388e310876c9c37386cac487571c3b03d45934e1b8cfa448a70cc449209e1604aec4e178a261c9c47ac10b06560bba109c21311e9384e08e82f08ce719cc15b4e0d89aa5842705c095017507e60fc85f526c138260b5939e8f1301143c484f29c0f17849224e058e62560a701c5812949380607484e29bfb212c2cc4dfb86ee0e8494a88df24321e2c3a286b7240130de1c48c369bf30eac96c4479806200dc2be84490c8a11e46f94df789c20a3c35742cf806a00cc196829f0dea0b3a6fac0fb2ff937ce274983e8007002400180d32c5537be1c0837716f937b618086ba90eb58ec16487e90f7a044200bc01710e9379600b932a9bbf005ca134ddd802e48a26edc0172455) (ReplayFast.packedGroup 6 0x1f5c031883b06ce10241e790d9041a083c886436786ce0834107910e86cf3fcc8738fa32d9a43b2133c0dd01b6099a0a3c1a70fae1f643ee88050fca072c1b38927028e010c7f94367a1e23fd47ed90ee828f249cb7390e68207110c2ad815302ae1a0c03e949b0e6e3f7c33e863d3002514436586cd0212595c2da813b2d8216542a39555281a08fc3ab819f013a12ac2478d830352051c1ea83670982040c2f283cf189a11ac869908a8bcb41cc106905a86cf40e482f908906ce3b0a260c48f1a2213021eacf93206e421c1b3905c828f011c0218fe0820742a47d092f90f2622043f28807206a072c8308f8b20be1a5c82e407f9f6e02e47db827104ba09ac13287790b2a1cdc1c9818b07aa1cf437e85e50ece1da438a87190c7a3f4c081814700fe054c7968f14828f3e842ad81b90102108c6448139005208040a38fb91e625b640a28bf89e63011c0229104828f3e6c862909f211e42c481d90b9028e4602644cfa11fc517961ea873d1f421de437e96570b2a1cdc798876b020218f47f4807f027605640818f151fda258c2f284ab1e921d5c6888fc319113fb63ab8fb9034e1f5c3ee8805013a123c22c9053083e10cc4939355238a11ac8ed4f158b2a1d5c78a89630bca12ac79c4f159e2a3ce425584209fd33e842ca855b0372108cb1081031fc73e0c78a8fb9034e1f6c80587969e2b3e0c7cd90bf218a3c548584f318b2a1d5cb3b95552ec63ce479881591e593cc62ad96211e610f56b2b85950e6e173c21d96bd07ea156c1ea815321665db43b594709f6f3edc2218fe29f6f1de47db86fd0cc20b7c2ca818d02ae49e408f855b037200a40408423087658842e7825f08de06841368edf034e1f6c78596751fcb43e479f87969e1700dc0188f0a9fc761ec2ad4fdf8886180c7ebc07d0ab53ede7db87690726063493c81a09f6f1cdc7db4fd382b23f46bfd96a69f6f0e4c6fa818c9f5f4ddca55855a9f5b054c7cb441ba7fe258cc33841b005a07f2779c1b31ac5099e7d7911121a20d9c821425584ce0952081cef30206445a77bcef707860f047db4579844615e27cecfed1f393ea612b82690c793c667ef8ff69dc7448c09c4ec59d8a3f5c7e98f191fca3f42136d0c91dc642fc862826d21713e9e310976e9f2b0eac0d24f91a2463e5a7c2d3ff0bc93e0e7c28f829f1b10d42104f8984b2515a080c15302013ce681d90bf218a3ce4a9790c8813b1dac39b819f019208dc04e4f45865a3012798c6830bf63cb278bcd871d4e3734751952f1d293c5623590b92cd240ea2f2c73730ce258c7d385e49deb199c244472ba2464c2c9b147298e521acc3954ecba162431477190c91e7242fc23592aa9d5f3abc1db83c321453abe89783b920f528fe7c696b717f128c61428a3f066628c274bce9721c909be13796ec8dff189c37f431f875a0c7a6acc0bb03190f7eaaa815300963e5c38c91fd25ea0c8415b862f0dba4e741ef4003a9c60b8c87c8f9b211e3b2c01981471ab21e4c78b879700124cdc16287af014e000c75781891e61000e004967d0006125c85b47b38f663e2c7c782c31f21365e0c68265031d17ae2f58f9497f33e2478a45eba1120b1c82f435f828a2fe218ac6ef16050b8e023804500823d12136cfe908e23bd20dac7370ed216b436f81b50ed60d7c1cd825904da0b8c85995ef062a50346cb85ea9d7f00cc01b80311d7d16ceb6287bf0b653ad60b681690736074c017446f9d6a11ba7c3c43323a610948e34f25808e3c927c1d0011f0605047c74f2d9f5a3c7e1dd83c322d53bfe8de83bb22893bd629396929de7040c7f74edf827e052c80b4ecd9d6a3e1477f81a70fb21ee47668fe31f5d3b36a9b97311fe93aee3d288410f6e02b4261842b1de5045e7c28f21034e1f5c3ec87dd0f561ee4b738ed52a6e045c80682c71fe102a67c280a91f0e3aea054ceb50152480275ac0db1de911be77a80df01ae3b7a236cf1f1d6a3ea4236953708de3b343de842b2a6a1fa4844956320bd3b5e3db90771dae41ec9558f2c9fc70f0c1428efe9e3b12c421a90589d070e6c7418f1d07760edc8f24f1d873642141dc83b522113a0e1cd90831d06442c519911a9d933f8c7648f1c9d070a1450a8a27145628643818e828867109c219431f8e320c7a832c21104124192857c1091af942b61d681a4a0eb4bd4bb1505581ba010c09f96e72dad414e82a91ed216a47a27edc5910b26158429390528983037c26090731fb641ec92a9074a06b42bc8569035216b15842c85085a0de41b4519910a9e43010c7904fc387863f0c8c25069a45e423a7f6cfed22b60f048885067a16a49b48c64f9da0ee3e7484450598d02409625984b108b2107a809cfa11e7e40a406e81a70fb61f743cb892708653cfe0218f3e9fb312648bd4fb981b603748a24f4981b63d221b2cffd05123d2215fc365075a0afa7c4c3c307763ee27c2c1451f0932267c48c891fb10d7e39b876906be1b7a7fecffd217d040e1068211020643727fccff922893fbe0818feea017011c02190249ffb463421390b88b6716cc36f4103840a040c87c4ff9885644e27f7c20f21a93f0e7f78fc29fef458488b4fefa11e0374b5b90169fdb0efc1e1911e9fbf48bc1df91269f4f0f6420d417582ea00ba79fc047008a3ff2790c04500823c82791c7e503993c7e0218fde9dd3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce0a98779022e068c0c794d907360b7c8ff90328247051ca0396570202054c041843b0886000c341829b0b2a1d5c237812324fe0b0412d8eca8247051ca0396570202054c041843b0ef2000c0c6816d02d606547cb8f910332048c1cd831702e50406b2b944b28ce040212dcec501ea4802080c547034a42b43bc875701ea040204fc141013d024e04980ba83c7149c18541b5833e0b8c0d141739de60bc208bc3ab17da068c0d080c902a63b3a082c6230c66120a04ec3b720dd000e04e80b9000504065958b2d217a2b4a03fc6db0db242ba001c09d00fe1cdc34194070b2a1de40018157037206140808681095e189c31981170dfa04143b48faf1bea03eca168d82822f027434185950006055c080868104ce156c221807f0e6e045c78c81b48203000c0ab855b088602740c286830b2a01fc3ab81050ed65d8c79c810102ae156c221814725163c62082c1a3034241d404ac0f730d5015e93c942e80071a0c2ca8147280e027403f80030d02015c2218fdf29362fbc38a9555031e04149459543033612ca02bc09d0d06165400182670d021d5c07a8779280e01fc2a380570dfa32ec04a87691f5e05cc0c740958d021d5c07a87792aaa59dc98d91fd0da650f417782be80af1a040a394072cae1cdc34185ad0cc2015c08b80951f3a078c25984b11e3a538c0d488c308b244d483381d3005e3bdc076965283c7066c0c740038eae03d43bc86830b2a051ca03809d00fe151c00184432d823f7ca4d8bef0e2a19f4aaa818f020a0bac341928b1f3a0e543218b2b0dee2aea001c25b0ed6000c080d1231fa5000e04e825b2ec61de400186fd0e7a1a0c2ca814700fe4a2cac38f9d1e320404a7181e284b7000c137825a857f4eac15f82f51aa22eec6068d0129f235ca17ac6f716de265c5c042bf98ba2ee4bc28c0a84df1d5c3bc80f5028e01fc2a3832b1fa649fc15682f3037e2cb45958729118a4d64bdb8b2484b71a0c0a3809d00fe4a2c0ffcf2d036b41a483e4003828e027439b86831ec249fc0ff81b50ed6045cbb18002836b0274bb181b483ff19844b18f852d7a096c2e740039f1a07fc03f8661031e16547ce87690eae03d40a3823f04ea498c78c800283ff3e3404e85ad0e6e1dac03f85951f3a1d5c07a8147280e074c13781ff1b6a06a49d88433057e0b8e0a99564857f0b8c87c8f9d29c63e0c1b296d900663bda0dac1471ec249fc341809d00fe06d40c7426782b23f4c0dc90750961041639b85c504de074c0ee81051b0a0afc36f42598e0a1c1c3818c12822f5d2c12b89b1035242ca02bc7370eea1b1c08b8056836b024c0a38169034a054c771855b08764a2c0918ef32e5905ce39b9587020a066c2598f1d0c4e550c6c19867285a0bd2091c3df0349045e39e81a92a350276341807f2cae051c04e8595022e055c0dc855b088606447c8826d02463ebc78c412382ae03e408f8faf12bd045e03f8194813f0c04005409d85323e9a03fc7570d0601fc2d885af0c665d547ef809d0b2a5db40c497631e2d027603f809d030e16540a394e71bd635e475189dd1b9a45f4722409d80fe16bc2d89755000a16546cf8ea71af23a8c74a8e93092242aa03fc07f030e0624a03807f2cae1654341809d090a10ec2ad81531f5e121477a845307f2199cc18955d0e6e09dc2e481d31afe04143b49470813b1a0c7d7807f0d0602747ef81472936110cb2b922902a604ecb6085950a8e11bc3bc95550246198439b867d013e16d411f87570d0605a40b79123033606d413b823302e636dc1e68259034e1f5c3ec87ab0f72201c07a8ecd1ffe045c76a95371ff6400a12cc46f1d923b5c832826704b210ac25f84bd1e66546476e42599e423afc3c9933704b1099e79a8ec30bd61eea12cc2591f323ae4b798f1284b303d423641b5a8a61cdc2e28f8907ba06d2091d5550cfa1c54b5e83f50bde00b4b3a409d8d063ebc04e4103834e1f643dc87d70f8603bc09181112e5e0cbc8bb40a180863c9204ec09d0726051c03f816902d602840a995651f2e3e441a4872b1de60f7a050c07f014202740a396570b2a1cdc0548f8922460964081955484b3165423796570152448c7e981e3028e08fc12c848f149212ccbb6819b24a6099c78f8fb084cf43e42378f83034e1f6499b87d70f861f7475d8aaf1f9603bc82a812322ee0bfc8db42598b2a595c05491231fa6051c7c68f8303c61d5c10190f901ea404a050c07f07261654237809d1d7e028437f41e39f364314833850f216102863178147280e16548918fad1fa638ec7c187570ef205bc317912304b2069c3ed816907ba18ec3138737248a028437e85b303c61da401681a508c612b47c38fe4814318bc8919245034e1f6c05087790eae3ad41ec8fe5086603d4814425981ea419a0d4c43b3001027621d809d02a6156a0a3c0811fad040e0cd84b3083502a63b5868128e102762ca846f2cae10ec39e96bd28460fd4c00855b00fa056404e976d004e258c7b0823f0eae0c7c1c68e9f0206096406480f501523b32081c6610e6e09dc85985c90ece1b7a04ec75724da03d47fe407f9f6e02e4341807f0886156c03e949b0b6a3f7caaa8fb704ba1cdc138867d0c7a054c0ab813b281a174cb60826b04ca595c2ca980128a21b2c366810902063e8411f8757033e0274255848f1b0606a413381a7028e) (ReplayFast.packedGroup 6 0x141f080b90915304e38083a1054252349044bf99ec610947b443039a960c0c6a74bed888610fc357426d887609b25dcc005084a3a4a40dc81b101a47ea557c333066a2db208ac1151ac9293e37486e7177528fe3388c4491af235c46e861511be1d8a4eec8212e0926c6024804f096125ce15e83631b8d258e33c928892bf04dc1d742b385620acc11e8dc6851b0a3414780828ce719cc191490f8afe1efa461c67b304e12ba440cc8d07ce33823eeccaf07ce34ea3edd54f0d551f1e32c958e882b10541c347bfa5761d14466886d240620a23ddc32d1c711dd61d08af28ee70a941508b728ecf192451244898ece12223b5d6f12a3a29823b4cd972ee51d9e229911c8eb31c7c2a286dd207a067a3a9c643253e1faa3a8c42b2ff11cae99d90268e5320ec20546978fae1f643e193372a520492330c0f32c2917be36d8d6c8bd71c0c3ac43ef87260fba06bc0d7241d1796324900e8b931d5ca0845c58cf6383216dc14d05b511a632284688b831c5c67445b786ee4a3a2d9c09b24b9049e09e812688b3081cb9d43878cf60e1a15cc459057114169c091e689bb19842db44d38dde50fa260c63b1b5d12ae25884ab0966013c6d344bf8106366c73644bda8465af42a244ad88765bd215ac2b5249112ae258937908df18cc31584b288db10d420e436186c20eba005d07f1e760344005446381161f1a219c3a115c9106e757911522d20eec846441799ee105c2c5858919b9105e672858d1a490f661ec841719b231b405a8c1a882f507c6a143dfa52e0f7694e8c0887b333ac69585871a7d099e48782671e6d0c6e0d1831b033d0f561428a20879b03740678f6e872b0ac417643679f8e3f041618fa486cb19043238a24869f55149f59208863f062c0914091991632342bf8c968007000c048815730e90bfe2ba85770da24c82171c7510ea61b1c71142bf887e0bfa137c26f23a107fe62983731755024604881532e820d920fec443249d06d666091d523c102460da8683012207fc28281fc83ff056400195891fa107f60018123036a06240488003036a067c74e97628123000c0da873703fe0afcbb180912a02492cb4b86810d9e066c2ce834f031e128c0fe42bf800606d4341819f03123ebcc3b812283ff03a42ce41b5836a054c18f974103fd06d63418faf00060c7c0c6816b0d0650847ef81950b3a137426480c903763e3425c816902da56242a38367280e051cc3a9877040604ec17182bf18de36fc1f8839b1d6a06d40174367806600c476043658006167218fc0030d06595ca108faf0b3a10fc271818d2d2e066cba081532b12051c101848f02765a9c0dd800b034e1f5c3d580c32bf90c1673a902085ff039427142e383761a0c2fd800b034e1f5c7c08f1123c647e43d582e285eb0eacc0b87730da65282171c4992d550b662489056837706ec75842bfa1f2028400596d9239e10948f1426f89323db2136c43f0909099e238846b1db9096e16c821f0f7d096606780d51d6d002e83f8f3b04b23fac005906a84b342447f5830120d507feb61848483fb097431e41bb81b648120dac667046609da0b9c6213091048e8c38fe6822f453c7da850f2275040618286ba80ff4bec0b140038b2a045c0ab807f01f2047c0b7818702024bd400186830246066caaa82931fbe3f4c0ff4117acae01fc08086810006045c0b9819b3032024a0b9c003022e01fc0cd816f02da05a43bc8101032a0e6c2ca812385be1a0425884b31e3a013c1ee8da72499045e03f816d0ef2040497a815b0d02000c2a386832aaa1dd40a396571fa61b4c14d811703120bbc74141178006040434096570d06051c14d87790b2a4bd403f8fad1fa655547ef816f02b61cdc3ab811708de03d40918a3f20f9048e34193bb248e0a14269922a80ff1654001810102e61a040da950108a212bc47c8101000605cc34081b52a0211442578d89000604040b9818f06e21a040da950108a2292425780c700921de497a85470d0606843b483ab07360b7c0a38fd300fe048c1788a4f0b82171c241407f9f060b7c16081a107561da43408451095e1a0c149846525ea123c39b86dd05620acc6cd807f03fa37041e984170c7e498412c81bb20f90966341891d2776488c12c94f30dca4fac3a141bb9f663fe49aa41b5abd2067a0b9c59502024bd40c680950ef2000cc0481910d021cdc0cf81a10092031c3b483ab07360b7c08d82d71afa35a436f41238e6e0bc471d93b8822f1214aae8451087625cc1e984ae80ff067c02480c700fe1b7c0dd863c8203040408b81852ec6067c07b81b4822f1a0c3bc96570202055c0a39407010610ec2218003053616543ab8485022e056c07c818702de047c091986b2aca065c22d84e501ea05cc77f8395245657348a68f4d25c63be20b9d09b214a0ecc76b41238202055c08b86832cae05ac0c38147280e020c21d844327fe108c0dc80030536165405491231fa60324785846f0142080c87c812320d23b5a091cedf2db1045e00196570d06051c14d94070202055c041843b08861654785877927fe108c0dc81170322539c1cd811b05ae06d4091986b1dc6559438c8321019200946b1412388de0c7c13682031dbe3cfc87c96d88203048cbb181010246065c0c64123828e501cb2b810102a6020c21d84430b2a000c09181731f2e3e44049930b2dbd)) (q (ReplayFast.packedGroup 6 0x327c33885ea802302342218bef0432087c102807d0c5616bc2d685fb0c4629ec356877b015e5a1c34180a3151236b436c89a9000a1b3c2ad85452b0e004428789350316005c62680850b72001401b84c710a621443cb933702965aec6b74011ab0e00141f081050d9e1b6431a85ad0c4616bc008818b24f2313413b8c371946329464e8c9f18761c0c3719775147d00464d48005006e364c49a80650f320d7c41c801104360fa40308c4c814702346f38ea30b5a16bc53d84431c425a1c1e18e3c811b166c051877b0166166442b84db09a21a9404697111bd618cc36c8573015e00142d685af19f614342838e1f1d320eec1e1841726463abc2bf86710fb9130e23584c686db146443340b38b36166442b8ea28147001436786d90b5a16bc2fd89e90f5a130c0598245011a028c28c853f029e133c6f58e9b040a01442168507029a361a059c7ad13d200141f086330b5a188c2d88553267a306c0598185031635f408d836c8aa716bc2d685fb000a3a6c2838cfa89871eb42d785ad0bf600141f0810509860ffc6f58e9b1d2a141c2358ca5193a327c6508ca30dc61924381866b0baa225c44c878b11561d0c1e0899a898700143d685af0b5a17ec6f58e9b1d2a3a4c2618507029a11ac1e785190aa5130e00283e12c7a04142d78deb1d363a5474980510a0e11ac1e78c9f19320fa4202880710a2130a4f4c5af0b5a17ec0028d8d0f5a37ac4f48e9b1b3e16647538dc51d2633ec1e7851d08ca154a6e2c005085a014412285192ccd33ee75386330db215cc74d86cf0a763a4c28e8c9919f6160468047ad8b5e16b436dc5fb1d451506025804f12f215043d686da9b1703ac21f8d989b0f001401b8e9b1b0e01046c54a958a0e2a524f4c9e9000936b6002842508563a2a6cec58d0b12270a6c9c1450296364a4f4c5070a1e36724d4c0511bc6037c6e946db800a16b44d489d107ce27a21b6c6350db60db400292791466397c6e28dad1cd2398c2168507205d290616e9836946728cca818a409b1b58dc6c64dd7843e0bb26d2c045008636926d4c2612b69368e6d48dd70282368a6d4c13f029636a2643c433161930d661a839f190d146e28d8c5e9b0b361487f4eb5a8321312758c71f06493abe38095990e4d09c63838270989f31c42c58c4e9d3f18a49b54e0fa062441c8c8914f013e3dea617c5e31c1d11f623e9170983b00cc0188ebc84e31c0c617425d84ba09c431e491d923a2d722ecc02f1b2217625e4c6c70d9614fa5d4cab3066a2b7a557caaf183914c6298937884df3a7c1374aaf955e162cbbf4aaf97522abc7a24b7396e62f2274fc491092e3d9a261c4c3085e3a7a752c079019139d638f8e749d3f10ac8e44e9d841e3d6a741c0f5177939d609b94cd252139b609b942e83870e840e14e5384663642722cb2d15c205dc57b4e3b95e62ca40bb8adc9c7340fc5624ba9955e2ea2606c1c70c9a093a5dacc0d2b412ec61d18ab296eb2ed4578817716e92dce5d88b8502ee2dca198c6e9066138d61d388ce9c4f1b8cae74da78de60cd467b4ce189d633824c8c335132135762758da6983f307c2c4912086470ca419196211af5256e4ad88e0983b30745b9833317911c3e38787051ab90c1e33783069c471b8cc1e4c1d866a3072692c57124664b6a66ac0f519a933a6385858919d130466088cfb02ee3492610c7790cae14049b28c21052d38363368e529843595c9f44c1d97920cb46104c0d8f1a2394a144bdf87462f7a5ffce3515dd2fde672817717fd2f5e1158a289207195c3be874c8deb1c2c1d086f52ae523462c588d08deb1bd446f485590aa60ea344d58d0d1202942228ea491a311341ac42e59a6a0b946804877a956176a2f9c2ad05e10d6e1cf835a87ef534c1fb44118be61042409c6e30e45202e0a8883086b71b8c1ad435990ee30746cd40758d6a0e8403a88d124fa0d623c4cb79016a2f5a28dcd1b016a3032277cbf719e90d6e152835b132d13b637686eb18b10d6e98693090a36204c481422f8e06169c39986e9066a0a84af18df52fca22fc27684ef2432202c1ad82cb045e08b43c44df58dd2541a6e6d23524760e1a1acce2706b136fe37788b49b6f46ac80e852123611bd627386f49b5f4e443a186511449104620892129b4f11344374cdd8dc6573ca5846f58dea3372389c713054a4cfa6cdc3a12c121d8a490c9212331353e6a790988ce734dc3394d9792a60cb4aa5409f81a2027a31bc6270c5e1a9a259c62d0c6e12ca6a7cd4f22be0f0c8924d858416084487d40cd84b2033479d4d7f8bf217dc0414d798872508a6bbc6270c5e1aaa6b6d40924ca59523edc6590fb535a621e8ee49aa30ab41774d4f87820efc88a47b38c5218c435543b385821ecc87e8261004a5d2204ec3b3212602748404be3a4de44a41da913288c7118caee94e48ee71dcc5f14d4389d61134a374d3b85be5612695c1cf05d91d9e3288766985b05dc6164d118dd233de380956d0e4933a633692b099c319b4be6857099bb0a841b992d299b30efc1da95130e4d2f86321866d17c12a1e543837518bd33063388cbb8ca22f821bed2190f160df21d9ccbb07660ec48364cbba1060ef48384caf81d2382a64bc44d10de6202645c37f15610aae06782ab29c9206e40d94ac9913189c31786ac97db2fb4af84c4d800a11cc2358d769837) (q (ReplayFast.packedGroup 6 0x1dba44ac223306e4bf2260cfcf1e1a3f3c7d542bd857a3d648c1849322fd0af615e8f5509223d5a15ec4971fb1074e4f4901082eb23bc793417382e608d41c6817525be22540e980b93036047cb30848509b652aa0bac2bd02e24f920b9c0b9071a08d4a84838d09824a4c05c817303220fc40ba45ff8bfe2dea600c7790b35222e328888a8e97160c3a54bf18b06274a5f7c0e71b512f7e3bc93cc97734c742ba41ed8f561fb40f680be97333d1c1808f28972338ec5ae48f791ee0ce41e344018802533a53fca7f0e020e8455f837305421ba437c8b4694ff0e843318a7f2eca02e41cc92c117222f145cc877d178d2e66a4f9569097255725c8d4e1164529fe51d94e114fd24be077850f02250e161c2892e9517389c6714a8980964e8a4c2d5d507561b4c1c897e8908f211c4c24a658c8e0a14ab7495f8346257c0cf4a31819e037424e48bb91762bf24dac335146122ee45d8aff136a2a2454597ed2a5a2fd45f8854b10b122ee57f870b136a2a2494b88e11516299411a88bb2a8221e4385872f1722139c5ee8b990fee5fb465c4b918e161cbc64d8b9109d61fdcbf68c9c94cb2bfc38589b515124a5c470887911c621ec5548a6517ba29c24daca8b15122bfc4da8bb5872238ba4dac70b136a372c65885890ec2238443c8b5d152a2e5c19a97d319412a560b68e8e95172b945458a95162e2a2c7448a8b072e2a2457f870b196216243b088e111be486419389072a8218fc65b8a6f06ea08ac1aa829d1d022d7258bc3270c4e05bc2bb4a9595fe1c2c544929711c221e4471887b15ca2a2c554954114ca231c5384a8b956e2a2457f837309ee2bf2544c7570746321c1c892e1159d29ee371870129fd29a63808a8b24ed255615f884b12a9092e46c878f11aa1ff41258e7f07892156158885488cf119c5304a6394c63bc41e18eda94c73bbc77e83bb1db114a6385937d0b1213ac2944a4f8dd20cd47574a3f8706506c14292d6883f5554b5a841e873f18c4314957f2bee4f3a0e1c1c3073d050e0a180ef0f421424a9549e98a4614848bf49a98b16470a4cdc4430c6e29224bcc64f0c9232da4b9c67b20492556356819e926b308c6a5817718e923ce16f97a891cb6084abc92b705d923263bd8e86805f360cc2b802e91330e845ef439f95c60e7c57c48978c9e1924656488b8706346243bc6510c9e29a2057c0af2b49215e07a8b2890ab074417648538e162cc22c9c59310461ea21a9cad706a62d12418c38918a905d60b8817489eb19fca1295c3083207ec27a8d829033222c3c688e528e5202e9238b428fe70e841b984f680b313a402c93da8fbb2b4456a93f915b51eb65b5817717311e6699392768ea3026491e474f98fe566c61347298dda1bac6864531819e10a44334005800a14c212ec00504b91c96002880a8dbf00148bc46db800a3ea236cc005195d1b3e0028d3a8d9300144b942b3800a0aca12ac00504a91ab6002883084c7001413146a9800a2322352c0051c150b4e00282d28d1f00146ed466b800a371a31ec0052e4518d6002967a8c670014b42462b800a49d207dc00501f5188e002863c8c27001436f45ef8b164c0c91992bc8bd7162c5da45b99822318a2d8cae716362b440bb8b0e8b5f0f3c20545ad8c5218c435345739ab6101469a45538746285a17cc37b05f1150633a8e4a8a7f52c4a4994a51945143696392950cea3002282c1c3258e2b6a261c0f51349122e73d920688fb1c0c19b872480c3196c11a806088df19d43388b1688db23cc6af443790aa1c0c33585d4883b03d468143e981ea346a1b6c7010e490d7e38087f284ef16246704271901e308203ac37700e9091692d8d6c80a31654028421b8ef252a20d8c6a310ed033605280cc820b0ddc40c410386e6304a059c3751c3502be32d85ee81471c041384097812e11f2048c6e3149d02360a2810280c31cec71b40598c2638c2028c43f0a09005e1c98dce80231ca43c340058d9e1b64008801700a225e4027804d009600141f085410916303c5dc8059000a00dc74d8dbb152a3a4a028c9791d45005e6339406802316b42d786c90022592c48185fb002e16543d680051bd63a6c028842d0a0e01841b6824480c3001474d842d00a23a9c749851d10cd005e00886c9120651142cc80170b5e16b42fd800507c258f4082862b0c6637ac74a805100c2123c2578437012101862a385af0b6211b4002846b0b5e16b42fd8ea71d260184248850d192a324c648868f14c5005e2d785ad0d92240c36d4011802e004404685951d59005e00885af0b5a17ec046859514f61aa2008c08d0b5e16c40518011002e10d421b841d1bd6123c048c00507c258f474a8dbb08d606c2030c0051d263a9c1e7968f1c2a0fa200bc011014618cc31584af0db215cc00283e1020a3a547498ea708d612440484011814600141f08105011a00dc31586330db216b431185af14f617ec22186ad13521a0c3bd968717de02bc10282190ae600446f18de91ba210ac23584c3008a214c41587971b4610dc2578de1079e1244b75858919190046046862b0b5e16b42fd862314f61ab42218bef0432087c102877b015e5a1c4d480a3000a0f840828547006e16c400883ff2eaa10dc4aa85191b463694247846f2b0e377ca808c4d002e143c49a874f04365ac43a88db2802f16b42d78ca3193a) (ReplayFast.packedGroup 6 0x2b478d81110f7a20d43d287b9006604fc0278f6b0042001c7c080d71e82049c3c995331eca05042da81630ced05060268f470412003400f806b03c2530c11f8eb703961302093c04f1ed6008421282b481af0b040258f29015a3c6c08887bd0fd200cc09f804f1ed601347a3806900d6001c10381ab067e073449392f91d6e16d47b984252e563d92056c2c100963ca409f80cd1eba013c7b5804d1e8e008403682e11e82035c0938eb7048e0cfc52387e7084a1e8c7b296d50159049e06b804d1e8e03347ae82e11e82081c01a804b1e5204fc0278f6b0042001c0a08f732db6049a0a0c4272db1049e01c8f6481af03347ae82e11e820b040278f6b009a3d1c0258f2900d2019c035806d04b2036c0c2800d1e56035c00a823f298a1f8c3e186610a4e3dfa06bc06700d65372066c04d00963ca45cc8299024e03340f68f1a819b0b0c75b80310532013c7b58069004201ac0368f3b019a050421284271f023d947b983f52a665b242328f410b6a252c06b4141853201340258f471e5205040be80f3077e3cac0c38f5e8587062c16b8f3a824f007c03582c105863d040ef812704d609847af83bd0019049e03582c1003e0b0c7a081df053201340258b991e8e082c7948141009e3dac0038eb7063e3c6c09382c50f923d7c12f800d1c8610947c097351ec90c7e160983685af0efc7af42c38532012c79482c705863c6c7af818b030e3cec12c96b11e550ad6a998f648533012c794804f1ed6148c7bb8519280d0946c1b8f1a81af01347a3804b1e52019c0358b9904a23c6cc1b82c12cb61f9c3d180d705320032128c2c703db50dc09341cb840a082400680eb0d460a620bec20b0602220a0b1c50f1ef504861648110822f18dc22341018f6a539204cc48f2ec5021625a866080ff0c0409f94ea8073011c01b84252db1003601c800d2296053483f400d807200348048e2920fe052c0a291191f6a03dc042853500f314bc3194039801a402471495932296054c83f8079208a45442ce81971e9e033cb9b87d70f56066403f8f970186123c24c913f1f1a5a9438e83db0d9e00e415a407f801a402403c9045033241fcac9914b22a2065c7a797370fae1eac067934d227e12640614079a0fe0034804914f0b3a45442b0807f05563d3c0ce9133013201e40d387d70f9e201407e83a10b2102668a8807f229e15840ad800d2012021428c8165026e163c666887d17ee1f4407e4079a0fe035477d800d2012067471484c9094612a403c825d17c501feac9914b0b3a00348048153009601fc0ce80e5056a1dbc8a94085801a4024ac9914b02a661d203fc48f229e564c8a591510ac2056c83f800d20123d3c0d1808b2e6e12643eb913f0f9e1fb42998f8d27aa058c2e982f706320c4400790fb1b0a07c203cc0d5019e3beca808f4e801b41fc09f8043229e45442cd859d001a01fc7a780e500f244ec01b80851f6a055c0c281871bca3bec10280d51a3a11ccb6c87d9084a4cdc8a9913f290a4fcc4ea408581de5cbc06a808480f301fc7a7810100f202643958fb482031464293913f07a65b7204ccd1d010b3bec0c4819b17c501e603f8f4f013204fc8a78157030a379477d80d51a3a54e489f85270d2e01e48a9407f827e453c06797370fae1f643d5933700fe3bec04396f12d565a34232849922765af489f407f827e5cdc3eb87c3019e06147da96b70f42045c2939729227d003682280f320fe453c8a88561001a3bec68e808900fd0036090800d099250ba006d07f208a453c8a88561020203a421f813f001a13440be80bb004e0214b528351227d05f68a7907f208a10fc8a8800d09a2158408080e9027e05f40e581a70e8259743eb913f0f9e3774a048421177203f40ab8117284258c405a8416839741fc06797631e9d05f682281cb20fd00362b08e01091e00343a08463227e129c7a7400d81e604fc0678f4f086244fc2938351001a05f20e5d15109a2196c3d88f8d227e1d0429380cf03962bfc7a7807930b104068a8813f0a321984b7287d30f9a3d3c04288230b1e123c91e403982b210fc01c80cb01aa033c1288d7b1df63d3c10e90fb030a06240cb819b21ae3ed4894900922660b240804039887e0b5c8048199032e45447a7831f0fae1eac1a290fb017e021c0618efb093203a489f80730072081417b81ec863f069c0a28be3030e3ed216bc15902d2047c09f8fb522a25adc0d381170fae1f0c81385190a4e251489f425181ba033c8a38de51e9d072e06e80cf228e3d3c25497628103020468285831a8102062c0932880f3119411182252232087c86b821921f601e489d84731df602043f487bd063e3ed408b97308103540411f81ab04a2558c7da407988ca02040e580790b6a0ff2128d501031608fc89482c32989072e11182252232087c86b80810fd21ef41fe85c30b36072c7da82c704a2044482281972011072e1118e29044a01f4040984f2d86508c0158519023e048c0c5818705ae3bec822861313fe14d480440798446089488c821f21ae086487d81ab040a01f403c81cb039a08fc16082c72a023ed477d876b048635a421e80a5009215e45f489d520fe43ec88c81870296411493c811f201200ac076830107ea16fc232879f09991dae831889521ae43d43b58f4100922fa41e190de8ed7225486b876b08e243cc1e190df306e)))) (q (q (ReplayFast.packedGroup 6 0xe740ee83451042236440f878d015205d40278049000e4e2426d807513f226b4327943480eb15b403a4007868a208446c80a90eae0d1c3bf8006868f27e44f983770fd50d1641088e7015205d4027804b046216543be853d068a0d1c4f5927713d90d164fa927713e508c60da859a83bb34dc1ce823101520134a56944312da2404aa0839313f20ddc2db8e7b220227c41a281dd21c108c61188007815201240258007218e47d481880cf0b1604fc0d387d70f56030a03ac075139506d603381b50e9a12dc0284231815205d4027804b0b2a14f41a38231295a510c4b3954111fd0d1e38588a4846301d44f741d3809e012c0e940a9846210840338231068e05d42ca804f009614f43bc80a9224624644a7891f128e0d6c4984347809601247ca42318462118cac4940d068e2462251d1030602458a231c069101e61d2218c5810afe269a0dac06900da06d214dc9d711fa276c4ec935312f908c60ba8069003a0084035806d13c610c469e93f5258225dc08f83f914024e5c48581c7053608c450583492e821d6a14dc90b00ce01ac502829b126508c6034804d009601ac4818a0b06921b3475882308863284c4f18175009e012402580070952067c4fe815b0afe500c4de84c9139a477424c91f4879b12dc27141278c96049a1a3c06900d601b43018947068e4ef20bac175009e01242588928836b47bc2ad417582ea012402781b4868b596ca9084f2846308c44c7426face2229c55441d383a640520bac049009e12c40ba826f00d2019c035877b00da48a4231806900ce01ac0ba877b00da48a4024804f096209bc1a2849708610d16024804f096205d4137806900ce01ac3bd806d245210c42488f6884df1d5c07a89be82eb0d1425a81750946013c02483cd09ea2a242a3826f0afe278c4ed858b0dc61c04adf942889eb013c024826f0afe27421e6c345096a128c2108587089a012402592a711be4ae4af3819e82eb128c509858b13be13a427a8049009e012c2c58175089a146450388eb28520f34b58886e896b0d1425a84a913f113d64f789df00d2013c024806d140e156c2a58f74899b013c02584f1124a281c2a289a102ee1c7c4c544b5896a130625489d2896b1bb41a284a3009e0134024804b095227f433a8d37033e0e740ad816d133e12d44f38a8913ea151c75780b506561d644c044b58b1a0412254c04900960c22253c04f009624942789777123e15144db80b50e3e25ea251c049009e12c4034806d1396128c4e1973d0ab61662251c049009e12c44e68049009626fc2bf819f02b605b403a899488c7013c02491df1efa124c8f64431809e01248e984991ee10d16024804f096201a4033806b00da1df43bc85990a8e156c8f79447053610842318675086223ac1a283bb0786129c1428905094623f2253cb5d13b2128e3738eae868b013c02483452279118e4e389c511f61c0414286471a6e0e741ef44318efa47bca2386750b1634dcb9e839d13ea27cc480927714ca238a210c0f513c50fee33a8cba87eb3424681426f84de3de21f4c19130e206521edc7012b7e49da1ded49d08864b1410c871b0cfe213c2ac84cf1b910d46a4e92c504322a2409784cf09e90d167a5849322850cfe1499189001909c6199832d158d042619f810904e20cfe0e581ed25ea26145c8431f81d202ea16bd80f17010ad63b686c7270107b615a81cb0ef207b2162d377249d0b0e3bc9420856b5ed4363970902110a66c22945284a7072c084d2f50e6e1deca10924b25b24e0c36386d30da204249c181cb28421a0446484d12cae051c5f6899b0c020a4432d9364821313444d886552cd64e1c2fc85f72fba25cc2cd819b033a15e4a6081571c9204243358d8304ae094c2238dcd2d7a218a123c75710ad072e12381cb25ea2e42123c24705324bd43ab81ed01ea2b4c595803d8dc600f214cd2f50532000c15a81cb1c890ad63ab83e90b350a6634085c1165909663338623046e394a128c91d0159091e0e5875715d203d40f6d38303bf000c2cd41cb8d024a241d592f50ad605b40d081a3012a0634a8083ab2aaa1a0497a93cf25aa01bc0b681a08357260c1fd418793062f6a0bec37102de06440c7980900ad058e6f78b9a828324dc309412789d21124a02412182da0bd2089c81d11c653ba06bc5250e8502ce3368647050a08acb3883750166229c34440cd850a02b6149800c80f321cc4718828803f171c49e86de803703dc09c974700f1001e0038f5f019a3d7400d8a411e35006e0258f29019a3d74034806b00360bdc35d82c10691006e0668f5d00d201ac1a34007800e3cea00ad1410225001e1b8801b000e60dc0ca40078036001c7a0806b003e077c13083c10019001e00d804b1e5204fc0278f6b009a3d1c034806b006a081c0038f65002a60dc78d8875024208fc3de8107124e3dca00ac04d1e8e006c0258f291d6e091c43a8250800f01347a3820700963ca409f804f1ed6001c21280151d6e0964123922508e63dea00ac0151e36006cc1b4015809a3d1c0258f29009e3dac034806700d601b443a823f002a1194093401b809e3dac0268f4700963ca4034806700d601b40568f1b01ae096406d9005001a006c7a08875047e041c0a080148037013c7b5804b1e5201a400d806b04c243f4083814188ca3d94093c9151ef5035e160804b1e52) (q (ReplayFast.packedGroup 6 0x1c5c2e48ae701ea1c5c57a800715e61b8ca108af1030260f42bf971515d9060657a8703000e2bcc33786430dc62354469889b10f621e418388a3195213c45764007800e2bbc407818115d22be49fd81b5ae7a2bb20c0c00715de2b9c2988ae8800f06d4572880f15f2060457392bf15da001c9c74181800e0c940c08aec864b203c57c95b715e219c40da8ae50c9e001c57a86e30b02413c96588d511a6070c44d88790e3e228a0dac00715ea203c57c86e32eee2bb4574857f0bd62b9c33d84152b6e4f3c9cc846115e2103c06386710a6a22c48a48559036a3b947748808836b06d499a832506560e74757453595f22bd43718c3d1599001e57a880f15f21c0437186d50dba1b442788ae915da15fc2f58ae70cf614d457795b715e219c42a88ae5279e114431e93990a6e001c2d98a1928ca0e7419481c28aa315fc407864f28064b2c0ad839d200e070a29ac4f115da2bd44078af915d215fc2f58ae70b6a14c63bb8aa315c913ce6b08ae8873315fcab3438f83862ba41ce875701ea4f3498a969715d62bc44658ae684eb1b1cb7f427384663efa089d541071e044a0d7c7792581044e08992c10ef24f8a089c1af15ea06bc1398b4516562b1c15081130b160e841b983992ffe1b84365875709d21b14386827501725dec20b8c0507d222c213ac2a107325ffc3708373074213a436287090e1a1b2cbb28275192a22ec65f8a8d17e909d61d08275103a2174a56815b169e0d7428b4275ad222d3a089c3a1158e0dcc1cc97ff0dc20a84279866d0cca51cc6cd811311c2237c0ad887b101a486474282270c1e0d7416881bf04ea09fc34344f5987e53845ca443390d64d644558802835f06bc139ca6b288d06be279866d073219941398b230866169432086e505ae13d4471935910f638142dd81af181113d6c449276886709ccbb28b2484e713cc1cc86652eca13d4139843329c22bba219c665073213cc1399765158109ce37387010cda09cc55a83a1252a2164ab4895724f655eca4f88e129fa15442a784b9066e0a2431d885b0bd637ccbfc941d124509ce32086e70e0219b419a95e31a0e2564ad388c5037e09fcb488273017210ca27ac23f09ea2bb41d094e124f629fc5c944f598da53845e244f3899e5504960821b071e2d7457984b51589138e5db84b518b5133e1cc8e2e809f013c26043238d8e1b3419144cd844a01ca0ebc33b03ae113a260c71f0d9d03ee07d811e897f1a0c86780ac85af2bf425f84c105ae1334aa08aba85af198c05982d6899b603c51c44c19656622419a8d0715fa198c57480b3143e535c59244bfafda12fc26086631f9a2aec37483350e0219b40ee83652b4d13063318fcd158e05cc54297872a5a302a25fc1dd219d12de1c4879a809b0b7c157804d08a909be336826e896b1c041d08373054212a6ad588bd2bc5129e35b86b306ea562a0eec1dd02e5121e1d3931888c710641de83510a7904a609f934902510ef620c83bc84b312bc06440cd8d060332003c00704b105ce0038172805f001c01740af800e02ba030c00700c110c60038d8a8843001c2ec41b1800e06c21f7c0071afd0f36003983286b7001c36442b3800e0aca146c00705190d6600384be8693001cbf04347800e133a1a2c00717d10c96003883e861f001c68f42b7800e24b214dc0070edd0a56003848684ef001c1874231800e1a3a00bc007002d077600383ee83a7001c6e041c1800e61920dac007056d05d600389ae820b001c6dc40a9800e0702041c0071b6901d60038db080db001c6d0406b800e3662034c0070bb5019e00392fc809f001c6c8404d800e363a025c00701050126ae3967280430c7c0c64007800e0124025819e803b1c0437c4007815205d4027804b020a06d429e80070e021c2c4f64007820a07743be8021000e0072010c17500ce01b4c0783cd064d00760ad80a902de05b44f9896d1c1a267a003c105000e07743be8175009e012c0da853d02b602a4034806b003a132425b88bb064e15f42248349004216244e840218152008413b81d32a7e25ba010c04f009614f402489ed12ce0cd48c5908d22fe14c47ac401d8aba04140ee877d02ea013c02581b50a7a056c054806700da138cc07801d07220e6469b839d004201d44f68967133a53844e840218b12162c4e0401d80d601a4036817500ce138cc0783490cc606d40548757009e013400e802100961d54a3683f9023e1b1c36686e10c0a606c19285ed052a0a6c6a78aaf1f7507761188174836b16540da4105800e056c0548175097204140ee834513de272c54486750a8e281c4ef87010dce13344fc816d0b1611344d090cb19b20d621a2c1dd02ea0d142bf843109b62744054817509722a242a389db137e276438086e30cea162c32190cb19b2475a1a2c0a903ba05d41a384c10b061bb42538345138627d426d86750e0205b44f9891f0c8631121a3c4a913cd07760ba84c903ba10c41a2858313a248844e94345815226b42538afe83bb27bc4dc922117d627e2082c16d000e12a4054870b02b605d469b839d03ba13241a2858909d61d8446f92b90ae211244dc810513250d164fc8bf1135907766ce8345074204144fc81dd13950d164cf8d43132901d603a89c3133e25b462b890080eb209403a899503bb3574ab94075a95a510c478400782da247c0b7815b1a6e) (ReplayFast.packedGroup 6 0x384410a830e8283359c105820f1bfe39ac6f88317063a050202fc5ab0b4e017c6ec8145029604fc6ca8e2b1b56079c17b831324f237fca9181c683cf376409f8dab028a36540a58e2b029a397409d8d670035040624c8100838f16ac2d282c105c207346f841c58afa211cad0416782ce283a0d5d6d9029a04fc97b4187a9b607320b0c6e907420cd44ab4149874208ac1ba8652824f0e04af193eb241501562da801300aa1ddc0a4801300aa2cbc0b0812701ea136c32c8483016e322414b8636824f16d402a8013165e05240b083e12bee049c3be865926be0294565877d254a0dc4517921511261ffc606822b0369049e093857f16cd049e26d80f5024e2f6c5d68a43111647ac24891dc824f03d427485b51d42049c28885472f7105860098055165e16d407a89ce8293004c02a85b5165e03d417e412790ba216c9ac88d3242a049c6ba8ab0824f03640b98381191503660d5818680ab0154597801301ea0cfc0b981b480ab01548c48b2f00aa03640938a4301ea0332093c055145e0dcc1508b2f00aa03642da8ea1038e25d43fd886b101a4854168850f01ea4c7a06ccbd506f22aaa02ac5b5165e3a8400980d90c9215fc1bb8749119a48dc43688d310b602e4bbd80f5024e042c0c6815b00aa26cc1508bac824f15fc27495930a2503660898b6680ab204401d4013961a004c09386f30b4a1cc42248b2f09d211e41f3857d075222bc94385cd11122244436885f3022145c044810d00aa152c28e851f07a21e7415082a314125c5a02ac12700262cbc1d488af0afa1bcc224824101b24a1c444886d302212ec02a85932c650156597812700260f8c27488af0afa17343798449048210bc943889110be052425d855519022192009cb2f0026049c3798055199215fc32481610702331c3a4833511a6134c43c86bf2bc505860938cc90afe19240b0850b04f5058637b8cc680ab330c32b821b099e4d7c5398379188d004e09392871122217c28b810d07522224436981101120f9c2be84e90de6052443588d3115e17342248241097210bc2a380d90062192c2d2873100aa0584a3481c51422004c99787d50451071610d859682c34a1c448885f0a2e04341d4888910da6044044857d09d21bcc0a485cd0892090421780d9006258cc3d1879f0f2e1f3c5018909099e284417c816080ab049c943889110be145c08683a9111221b4c08808907ce15f427488af0b9a11243798241085e0364018864b0b4a1cc402a80130faa0714b1987a30f52211426284950922058444e83d1045a1e120e2c7310b4a13a422483e70c960ea445781270de615f41209287111222442e6842f10be21b4c0880890a2e043402a80130faa0714102886b11a612e42da823f28d2079c114838b113a19a41a8857d21d50d461fb959119f20d44679438bb02208ac0b0422990da604422487310715004e06c803110821e9426280a7092a124444e83d10452004a1c5c49502c208ac44e4127973a2ef42da8ea1024d0526274857d07ce145c0a4851086a3086c32b86a6824f2ef4741857d0b3616742a384b9024d0d3e11582a107ce168c2de888f11120edcb0d42d785ae2ed459442d782260b5a1a1c0cd14490b5e16b97ed16490b5e16b8b2f0ef212fa16bc64116462cac867957b18120e74454866d0c82169439882d708920d0c113922c869b0e2c1578e80864b1b9c37486e517650c1e37195c9283506d6574832515ee2bd40038aeb060e06d4be18aec864b2bd40038aeb0a9606bc16f8705301e241c4818ae515de56bc57941b595d206bc0038aeb15ea06d457c8d6115ee34f4c07877d120e2b945ff8af2836b2ba43ab80f515ea1b9c0d7800715d634f457b81b51432506c46988cd10f221b45ee8e3f159a0d3457341b5835e001c5758af5036a2bbc03683078af62b920dac00715d62bd429586fb119a2b94436977b1c7e2b9a0d7cae9036a03d457c8af5156a0cd40038aeb2fa622fc3c5832515e6551457b81af060d0c9657a800715d62ad419a97d3117a06d407a8af90cf20c94a108af0864b2bd40038aeb036a03d41928aed09d61cc457c8ab50b4e258456687190ed90c960da8af915ea2ad419a800715d61c14a2f8af70e5a2ba427380f50a965f4ca10834f117a2bc457985a72f6a258438c8acc836b2ba40da8aed15ea2ad419a800715d65f4c45e9203254e5fc45734307819a286217dd7d327c23e7a0dac1b515ee001c575858915ea2ad419a8ae92fa622f490192a725e22b9c579877d152106d600384f315d506062bf9330800f2bd40038af703022be457486e7101e2bcc1618af10b4e517c57684e90e621de45ef83ad159a4d4c6b98a1913922ad20c0c00715ee06040da8ae703d3195c280877d26ca088c9fa8e87077a584a0dac181000e2bdc0da8af512060b7c55a877d27ea2bbc33a858b1b4d0606579800715ee0604471887b0cda044c9568a188303060457a8701305606d20c0caf3000e2bdc28c8af515ce06045788c390e3651e420c92c5077a2b94574853b0a7a60e41a8838f278249ec30d8aee83032b9c5798ae924422bb417d8af50dce06042a381e885f72bd43738acd071e255c45b82fb290d07a6ad983ff299e10dc1ce832b1ce9060657a86e70b4e1c0439183db2ba222fc1ce838f03d25f6c14e8542800f2bd40c0800709fe2bca0c0cae915f2))) (q (ReplayFast.packedGroup 6 0xa6c0748e6108e635c201bc5a50b52005400f83eb08d6398200fc0630856109472c8e551bb2055c0348e11003e36042ee81f0803f055c0348e11088600046d5801f052a3b94715809f1bfd007e2d585a701d235c400f8dff08ce07ba00fc5e3008213542e84015906e20bc41c87f50f561f0400a842300c610b42158e5d1cb239ac00f8d95006e03940748d8114c235c2020d739005a30ba00fc7c3003d00de0008dab0b56169c0ab82951dca38ac9188dfe803f00046d5964102220bdc160832d273638aa00acdd9105e1f0c0008dab008239740398d9502ae005406d80dd038e01c47088e591bfe370c218807f1c5500560398d95006e20e40208e5d000236ac021805f00ca081400a8e11042208347158df105c249fa00ac0011b56010c02f8839006e019410280411cba01cc6ca8157105e20ec1878e59002a36040718ddd003d00560208e5d00e636540ab88330f4620bc41d803701e2395400a80e70f9635c2078c5a90b4e124c204407390721f040008dab00be24bc73040419bb220e43e080011b5601046ca80ef0a165d9a038c0d500cf06146b84041905e37640208dc31bb2201c3ec80011b56061468e8d7080831f0c0008dab05b6399a00fce552df2399a00ac839000236ac021805f086a3774102806501a6037c6c08e110af239aa000c0730082370c0cc8e4d1cce00046ca809500ce146400f8e54800301046e181971b02000472880151cba10b46ec805f045a201c3ec97368083000472880151cba10b46ec80411b2a142c116954d2a6101060008e51002a397421680730b52169c2d280950a3201046c0819d1c9a019c72a85af107a201c120406780e602546ec8d6724f20b7c31582d503cd010603980950a32399c0008e51002a39742168dd9006e017c6b385ab0b52169402080cf24f20b0416f81011caa14e429b862b0dbe0b546f88e2b041e061a00ac15300e6019c7cb8dc31bb202546ca813901da00ac0008e5100be005472a93d5086a123c1558d81033a39340bd841f0385005602f85a504360052033c0011ca2169c28c85331cce395421285af105621fc00f8dc300ce163c2b08e6080cf39542488e59008f1654737401f8002394421285a70b5e20ac6ec81971b021264b864001800216640338e1100e6359c0a98dd9008e370c00f8d95003607c2023c0011cb201cc2d480ff1f5a065c73380530a32360472a96eb091a01c200fcdd900ce384400f808b0361007e0788dd90066000472c805f0b5616a450787d70f02011c08340019bb2019c70880db000239740a9807300be359c2d585a5003e365407b80952e8e14bc00d92791c560b0436f8211034e1f7c6f8401f803e395402380671c22036c0008e5d02a601cc02f8033034e1f5c41d87ed1cce06cc09c8f97028200ac6e196db011235c20d9c1530b52169c28c840b081a39ac031849903e636046ff82191bc9007e0008e5d0a662512008c5a90b4e10a400840019cd637640338e1100e6359c10a80011bfe081c72a801f045208441068e2b1be206cc3d38e070d51007e6b385a7006600d449d82231b2a37c42f0802d003e5cd2114c04701b6017c2d485a70f0e20ec205851d1ccd088e01a80311be2487c6b8420787a6129423f820680030824000421580ce38446ec80db00e6017c6b38063085239541e984a508fe081c6ff81f30fda09f2103d6cb0bc606dc250862283e716ac2d381ee83e30f0c715400181b6017c00081b19b0206741dd8e4c800301142d585a703de1fb43f887870f5e000405f406780ce06c4735406780ce16620a0c5ab0b5204e4076878104f9019e72c8153087639ac111857900ce36040738d710ab616a428c85331cce39546f6848d2dd5041e6c48e5480e7017c10a8dff05a205440f98e5100e608141048e6b1c22019c07180e71bb236047168d7080e7081c6ca803303e6394416882151bfe01140a08e5d05ee017c2d585a703e21fd4083821d048638440398e59085e08a43ca4073887203ac039424385a20c4472683bb1bb1041e17b85ab0b4e08546ff81f10fde1f940f98e5105a205440a08e5d0b4a37c422c823f052e10bc72c8e6b00d208947088107048635c2055c7e5266e1694b9496bd1ae21194055429785ee16ac2d382151bfe07c416882070fea365401981f31ca20544022805f0f2a032c1a28e6a840f0b4410a8dff05ee16ac2d385a501ee49e4aad82c11be2081ca9241f385a208546ff81f31b2a03dc14b82072ab637c20f9c1411cba10b410a8dff05ee16ac2d3822d106e1fd40f942d1842a37fc0a08e5d05ee16ac2d38e2b041607c43f7880705a2365417c8e51085a08b217cce2b042a37fc10582f70b56169c0f887ef0fca0b446ca82d31be23544735843d0b8e5cd401683f885a716ac2d282c703990b4671582151bfe082c7358d67052e394493c82a3887a113c00f821f0b8e5b3a14bc2f70b56169c10a8dff03e21fbc40381411cba16a42d2827b885a09061f685071cc108b62d485a50a160fb2114c0dd1bb105060a98229045a37fc1898e2b028214bcb5f8e6a845b08a46b3820b040e08b47158df11cd61c7c2978533061a110c169422d841638acb608e6a845304dc6ec82f70b56169c10a8dff03e21fb43eb815300be283cba08e58842b08546ec421b8a1e398210ac3191c9a0c4c0f3c3b91c55071e06e80db1cb2) (q (ReplayFast.packedGroup 6 0x44220c3c2770aed06161c9829082cf14bc2604155856234aa0a7d41d01721bfa0a2c3bd0b31050e176822511e50506083859c827b07844794125844a375a08fc0ff1d61041e157873b09b611540b695a5032218a431886d882030bbc179821d2d4d03ae07595b481ff0cec19e804a81f30d048c840f791a62384a0b40f39d8e0b1c77540f19a9201546a940ef8cce1222076d4b721b60b248ae40e98afe160457e40e782da0642072c5830b022c8a069c2eb05e60ab4b5340cd8a360452061c46b23e102ae32b8e2f26be2df49fa80ab172902fe5cb8113006228d2055c3710efa240c69e86cb074202ac9c78b9281571df469e8113117628d40f4864d04562e3c226959c813f13d465c4013802632f204cc583164502361d282a50e1a39e2045c70b09d6250c46687470c0e18349fb408988320ef429e4085873628cc004407f87425712005cf83001501ce399871280e31c344f2406987aa2cda00dc14f0035019e1bb943a80cb060c62740638dae0d6a02fc6e528550176321897880b70c945e8404786e608ba021c05b0119010616f84aa806f1ccc6fa40338cb2120a015d3390229003e2cc8005095d00260198009001e00dc8d5802b1f9100de01b901d0012549c7e44033801e00dc6db402b8a1246ba007c037203a00247e4813d213a00ac00781a70fae1f643e187b90f4259040888519065e458cb6091b2801f42740158037203a00247e480ef027a00cc02181a72db21f5c00787c3234e1e8428c91b1235e149cb9791a3128a467a007d09d005600dc80e80091f9204f421391a32366069c3eb87c30f42590428c800e8013166c0048519236200dc80e852711f2468a007c2f7006e4074b6092690945002601b901d213a04fc01581a70fb24cdc3eb87c30b36055cb5881292c2a41440768009001e06148d7859d1e0a5a3421f8697233e1194c27811f1af25ebc160855b08ca5af439e923f0b6a613c01687d90fca00dc2a2871b003e01040e691b310d2438a020c2f7040a07ac1009102806f1674ac991ab02a600dcba0402b81ba00ac8d340378b3a166c84e802b235e146409b803702a64274739814b028a458c00d8fc88057036c06a80cf008244a47828f5f099200aa01bc037213a46c40d387d70f5620142c7856120a2065c0618f5e806f46c401b80470b3614cc8d184991ebe065c0c74047a13a00dc7e48145091e46c402381971ebe033c24c91a328125cdc8cf87d70f5646bcb978009017d011e01b818e808303540678f052ec63d7a01bc59b24f2053c8d88e731b12468c2488499234e3d7c0ce8de512420cec00d403587860032018c23f019900aea808e7304ae09a431a9762803f007c59185831a8d007e2be85811a2500560db8c2e8023087c2e397252a65000600a8e5d000236ac03280111b2a050c73040118022005602380368023397400a80111ae100560328037002a39440008dab2e52061472a8dd91b8610a4042801e802302940088df1006202940088df1006a005472880011b56359c2d585a71c5600ac73595330b8e00b41eb83d304b65f643d38e550c260a8c214801f1c0e210c6ff87f5246100ae00a8e51005654cc7354035802a39446b380311c5608441058e6b1c2237fca99802b04c500c6aad80f90321004600a8e51006e10e4008820d041e384471580eb0799004673580351c5637640328031006e005472880011b56010c02f8d6701aa00440948e5505ee0c041038dfe806b019401880151ca200dc21c80011b56010c02f8155052a01a46ec80cb1c2200440d38e5501561f62018c0151ca200dc01a8df1006235c424095051cd500de00a8e51000236ac72c80411cba10ec6ec80dd006e00cc0188d951ae2055c0c28dc32da25ac201bce591bb203740208e5d002a39440008dab00be16a4733805d1b2a03bc0d387d70fb220ec3e187e505b2585472a8519006d017672c8dd900ba35c400a8e510082397421d80011b56055c73096d12055017672c8dd900ba00547288067008239740c28d95000236ac077805f141e1f5c3ec87c30fca585428c80731caa00de1e994092d7a123c232935500c639aca9996c1006d019e02e8d8100ce36540008dab01de37646c08e59002a39440208e5d0876017c50787d710761f0cb0a851900e23954b7b940880e3109c07840679bb2396402f81851ae239840b396f280bb39640008dab1b8603cc0338d8101160172033cdd9000236ac6e18e5901ba0054728805f0c22186403880891ae2019c3e88e612d62283cb2e85190fae20140398e552812399c24785610b224a1407e40739cb2376402f8a0f0fae20ec2d485a7084e02642044071800236ac07980430b5616a43c180678fb2376472c805f141d01060208dd880cb00046d585211ccd017606980151ca200046d5804300be16ac2d4878300ba1f142478493024a395428c940880bb16ac2d48c828083396421780011b5603740208d951cce1484b338e608083396406e842f002a39440008dab00be069c3eb883b003e3954b5e846526aa123ca0485192d621a5c0338dc2803f16a42d385230815005600f8e5d0b4a16a400a827a803f007c6ec40379c560b4c6f8401f800236ac00f8d9501de00542d485a51cc2143cb97805d07d9007e7358157006e39640348e11003e38ac1e18dd8803f00dc72c85a90b4a005400f83eb02ae) (ReplayFast.packedGroup 6 0x289a028c01300025d04b2b884b00a21b1c977409f999631240bb8bfc811f09d40ac83228027004c02dc0010b39004e0f9811303d6023c0f3801300aa2d4a009c1b5002638bc1b884d109b612e40f5808f03ce0e8402d8ac7013e02ac5388c950c9a19d40db40ab81562a140e28a7881570d3c0a48cd0813f32e4512814919d5016e0f5801309a2136c0f3805b144a027c57e8149199d027ea7080bf013d016e0f3912d03d6023c000805b29c202ac2be93d680b70e8457e805b2c2e05245cf405b896a28e2009c1eb011e079c0008013254a0dc402d8b2f040a02cc5c08c5d18b2264452b405b83d600040f3808f00264a941b884c90aba07a40788b5d00b606ba0f4c08f03d600040f38013067e06d4059c1e70002198c25c83a101662894ab4825080b70e84a708ee7174e2f3c51e844d0c9a08aca8a4013897244b410380130afa07a48e640138972081c009820b06ca016a105cb5d188253845cb41e98972081c2ae83e7068603c45ae820d179d016e02d8013013e082c0f4420da9c231e2105c3a1013e55a4563879114e107a65be8a5303d2310a103cafd165e08141038b8118ba31641f18a56840f0e842348a252ad22a1205fcb8702922e92055c001015602fa102c4e316b9023e00093d11692023c0f9c001072205b473e408f80024f440f5808f0cea19b40f981b5040e12d45e341f380022c8c5488ce5189653845d1408f800234f410283a1011e081c380929511c221e40f981131d1a2f1c1378a3a840f079c00093d10742044c5638b5d1a7e1e4454e408f840a023c0f98b44811f00049e883a10e024a5446f921903ce000459194e102262f1451d896b12d20dd4115864d28862a441aa951517460a9c154808f089508160f581ae83e700049e841eb800234f20f3c00127e90796149880b001900060008161804e4f8a000c00103e60582000c77d00022d741378113000228aa0b0c77d00022d740b0826f0efa00040898161036a2d74142946d25c205b41498e8f2ac22b1c0f297872df62b620b0c0010226079c526952d14ba07ac0b08a9d2fe25cf453c8a930dea2a120b0c00102261df45ae81e7149a54b452e81eb06e651b41d0816114e20d9433684490bfa54520f5c00102261df45ae81e7149a54b452e83a102c229c4a368a25158e2a1419383e70c422c5c54e857d1032162c53c83f70526247489b41e782261df4a368a250b4a00045ae872f2f8e1c3447088df03ce2b1c54283270de218a422a8a5d054a4cfcbed84e5271e2a720f3c77d00022d74be388e10e1a044ca368a250e5e1fdc272938f153a13a4542416182261df4a368a2500022d74397980f2f862b1c54e8a8509d2058452688b32f8d05860008113150a5f0c54e84e92e7e1b2ca36980f00b62b1ca968a5d07420dcc15084f70d8a2a4c38488b1154e0ef453c805702b604c2000c1130efa0004514820528da000401381e72b360e8493b88e326b2044c51283650dca341c2dd8161065606fc50a844f142d079e089820528da0004512836503d6081c0f381b4840f082c1038a4484170ccc1d18d06840f1c041a688e12f8e285a0f5c20528da000451282070aa607aa103c20525c206d2102c397022607cc1b880010efa081450a83a1066a53848678798840b2a0c51e41f3872206d20f5d57b136a341a000c1f3072207cc54a877d28da081400086e50dd22f3a000c77d040a51b400081eb068207cc380872f158a0cd41bf915d15ba2d3414f86b10f36223c28182d680031694000837f179d081638082850c8e08141d183de840b07ac102839d03e649c41038ad907c62ec20f9c1f30369081e0f997ed0369081614281f303d649dcabd88e715b21e3c32e946d06e20f1419a97ed064e2da20f9c3a103e61df4013959b15ba07ae10283752a5a1df40f58775040e19a472786751632118c59b820b158a13dc594420b966e1c7439a90bb072e268c483980f169a2c1c594966d27fa466a103d52d0efa07ac3ba820506ea520411f8bd70e024a5447188df243241e4a21815b158a0c9cc07863f160e05247028b1930122d0a102d52d0369080619a8d1083e749dc0f8c8e310f62aa20f5d52d03d507be1d081b483d709bc0da41e98e0219b4219949883cf0e9c93841e1a64e1d820e6c0270efd072e3418292838f11241439402836f08ac226872f2b02598c41088df0c3d00ee224857f09d21bb401d874902b62354469884910b611dc754851283630e8c1998eae80d301a40064057831e015c0c841318cea2342087c2a10dd24cfa01ec3770dc61ccc30592392ce5009e3ab80f516561d5c07a802703621de40da8ad3007a2cb2082ca8706ee0e0c52b407b86ee06d2024c16b309500fe1c981d72082199c05c810504e60d22013c77b048e009c1d687790ef655540e5875701ea2cb40b5815b075a490c89186690e320124087813720ea1d44064813129122c8c03d84bd15fa099c3db8581077600fa024c6430006166425c81b70dc62c9c0248685115621e4c1d83b1077e06cc16290a4836f33445918b5716721134202858709365792098d0750ea2553a024c6430091009e1d6924322461de43bd81cb034606848039075026206440c6927908b60b7427d9197004e00b47528d6283670cac1b883bf013906c60b6877907561dec0e581a303425d8c0fb9850832f027484183b50776))))) (q (q (q (ReplayFast.packedGroup 6 0x38d40b7938f030e02121c0c10114560474194986f07060e042c18a1a870738d4511438180c252c44669203010a0b7c1c183a1258e0e0438e8965144a286c37d8a208707296c1d48a5887032a3c2bd8a6c86535cf4511411d8e021b8c030811d049a04dc38f8085055a287c2bf839b28162334901834f065206948ba93a6869f0e749638a1d08c6289a08ec06114423584460986f15f904065158099142e040438383330dc6564c39341018dc6018445f88bd0f16480c3a186071c9628ba04cc027262e37e450b859b0a8e06d44cb8a2a80f70eb40ef4061876a01841c18a2301320e0c03083b725ca02641c18061076e0e04521807b02820cfa04cc07b02da01841c180990776285c1d1870d0202620450e410187760e0c0308a170e1a026447088df10f21e2c08e81012816287a08ec3bb0706018450b870d01321cfc08e940b2eae29e208ed7571509040653c8a750dc651fa04cc07b06e24b84030807b0e760e041c18099158e0b7c1578a4b0c760d9c5ae8a8509a235842238599000a2ce204cc07b0e760dc404c84d1069e0b7c1578a4b0c76111c2cc800503720474080434f870601841c08a1481331b8c1c18061142e073477080510b3501861dc8381077a2b1c38086e3069e0efc1dd807b03ba0ed41b88099079a4f949068061053a0e744dd8b6f2fce2eda1e6c16d00f50d3e03d979d077e0ee403d81dd07022b1c1e68701069e2e3a1e6c381077e0ee495f8ab8877f0ed41c08abf077b01ec1dd86b907710eee03d837125c10ee603d837125c201ec1c083b72f3a17fa1dbc2f500f509e650b83a3145d03a61479332813303a404c827882e305c4bca43b580f60dc43cd41c78c9e1bb427481c6876325448278b2287531bb4bf897c314aa603452941398746093413d409d8272608404e43a5833a57a2039c5a500e5022e2c4808a873715fca49439789a205121c8d39127d6017a0d6c1ad11ea5f4a1bdc91b11be0deca77930f242d0e3e011817f02710e2e2318b5686f308fc1b34377a43a2b1a1b3c68306cd0cbe1978b2283bf009c17a92d92b122e4401393cd03bd0d9e0e6825082830e240a04365a6320d6e0e680ac85eb05b401382f480d3073403443518e02234c47094152ce50d3ea058afc869b115c0e943498e724e3cbe197f102de1b2c36884f9034203c46fe813885ff0a7c2eb40ad85fe02b21a3d7df013232ca1a2c34b074230d2066c083004a15dcaf5818d08f6607c6bb4001800203320b1c00102c5007e000801e868700044c640d980020362040c00101010cee00084ee865f000449a4327800211b2192c0010ae50c0e00083028647000472242e580020b9218ec00126850c5e0009574862700043c4411580020452188c00114650246000809083ff00040ff430f800261ca186c0012a8d0c0600094f885ff00049dd42fd80024e8217cc00127490bce0009322839b00040e642ed80022842175c00112910b8e0008a0c85c300044a642dd8002262216dc001130d0b660008be685af000461142d58002305a169c001168d0b460008b588593000456442c780022cea162c00118a50b0e0008cde856b00045d542ab80023552154c00115590a8e0008cc48537000467a42978002321214ac00118d10a4e0008b8a852300046a54287800231d2142c0011a4d09f60008b2c84f7000457042778002301a13ac001186509ce0008b6284e300046b2426f80022c72134c00116cd099e0008d3084c7000469c425b80022d7a12bc00119f1094e0008ab0848f0004673424380020e6a120c00117b508f60008bc0845f00045e5422d80022c2a114c0011459088e0008a9e843f000452f421d8002350210dc00116a108660008cec842b000469642118002346a106c0011a1d082e0008d12840f0004680420580022eea0f9c00118bd07a60008cd28393000437e40b5851a08f2003c001158e001c0f481f3016a2aec0e4817716e22de44a0857b0f5907ce55d8ac7016a07240bb800703d2000c5bb41c983922e24563800703d202d4001c00303d7009c2cd41c9800202d45c18b8b15762b1c00381e9128215ec5be40b5958e001c0f48abb2e7a009c40780ab16e6166c5ba8547016a05dc0da40b580022de45bb857f2225001e563800703922dba003c001158e024405a8b8b000e2e0c6b08b7300022e2cbe197f116fa60345bf4007800e02d600081eb158e1e2405a87012e7a2dcc2bf940b16da04b472d8b74825b02241de92c5293a04b42cc8219068d07ae0008ac70f1202d40488b711ac22dcc0f597c316d507ae0008ac70f1202d42c198052fe22db20f4cb8d16f605dc5de40ed81da0d9a0f3c59b061e16720e2c02702de0bfa02dc00100b506de1388ba880570004015410580020412042c001010906ce0008d5b185a2bc20d7c00104a5065e2028ce480d30a4c034411380aa2f4a084ce9d1e79027604e819703660ee41e1911a81e3054c356407389ce1bc403940bf98ee3092055c67d004e4baa02dc683039901462a381b0808f0e94bb0921b1119004e27484eb175d000600980012b12011c055800100a218849af8b9080a3016c009800125d6044c6008109056a0142059c1572e8102ae27e8012808f004c3418c6f000234f4089945f0526079425f82c305c6003439884e90bf60e4448e8e3923ee32ac7558d730ac206d401888e9008e) (ReplayFast.packedGroup 6 0x179c2574015806200545488069953205b4950401582da27ec54c8031002a068409981a3254213441da401580d20584018931902da06840d180c7018a00540b6873b2f9218f404a8d58802b05b40d1803109a206840178a99018a0244063867b00a24c6403088cf0c5218ec3d9836304b2005407c8599226a17d403740f987fe05ec095832107de177c72395f31b5e4bfc46a88d30482226c43c88ad2bc62b0a048c3412c425f2c26687b280d305844678a9902da307c0d081a3083605441c797ee80b306dc07c405180a208a498c83a704f609cc1d582690e1a0e7411a803102da02bc22a93e5071a05cc13782c9053a08b43cd86e905a6162c02c827c80a301a402882c704e62a640fb8d57073a09a413d8333096e0b4c2c48091294d01a61648051058e09cc03482d309ae09a4bf888cf04fa0c3c1ce854b149d01a603482f504d101a613982e105d6014416382c900d209ecbe5863b074e05b40188139254e4df413782fd0342171420881f90256012a09cc2c9066a0144163809191c221e4be9827c80d3162437483350e0a0dfc1d1974f0f76518c0f088e10a9a0a0406d886103550146018824d12c609ec134805102da0b2414f8139068209cc0b282d300d2162c137839705a2521c13e4069865a1cbcba7918f209639041d440518062258c134824d04f609cc026838904fa1c6c08386e705fa01442cc403181224c641ad8069049a024498c82f500ba01840188a2f04f207c450b406981224c6417a81b100d2058419f41b181220d92034c09102da48340348091036205b44fd920d0106018402e86430cda1c2c292945b00621624511403180ba073401841b19532024618a83a7073a01740488389036201843cd979d02da55841dd8aa103e35d643768a1e83630244bce835a81230c541d3839d00ba02441b8838d036209ec11481f12bc106c653d8366812305b4ab0805d062a0e9c1ce879b06ba09ec0e6805d0cda166c1398547012206c21aec06106ba07741dd97590dde2a8450a43bb942e2b5c0f897b1257a4b1c3ee435d80c2190c336835d15662b5c56786ef110e4afc15d83bd15a90d76bac95e10dde237c55f8ab70f16380a18ac2f5074e0e7402e826915c601840b683bf15960eec3778315071a234c406835d05fd0efe17a82690712058409043bb84d22b8c51783bb15950ef6568812d15b50eee37788848773162c64b411f855a047a06ac37301a90d460139304869b19ec4cd4349804e10721a1c0271d050c5e0138cd48577018496442b380c20d420b8c38902e10a96013831680c70aec03141ff80c207fa14cc70b0e1d096e030967280b315f402c41838dae0aca020c4b3008103561d18d9680cb197c0ea834c80bb2ca41dc818304b61bb403082a500ba1d0c466920300ca5fc4b9e8b37254e2c62032c25b00c201945a189ab1631019612d86ed01aa019459b40d584b60184126846303de4b245aa406584b635845a1405d854a0ee40c1805d2fe2019426483430b39019612d864f0c0e183c030945d28d6524c24388cd18820e843af405d84b6193c15283b903060194b9e97c3271e38d457f946b00ba0a6462087f3172d019612d864f054a018406a834300c9035612d945d19621efc649406584b61944303860f054a01841dc8183069203541d383bb11ae0e6c46d80648777096c0308009153631c41c98bc729c22d7206ac25b00c20a9400483b903060bdc8e090a70afe2a6c0ee80b9072631c47848bc701aa1c440948d23026e407a1a4c25b00c20e8458c890f1536077463842a587722d820c1c3bb0e725fc40b7973d2f864e3c1a486cb09ca1b441ce818301ea166c4aa859c8307096c37681830b062fcc6498cb500e231044ae8a6e8307096c03086ed29262334901818319b6150460a418384b61c2c95392b529ea300c15281828777096c0308b430afe0eec61887bf1ac20e6c6018c15119a04b49018a51258e30a21ddc25b00c22d0c2bf8b6107361efc6b083a30e1a233458c8b37240604b486643b985ea009cac48b9086d757a42cc428b851620040d3406b89b61684a48806a836706cc1054369861e1d92189c16f0345090659c8b0911822d120bdc7010e162ce2053d36707e9027612083130525021e0439753014d00beab0873b033a031c968817b06d252fc1b586cd0da618c4017872501390edec36818c876b19ec063802e8753158c4ad4383863a06d21c0c1cd0019058e0b1837303690d3e38e85e88653193c01d42518b1650a20c3cce3013104860308008823b17c449c4101ad7a1c7c29e843b097902c605892e501320cfc058c09903be009c09083ad0b36285c2a38251132e06d204cc09901624b9408040b194561b8c058811d11a621e44669203030e288c380982b00c20ca41a78a211ac2287a1a7c4db0e0204dc38f834f0b32151c3939209065656c43398415146d0ca6380982b0dc6286c32784491182288409b834f143e38940d0411d830e288c030839b143d02c60c38a230dc6018450b80b109a204742cc96730a8e181c0d840b1942e02c450e84db142e1b8c2c5965f28c502c61d18333065215fc058432994ea4afc57e4187afe25cf4be186e31436288450e980d143d04764698879142e597c0ed4101813228bc0808a2b023a0184194986f030e59cc466920307022c8c53e97f1254e29d20c3c76710ee)) (q (ReplayFast.packedGroup 6 0x2d14139803900d207b458d40698c860bd42268b2b0dda0e642bf84e911a6233442d886d1baa009c0ef81eb02b60e542a385130216010e05c818c8073000c01c81ed1da20de403d802704e607acbef8557163601a402184bb161101a61c682bf1e1e04647bd4043afbe0d9c03081210ea60e4c1a090c0807302ac00140358d861dcc70c8406804714943a2400b85fe009c0f5859d0166009c17f98770046009c17f81df031a066c2ce819500720e4c19886d305e203ac0dd83ad27820b040cc8715035e07ac7c68043006a002a021cf83008642347ee908703c63e3a021c1a70fb21ee480c81111f8900e601383ef05fe077c011818d02d6066c0cc859d00d201c40f583310e2a1b1c17e81af075a0e740e280fd0e6e06dc0038195048608fc7c1818d02b63e340a38203010e00e48b883fd080216d40dd8403034e1f6499b87e5008611647768bd91e85010e02190da810f06fc12f8e0f00870a8c40d81b480733e0ca2896130776021c01c81090085021e8468fdd1db23cbc8438f8f24be0302021cc1d014200e45fc8c6b1d6500e606781a70fb24cdc0438f008047009c1f782ff03be167403883310e2a06bc0f58f8d0da60bf41d681c501fa1cdcbb198770046024c0cc81891f060bbc0db80bb012e001c0918bef03620ecc076804302c63d448ac9157019e00e20b1c00702c601841b9840903e5010e2b380431da502ee200812281270c6c0c793b104b9008e04980bb00460c6a206caff01ca15f4142440981ca1022205cafd01ca0842204c57d065d101e0da82a11e0d1016191827284ab095412144039db2046479744018802090c6de440184aa1b6c0ca43ff8dc61ca21a3d2b104090a8e1a38291054615f41084395839602121c0c1b5165e2f8450f4289874205820e5c1cb00b602b2032c065072a074a0f2d51107bd072e14481cb219e5fd4321839d06ce016c93b8a7b11be0dc43c589f72ace15fc0f241cb83960e02144c39d058207141b3805b015a1b8c25f81ed039600347de82890eae07942bf84e91c46234c46681eb10b621b42a38513136657ec51f80b0803b0a843778061074200721fbc6c3053a1afc70b40df837e03a42e740d18802239c3c788e110f2238c426870108fa23dc1fb84030f061e4c51883c901be034424e43f791c6226c2ea43c18c8a1c341d183c107bd01763278a968093012402e4031806201721faca9100b905060a0805c8133026402e4397872e01721f7cdf900b90ed61da805c87031a0c1c04187830e017208ec11d00b901ae035805c819b033402e403380660172056c683015902d605a805c83cb1a0c0f24107820e01721f6c5ad00b90cfe341833e822f045c02e43eb888e01721f1d78f00b90d361a6805c87b73a1c02e43d79d3e01721eac63700b90916122805c87a30fbc02e43cd9aee01721e3c7db00b90f163d9805c877f322402e43bd90c601721ddd85900b90eae20a805c8307060c02e428d851a01721d4d7c100b90e3e461805c871b1a0c70041fd8d0607f215fc683057d0e1e63e805c870b0e1c02e437f9bee01720fcc1f900b90dde72b805c86df137402e423b847601721b2c41300b90d8ebb5805c86bb1ddc02e435ba5e6017200bc01700b90d2ebdc805c86635ed402e4321a59e017218ad04900b90bfe407805c85fb250402e42ebb0be01720e0c1c100b90b86c37805c82eb05d402e42cf91da0172147d25b00b909ee908805c84f34fbc02e4259abb6017203ac07500b9093e31e805c84835ccc02e4235acd60172113d4ed00b907de9b2805c83e317c402e41cd8bee01720d8c6a300b906ae350805c82cb1a7c02e41518d3a01720a6c69900b9050e34a805c82771a4c02e41398d220172099c68d00b9043633d805c81fb19e402e40fb8cb6017207cc65900b903a632a805c815f0a3c02e40a589b60172048c4d100b901c6270805c80df136402e406989be0172031c6ab00b90166353805c80a31abc02e4049913e4844042404596a601545a4403189961f1c913982e802b0144018873b02da00541d3806100c606dc1a08045013208d405793e5071a012436686d301d2063c840904701923d44203813b01f501160188015074e018c1a081b700a201841ce816d069600bc46988d910f21e3c1e283c7050601c4034806f029a069c02287d700b241343e7857f01f901c65638ab30dc65d5a037c015073a014403083a700c606dc01788d90f1e0f1414183c711a621e417a86ef00d205340d387d90f7201bc0388e8d15bd01c640a880d0e1a528ca9b82fe80df2d9445c8ae280d301443778015073a018401883a700c606dc01788d90f1e0f1413f88cd2406234c43c880d05ea01a45b281db15c501a637792c700e10116030802f11b21e3c1e28281050609fc1e388d310f2205440686510a4a058415d806901220114037807180e22b7c380830680e301c414f833116360e145ab8b4f09a24b3a022c04526da245a048c92b059e244a037c14d034e1f5c3e196d91d1a2b7c595870d29460bfc08685492c2901a64868911158e2aec38093dd060d018e0288061006200541d3839d055e5e7422a83890132089c08380e70ca2029403188d504961ff413f824f0f6606fc0a1406380c2338ca6a8b2a805f338c1bb401580d24c640188015304205b433d84d10342068c548869b0b3200bc031836f0c76) (q (ReplayFast.packedGroup 6 0x82c7488206815b02cc59183b10186234c14c88b510f21c9cb1140a7870e015c258838f05be0d8c01080270656029c1ff895111aa234c424885b015a500c0e3815b29ce1da2056c95111a621e45a48a67167225fc69f40a7870e015c0108027054a029c14880710509029e1c3805724260b7c1b191f30b12355c133821516720e0c22f409782b201ac2ad843b007e5b040a3927f05be0d8c0108595004e0cac2a380ad079a00cc02b80a7012e0a9407691cb07ce087410c85eb0555025e01080a700ae009c1ff8951012e23348e58d0b24060f9c4408b49254e3482053c057004e2c8c05980bb00c2029c45a92bf1995029e5919631014d02b60ac806b0ab610ec01f96c1028e49fc16f83632d4e00840dc80270a8e04e41a780ad164602cc05d80c3116a13ac18b963107ca3452061ccfd167233fc030839081770a940f495b9040d02ce18683ff041902b60ac855b087600fcb60814724fe0b7c1b180ad0dce0c341ff82aa815b056403581b92d82051c01f96a702720d3c01080270656151c04b91d9015a2d240bd80b31672065c6a240b394ce22f443c920301ee50a41234097804e105c07680f500c2025ca5840ad82b201ac2ad843b007e5b040a3927f05be0d8c010832b0a8e02b402b8d0b03260a9410a8069055502b60ac855b2cae537c13640a98c4a18b402c406b807e0564b6096572e82156c028843b00d6015c8fb80c3239d01bea04824500de1212041c0fb010901ce5638373052d01b6238805680b70e4c4d1403f800600fc0668268807f005404180cd0592016c05480ad019e033405d83a1004202cc142870b252e238408a805700da45cc08c816900e600fc16b41158e1619141ef40b3874202ccbbd805719d2045493b8b38822b19141ee40b38166008433682f305861d8c40c88e100ae01b48b9821902d201cc01f8276817719b414a802109ce0a1c08a858919d2237c02b92b922e65dec0ad97d70589016e04180a9015a033c066802100b60a4c14380f101660b14bbd812d00ae2bc4322812a816711342c584e9257a206446f80572572323c8b9405b819a020c16480b30742033401080ad0006016c05d832f2f3e26a419d40bb815a166c2ac80a9001a0e4c0eb81e681670e8433680a9015a033c066977b025a015c322805b001a166cbe883df03fa1c047b082aa810700840568083090e033c06680b3050e538414840b3819e033405980bb0fe60b1a05dc083015a121c0da40b382c6033c27480ad0106121c0548003019a02ec162858b089a02cc95e881911be239c02b92b90f1e15c40ad816b26ba5ef20b5c335052d058e06780ad0106121c0548003019a5dec02b864519d20b1c1c1812d05a204ae38483de8107020c06780cd002a03ce16c94e104e9020e160866d015202b406780cd2f8e1c341d1832d2cde239c1b883730f1e0f2c1e0805703ba0084143977b2f7a13a404180f2815302a400180cf019a030413482c90177538413940a98006033413480bb015a09fc15680a9015a0e4c1568003019a030418e821b0c8229a413940bb81760334202411980420872056c05b01590456143937d052902b606680ac8223285c0bb82a88213185430e82a106e60e844ee835481fb0454181844d067503ce15a82c503fe0e8415081e481db0bcc12b82630b0e2d22067c27d019b033c07680cd0042018458188cd240603c453d92bd168903b600186ed002a0e0400a80cd01da1bb40018525072604840798057257e2cba079c6eb00c245cc036815b06a204c427640ed8dda008459140cd8042000c0668b4901da01840788a7b19c903b60108003019a2d242b780f10c860aec076812d168103c600a81ee81db0184336864310a6503a075d68910cd033600a80cc81775e7405d40cd819a033e001864300b62d94090859b067e0e4c2a386f71595033603081ef14f60d9c03081ef14f619b40608b1b2ef6015c2c08887011a37ec3848adf07162ce2060c015036902ee0e58a98816709341c140578006015c586400380420bd400181b480af00540598aff15fa00840da822d00c20e84580839b121e233457d9203025a015a059c021045a2bf46b08b008007002c0d7800281630dcc030857d002a07ca055c0150621028604883e2812f1c04ae4409592a606d2027c639046e08cc027409382f65f52043c0610115020e0ad83b880f703cc78140718a961c1437380710e4501d6382801507060b4c2c4876080e322fc95c8f9f05a501a617d82d2805b02c412940258e0a204c9f5825a80435cf401097f101060094016923d061100b6041802500425fc42cc816f00d2067a010c0212fe2020c0128599005a0c4c034d6570191015e9638b04805b4e3c36887390042166436580f11c6a020c01697f12d4a05bc2bb862f03f618ec31386dd2f86067418c81bd00ae01a40c896570d4901a612181cf03aa072c17396130199015e0e8805704d60eda010c02102a65d02010d7f10106166c012923d062606642bb863b0aea1b74af58083005245bc013802500420c6409581bd00d249e4173815510aa072c03a4069831a063c135831e80430ebc04a8083004a25740bc8721004100e61f3858308e9000e00180ab1da201a401c82f5004e01ec0f585470646190c0388b270e06204c46292810b3901c60bb857f22262b6a034c039164605dc03d8ad68073) (ReplayFast.packedGroup 6 0x6d415d822b16820e5c10f821d1661005e01f801b0ade2c8c00f8031055a078c0ba8b45007e005c44b8057007e01840f587450e02234c42d82ad10f206b446a884926b203ec59880f1167e013ca078615278d007e00d8b23002a0d4a00dc161007e00c401c8099002e015c0a3803f00c207ac3df80170a7e2354424803d011600fc02b82c11cca469484b80dd24023f1c07591a900ce131442287e1034e052c09f915d2036007c0b3801a80cf10ac213919d2d7a468201ec03f02ca46b201cc015007e00c40308067036a330401c8089026a02440a28b56807300fc1d0837d11be22fc4138cc10d6a0fec115806700c208fc32886e30e02061c01e88f7294e234c466829d10b648dc12588a105060a042b080390122051449f8b2712760fdc2a793dd265e425201cc03f07420df446f94a7047e061c466923711421584469885b11aa212435a8701007a06bc37188bf197618541fd80610ca20b7c08e8bfb0a1a00e4b2f83f680cf06d4030823f07420fec1be88df008e2ce4033811d013d019e01f83a106fa237c11f80471672061c46a87fd00c232ec3348cc10456194416f809103162cd2018c161007e08641c483930132019c01881b501130e841fd8cc106fa237c0238b39026e2c6c0448b56808f162495a4031807e019c1c9809904320e241b88135036a2b7c01f8371045602440868651011a011c4a985810b121fe402b8b3901f2115c2308030826b04d40a6cc51121e317209ac3fb180a587c3768cd080cf00fc1c9809904320e2467188cd2406094409a80670b6100e601f84b9014a05340b280570b9600e2033c03f19c62334901923711a621e437180910b32151c0ed803f036a141403383970b122b5209ac03f04320e4c04c8ce3119a480c91b88d50ffa19441c4837105be086c0868091036a03c41158cc100ce22842c4815b026a0e5c0c5c21f007e2ccc590835d1546015a09ac389036a08ac3288b35026e075c59380c7018a00c402b8101057204d45518b4a826b00fc16f83bd03820b9c09a4031807e0dc407c828f00620eac96a835d031607342ac8358843706d408ec03f0132338c466920304a248dc46a87fd0ca20b7c1158cbb0742019c33488a10b12056c588846f1cda0d94587821b00ae04745518b14843700fc07c80a5043e122210cc03f043202440868393040619440f1838906e20b7c5a281b50436338c1158cc1166223545a087fd043a087e01f81f1059d087659f8b23007e1bec1ae805684370e240da803f043202440a283930406078c6608b4084330e4c1018389042b078c0da83fb162508360f19429294e0e84625420b83c619a40789294840700fc04c41fd83c631cc54e83fb19c907e601f96b3084e3ad2049c4eb0b12024a0f7c6e306be482a08ec03f01d207e417581f1023a5af4c144059807e029407c8059062a02e4aa741c78aba0c0427482068223044410f4065954a01920a3c95111a6216c46a88490b06071a089c113028d07b60728409000107ae01081e700ae03940f5857d05a507ae01081e700ae039413e41e7807e005a07ec0f10015000e00180fc81db000c076402d800600b2022c003008907960018382813b000c04e41e380062d220efc0030689044e00181128057000c01540bf800602fa000c00300010156001805483bb000c3a740d9800603620ebc00312bd0756001832683a3000c26141cb80062692051c0030145071600183608387000c20b41bb80060f620dcc003038506c60019630835f000cacd419d80060be20cbc0031a65064e0018b3c82f3000c5e14177800633c20b7c003163d05ae0018b6482d3000c6a64163800630620a3c003179904e60018d288257000c5d64119800631fa08ac0031a5d03de0018cee819f000c5a940cd80062ef2061c00318c102ee0018d028167000c59740ad80060eba053d03106163f5204bc2c1010900e601c8ad881271604040d4a524fa4d5a03ac22b045101ae1b581a4804f009c035803f04f610ec0488147070a5bdc1ae923b29820c82035c027087600fc048810d2de901a621d855b007e024408696f5007e024413d838506ba48ecc108320801700fc005826880bf05ec0344027afe200fc048848f003e151c1c3802700bd01a60348b39052209d42c483a32b8901a60348015065e0bec172406986660b5c16a8f9f102e21c202fc03f00160a94138980705c60bb48c891eb239a0cdc19c842b265e0374863402780ae05ec01382c70dce5fc401f800b2b7e01d2013c17b2fe22ce4148858901e2571200fc32b02b200fc03580270ab6008421d8097003e017c1c38057300e1034072857d00d20a4202fc01f02b201ac2ad843b007e5b040a3927f05be0d8cb53802103721654013832b0a8e017c15280ed02f602043738727117a480c187875c81032ce415582910536064c33a80570a525f3c1a7832480bf025c0ac806b0ab610ec01f96c10042595c2ca8080803f025c0ac806b0ab610ec01f96c1028e49fc16f83632d4e00840dc96570b2a0cac2a380b3003e017c040c0e500ae09b401980b9265a0f3202fc027054a03b410881e914ce531c049401f804e0e1c90980570816007c0728081054a081c02f94c700e9025e0ac806b0ab610ec01f96c1028e49fc16f83632d4e00840dc8595004e0cac2a38097070e0fac9098057088a029c59180ad054a)))) (q (q (ReplayFast.packedGroup 6 0xfc0528061000a1d1446a88cd26b221b42b492ed088a05dca0e81f10132526407b402d80c2160409386bd0101006e45f88dd01650036010800d000a006c00580ed058619d41008b388037003459c800d003600fc19a806105823a340f7801d117e015c3c580a505c2061c9c881ab02e602e41b78c64803700341608139009e00fc0f881970e06049c02b834905c1003600d859d003600140248441001a008402b85190582166cb4a919301da00b40e140498036011e01f82e08037006c02b802100561bbc023870b2aa200540354047804200ac02b8a77005b1c14093401b802a00840158519000a0b040238a770e0a012400d802c809300fc06c8a7703560594099814f01721214037836f07c25cd443485e503f60772023c03f00ea008401581ab02ca04cc28c8005058201240a780b925ba1214037836f06e20f84b9a88690bca07ec0db8ad90376011c1748c7a809301240154075807e008401581650c76507403a8049807e00143888099243a234c466887924063a349538c5080330dbc08c4005807e006402b80050a320b04024407594ee00b4382801ba43a408c4694019800a006c377801900ea160482788b511a6278453b4075800a006c00a97f103c61c2c035c711024e31ca00cc03f0122167c16096950886001400d8015007e193c37784650a325fc4048810d058203942ad815702a612b4042823f075204841b8826504be1d24466886d00d6112400c807b1ce25da4182406b964615ec5a2401f8dde0b0445a80d90011006e01f97f100560fd2002c03f003e006cbf8800507e9006e01f82c100d6015c07c801b2afe02dc03a83ab25aa5b242ac83d080eb00fc02b8049809206ac01f80f92afe10f4048810d279e48ec1e9832107f101ae01f864f0dde007cbf882c100d62ce41cb806101ae2334901801500ea160405f95d702d101d60b5848b18562f940ef82ba80d7018401f82c1036e193c06b81ef11a621e409388b901460e5c0b1401f807e007c0d58069807e0fd2033c58103c5007e00f8067049a00fcbf8802b0286024459c834902f6049c02b957f00d21662033c03f01220f5cbe5401f80d60b04042803f02860244086801f2afe0d74230859907a21564034401f807e5fc402b8067072e007a035c03f0122043424383a92ef6019c01f83972fe2121cbbd8057003f007c16085250762233490188d310f201ac74680f1258e2d5a035ca771c3a1c0c0934067afe2007c160852500ae0ec4469887916723a341a44065861e002a031c17d06e608ba027c0550229013601f814080971aec81840478dc60db467b88bf0c0e5702017c02b000600bc46692030072094455c803f0056000c01788cd24061c0401c8091007a06dc2cc8547060d00f6015800301e2011c9638abd08c62b0a01cc003157d00ae00a801f836a000c164800b07420dcc15082730e0212a2002c03f0016000c0db8015065e00ac04e8005003e1c34ba788e111be205490c94a326da00e414b807326e203540f0813f01b6082414540398016027400f975f2e9d007e00f800a800b00fc00585890b160cec04885990a8e005c002801f81e6000200bc00b1672040c14a4005807e0a7c005870d0b160cec0158397036600042d38999258d000e00b82d3007e005c00582c1033a00140f5801f007200c423280a5007a012c000833b000613a40888041036a00fc00592bd11ce1e3c46f921911c621343fe858b0cea4dc40af815d04560dd43b884a704ea0b7416d9663054e19340688ad903aa0c8413f8ca7079228c4032404b807a00e400f800503d6005c005804d009613a40f481f3020a04c2026c04f002e001400f8039006215840ad8063009901961e1814b0d16069c12487d9041e3c8a031c03f014a13047369240809f00fc01e8017000a007c01c803101f2029422b846503d6002c272804b02b615942b0830f04de1d8c47188e111be213442d9219018201d402681d71cda166405e80c9031a06442428547093a127c065810b06e20f8421384c706aa214435b882d0a2a1612026c00b061e1d8c470827304fa205c163404b801609bc020c58b089a349201ec017000a00c46ab803f07120abc07c80a508ae07ac22a81710472074c472813d024a0f1201cc03f0122043400281eb002e00c407c84572afe006c01c818306ba00fc05b80f905be0fc401e96ef07a2384c19e8404807b00fc5f7953300c500e601f801b016e03e4048845705be1cec1c4824f073e09e4032965901fe5a9c113403180ae15f413e401f802e03f2002c031002e2a640f2801f000a002c8df800f8b1609ba002c03f272a146416f848f021a024473b91bb214201ac2cc80dd076a0ac4007800508a206a48dc91b5079e07e2018c39d003e146400b800b00620c3c01e80ad00720bdc09b858b089a01e4861902d109a28c4094403d807e0e240b68171020e039cbb1804d0636166201cc01704dd00c601f810d012205142cc83a50aae1564018816d033602b438f80408063067c01880c5018e0e2402580ad0e3e047c07f821303ea17cc08d8420806300fc0c78191023603841da81cf02aa085c11082b1044a0f140de401f802e002c0e3817b28aa09bc13e803f0122009c2cc401b807e0a3a00bc03f05be006c0f1801f1aae15bc030801704061944a0d88d5119a1ff49018b450e020854105809101e2) (q (ReplayFast.packedGroup 6 0x8415a822f0b1619d41a34001801e000400bc0210006166a007c005001d00060028001001f00540034001800200840014001801e0e4c1b8815702b220c40a985590b3a00fc2a384b9014a024402b80210002005c3a5832911a616e440b81fc802f017c0054001800a015c0f680011646072c04980a6801f055c0ac807d02462a9417780d30dae0ac40ca818f04c200a415b4005800a0b040be8049058200140558005058205f400b8015003e008c0588056800b00fc00d800505820074010800f014a507405c801f079a114c242802b015e1bbc01a859904da0fa4146825f0ab2054cba2817b011e0e74bae803f003a001400780a5283a0f3405780170b3202e4136828d02a60b0400d848508a60fa412f9745011e0e742a380350042007c015977b002a614c5278044806b005c010801d001e007c015804f03c5003e010801700ae003c033800a801f015c0108017002a0b0402982a1001e160432780d7119a00d45a287012b55003e0108037001e0b4a01bc0210056005c01b82a2801f00fc00e80fb000a008401581f7001d014e01f8021003a005407d800500a600ac14b828703ee00dc2c582c480a7005c02b802101c90116639857f18b9007e05c801e806f00fc380801d01f600140fb801503ca0da447088df243206d400b801503ca1c0439782a10d82043c1ab856300420b4a01ac1e50b02011200fc03f000a0294aa78258803b0b0400e80850042007a014c03f0051007e01f801f00360074002803507da5f2a01ac03f0582005cc109301000a029415183352329007e01f801d0036001411d97ca803b008400e82c1002a090a00ec01b25c200fc015801d0132005c015857f243a233491b801f0186014cac0401fa43a233491b9079018100760158203243a233491b8045006d005e01f801d002e005400f803500161bbc01081e305820364170805700ba234c406801b00aa04dc080800502d6033c06f91fa806b00fc01081e30582006c02a82e1026e04040028119010a03a42e7836306fe0764a5e93c51bba2f2200fc017032600fc00b82c1002a036400586ef0042078c00e800505c2015cb038035021a024402880a907aa095400f403582de005e01f801d0036001400b97cb02fe0e9c0b683f507da48f40d14017807e00740108063002e0b4c03286ef008a0b8402b80198c9e2c4c33a8d6b1689005e00c801d006a005c13781e50bde09f200bc03f00360014086809107b608d40fb811706b6014405483ed0a8e072439e80fb08ba382400b82b90a5a08c201ac01d00c601943df80350181019601f80050582020c0fb4063807e006c00282c106e24b8418880fb03ee018401082c100360dc4970802303fe0dcc03985eb03e5006601f801d0042006c00282c10e1600641b892e1062203ec0fb802309d6018c0f2945503fd018e01082c100360dc49708dbf004701840318286803300fc00e8021000a0b0400a8065008a021407d81f705a6008c46692030031019601f8589002a0074002806501f607dc04595b9061e0b1408493f680cb005404b801d803a03c400e801500a50076060803f004200ac160801d0156008c46692372b02026201bc0210056080cac080c0803b008401b81e3004200ac060801d1689011607881e2806f005401b804500a703d414480c2808b03c401bc03f002a008401586ef000a00dc08680912ef6090402b827f0c9e4f2402292cb119a22d490180530e024a5406086171a2d014e59c812d16ad00de01f8015004200ac00282c1006e0294a0e83cd04fe011403080230f7e23643c796af16350116010802b058229dc06c94b111b21e3cb574037804200ac02b8161257e0304010802b006b007458d4029814a054409d86d8803700dc00d82c1036e0d04014804500a6068c0b681b922ce45a48b28f53006a4b8c0c48a6280a700a416092a1008a00a40b6803f00360b040db8341000a5d8c0dc83c722ce45940368efc808b00a400d82c1008a038ca3382c100524a82022c1a3007e06dc1a0816d034a16642ce8fad27aa054c2ab82bd051a07441218899006b06dc1a0916922ca3d4c8aa849703fd00a616081b706820014014816d037245aa014c015007e043400d8005006a18ec1e284af0142026c0d0859902a629240298029016900d601f8021058206dc1a081b922ce38cc12781ed00ad006e01f801b01221d441608341036e006c01a8189002a00840228199037245b48aa804980c200aa022c015015a069201ac03f0042006c0528057058206dc1a08035232205b40f64035804200ac030803f004200ac377801b02b60b04052816d006a015c32781b7068200143a188d3101a0b34165810b037e06540e281b91d2d006e00d8037802a02b200dc2c1007e02449504019aae62c4a006c4eb0ad1001600c816b003209cc00a8019001a5cf45a28019000a006c1d0837b0b162c6a00dc06102990066002801900161c0474688bd2406005400d402d80161c0403292948037002c18781e52529006600c801d01810066006973d000a078c00d8019005a00fc0f8973d05820112016c70301462d6c0bb4019807e006c006973d03c6018409395e300ae22fc052878b030e096ca589391002a02e4304855f0b3a00dc0d5801880370034b9e81e3005a006caf1402d801a5cf40f186e9005a015c35e87030092013e2bf80b28093) (ReplayFast.packedGroup 5 0x445638ba3003e0832008c03f12a2233490188d300c2078c0018009072607f404c820d0022205c66b40118b1a0524631400d800e2c8c015804700ae0a44142807103c5001e003802b008e015c005800102f6003407e95c5001e03b2006c005000e00ac0238057038e002c1028207042201342c481f30742529c46f92b900624d5a003c00d000e03d40009874800f004402b92bf001a15fc043806107362334901800116720054003800900260e4c007821b013d003e01f800e8027001455e4007800a00540018ba1007a001a008c005007e00342bf8061008e000c07a8ac7010e243c0178ba12ef60262006c005007e00040068057014a011c0018ac7019a2ebc01785890132005405c8b81090a5e0c5d983f3051a0dba006c005007e018400080e5001a021c95f8baf1996000c007400d800a00fc07294a5119a21b422480cd0176000c00681b1001f02441ed834d0ab50006009827d001e055c0ac80171062000400880570042004c0058559004e006c12382870292088a00dc021001e1564009802701da004402b800b02f603f4ae24001800a004402b8021001e1564009800b02f6000400a805b047a081411782930b1201fa008c01703ce00fc00781590002055c00b85f3002600840158059014a00440199821077d005e0028013004200ac034800b001e1564563823d040a0ad4b7e88c68027008401f800f0ab2151c000801313460e4c04c801702f62a2c01f8017002600044d183930132000c007815702b220c42ac8b39168a358462e806907f6334200bc0130002268c00782ad05ee05ac01f8393013219440ac8e1305be055c2ac8547030e234c43c8017002225c44098025022a1c0c1bb8196802f00fc1c9800302ae054c03b807d062a015c0728017030a0142009c00500c2003c2ac8547158e004c0f18179019a1c142bf8cdc802700fc002800f158e151c380801315160262009c0050036015c0078ac702ae1564bbd804302b603c455f801300822e7c0c08ba08037001456380610002482c46692030036007401e8abe8037000417b800f02a6055c072859d002f00142ca804b1fa9003e01f8005002e2b1c00780610036167c1a5809100ae008490588cd24060074002803f002e2b1c007806100360d2c02b920b11aa2124010859f012212e4292800103c604ac9d6972102f20f8438f812f02262a045e48376803f00142c58675188a2e1200ec005157e094455c401b800a005c563800f00c2006c02b920b119a480c0108001068603c455f92c704a2024c5618ab908c62af200dc03f014a1662007c00f004200aa007c005007e005c563800b0e02167c1a5809100ae))) (q (ReplayFast.packedGroup 3 0x40594003800a000c1a14001800a00fc00380010012015c05282e10b32000c2ab8ac7005e026405c828d06de03ba004c0e5001e002437686e30ade4aec6684009801e018432780e50e8e2334003800d0f7e0044001804d001202541c98b1b04362b42008c0051571003e078803f000a001c1cb80610c9e03943a388cd24064b1c561803f0122000c2ce400d807e01843278747119a480c07892c7001a0e5c5a0400d80c20062003c03f000a001c59181e3001a003c02b804700062b1c5df802f01325dec5d1858d102e0aca007c005000e00342b78b23000200540088039001d00460028951119a480c32781e302f6) (q (ReplayFast.packedGroup 2 0xc000802b01220b840058005164607a4018858b23e9001601f8001001600ac07880030122166c2a380050e0200b437395be800b00fc000800b005603c4001809105c20a4414d80310bdd000e000802b0b390006030800103c6000c0028007007e0b8402b864f0972166c2a3803a800f0004001859c800b) (ReplayFast.packedGroup 0 0x21007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36944 : (runProg 6 (evenMask 217) (s36944,get4 s36944 0) p36944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h64 h78 h79 h87 h96 h106 h110 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36944 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,Z7229,(R u1 Z4 1)⟩,⟨Z967,Z4692,Z967,Z967⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,⟨(R Z2716 u124 124),Z6410,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3754,(R Z7434 u80 80),(R u68 Z173 68)⟩,⟨(R u32 Z1193 32),(R Z5151 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1963,Z5579,Z1963,Z1963⟩,⟨(R u117 Z2846 117),Z6610,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4160,(R Z7593 u110 110),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z5250 u23 23) u87 87),Z1349,Z1349⟩,⟨Z2140,(R Z5759 u106 106),Z2140,Z2140⟩,⟨(R u57 Z3000 57),(R Z6837 u52 52),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4340,(R Z7717 u64 64),(R u79 Z640 79)⟩,⟨(R u32 Z1513 32),(R Z5330 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2356,Z6061,Z2356,Z2356⟩,⟨Z3317,(R (R Z7036 u52 52) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7271 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z5064 u23 23) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,(R Z5485 u124 124),Z1816,Z1816⟩,⟨(R u117 Z2737 117),(R Z6478 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R (R Z7457 u80 80) u110 110),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),Z5171,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2004,(R Z5668 u106 106),Z2004,Z2004⟩,⟨Z2903,(R (R Z6690 u110 110) u111 111),Z2903,Z2903⟩⟩,⟨⟨Z493,(R (R Z4206 u23 23) u87 87),Z7647,Z493⟩,⟨Z1389,(R (R (R Z5268 u23 23) u87 87) u106 106),Z1389,Z1389⟩,⟨Z2196,Z5790,Z2196,Z2196⟩,⟨Z3062,Z6904,Z3062,Z3062⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),Z4416,(R Z7750 u110 110),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u32 Z1557 32),Z5364,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6166 u64 64),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,Z7334,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z5086,Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z5528,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z6521 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3860,(R (R Z7478 u64 64) u80 80),(R Z303 u15 15)⟩,⟨Z1288,(R (R Z5202 u23 23) u87 87),Z1288,Z1288⟩,⟨Z2046,Z5701,Z2046,Z2046⟩,⟨(R u57 Z2927 57),Z6742,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4238 u23 23) u87 87),(R Z7674 u110 110),(R u4 Z554 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5287 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2239,Z5826,Z2239,Z2239⟩,⟨(R Z3179 u64 64),(R Z6958 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z875,Z4520,(R (R Z7793 u64 64) u110 110),Z875⟩,⟨(R u32 Z1620 32),Z5388,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2599,Z6250,Z2599,Z2599⟩,⟨Z3420,(R Z7124 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R (R Z7407 u80 80) u110 110),(R u4 Z156 4)⟩,⟨Z1114,Z5114,Z1114,Z1114⟩,⟨(R u117 Z1917 117),(R Z5550 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2786 117),(R Z6553 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3883,(R Z7527 u110 110),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5220 u23 23) u87 87),Z1328,Z1328⟩,⟨(R u112 Z2076 112),Z5726,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2946,(R (R Z6789 u80 80) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4274 u106 106),(R Z7695 u52 52),(R (R Z620 u14 14) u15 15)⟩,⟨Z1476,(R (R Z5309 u23 23) u87 87),Z1476,Z1476⟩,⟨Z2299,(R Z5869 u124 124),Z2299,Z2299⟩,⟨(R Z3234 u64 64),(R Z7008 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z913,(R Z4586 u106 106),(R (R Z7831 u64 64) u111 111),Z913⟩,⟨Z1712,(R Z5421 u106 106),Z1712,Z1712⟩,⟨Z2648,(R Z6322 u80 80),Z2648,Z2648⟩,⟨Z3475,(R Z7195 u80 80),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R Z7237 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4727 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,(R Z5465 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R Z6438 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3775,(R Z7438 u80 80),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),(R Z5156 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1974 u110 110),Z5586,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2883 u64 64),(R Z6626 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,Z4187,Z7633,Z436⟩,⟨Z1363,(R (R (R Z5255 u23 23) u87 87) u124 124),Z1363,Z1363⟩,⟨Z2149,(R Z5766 u106 106),Z2149,Z2149⟩,⟨(R u57 Z3010 57),(R Z6855 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4363,(R Z7723 u110 110),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),Z5336,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,(R Z6098 u64 64),Z2413,Z2413⟩,⟨Z3325,Z7056,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z7281 u52 52),(R u65 Z31 65)⟩,⟨(R u53 Z1030 53),(R (R Z5069 u23 23) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1827 4),Z5499,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R Z6492 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3827,(R Z7461 u80 80),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),Z5186,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2013,Z5674,Z2013,Z2013⟩,⟨Z2907,(R (R Z6705 u64 64) u111 111),Z2907,Z2907⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4212 u23 23) u87 87),(R Z7651 u64 64),(R Z518 u15 15)⟩,⟨Z1393,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1393,Z1393⟩,⟨Z2210,Z5795,Z2210,Z2210⟩,⟨(R (R Z3077 u52 52) u64 64),(R Z6916 u64 64),(R (R Z3077 u52 52) u64 64),(R (R Z3077 u52 52) u64 64)⟩⟩,⟨⟨Z811,Z4480,(R Z7759 u110 110),Z811⟩,⟨Z1592,(R Z5370 u124 124),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6190,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R Z7349 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,Z5094,Z1097,Z1097⟩,⟨(R u53 Z1879 53),Z5533,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6530 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3866,(R (R (R Z7486 u52 52) u80 80) u111 111),(R Z330 u87 87)⟩,⟨Z1305,(R (R Z5206 u23 23) u87 87),Z1305,Z1305⟩,⟨(R u112 Z2058 112),Z5707,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2932 121),(R Z6749 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4245 u23 23) u87 87),(R Z7678 u110 110),(R u4 Z561 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5291 u23 23) u87 87),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2244,Z5834,Z2244,Z2244⟩,⟨Z3183,Z6976,Z3183,Z3183⟩⟩,⟨⟨Z885,Z4545,(R Z7810 u52 52),Z885⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5394 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2606,Z6266,Z2606,Z2606⟩,⟨Z3427,(R Z7136 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,(R Z7417 u80 80),(R u68 Z161 68)⟩,⟨Z1118,Z5130,Z1118,Z1118⟩,⟨Z1928,Z5557,Z1928,Z1928⟩,⟨Z2806,(R Z6558 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4121 u23 23) u87 87),Z7540,(R u68 Z373 68)⟩,⟨Z1334,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1334,Z1334⟩,⟨(R u57 Z2089 57),Z5739,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),(R Z6804 u52 52),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4281,(R Z7702 u111 111),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1496,Z5313,Z1496,Z1496⟩,⟨Z2316,(R Z5947 u52 52),Z2316,Z2316⟩,⟨Z3244,(R Z7020 u52 52),Z3244,Z3244⟩⟩,⟨⟨Z917,Z4600,(R (R Z7838 u52 52) u110 110),Z917⟩,⟨Z1734,Z5430,Z1734,Z1734⟩,⟨Z2660,(R (R Z6338 u80 80) u111 111),Z2660,Z2660⟩,⟨Z3493,(R (R Z7200 u52 52) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7243,(R u1 Z16 1)⟩,⟨(R u4 Z987 4),Z4731,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1797,Z5473,Z1797,Z1797⟩,⟨(R u53 Z2726 53),Z6453,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3782,(R (R Z7443 u64 64) u80 80),(R u65 Z202 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5161,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1982,Z5658,Z1982,Z1982⟩,⟨Z2894,(R Z6642 u111 111),Z2894,Z2894⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4191 u23 23) u87 87),Z7637,(R Z461 u14 14)⟩,⟨Z1373,(R (R Z5259 u23 23) u87 87),Z1373,Z1373⟩,⟨Z2157,(R Z5778 u106 106),Z2157,Z2157⟩,⟨(R u57 Z3014 57),(R (R Z6883 u52 52) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4374,(R (R Z7729 u64 64) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u78 Z1536 78),(R Z5353 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6122,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3341,(R Z7072 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3633,(R (R Z7289 u64 64) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1044 u23 23),Z5073,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u68 Z1848 68),Z5505,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z6498,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3833,(R (R Z7466 u52 52) u80 80),(R u78 Z262 78)⟩,⟨(R u121 Z1270 121),Z5192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2025 u111 111),Z5683,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2911,Z6719,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4220 u23 23) u87 87),(R Z7658 u52 52),(R u79 Z531 79)⟩,⟨Z1398,(R (R Z5277 u23 23) u87 87),Z1398,Z1398⟩,⟨Z2223,Z5809,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6936 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z828 1),Z4494,(R (R Z7767 u64 64) u111 111),(R u1 Z828 1)⟩,⟨(R u32 Z1607 32),(R Z5374 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3386,(R Z7114 u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3690,(R Z7361 u64 64),(R u4 Z144 4)⟩,⟨Z1102,Z5101,Z1102,Z1102⟩,⟨(R u117 Z1900 117),(R Z5539 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),Z6537,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3875,Z7506,(R u4 Z340 4)⟩,⟨Z1313,(R (R Z5211 u23 23) u87 87),Z1313,Z1313⟩,⟨(R u112 Z2064 112),(R (R Z5714 u106 106) u124 124),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2937 121),(R Z6763 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4249 u23 23) u87 87),(R (R Z7686 u64 64) u111 111),(R u68 Z580 68)⟩,⟨Z1461,(R (R Z5301 u23 23) u87 87),Z1461,Z1461⟩,⟨Z2258,Z5855,Z2258,Z2258⟩,⟨(R Z3207 u110 110),Z6982,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z895,(R Z4556 u106 106),(R Z7819 u110 110),Z895⟩,⟨Z1680,(R Z5405 u124 124),Z1680,Z1680⟩,⟨Z2611,(R Z6298 u80 80),Z2611,Z2611⟩,⟨Z3443,(R Z7161 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R Z7425 u80 80),(R u68 Z165 68)⟩,⟨Z1122,(R Z5135 u124 124),Z1122,Z1122⟩,⟨Z1939,Z5562,Z1939,Z1939⟩,⟨(R u53 Z2817 53),(R Z6566 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4128,(R Z7554 u111 111),(R u1 Z392 1)⟩,⟨Z1338,(R (R Z5230 u23 23) u87 87),Z1338,Z1338⟩,⟨(R u121 Z2121 121),Z5746,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2954 57),Z6820,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4302 u124 124),Z7707,(R u78 Z631 78)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨Z2321,Z5989,Z2321,Z2321⟩,⟨(R Z3260 u111 111),(R Z7025 u52 52),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z941,Z4628,(R (R Z7842 u52 52) u64 64),Z941⟩,⟨Z1744,Z5448,Z1744,Z1744⟩,⟨Z2693,Z6361,Z2693,Z2693⟩,⟨Z3501,Z7207,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7247 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z5059 u23 23) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,Z5480,Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3787,(R (R Z7450 u80 80) u111 111),(R u65 Z212 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5167,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1995,(R Z5663 u106 106),Z1995,Z1995⟩,⟨Z2899,(R Z6678 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4196 u23 23) u87 87),(R Z7642 u64 64),(R u78 Z467 78)⟩,⟨Z1384,(R (R Z5264 u23 23) u87 87),Z1384,Z1384⟩,⟨Z2189,(R Z5785 u106 106),Z2189,Z2189⟩,⟨(R u121 Z3038 121),(R Z6899 u52 52),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4384 u106 106),(R Z7740 u64 64),(R u79 Z743 79)⟩,⟨(R u78 Z1546 78),(R Z5360 u124 124),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),Z6138,(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112)⟩,⟨Z3355,(R (R Z7078 u80 80) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R Z7301 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5078 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z5521,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),Z6510,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3841,(R (R Z7472 u52 52) u80 80),(R u78 Z274 78)⟩,⟨(R u121 Z1277 121),(R (R Z5197 u23 23) u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,(R Z5695 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2919 57),(R Z6733 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z543,(R (R Z4232 u23 23) u87 87),(R Z7665 u52 52),Z543⟩,⟨(R u32 Z1413 32),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2235,Z5816,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6944 u52 52) u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4508,(R Z7778 u110 110),(R u65 Z851 65)⟩,⟨(R u32 Z1612 32),(R (R Z5379 u106 106) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2581 u52 52),(R Z6222 u111 111),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3708,(R Z7401 u80 80),(R u4 Z152 4)⟩,⟨Z1107,Z5106,Z1107,Z1107⟩,⟨(R u117 Z1909 117),(R Z5545 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2782 117),Z6545,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3879,Z7514,(R u4 Z347 4)⟩,⟨Z1322,(R (R Z5216 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2068,Z5719,Z2068,Z2068⟩,⟨(R u121 Z2942 121),(R Z6782 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4254,Z7690,(R u68 Z592 68)⟩,⟨Z1471,(R (R Z5305 u23 23) u87 87),Z1471,Z1471⟩,⟨(R u112 Z2275 112),Z5862,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3230,(R Z6989 u111 111),Z3230,Z3230⟩⟩,⟨⟨Z903,(R Z4576 u106 106),(R (R Z7827 u110 110) u111 111),Z903⟩,⟨(R u65 Z1698 65),(R Z5416 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z6309 u80 80),Z2639,Z2639⟩,⟨Z3470,Z7176,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3743,(R (R Z7430 u80 80) u110 110),(R u68 Z169 68)⟩,⟨Z1126,(R Z5145 u124 124),Z1126,Z1126⟩,⟨Z1949,Z5573,Z1949,Z1949⟩,⟨(R u117 Z2834 117),(R Z6594 u52 52),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4144,(R Z7576 u52 52),(R u65 Z418 65)⟩,⟨Z1342,(R (R Z5234 u23 23) u87 87),Z1342,Z1342⟩,⟨(R u121 Z2128 121),Z5752,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),(R Z6827 u52 52),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4322,(R Z7711 u64 64),(R u78 Z635 78)⟩,⟨Z1505,Z5325,Z1505,Z1505⟩,⟨(R Z2346 u110 110),(R Z6022 u52 52),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u112 Z3293 112),(R (R Z7031 u110 110) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z952,Z4644,(R (R (R Z7852 u52 52) u64 64) u111 111),Z952⟩,⟨(R Z1762 u106 106),Z5453,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2705,Z6378,Z2705,Z2705⟩,⟨Z3527,(R Z7213 u52 52),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3550,Z7230,(R u1 Z5 1)⟩,⟨(R Z968 u87 87),Z4719,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1777,Z5460,Z1777,Z1777⟩,⟨(R Z2717 u124 124),Z6418,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3756,(R Z7435 u80 80),(R u68 Z174 68)⟩,⟨(R u32 Z1196 32),(R Z5153 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1971 u110 110),Z5583,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2859,(R Z6614 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),Z4173,(R Z7596 u64 64),(R u65 Z428 65)⟩,⟨Z1352,(R (R Z5252 u23 23) u87 87),Z1352,Z1352⟩,⟨Z2141,(R Z5760 u106 106),Z2141,Z2141⟩,⟨(R u57 Z3001 57),(R Z6838 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4358 u124 124),(R Z7720 u111 111),(R u79 Z641 79)⟩,⟨(R u32 Z1515 32),Z5331,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2365,Z6070,Z2365,Z2365⟩,⟨Z3319,(R Z7038 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7275 u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R Z5065 u23 23) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5486,Z1818,Z1818⟩,⟨(R u117 Z2738 117),(R Z6482 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3809,(R (R Z7458 u80 80) u111 111),Z225⟩,⟨(R u57 Z1244 57),Z5179,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2007,(R (R Z5669 u106 106) u124 124),Z2007,Z2007⟩,⟨Z2904,(R (R Z6694 u52 52) u110 110),Z2904,Z2904⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4207 u23 23) u87 87),(R Z7648 u110 110),(R Z514 u15 15)⟩,⟨Z1390,(R (R (R Z5269 u23 23) u87 87) u106 106),Z1390,Z1390⟩,⟨Z2198,Z5792,Z2198,Z2198⟩,⟨(R (R Z3073 u52 52) u64 64),Z6906,(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),Z4418,(R Z7753 u64 64),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u32 Z1560 32),Z5365,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2507,(R Z6174 u80 80),Z2507,Z2507⟩,⟨Z3375,Z7088,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,Z7337,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5087,Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R Z5529 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6522 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3861,(R (R (R Z7483 u80 80) u110 110) u111 111),(R (R Z306 u15 15) u23 23)⟩,⟨Z1299,(R (R Z5203 u23 23) u87 87),Z1299,Z1299⟩,⟨(R Z2052 u48 48),Z5704,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2928 57),Z6743,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4240 u23 23) u87 87),(R Z7675 u111 111),(R u4 Z555 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5288 u23 23) u87 87),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2240 u111 111),Z5827,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3180 u64 64),Z6960,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z877,Z4524,(R (R Z7795 u64 64) u111 111),Z877⟩,⟨(R u32 Z1623 32),Z5389,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2600,Z6253,Z2600,Z2600⟩,⟨Z3422,(R Z7126 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R (R Z7410 u64 64) u80 80),(R u4 Z157 4)⟩,⟨Z1115,Z5127,Z1115,Z1115⟩,⟨Z1919,Z5551,Z1919,Z1919⟩,⟨(R u117 Z2787 117),(R Z6554 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R Z7530 u64 64),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5221 u23 23) u87 87),Z1329,Z1329⟩,⟨Z2079,Z5727,Z2079,Z2079⟩,⟨(R u57 Z2947 57),(R (R Z6791 u52 52) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4275 u106 106),(R Z7696 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1478,(R (R (R Z5310 u23 23) u87 87) u124 124),Z1478,Z1478⟩,⟨Z2302,Z5871,Z2302,Z2302⟩,⟨(R Z3235 u64 64),(R Z7014 u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z914,(R Z4588 u106 106),(R (R Z7832 u52 52) u64 64),Z914⟩,⟨Z1720,Z5423,Z1720,Z1720⟩,⟨Z2649,(R Z6326 u80 80),Z2649,Z2649⟩,⟨Z3488,(R Z7196 u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,Z7238,(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4728 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R (R Z5470 u106 106) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2723 53),(R Z6442 u52 52),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3776,(R (R Z7440 u80 80) u110 110),(R u1 Z186 1)⟩,⟨(R Z1205 u23 23),Z5157,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z1975 u110 110),(R Z5653 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2885 u52 52) u64 64),Z6630,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z440,Z4188,Z7634,Z440⟩,⟨Z1364,(R (R Z5256 u23 23) u87 87),Z1364,Z1364⟩,⟨Z2151,(R Z5767 u106 106),Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R Z6861 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4364,(R Z7724 u111 111),(R u78 Z695 78)⟩,⟨Z1533,Z5338,Z1533,Z1533⟩,⟨Z2415,(R Z6100 u64 64),Z2415,Z2415⟩,⟨Z3331,(R Z7068 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z7282 u64 64),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1831 4),(R Z5500 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6493,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z251,Z3828,(R Z7462 u80 80),Z251⟩,⟨Z1256,Z5189,Z1256,Z1256⟩,⟨Z2016,Z5679,Z2016,Z2016⟩,⟨Z2908,(R (R Z6709 u52 52) u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z525 79),(R (R (R Z4213 u23 23) u87 87) u106 106),Z7654,(R u79 Z525 79)⟩,⟨Z1394,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1394,Z1394⟩,⟨Z2212,(R Z5804 u124 124),Z2212,Z2212⟩,⟨(R (R Z3078 u52 52) u64 64),(R Z6931 u64 64),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4482,(R Z7762 u64 64),(R u1 Z814 1)⟩,⟨(R u79 Z1595 79),Z5371,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6193,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,Z7108,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R Z7350 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z5097,Z1098,Z1098⟩,⟨(R u53 Z1883 53),Z5534,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),(R Z6531 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3868,(R (R (R Z7487 u64 64) u80 80) u111 111),Z334⟩,⟨Z1310,(R (R Z5207 u23 23) u87 87),Z1310,Z1310⟩,⟨Z2059,(R Z5708 u106 106),Z2059,Z2059⟩,⟨(R u121 Z2933 121),Z6750,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4246 u23 23) u87 87),(R Z7681 u64 64),(R u4 Z563 4)⟩,⟨Z1447,(R (R Z5298 u23 23) u87 87),Z1447,Z1447⟩,⟨Z2245,(R Z5835 u124 124),Z2245,Z2245⟩,⟨(R Z3184 u64 64),(R Z6979 u111 111),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z887,Z4548,(R (R Z7812 u110 110) u111 111),Z887⟩,⟨(R (R u32 Z1631 32) u64 64),Z5395,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2607,(R Z6282 u111 111),Z2607,Z2607⟩,⟨Z3428,(R Z7143 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R (R Z7422 u64 64) u80 80),(R u68 Z162 68)⟩,⟨Z1119,Z5132,Z1119,Z1119⟩,⟨Z1935,Z5558,Z1935,Z1935⟩,⟨(R u53 Z2807 53),(R Z6561 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4122 u23 23) u87 87),(R Z7542 u110 110),(R u68 Z379 68)⟩,⟨Z1335,(R (R Z5226 u23 23) u87 87),Z1335,Z1335⟩,⟨(R u57 Z2095 57),(R Z5740 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2951 57),(R Z6805 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4283,(R Z7703 u52 52),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1497,Z5315,Z1497,Z1497⟩,⟨Z2318,(R Z5970 u80 80),Z2318,Z2318⟩,⟨Z3246,(R Z7021 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z926,Z4608,(R (R Z7839 u64 64) u110 110),Z926⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨Z2661,(R (R Z6342 u52 52) u80 80),Z2661,Z2661⟩,⟨Z3495,(R (R Z7201 u64 64) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7244 u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,Z5476,Z1799,Z1799⟩,⟨(R u53 Z2727 53),Z6454,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3783,(R Z7444 u80 80),(R u65 Z206 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5162 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z1984,Z5659,Z1984,Z1984⟩,⟨Z2895,(R Z6646 u52 52),Z2895,Z2895⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4193 u23 23) u87 87),(R Z7639 u110 110),(R Z462 u14 14)⟩,⟨Z1375,(R (R Z5260 u23 23) u87 87),Z1375,Z1375⟩,⟨Z2159,(R Z5781 u106 106),Z2159,Z2159⟩,⟨(R u57 Z3015 57),(R Z6886 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4376,(R (R Z7731 u64 64) u111 111),(R (R u78 Z703 78) u110 110)⟩,⟨(R u78 Z1543 78),Z5355,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6126,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3351,(R Z7075 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3635,(R Z7295 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5074,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1851 68),(R Z5506 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6500,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3835,(R (R Z7467 u64 64) u80 80),(R u78 Z263 78)⟩,⟨(R u121 Z1271 121),(R (R Z5193 u23 23) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2027 u111 111),(R Z5684 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2914 57),Z6720,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4222 u23 23) u87 87),(R Z7659 u64 64),(R u79 Z532 79)⟩,⟨(R u32 Z1401 32),(R (R Z5279 u23 23) u87 87),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2224,Z5810,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6938 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4496,(R (R Z7768 u52 52) u64 64),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R Z5376 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6210,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3388,(R Z7115 u111 111),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3691,Z7377,(R u4 Z145 4)⟩,⟨Z1103,Z5103,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5540,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z6538,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3876,(R Z7508 u110 110),(R u4 Z341 4)⟩,⟨Z1316,(R (R (R Z5212 u23 23) u87 87) u106 106),Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R Z5715 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2938 121),(R Z6779 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4250 u23 23) u87 87),(R (R Z7687 u52 52) u64 64),(R u68 Z581 68)⟩,⟨Z1464,(R (R Z5302 u23 23) u87 87),Z1464,Z1464⟩,⟨(R Z2264 u48 48),Z5859,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3208 u110 110),Z6983,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z897,(R Z4560 u106 106),(R Z7821 u52 52),Z897⟩,⟨(R u65 Z1689 65),Z5407,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6302 u80 80),Z2613,Z2613⟩,⟨Z3445,(R (R Z7168 u52 52) u110 110),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7426 u80 80),(R u68 Z166 68)⟩,⟨Z1123,Z5137,Z1123,Z1123⟩,⟨Z1942,(R Z5563 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2818 53),(R Z6568 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4130,(R Z7556 u64 64),(R u1 Z398 1)⟩,⟨Z1339,(R (R Z5231 u23 23) u87 87),Z1339,Z1339⟩,⟨(R u121 Z2123 121),Z5749,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),Z6821,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4306,(R Z7708 u110 110),(R u78 Z632 78)⟩,⟨(R u32 Z1501 32),Z5319,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5990,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3261 u111 111),(R Z7026 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z943 u23 23),Z4636,(R (R (R Z7849 u52 52) u110 110) u111 111),(R Z943 u23 23)⟩,⟨Z1750,Z5450,Z1750,Z1750⟩,⟨Z2698,Z6362,Z2698,Z2698⟩,⟨Z3503,Z7208,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R Z7253 u110 110),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R Z5061 u23 23) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,Z5482,Z1813,Z1813⟩,⟨(R u53 Z2734 53),Z6466,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3789,(R (R Z7451 u52 52) u80 80),(R u65 Z213 65)⟩,⟨(R Z1234 u96 96),Z5168,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1998,(R Z5664 u106 106),Z1998,Z1998⟩,⟨Z2900,(R Z6682 u52 52),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4198 u23 23) u87 87),Z7643,(R u78 Z472 78)⟩,⟨Z1386,(R (R (R Z5265 u23 23) u87 87) u124 124),Z1386,Z1386⟩,⟨Z2193,(R (R Z5786 u106 106) u124 124),Z2193,Z2193⟩,⟨(R u121 Z3039 121),(R Z6900 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4386,Z7743,(R u79 Z745 79)⟩,⟨(R Z1548 u96 96),Z5361,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),Z6146,(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112)⟩,⟨Z3357,(R (R Z7080 u52 52) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R (R Z7305 u52 52) u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5080,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z5522 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z6517 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z277,Z3854,(R (R Z7475 u80 80) u110 110),Z277⟩,⟨(R u121 Z1279 121),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2033,Z5696,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6736,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R (R Z4233 u23 23) u87 87),(R Z7666 u64 64),Z546⟩,⟨Z1422,(R (R Z5283 u23 23) u87 87),Z1422,Z1422⟩,⟨(R Z2236 u111 111),Z5823,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6945 u64 64) u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R Z7783 u110 110),(R u65 Z854 65)⟩,⟨(R u32 Z1614 32),(R Z5380 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2582 u52 52),(R Z6226 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3415,Z7120,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R Z7403 u80 80),(R u4 Z153 4)⟩,⟨Z1108,Z5107,Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R Z5547 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2783 117),Z6546,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3880,(R Z7518 u110 110),(R u4 Z351 4)⟩,⟨Z1325,(R (R Z5217 u23 23) u87 87),Z1325,Z1325⟩,⟨(R u112 Z2070 112),Z5721,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2943 121),(R Z6784 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z599,Z4258,Z7691,Z599⟩,⟨Z1472,(R (R Z5306 u23 23) u87 87),Z1472,Z1472⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5866 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3231,(R Z6990 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z905,(R (R Z4580 u106 106) u124 124),(R (R Z7828 u52 52) u110 110),Z905⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6310 u80 80),Z2645,Z2645⟩,⟨Z3471,(R Z7190 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3750,(R (R Z7431 u80 80) u111 111),(R u68 Z170 68)⟩,⟨Z1127,Z5147,Z1127,Z1127⟩,⟨Z1954,(R Z5574 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2835 117),(R Z6598 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4148,(R Z7577 u64 64),(R u65 Z421 65)⟩,⟨Z1343,(R (R Z5247 u23 23) u87 87),Z1343,Z1343⟩,⟨(R Z2131 u106 106),(R Z5753 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2981 121),(R Z6828 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4324,Z7712,(R u79 Z637 79)⟩,⟨Z1507,Z5326,Z1507,Z1507⟩,⟨(R Z2347 u111 111),(R Z6026 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u112 Z3298 112),(R (R Z7033 u64 64) u110 110),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨Z958,Z4646,Z958,Z958⟩,⟨(R Z1763 u106 106),(R Z5454 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6394 u52 52),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3530,Z7216,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7232,(R u1 Z9 1)⟩,⟨Z970,Z4720,Z970,Z970⟩,⟨Z1782,(R Z5461 u124 124),Z1782,Z1782⟩,⟨(R Z2718 u124 124),Z6422,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z175,Z3757,(R Z7436 u80 80),Z175⟩,⟨(R u32 Z1197 32),(R (R Z5154 u106 106) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z1972 u110 110),(R Z5584 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z6618 u111 111),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4180 u124 124),(R Z7616 u52 52),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5253 u23 23) u87 87),Z1358,Z1358⟩,⟨Z2143,(R Z5762 u106 106),Z2143,Z2143⟩,⟨(R u57 Z3002 57),(R Z6847 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4360 u124 124),(R Z7721 u52 52),(R u78 Z683 78)⟩,⟨Z1518,Z5332,Z1518,Z1518⟩,⟨(R (R Z2374 u14 14) u48 48),Z6078,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3321,Z7042,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7276 u52 52),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z5067 u23 23) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5487,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z6486 u52 52),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z3823,(R (R Z7459 u52 52) u80 80),Z228⟩,⟨(R u57 Z1248 57),Z5182,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2009,(R Z5670 u106 106),Z2009,Z2009⟩,⟨Z2905,(R (R Z6697 u64 64) u110 110),Z2905,Z2905⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4208 u23 23) u87 87),(R Z7649 u111 111),(R Z515 u15 15)⟩,⟨Z1391,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1391,Z1391⟩,⟨Z2200,(R Z5793 u124 124),Z2200,Z2200⟩,⟨(R (R Z3074 u52 52) u64 64),Z6910,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),Z4420,(R Z7755 u110 110),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨Z1566,Z5367,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3376,(R Z7091 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R Z7342 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z5088,Z1090,Z1090⟩,⟨Z1871,Z5530,Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z6526 u52 52),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3862,(R (R (R Z7484 u52 52) u80 80) u110 110),(R u79 Z316 79)⟩,⟨Z1300,(R (R Z5204 u23 23) u87 87),Z1300,Z1300⟩,⟨(R Z2055 u48 48),(R Z5705 u124 124),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2929 57),(R Z6746 u52 52),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4242 u23 23) u87 87) u124 124),(R Z7676 u52 52),(R u4 Z557 4)⟩,⟨(R Z1444 u124 124),(R (R (R Z5289 u23 23) u87 87) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2241 u111 111),(R Z5829 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3181 u64 64),Z6964,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z879,Z4540,(R Z7801 u52 52),Z879⟩,⟨(R (R u32 Z1628 32) u64 64),Z5391,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2601,Z6254,Z2601,Z2601⟩,⟨Z3424,(R Z7127 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R Z7412 u80 80),(R u4 Z158 4)⟩,⟨Z1116,(R Z5128 u106 106),Z1116,Z1116⟩,⟨Z1924,Z5553,Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R Z6556 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R Z7537 u52 52),(R u68 Z367 68)⟩,⟨Z1330,(R (R Z5223 u23 23) u87 87),Z1330,Z1330⟩,⟨Z2083,(R Z5729 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R (R Z6792 u64 64) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4278,Z7699,(R (R Z622 u14 14) u15 15)⟩,⟨Z1485,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1485,Z1485⟩,⟨Z2304,(R Z5872 u124 124),Z2304,Z2304⟩,⟨Z3237,(R Z7015 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z915,Z4590,(R Z7834 u111 111),Z915⟩,⟨Z1726,(R Z5428 u124 124),Z1726,Z1726⟩,⟨Z2658,(R Z6330 u80 80),Z2658,Z2658⟩,⟨Z3489,(R (R Z7198 u80 80) u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7240,(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z4729,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1791,(R Z5471 u106 106),Z1791,Z1791⟩,⟨(R u53 Z2724 53),Z6449,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3778,(R (R Z7441 u80 80) u111 111),(R u1 Z192 1)⟩,⟨Z1221,Z5159,Z1221,Z1221⟩,⟨(R Z1976 u110 110),Z5655,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2890,Z6634,Z2890,Z2890⟩⟩,⟨⟨Z450,(R (R Z4189 u23 23) u87 87),Z7635,Z450⟩,⟨Z1370,(R (R Z5257 u23 23) u87 87),Z1370,Z1370⟩,⟨Z2153,(R (R Z5776 u106 106) u124 124),Z2153,Z2153⟩,⟨(R u57 Z3012 57),(R Z6873 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4366,(R Z7726 u64 64),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u78 Z1534 78),Z5339,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2418,(R Z6110 u80 80),Z2418,Z2418⟩,⟨Z3337,(R Z7070 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3629,(R (R Z7287 u110 110) u111 111),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R Z5071 u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),Z5501,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6494,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3829,(R (R Z7464 u80 80) u110 110),(R Z254 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5190 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2022,Z5681,Z2022,Z2022⟩,⟨Z2909,(R (R Z6710 u52 52) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7656 u110 110),(R u79 Z526 79)⟩,⟨(R u32 Z1395 32),(R (R (R Z5275 u23 23) u87 87) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6934 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4484,(R (R Z7764 u52 52) u110 110),(R u1 Z819 1)⟩,⟨(R u79 Z1598 79),Z5372,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6194,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3384,Z7109,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3684,(R Z7352 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z5099 u124 124),Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z5537,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6533,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3873,Z7502,(R u4 Z335 4)⟩,⟨Z1311,(R (R Z5208 u23 23) u87 87),Z1311,Z1311⟩,⟨Z2060,(R Z5709 u106 106),Z2060,Z2060⟩,⟨(R u121 Z2934 121),Z6753,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4247 u23 23) u87 87),(R (R Z7683 u52 52) u110 110),(R u4 Z564 4)⟩,⟨Z1455,(R (R Z5299 u23 23) u87 87),Z1455,Z1455⟩,⟨Z2250,(R Z5836 u124 124),Z2250,Z2250⟩,⟨(R Z3205 u110 110),(R Z6980 u52 52),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z888,Z4552,(R (R Z7814 u64 64) u110 110),Z888⟩,⟨Z1659,Z5396,Z1659,Z1659⟩,⟨Z2608,(R Z6286 u52 52),Z2608,Z2608⟩,⟨Z3430,Z7146,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,(R Z7423 u80 80),(R u68 Z163 68)⟩,⟨Z1120,Z5133,Z1120,Z1120⟩,⟨Z1937,Z5560,Z1937,Z1937⟩,⟨(R u53 Z2808 53),(R Z6562 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z387,(R (R Z4124 u23 23) u87 87),(R Z7548 u110 110),Z387⟩,⟨Z1336,(R (R Z5227 u23 23) u87 87),Z1336,Z1336⟩,⟨(R u57 Z2100 57),Z5741,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2952 57),Z6807,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4284,(R Z7704 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1498,Z5316,Z1498,Z1498⟩,⟨Z2319,Z5982,Z2319,Z2319⟩,⟨(R Z3258 u111 111),(R Z7023 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4612 u124 124),(R (R Z7840 u52 52) u111 111),(R Z938 u23 23)⟩,⟨Z1736,Z5445,Z1736,Z1736⟩,⟨Z2663,(R (R Z6346 u64 64) u80 80),Z2663,Z2663⟩,⟨Z3498,Z7204,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7245 u111 111),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z5057 u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,Z5477,Z1802,Z1802⟩,⟨(R u53 Z2728 53),Z6457,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3784,(R Z7447 u80 80),(R u65 Z207 65)⟩,⟨(R Z1231 u87 87),Z5164,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1985,(R Z5660 u124 124),Z1985,Z1985⟩,⟨Z2896,(R Z6666 u52 52),Z2896,Z2896⟩⟩,⟨⟨Z464,(R (R Z4194 u23 23) u87 87),(R Z7640 u111 111),Z464⟩,⟨Z1378,(R (R Z5262 u23 23) u87 87),Z1378,Z1378⟩,⟨Z2160,(R Z5782 u106 106),Z2160,Z2160⟩,⟨(R u121 Z3036 121),Z6889,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4380,(R (R Z7732 u52 52) u64 64),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1544,Z5357,Z1544,Z1544⟩,⟨(R u112 Z2497 112),Z6129,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3352,(R Z7076 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3637,(R Z7299 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z5076,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1853 68),(R Z5507 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6502,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3837,(R Z7468 u80 80),(R u78 Z268 78)⟩,⟨(R u121 Z1274 121),(R (R Z5194 u23 23) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2028 u111 111),Z5686,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2917 57),Z6725,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,(R (R Z4224 u23 23) u87 87),Z7661,Z535⟩,⟨(R u32 Z1407 32),(R (R Z5280 u23 23) u87 87),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2225,(R Z5814 u124 124),Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6940 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4500,(R Z7772 u110 110),(R u65 Z845 65)⟩,⟨(R u32 Z1609 32),(R Z5377 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2560,Z6214,Z2560,Z2560⟩,⟨Z3390,(R Z7117 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3692,(R Z7386 u52 52),(R u4 Z146 4)⟩,⟨Z1104,Z5104,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z5541,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2780 117),Z6541,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3877,(R Z7510 u52 52),(R u4 Z345 4)⟩,⟨Z1317,(R (R Z5213 u23 23) u87 87),Z1317,Z1317⟩,⟨Z2066,(R Z5716 u106 106),Z2066,Z2066⟩,⟨(R u121 Z2940 121),(R Z6780 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4251 u23 23) u87 87),Z7688,(R u68 Z586 68)⟩,⟨Z1469,(R (R Z5303 u23 23) u87 87),Z1469,Z1469⟩,⟨(R Z2267 u48 48),(R Z5860 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3209 u110 110),Z6985,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z899,(R Z4566 u106 106),(R Z7822 u64 64),Z899⟩,⟨(R u65 Z1692 65),Z5414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z6305 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3446,(R (R Z7169 u64 64) u110 110),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R Z7427 u80 80),(R u68 Z167 68)⟩,⟨Z1124,(R Z5138 u106 106),Z1124,Z1124⟩,⟨Z1945,Z5564,Z1945,Z1945⟩,⟨(R u53 Z2820 53),Z6578,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4132,(R (R Z7563 u64 64) u110 110),(R u1 Z404 1)⟩,⟨Z1340,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z5750 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2956 57),Z6823,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4310,(R Z7709 u111 111),(R u78 Z633 78)⟩,⟨(R u32 Z1502 32),Z5322,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5998,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3263 u111 111),(R Z7028 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z945,(R Z4640 u124 124),(R (R (R Z7850 u64 64) u110 110) u111 111),Z945⟩,⟨(R Z1760 u106 106),(R Z5451 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2699,Z6370,Z2699,Z2699⟩,⟨Z3505,Z7209,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7256 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z5062 u23 23) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R (R Z7452 u64 64) u80 80),(R u65 Z214 65)⟩,⟨Z1235,(R Z5169 u124 124),Z1235,Z1235⟩,⟨Z2001,(R Z5666 u106 106),Z2001,Z2001⟩,⟨Z2901,(R Z6685 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4199 u23 23) u87 87),Z7644,(R u78 Z478 78)⟩,⟨Z1387,(R (R Z5266 u23 23) u87 87),Z1387,Z1387⟩,⟨Z2194,(R (R Z5787 u106 106) u124 124),Z2194,Z2194⟩,⟨(R u121 Z3040 121),(R Z6902 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4388,(R Z7744 u110 110),(R u79 Z748 79)⟩,⟨Z1553,Z5362,Z1553,Z1553⟩,⟨(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),Z6150,(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112)⟩,⟨Z3359,(R (R Z7081 u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3644,Z7332,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1070 u87 87),Z5084,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1860 68),Z5524,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R Z6518 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3858,(R (R Z7476 u80 80) u111 111),Z281⟩,⟨(R u121 Z1280 121),(R (R Z5199 u23 23) u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2036,Z5697,Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z6737,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4234 u23 23) u87 87),(R Z7670 u111 111),(R u4 Z548 4)⟩,⟨Z1423,(R (R Z5284 u23 23) u87 87),Z1423,Z1423⟩,⟨(R Z2237 u111 111),Z5824,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩,⟨⟨Z859,Z4512,(R Z7785 u52 52),Z859⟩,⟨(R u32 Z1617 32),(R Z5381 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,(R Z6234 u80 80),Z2585,Z2585⟩,⟨Z3417,Z7122,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,(R Z7404 u80 80),(R u4 Z154 4)⟩,⟨Z1110,(R Z5112 u124 124),Z1110,Z1110⟩,⟨(R u117 Z1913 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),Z6549,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3881,(R Z7520 u52 52),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z5218 u23 23) u87 87),Z1326,Z1326⟩,⟨(R u112 Z2071 112),(R Z5722 u124 124),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2944 121),(R Z6785 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4260,(R Z7693 u110 110),Z618⟩,⟨Z1473,(R (R (R Z5307 u23 23) u87 87) u124 124),Z1473,Z1473⟩,⟨Z2295,(R Z5867 u124 124),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z6991 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z908,(R Z4582 u106 106),(R (R Z7829 u64 64) u110 110),Z908⟩,⟨(R u65 Z1703 65),Z5419,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R Z6314 u80 80),Z2646,Z2646⟩,⟨Z3472,(R Z7191 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3752,(R (R Z7432 u52 52) u80 80),(R u68 Z171 68)⟩,⟨Z1128,(R Z5148 u106 106),Z1128,Z1128⟩,⟨Z1957,Z5575,Z1957,Z1957⟩,⟨(R u117 Z2843 117),Z6602,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4152 u106 106),(R Z7586 u52 52),(R u65 Z422 65)⟩,⟨Z1346,(R (R (R Z5248 u23 23) u87 87) u106 106),Z1346,Z1346⟩,⟨Z2137,(R Z5755 u106 106),Z2137,Z2137⟩,⟨(R (R Z2998 u106 106) u124 124),Z6830,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4332 u106 106),Z7713,(R u79 Z638 79)⟩,⟨Z1509,Z5328,Z1509,Z1509⟩,⟨Z2353,(R Z6042 u80 80),Z2353,Z2353⟩,⟨(R u112 Z3304 112),(R (R Z7034 u52 52) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R Z964 u87 87),Z4648,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z1764 u106 106),Z5455,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2714 u124 124),(R Z6398 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3559,(R Z7234 u110 110),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R Z4724 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6426,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R Z7437 u80 80),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),(R Z5155 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1973,(R Z5585 u124 124),Z1973,Z1973⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6622 u52 52),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4186,(R (R Z7629 u64 64) u110 110),(R u65 Z431 65)⟩,⟨Z1362,(R (R Z5254 u23 23) u87 87),Z1362,Z1362⟩,⟨Z2147,(R (R Z5765 u106 106) u124 124),Z2147,Z2147⟩,⟨(R u57 Z3003 57),(R Z6852 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4361,(R Z7722 u64 64),(R u78 Z684 78)⟩,⟨Z1531,Z5334,Z1531,Z1531⟩,⟨Z2412,(R Z6094 u52 52),Z2412,Z2412⟩,⟨Z3323,(R Z7051 u52 52),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7280 u111 111),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5068 u23 23) u87 87),Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5498,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z6490 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3826,(R (R Z7460 u64 64) u80 80),(R Z249 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5184 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2010,(R Z5671 u106 106),Z2010,Z2010⟩,⟨Z2906,(R (R Z6702 u52 52) u111 111),Z2906,Z2906⟩⟩,⟨⟨Z517,(R (R Z4210 u23 23) u87 87),(R Z7650 u52 52),Z517⟩,⟨Z1392,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1392,Z1392⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨(R Z3075 u64 64),(R Z6914 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4476 u106 106),(R Z7758 u64 64),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u79 Z1591 79),Z5369,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3378,(R Z7093 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3671,Z7343,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z5090,Z1093,Z1093⟩,⟨(R u53 Z1874 53),Z5531,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6529 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3864,(R (R (R Z7485 u64 64) u80 80) u110 110),(R u79 Z322 79)⟩,⟨Z1302,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1302,Z1302⟩,⟨(R Z2056 u48 48),(R Z5706 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2930 121),(R Z6747 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4244 u23 23) u87 87) u124 124),(R Z7677 u64 64),(R u4 Z560 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5290 u23 23) u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2242,Z5830,Z2242,Z2242⟩,⟨(R Z3182 u64 64),(R Z6970 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z882,(R Z4544 u124 124),(R Z7806 u52 52),Z882⟩,⟨(R (R u32 Z1629 32) u64 64),Z5393,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2602,Z6262,Z2602,Z2602⟩,⟨Z3425,(R Z7133 u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,(R Z7415 u80 80),(R u68 Z160 68)⟩,⟨Z1117,Z5129,Z1117,Z1117⟩,⟨Z1926,Z5555,Z1926,Z1926⟩,⟨(R u117 Z2789 117),(R Z6557 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3886,Z7539,(R u68 Z372 68)⟩,⟨Z1331,(R (R Z5224 u23 23) u87 87),Z1331,Z1331⟩,⟨(R u57 Z2086 57),Z5730,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),Z6800,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4280,(R Z7701 u110 110),(R (R Z623 u14 14) u15 15)⟩,⟨Z1495,(R (R Z5312 u23 23) u87 87),Z1495,Z1495⟩,⟨Z2310,Z5914,Z2310,Z2310⟩,⟨Z3242,(R Z7018 u110 110),Z3242,Z3242⟩⟩,⟨⟨Z916,Z4592,(R (R Z7837 u110 110) u111 111),Z916⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨Z2659,(R (R Z6334 u80 80) u110 110),Z2659,Z2659⟩,⟨Z3491,(R (R Z7199 u80 80) u111 111),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z7242,(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z4730,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1796,(R Z5472 u106 106),Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3780,(R (R Z7442 u52 52) u80 80),(R u1 Z193 1)⟩,⟨Z1224,Z5160,Z1224,Z1224⟩,⟨Z1977,Z5657,Z1977,Z1977⟩,⟨Z2893,(R Z6638 u110 110),Z2893,Z2893⟩⟩,⟨⟨Z456,(R (R Z4190 u23 23) u87 87),Z7636,Z456⟩,⟨Z1372,(R (R (R Z5258 u23 23) u87 87) u106 106),Z1372,Z1372⟩,⟨Z2154,(R Z5777 u106 106),Z2154,Z2154⟩,⟨(R u57 Z3013 57),(R (R Z6880 u64 64) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4368,(R (R Z7727 u110 110) u111 111),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1535,Z5352,Z1535,Z1535⟩,⟨(R (R Z2423 u15 15) u48 48),Z6114,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3339,(R Z7071 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z7288 u52 52) u110 110),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R Z5072 u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),Z5502,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z6497,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3830,(R (R Z7465 u80 80) u111 111),(R u78 Z256 78)⟩,⟨(R u121 Z1268 121),(R Z5191 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2024 u111 111),Z5682,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2910,(R Z6716 u80 80),Z2910,Z2910⟩⟩,⟨⟨Z529,(R (R Z4218 u23 23) u87 87),(R Z7657 u111 111),Z529⟩,⟨Z1396,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1396,Z1396⟩,⟨Z2219,Z5806,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6935 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4490,(R (R Z7765 u64 64) u110 110),(R u1 Z825 1)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5373 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6202,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3385,Z7112,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3689,(R Z7358 u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z5100,Z1101,Z1101⟩,⟨(R u53 Z1888 53),Z5538,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z6534,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3874,Z7504,(R u4 Z339 4)⟩,⟨Z1312,(R (R Z5210 u23 23) u87 87),Z1312,Z1312⟩,⟨(R u112 Z2061 112),(R Z5711 u106 106),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2936 121),(R Z6762 u52 52),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4248 u23 23) u87 87),(R (R Z7684 u64 64) u110 110),(R u68 Z574 68)⟩,⟨Z1459,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1459,Z1459⟩,⟨Z2256,Z5837,Z2256,Z2256⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z892,(R Z4554 u106 106),(R (R Z7817 u52 52) u64 64),Z892⟩,⟨(R u1 Z1663 1),Z5404,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,(R Z6294 u80 80),Z2609,Z2609⟩,⟨Z3441,(R Z7149 u111 111),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7424 u80 80),(R u68 Z164 68)⟩,⟨Z1121,Z5134,Z1121,Z1121⟩,⟨Z1938,Z5561,Z1938,Z1938⟩,⟨(R u53 Z2809 53),(R Z6565 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4126,(R Z7553 u110 110),(R u1 Z389 1)⟩,⟨Z1337,(R (R Z5229 u23 23) u87 87),Z1337,Z1337⟩,⟨(R u57 Z2102 57),Z5742,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2953 57),Z6818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4300,Z7706,(R u79 (R u78 Z629 78) 79)⟩,⟨Z1499,(R Z5317 u106 106),Z1499,Z1499⟩,⟨Z2320,Z5986,Z2320,Z2320⟩,⟨Z3259,(R Z7024 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R Z940 u23 23),Z4616,(R (R Z7841 u64 64) u111 111),(R Z940 u23 23)⟩,⟨Z1741,Z5446,Z1741,Z1741⟩,⟨Z2665,Z6358,Z2665,Z2665⟩,⟨Z3500,Z7205,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7246 u52 52),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5058 u23 23) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z5479,Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6458,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3786,(R (R Z7449 u80 80) u110 110),(R u65 Z208 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5166,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1986,Z5661,Z1986,Z1986⟩,⟨Z2897,(R Z6670 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4195 u23 23) u87 87),(R Z7641 u52 52),(R Z466 u14 14)⟩,⟨Z1381,(R (R Z5263 u23 23) u87 87),Z1381,Z1381⟩,⟨Z2161,(R (R Z5783 u106 106) u124 124),Z2161,Z2161⟩,⟨(R u121 Z3037 121),Z6893,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4382 u106 106),(R Z7737 u110 110),(R u79 Z742 79)⟩,⟨(R u78 Z1545 78),Z5359,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z6130,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3353,(R Z7077 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3639,(R Z7300 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5077,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1854 68),Z5508,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6506,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3839,(R (R Z7471 u80 80) u111 111),(R u78 Z269 78)⟩,⟨(R u121 Z1276 121),(R (R Z5196 u23 23) u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2029 u111 111),Z5694,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2918 57),(R Z6730 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4230 u23 23) u87 87),(R Z7663 u110 110),(R u79 Z538 79)⟩,⟨(R u32 Z1412 32),(R (R Z5281 u23 23) u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2230,(R Z5815 u124 124),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6943 u80 80) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4504 u124 124),(R Z7774 u52 52),(R u65 Z849 65)⟩,⟨(R u32 Z1611 32),(R Z5378 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2580,(R Z6218 u110 110),Z2580,Z2580⟩,⟨Z3412,Z7118,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3696,(R Z7400 u80 80),(R u4 Z147 4)⟩,⟨Z1105,(R Z5105 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5543 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),Z6542,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3878,(R Z7511 u64 64),(R u4 Z346 4)⟩,⟨Z1320,(R (R Z5214 u23 23) u87 87),Z1320,Z1320⟩,⟨(R u112 Z2067 112),Z5717,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2941 121),(R Z6781 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4252 u23 23) u87 87),Z7689,(R u68 Z587 68)⟩,⟨Z1470,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1470,Z1470⟩,⟨(R u112 Z2273 112),(R Z5861 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩,⟨⟨Z901,(R Z4572 u106 106),(R Z7824 u111 111),Z901⟩,⟨(R u65 Z1694 65),(R Z5415 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z6306 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3469,(R (R Z7170 u52 52) u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R Z7428 u80 80),(R u68 Z168 68)⟩,⟨Z1125,Z5142,Z1125,Z1125⟩,⟨Z1948,Z5565,Z1948,Z1948⟩,⟨(R u117 Z2833 117),(R Z6588 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4142,Z7572,(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5233 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R Z5751 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2977 121),(R Z6825 u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4312,(R Z7710 u52 52),(R u78 Z634 78)⟩,⟨(R u32 Z1504 32),Z5323,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6006,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3292,(R Z7030 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z947,Z4641,(R (R (R Z7851 u52 52) u64 64) u110 110),Z947⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨Z2704,Z6374,Z2704,Z2704⟩,⟨Z3517,(R Z7211 u110 110),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7264 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R Z7455 u80 80),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),Z5170,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2003,(R Z5667 u106 106),Z2003,Z2003⟩,⟨Z2902,(R Z6686 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4200 u23 23) u87 87),Z7646,(R Z490 u106 106)⟩,⟨Z1388,(R (R Z5267 u23 23) u87 87),Z1388,Z1388⟩,⟨Z2195,(R Z5788 u106 106),Z2195,Z2195⟩,⟨(R u121 Z3041 121),Z6903,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z4392,(R Z7747 u64 64),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u32 Z1554 32),(R Z5363 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R (R Z2505 u80 80) u111 111) 112),(R Z6162 u52 52),(R u112 (R (R Z2505 u80 80) u111 111) 112),(R u112 (R (R Z2505 u80 80) u111 111) 112)⟩,⟨Z3372,Z7083,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3645,Z7333,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z5085 u124 124),Z1076,Z1076⟩,⟨(R u68 Z1862 68),Z5526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z6519 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3859,(R (R Z7477 u52 52) u80 80),(R (R Z302 u15 15) u23 23)⟩,⟨Z1282,(R (R Z5200 u23 23) u87 87),Z1282,Z1282⟩,⟨Z2042,(R Z5699 u124 124),Z2042,Z2042⟩,⟨(R u57 Z2922 57),Z6740,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4235 u23 23) u87 87),(R Z7672 u64 64),(R u4 Z551 4)⟩,⟨(R Z1441 u96 96),(R (R Z5286 u23 23) u87 87),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2238 u111 111),(R Z5825 u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3176,(R Z6957 u52 52),Z3176,Z3176⟩⟩,⟨⟨Z864,(R Z4516 u106 106),(R (R Z7791 u110 110) u111 111),Z864⟩,⟨(R u32 Z1618 32),Z5382,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2598,Z6246,Z2598,Z2598⟩,⟨Z3418,Z7123,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3713,(R Z7405 u80 80),(R u4 Z155 4)⟩,⟨Z1113,Z5113,Z1113,Z1113⟩,⟨(R u117 Z1914 117),(R Z5549 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2785 117),Z6550,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3882,(R Z7521 u64 64),(R u4 Z353 4)⟩,⟨Z1327,(R (R (R Z5219 u23 23) u87 87) u124 124),Z1327,Z1327⟩,⟨(R u112 Z2073 112),Z5723,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2945 121),(R Z6787 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,Z4266,(R Z7694 u111 111),Z619⟩,⟨Z1474,(R (R Z5308 u23 23) u87 87),Z1474,Z1474⟩,⟨Z2296,Z5868,Z2296,Z2296⟩,⟨(R Z3233 u64 64),(R Z7000 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z911,(R Z4584 u106 106),(R (R Z7830 u52 52) u111 111),Z911⟩,⟨Z1706,Z5420,Z1706,Z1706⟩,⟨Z2647,(R Z6318 u80 80),Z2647,Z2647⟩,⟨Z3473,(R Z7194 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3753,(R (R Z7433 u64 64) u80 80),(R u68 Z172 68)⟩,⟨Z1182,(R Z5149 u106 106),Z1182,Z1182⟩,⟨Z1962,Z5576,Z1962,Z1962⟩,⟨(R u117 Z2844 117),Z6606,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4156,(R Z7587 u64 64),(R u65 Z424 65)⟩,⟨Z1347,(R (R Z5249 u23 23) u87 87),Z1347,Z1347⟩,⟨Z2138,(R Z5756 u106 106),Z2138,Z2138⟩,⟨Z2999,Z6833,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z639 79),Z4338,(R Z7715 u111 111),(R u79 Z639 79)⟩,⟨(R u32 Z1511 32),Z5329,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2354,Z6054,Z2354,Z2354⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7035 u64 64) u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R Z966 u87 87),Z4690,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1765,Z5456,Z1765,Z1765⟩,⟨Z2715,Z6409,Z2715,Z2715⟩,⟨Z3534,Z7227,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36944 ok36944)
