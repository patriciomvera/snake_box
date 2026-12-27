import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s32594 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080959577141149742) (lf 155653) (lf 155653)) (node (lf 105015105872015) (lf 131948911968308) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587207) (lf 1022425977399590938) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 122055857504278) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 1080976068271767557) (lf 13758734477) (lf 13758734477)) (node (lf 11511308765289616048152) (lf 1026938369496236086) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401323098144) (lf 1044959920468590648) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195139) (lf 936836688792485920) (lf 3195139) (lf 3195139))) (node (node (lf 1812127759) (lf 963864884029063212) (lf 1812127759) (lf 1812127759)) (node (lf 14430052551) (lf 8855401037858544992332) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404901) (lf 8117288045344570212364) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 122057602334768) (lf 3506491) (lf 3506491))) (node (node (lf 15637749927) (lf 918829986595897390) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 9150621013826612281444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 8117360104038119899150) (lf 16175194343) (lf 16175194343)) (lf 3375473))) (node (node (node (lf 565253) (lf 123151745187847) (lf 565253) (lf 565253)) (node (lf 62125695672337) (lf 1035940071326974004) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076770979996205891734) (lf 1022425977802244128) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 6789122479731647971354) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 123154362794074) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998013082) (lf 1117018059967332406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843875) (lf 127558583386172) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 999917875270189088) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 1116987273641377836) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 9371972922318135263308) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 999900281741705228) (lf 893003) (lf 893003)) (node (lf 3342663) (lf 8560172056890246201400) (lf 3342663) (lf 3342663))) (node (node (lf 11611234467) (lf 1080959575597170734) (lf 11611234467) (lf 11611234467)) (node (lf 16040648847) (lf 1022418279878557708) (lf 16040648847) (lf 16040648847)) (node (lf 13577312604388730732592) (lf 8117504219226196017166) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3539321))) (node (node (node (lf 79791760605869320014184452) (lf 125351036895237) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691421747) (lf 1035951066443415604) (lf 3691421747) (lf 3691421747)) (node (lf 16711885015) (lf 1022438072698765348) (lf 16711885015) (lf 16711885015)) (node (lf 9187586568371679461560) (lf 972881983452151834) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838921751) (lf 1117015861950873696) (lf 5838921751) (lf 5838921751)) (node (lf 1564849) (lf 963872580879171642) (lf 1564849) (lf 1564849)) (node (lf 130307497435301) (lf 124809469542470) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277089) (lf 1044925280483246116) (lf 3277089) (lf 3277089))) (node (node (lf 1026915284316102818) (lf 9150503889449974857772) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1679563) (lf 9371954913417183887446) (lf 1679563) (lf 1679563)) (node (lf 1958091) (lf 7231799294908138962958) (lf 1958091) (lf 1958091)) (node (lf 3359067) (lf 122058944577596) (lf 3359067) (lf 3359067))) (node (node (lf 90673421238059478307651596) (lf 9150503890549486485550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716473473078755344) (lf 1022418280012775438) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 958515) (lf 6125039690877872898070) (lf 958515) (lf 958515)) (lf 3539327))) (node (node (node (lf 13624254603) (lf 1008908580172857402) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 102260621656118) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 124806381404208) (lf 6510321741) (lf 6510321741)) (node (lf 17114783967) (lf 6789194540624220913696) (lf 17114783967) (lf 17114783967))) (node (node (lf 6107389979) (lf 1144046255808168048) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 9150593969139103825978) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076843046387410583718) (lf 6051171644292049518604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211569) (lf 936853187238428710) (lf 3211569) (lf 3211569))) (node (node (lf 1035923583082487942) (lf 8486511174787770613804) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344237589254090412032012) (lf 1080990361923141722) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892973) (lf 6789122473134578204686) (lf 892973) (lf 892973)) (node (lf 3539301) (lf 1044953873557291096) (lf 3539301) (lf 3539301))) (node (node (lf 26941189349415) (lf 9371954891426951331886) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107586627) (lf 82470016352278) (lf 6107586627) (lf 6107586627)) (node (lf 2056403) (lf 747680005542428694) (lf 2056403) (lf 2056403)) (lf 1026915282100977708)))) (node (node (node (node (lf 548871) (lf 1144009971924451374) (lf 548871) (lf 548871)) (node (lf 8781505959783715651750) (lf 963872580610506804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788950) (lf 124809469181978) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 990896381693231126) (lf 8121147447) (lf 8121147447))) (node (node (lf 9961448974183116652550) (lf 1117004866834595916) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33539064422427) (lf 1144031961552699446) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321433) (lf 124807723647036) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 891817190561988640) (lf 3318163) (lf 3318163))) (node (node (lf 157231907782670) (lf 1035922479140732972) (lf 157231907782670) (lf 157231907782670)) (node (lf 15503909063) (lf 1026932871938129996) (lf 15503909063) (lf 15503909063)) (node (lf 132506789388489) (lf 7231862344203410636812) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309885) (lf 999913478297354288) (lf 3309885) (lf 3309885))) (node (node (lf 12416589993) (lf 1026916379263402030) (lf 12416589993) (lf 12416589993)) (node (lf 14966989003) (lf 9372063007504822370404) (lf 14966989003) (lf 14966989003)) (node (lf 17114718439) (lf 999900281875922958) (lf 17114718439) (lf 17114718439)) (lf 3482023))) (node (node (node (lf 319495) (lf 126452897726516) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 117653784674356) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 124809469231136) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 7305631313796454940698) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805715087) (lf 126452897726554) (lf 10805715087) (lf 10805715087)) (node (lf 4094124085) (lf 1144040757645852726) (lf 4094124085) (lf 4094124085)) (node (lf 1892579) (lf 14899724387) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 792723698397610020) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 837764094731173932) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 9150666036628746534988) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 936853185493598220) (lf 909355) (lf 909355)) (node (lf 3211601) (lf 8560226100085774745656) (lf 3211601) (lf 3211601))) (node (node (lf 12550791339) (lf 7896044228741662457902) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074081079438) (lf 1022425976460066828) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057856689) (lf 8560280120191559106574) (lf 132507057856689) (lf 132507057856689)) (lf 3391869))) (node (node (node (lf 1384593) (lf 131948911968261) (lf 1384593) (lf 1384593)) (node (lf 3691405347) (lf 1035953265466703924) (lf 3691405347) (lf 3691405347)) (node (lf 51133398278219) (lf 1022418281623388198) (lf 51133398278219) (lf 51133398278219)) (node (lf 7315628093) (lf 999913476820959258) (lf 7315628093) (lf 7315628093))) (node (node (lf 14362534022) (lf 1035953265466703879) (lf 14362534022) (lf 14362534022)) (node (lf 1515681) (lf 8855401027962940342330) (lf 1515681) (lf 1515681)) (node (lf 9003074083391570215076) (lf 124809469624400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162407) (lf 990896382632755236) (lf 3162407) (lf 3162407))) (node (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 9150666042126304673878) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 999881590177972238) (lf 2056395) (lf 2056395)) (node (lf 3490139) (lf 122060286918716) (lf 3490139) (lf 3490139))) (node (node (lf 95119232770189) (lf 8486466139891008454702) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 1022425976594284558) (lf 16174948557) (lf 16174948557)) (node (lf 811091) (lf 855771900197208086) (lf 811091) (lf 811091)) (lf 139647037456389))) (node (node (node (lf 11476885643) (lf 1080966174210916410) (lf 11476885643) (lf 11476885643)) (node (lf 11437512780695877238806) (lf 1080966172666970166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305037) (lf 1022431476434206768) (lf 15101305037) (lf 15101305037)) (node (lf 17114587327) (lf 7674638256163890004000) (lf 17114587327) (lf 17114587327))) (node (node (lf 14832378011) (lf 783720896786710572) (lf 14832378011) (lf 14832378011)) (node (lf 13758963909) (lf 9150611983537613340730) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755045) (lf 7674485122781442850828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424565) (lf 999906880556400678) (lf 3424565) (lf 3424565))) (node (node (lf 3288670247) (lf 8486529189186280128556) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 1144046255204073562) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 7305631307199385174030) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 999920076709396548) (lf 3457383) (lf 3457383))) (node (node (lf 11142328842871013457958) (lf 9371972905825460846638) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14430134467) (lf 1022431474689376278) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 792716001816215574) (lf 1728691) (lf 1728691)) (lf 1116987273641295879)))) (node (node (node (node (lf 1138823) (lf 102258474123271) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1035930175722176564) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 1022408385615937568) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7674737329858134196246) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 11584825526706189451290) (lf 136347495645238) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305041) (lf 124808529051708) (lf 15101305041) (lf 15101305041)) (node (lf 3482023) (lf 122058542678048) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455625232) (lf 837764092583657516) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 8412724216084984234060) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579048063176) (lf 855780695619272716) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195205) (lf 990893079265771576) (lf 3195205) (lf 3195205))) (node (node (lf 1400875) (lf 1144009971319865390) (lf 1400875) (lf 1400875)) (node (lf 14027382927) (lf 9372063014101892137072) (lf 14027382927) (lf 14027382927)) (node (lf 17114718383) (lf 891817189354029070) (lf 17114718383) (lf 17114718383)) (lf 3506547))) (node (node (node (lf 1368199) (lf 136348502523956) (lf 1368199) (lf 1368199)) (node (lf 16174686383) (lf 1144031961552699444) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 1022413883442593828) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130793) (lf 738675005310926874) (lf 16712130793) (lf 16712130793))) (node (node (lf 14026940557) (lf 136348502523994) (lf 14026940557) (lf 14026940557)) (node (lf 12819325103) (lf 7896125300132025040954) (lf 12819325103) (lf 12819325103)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 828752495416639524) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 8855274919476792344620) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335817) (lf 1026938369496268886) (lf 14564335817) (lf 14564335817)) (node (lf 13355938164704931299370) (lf 999913475881435148) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3408215) (lf 1044957171689521208) (lf 3408215) (lf 3408215))) (node (node (lf 33538393350187) (lf 8486340039101441851438) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 124809469067276) (lf 1712209) (lf 1712209)) (node (lf 16175145169) (lf 693636810013884438) (lf 16175145169) (lf 16175145169)) (lf 3506557))) (node (node (node (lf 1138699) (lf 136348502523958) (lf 1138699) (lf 1138699)) (node (lf 33538930286643) (lf 1080990361923141684) (lf 33538930286643) (lf 33538930286643)) (node (lf 1558296054712647706) (lf 1022424878693253158) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 208914457788476) (lf 738678303845810208) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 3825475609) (lf 1117018060974129252) (lf 3825475609) (lf 3825475609)) (node (lf 13356277955) (lf 1026922976333479994) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 124809469689944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326247) (lf 8560226089090658467876) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 9371909854331165917228) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 1035951066443415642) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 855768601125404686) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 936856487383924804) (lf 3375457) (lf 3375457))) (node (node (lf 130303739076749) (lf 1008901980485795886) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 124809469083662) (lf 16175079633) (lf 16175079633)) (node (lf 2007267) (lf 7969714098252183502870) (lf 2007267) (lf 2007267)) (lf 837764092583575559))) (node (node (node (lf 9887652990688889487364) (lf 1144016568994218042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279136309) (lf 112156226453558) (lf 66524279136309) (lf 66524279136309)) (node (lf 17114587351) (lf 124809469362224) (lf 17114587351) (lf 17114587351)) (node (lf 2089201) (lf 8560081971703559094304) (lf 2089201) (lf 2089201))) (node (node (lf 1319053) (lf 8264925065921484406828) (lf 1319053) (lf 1319053)) (node (lf 1026932878649893058) (lf 9371981919621785370682) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 62129454243881) (lf 999881590043754508) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 8560280133385698639910) (lf 3522871) (lf 3522871))) (node (node (lf 3825541157) (lf 8855473077860397006892) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 9150612004428334268512) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 8560009904213916385294) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3309929) (lf 999917878491414608) (lf 3309929) (lf 3309929))) (node (node (lf 11142328842320922066958) (lf 9150666020136072118318) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1810649) (lf 138003608682518) (lf 1810649) (lf 1810649)) (node (lf 8121131109) (lf 855785094336938006) (lf 8121131109) (lf 8121131109)) (lf 1144008872412823596)))) (node (node (node (node (lf 1597603) (lf 117656804573236) (lf 1597603) (lf 1597603)) (node (lf 62125695688749) (lf 963882476215304244) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 87967574491168) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 999920073622388758) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957263) (lf 1117010364392734806) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 1117015860944044086) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 124809334456380) (lf 15101272225) (lf 15101272225)) (node (lf 3211529) (lf 8560172043696106668064) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1008900880973873196) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 9371954907919625748556) (lf 5973286981) (lf 5973286981)) (node (lf 9150666052579047833768) (lf 855785093665849356) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162439) (lf 122058542874680) (lf 3162439) (lf 3162439))) (node (node (lf 3154468875) (lf 95663551856686) (lf 3154468875) (lf 3154468875)) (node (lf 13624729743) (lf 1022405085738827788) (lf 13624729743) (lf 13624729743)) (node (lf 13577312605488510992464) (lf 122058542530574) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408249))) (node (node (node (lf 335889) (lf 112159246352438) (lf 335889) (lf 335889)) (node (lf 16174686377) (lf 131948912263220) (lf 16174686377) (lf 16174686377)) (node (lf 103972048137830297584074776) (lf 1022424878559035428) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16712114393) (lf 999900282681229338) (lf 16712114393) (lf 16712114393))) (node (node (lf 1237015) (lf 1035951066443415559) (lf 1237015) (lf 1237015)) (node (lf 139650796044462) (lf 8486421110491804434490) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076771388835266596) (lf 1044959921273897028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847))) (node (node (lf 95119098552483) (lf 918828888023990316) (lf 95119098552483) (lf 95119098552483)) (node (lf 1663051) (lf 1144031961552732246) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 6493929531958414721038) (lf 1941707) (lf 1941707)) (node (lf 3211609) (lf 120959030493244) (lf 3211609) (lf 3211609))) (node (node (lf 33538393350157) (lf 7896125293534955274286) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192721) (lf 1022405085873045518) (lf 62128917192721) (lf 62128917192721)) (node (lf 8892402629997261095088) (lf 7674539171474529533974) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3408255))) (node (node (node (lf 1812062219) (lf 963872580610506759) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950966136882) (lf 1144046255204073524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810525) (lf 1022438072832983078) (lf 1810525) (lf 1810525)) (node (lf 210015244697710) (lf 747685503100567584) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3959644179) (lf 1144040758250029158) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 1144016568389943354) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 138003609256028) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 8560081975002093977638) (lf 3522861) (lf 3522861))) (node (node (lf 127005338427555) (lf 1080958476085837868) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 1035953265466703962) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 8117261024846317568014) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 122059750883408) (lf 3375461) (lf 3375461))) (node (node (lf 1062946280693907596) (lf 1144009971320176686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579089) (lf 1022407285433204758) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 738672806287671318) (lf 2023651) (lf 2023651)) (lf 94564040146951))) (node (node (node (lf 11610988683) (lf 1008918475777507404) (lf 11610988683) (lf 11610988683)) (node (lf 66524279119897) (lf 1117004865827602486) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800609) (lf 124807321944120) (lf 53332555800609) (lf 53332555800609)) (node (lf 1974497) (lf 7969822190140798730272) (lf 1974497) (lf 1974497))) (node (node (lf 120957017735308) (lf 9371729710346070769708) (lf 120957017735308) (lf 120957017735308)) (node (lf 12027664485213765386246) (lf 963882476483821644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 6493974566855176880140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359035) (lf 104465416290352) (lf 3359035) (lf 3359035))) (node (node (lf 7046897705) (lf 9372026947921477763116) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 9371981940512506298464) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 8560027918612425900046) (lf 7584210991) (lf 7584210991)) (node (lf 3441003) (lf 999920078051573848) (lf 3441003) (lf 3441003))) (node (node (lf 105015240155279) (lf 112155286749236) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007261) (lf 1022413882771505178) (lf 2007261) (lf 2007261)) (node (lf 7852564533) (lf 999900282412793878) (lf 7852564533) (lf 7852564533)) (lf 95666572050478))))) (node (node (node (node (node (lf 548869) (lf 1116988374160179246) (lf 548869) (lf 548869)) (node (lf 131404458746023) (lf 136347495350324) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 1022431474957811738) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 882809990636142614) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891648401546) (lf 1080976068271767559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16711622825) (lf 1035945568885194806) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401323032608) (lf 12751495228) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3219847) (lf 122056528592928) (lf 3219847) (lf 3219847))) (node (node (lf 157232310468630) (lf 94564040212524) (lf 157232310468630) (lf 157232310468630)) (node (lf 14430036163) (lf 9150548943038434689100) (lf 14430036163) (lf 14430036163)) (node (lf 136904835916005) (lf 999887087601975308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 936853187909517360) (lf 3522875) (lf 3522875))) (node (node (lf 11879653541) (lf 963865983540690990) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 9371981942711529554020) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 999895883829346318) (lf 17114734831) (lf 17114734831)) (lf 3408241))) (node (node (node (lf 1105927) (lf 123154362794036) (lf 1105927) (lf 1105927)) (node (lf 11215841098488869093392) (lf 1080976068271767604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061472918) (lf 1022431475360464928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 720660606801412122) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 125351037190149) (lf 5436088337) (lf 5436088337)) (node (lf 1126002723126591642) (lf 1144039658134208566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811075) (lf 124807724646468) (lf 811075) (lf 811075)) (node (lf 3178765) (lf 999920074293477408) (lf 3178765) (lf 3178765))) (node (node (lf 12013854883) (lf 1144008871808253996) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 8855473095452583051340) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 104463000371212) (lf 892971) (lf 892971)) (node (lf 3375437) (lf 999907981276004408) (lf 3375437) (lf 3375437))) (node (node (lf 12550774955) (lf 1116988373153005614) (lf 12550774955) (lf 12550774955)) (node (lf 16040845455) (lf 76972458213388) (lf 16040845455) (lf 16040845455)) (node (lf 16175194321) (lf 999913476015652878) (lf 16175194321) (lf 16175194321)) (lf 3187075))) (node (node (node (lf 1187975) (lf 125351036895239) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 1080987063388209204) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 124809469263908) (lf 15101272265) (lf 15101272265)) (node (lf 2089211) (lf 990896381961666586) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 1144037459110920197) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564833) (lf 8265105217603160948794) (lf 1564833) (lf 1564833)) (node (lf 9003074085041039229124) (lf 1044959921408114758) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195173) (lf 891817190830424100) (lf 3195173) (lf 3195173))) (node (node (lf 125355601207458) (lf 9371864818334892130348) (lf 125355601207458) (lf 125355601207458)) (node (lf 13758980291) (lf 8486529212276024311894) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7305586271203111387150) (lf 1958059) (lf 1958059)) (node (lf 3391835) (lf 990906273405468732) (lf 3391835) (lf 3391835))) (node (node (lf 90673421238057828838834188) (lf 9371864819434403758126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461164236816) (lf 78071969841166) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 6493974572352735019030) (lf 974947) (lf 974947)) (lf 112159246352389))) (node (node (node (lf 10403045515) (lf 1035930175722176517) (lf 10403045515) (lf 10403045515)) (node (lf 11437512781245968695334) (lf 1008908577555300406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1567305453124927564) (lf 124807321878576) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 17114783935) (lf 792721499374354464) (lf 17114783935) (lf 17114783935))) (node (node (lf 12550627467) (lf 1144050653250650119) (lf 12550627467) (lf 12550627467)) (node (lf 13758931139) (lf 9371954898024021098554) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 6493893502061884063756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244337) (lf 990896382766972966) (lf 3244337) (lf 3244337))) (node (node (lf 1035923583015338118) (lf 8855446056262632734764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 1117019159478976602) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 720654009731645454) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 122060556189788) (lf 3359079) (lf 3359079))) (node (node (lf 26941189316623) (lf 8486529190285791756334) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 124804636573718) (lf 6107586579) (lf 6107586579)) (node (lf 2056371) (lf 855775198732140566) (lf 2056371) (lf 2056371)) (lf 1035922479140667399)))) (node (node (node (node (lf 548875) (lf 3624304645) (lf 548875) (lf 548875)) (node (lf 8781442908838841073806) (lf 102260621656116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713690646) (lf 138003608715290) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800679) (lf 122058542596118) (lf 8523800679) (lf 8523800679))) (node (node (lf 11745239183) (lf 1144026464598868044) (lf 11745239183) (lf 11745239183)) (node (lf 1414163272303001642) (lf 123151745499190) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101321425) (lf 108858295500860) (lf 15101321425) (lf 15101321425)) (node (lf 3326211) (lf 936853186835775520) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 1080958476085526572) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 1080976068271882316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789388457) (lf 7674584201973245181964) (lf 132506789388457) (lf 132506789388457)) (node (lf 3350935) (lf 999920075367219248) (lf 3350935) (lf 3350935))) (node (node (lf 15637815465) (lf 1035923578652360750) (lf 15637815465) (lf 15637815465)) (node (lf 14027415695) (lf 9150666050922397696102) (lf 14027415695) (lf 14027415695)) (node (lf 1958119) (lf 8560117990604973473806) (lf 1958119) (lf 1958119)) (lf 3359091))) (node (node (node (lf 581639) (lf 131950455947316) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 1008923970718318644) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348761) (lf 138003608764448) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 7674566195271317061658) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456911) (lf 131950455947354) (lf 11879456911) (lf 11879456911)) (node (lf 4094124077) (lf 1117024657037197366) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 15235530942) (lf 1859779) (lf 1859779)) (node (lf 3293453) (lf 855780697229885476) (lf 3293453) (lf 3293453))) (node (node (lf 29140078338083) (lf 8264979109117012951084) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 9372026965513663807564) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 972881982512627724) (lf 811083) (lf 811083)) (node (lf 3244369) (lf 999917876880801848) (lf 3244369) (lf 3244369))) (node (node (lf 12550758563) (lf 837765194242801710) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065159822) (lf 1022431474018287628) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175177937) (lf 1044957168870948878) (lf 16175177937) (lf 16175177937)) (lf 3416479))) (node (node (node (lf 1646737) (lf 131948911968263) (lf 1646737) (lf 1646737)) (node (lf 3691405331) (lf 1080989262411497524) (lf 3691405331) (lf 3691405331)) (node (lf 51133398212635) (lf 91266109374502) (lf 51133398212635) (lf 51133398212635)) (node (lf 208914994790492) (lf 999917874867535898) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 2214797335) (lf 1035953267681312868) (lf 2214797335) (lf 2214797335)) (node (lf 1450145) (lf 9150548933142830039098) (lf 1450145) (lf 1450145)) (node (lf 1892455) (lf 138003609157712) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 122058542710820) (lf 3211559) (lf 3211559))) (node (node (lf 30239724216359) (lf 8486466138791496826924) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 6493947546356924235790) (lf 2056363) (lf 2056363)) (node (lf 3539291) (lf 122060555386940) (lf 3539291) (lf 3539291))) (node (node (lf 97318390243469) (lf 8855401021365870575662) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1022431474152505358) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 7231844335302459260950) (lf 679987) (lf 679987)) (lf 94561490010117))) (node (node (node (lf 13624369291) (lf 1116994971229945914) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1116994970222805046) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 1022435874480783408) (lf 1810637) (lf 1810637)) (node (lf 9408965512754617893054) (lf 7969786161343779700768) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269901) (lf 7527055302971760164908) (lf 1269901) (lf 1269901)) (node (lf 125907840344261) (lf 9371972912422530613306) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 999877191997177868) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359031) (lf 8117504232420335550502) (lf 3359031) (lf 3359031))) (node (node (lf 3825541159) (lf 8855464070661142249516) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 1144050653250650202) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 7674566188674247294990) (lf 15906676941) (lf 15906676941)) (node (lf 3539303) (lf 8117504250012521594950) (lf 3539303) (lf 3539303))) (node (node (lf 91277957880799342247591950) (lf 8855473078959908634670) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1777875) (lf 1022435872735952918) (lf 1777875) (lf 1777875)) (node (lf 9224480056518695862450) (lf 855780696290361366) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987274648551468)))) (node (node (node (node (lf 1335431) (lf 112155286732805) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 1080966172666970164) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 792721501991600160) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 999907978994302998) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 1080981567373705302) (lf 1140973581) (lf 1140973581)) (node (lf 1414162721943142426) (lf 139646433181750) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101304993) (lf 118753900298300) (lf 15101304993) (lf 15101304993)) (node (lf 3514795) (lf 1044939577892864032) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 918828887084285996) (lf 1319057) (lf 1319057)) (node (lf 5973286983) (lf 8486511192379956658252) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 7674638245168773726220) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227973) (lf 122058139205688) (lf 3227973) (lf 3227973))) (node (node (lf 3154485291) (lf 837765192095285294) (lf 3154485291) (lf 3154485291)) (node (lf 16040845521) (lf 1022395190134030348) (lf 16040845521) (lf 16040845521)) (node (lf 1958063) (lf 936853185627815950) (lf 1958063) (lf 1958063)) (lf 3539315))) (node (node (node (lf 1630343) (lf 139646432870405) (lf 1630343) (lf 1630343)) (node (lf 11879686313) (lf 123151745499188) (lf 11879686313) (lf 11879686313)) (node (lf 12691792317210438467608) (lf 1022418281489170468) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130777) (lf 855775199000576026) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027071633) (lf 139647037456474) (lf 14027071633) (lf 14027071633)) (node (lf 17114325179) (lf 918836584605384762) (lf 17114325179) (lf 17114325179)) (node (lf 59930162274341) (lf 1022431477776384068) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244303) (lf 855785095276462116) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 9150422824656682041388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638077641) (lf 1035945568885227606) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 999917873928011788) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 107764890763324) (lf 3424599) (lf 3424599))) (node (node (lf 33538124898341) (lf 8855274920576303972398) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418185) (lf 1044959917515800588) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145137) (lf 855768601662275606) (lf 16175145137) (lf 16175145137)) (lf 3539325))) (node (node (node (lf 1006739467) (lf 139647037456438) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 1117019159478976564) (lf 31339638579237) (lf 31339638579237)) (node (lf 1558296054712582170) (lf 1022425978204897318) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 1711431637323710524) (lf 855774099891585056) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5972959257) (lf 1144039658738401380) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 1035930175722438714) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 138003609223256) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375405) (lf 999920074561912868) (lf 3375405) (lf 3375405))) (node (node (lf 88858040197222780681601030) (lf 1008900880974168108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1080987063388209242) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 7231817309306648477710) (lf 7584194661) (lf 7584194661)) (node (lf 3408225) (lf 122059079794758) (lf 3408225) (lf 3408225))) (node (node (lf 792728653582860428) (lf 1026916379263713326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 1044959917650018318) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 8117288050842128351254) (lf 2007251) (lf 2007251)) (lf 918828887084204039))) (node (node (node (lf 9887797105876965343236) (lf 963882479503720524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136297) (lf 1008918473160097846) (lf 66524279136297) (lf 66524279136297)) (node (lf 139653010940118) (lf 1044959919931719728) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089185) (lf 828750296393383968) (lf 2089185) (lf 2089185))) (node (node (lf 1810593) (lf 8412499018511429255212) (lf 1810593) (lf 1810593)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 693631312455745548) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 828759092486406192) (lf 3227961) (lf 3227961))) (node (node (lf 7046766629) (lf 9150620983040286703660) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 9371972933313251541088) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 738668408241160206) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 999920077514702928) (lf 3342697) (lf 3342697))) (node (node (lf 97318524510351) (lf 9372026949020989390894) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777861) (lf 1044959918186889238) (lf 1777861) (lf 1777861)) (node (lf 8121131061) (lf 7674674279463350894614) (lf 8121131061) (lf 8121131061)) (lf 95661001654277)))) (node (node (node (node (lf 106663500660870) (lf 6040223749) (lf 106663500660870) (lf 106663500660870)) (node (lf 62125695688745) (lf 112156226453556) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061571270) (lf 124805307662368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 8560280124589605617686) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 1144031961552699397) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 1144037459110920246) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 14898978876) (lf 15101206689) (lf 15101206689)) (node (lf 3227913) (lf 8117504229121800667168) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 1026915279751790636) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 8486529206778466173004) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052578913616040) (lf 7231952416195958210572) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 1044939579503476792) (lf 3211591) (lf 3211591))) (node (node (lf 3959775267) (lf 1008901980485500974) (lf 3959775267) (lf 3959775267)) (node (lf 14966939791) (lf 1022407284762116108) (lf 14966939791) (lf 14966939791)) (node (lf 13577312605488510992432) (lf 1044939576684904462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424633))) (node (node (node (lf 598033) (lf 117656804573238) (lf 598033) (lf 598033)) (node (lf 16174686353) (lf 136347495645236) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987383320) (lf 1022425978070679588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16712016089) (lf 8560117997202043240474) (lf 16712016089) (lf 16712016089))) (node (node (lf 3691192343) (lf 1035951068658057312) (lf 3691192343) (lf 3691192343)) (node (lf 12819308705) (lf 8855355991966666555450) (lf 12819308705) (lf 12819308705)) (node (lf 130307766132933) (lf 1022431477910601798) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178785) (lf 104464610983972) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 8265060173910305767468) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107537483) (lf 8412724221582542372950) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 6789077437138304417806) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 14899724348) (lf 3227993) (lf 3227993))) (node (node (lf 33538124849165) (lf 918829987535618094) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078755400) (lf 1022407284896333838) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 974965) (lf 8117261029244364079126) (lf 974965) (lf 974965)) (lf 3441023))) (node (node (node (lf 9597722763) (lf 102260621656069) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530148) (lf 1144050653250650164) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555817037) (lf 1044959919260631078) (lf 53332555817037) (lf 53332555817037)) (node (lf 25636626550) (lf 855775199403229216) (lf 25636626550) (lf 25636626550))) (node (node (lf 6107127827) (lf 1117024657037197317) (lf 6107127827) (lf 6107127827)) (node (lf 11953832472922519257092) (lf 8412724206189379584058) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394310) (lf 1044959922884509788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359023) (lf 8560118003799113007142) (lf 3359023) (lf 3359023))) (node (node (lf 783718705347707014) (lf 1116987273641672748) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140365) (lf 1080989262411497562) (lf 51132727140365) (lf 51132727140365)) (node (lf 893029) (lf 999883789201260558) (lf 893029) (lf 893029)) (node (lf 3391845) (lf 1044949475510779984) (lf 3391845) (lf 3391845))) (node (node (lf 1062944631225090188) (lf 8412724199592309817390) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609772716176) (lf 1022408384944848918) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023635) (lf 855774099220496406) (lf 2023635) (lf 2023635)) (lf 1008900880973791239))) (node (node (node (lf 13758472331) (lf 1026932871938015237) (lf 13758472331) (lf 13758472331)) (node (lf 11511025036863824265240) (lf 1144026463994478646) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555735073) (lf 1022431476971077688) (lf 53332555735073) (lf 53332555735073)) (node (lf 139654621692128) (lf 999900283083882528) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 2214813719) (lf 94561624293420) (lf 2214813719) (lf 2214813719)) (node (lf 12027736542807803314182) (lf 8265105227498765598796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 855771899526119436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 936845484885508144) (lf 3391803) (lf 3391803))) (node (node (lf 11342766245) (lf 9372062976718496792620) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 9150666047623862812768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735143) (lf 855775198195269646) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 1044957173837004888) (lf 3457387) (lf 3457387))) (node (node (lf 131403519221903) (lf 6040240180) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007237) (lf 84669039607834) (lf 2007237) (lf 2007237)) (node (lf 16712114405) (lf 8560117995003019984918) (lf 16712114405) (lf 16712114405)) (lf 1008901983103090734))))) (node (node (node (node (node (lf 90119) (lf 1144009971319816197) (lf 90119) (lf 90119)) (node (lf 131404458745999) (lf 139646432886836) (lf 131404458745999) (lf 131404458745999)) (node (lf 47834326425623) (lf 1022435873004388378) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 936853186164686870) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 1080976069815566412) (lf 1171471) (lf 1171471)) (node (lf 16644513960) (lf 1080981565829988406) (lf 16644513960) (lf 16644513960)) (node (lf 15101321437) (lf 15235268668) (lf 15101321437) (lf 15101321437)) (node (lf 3227907) (lf 1044923081459990560) (lf 3227907) (lf 3227907))) (node (node (lf 157232310468622) (lf 1008900880973856812) (lf 157232310468622) (lf 157232310468622)) (node (lf 15503777987) (lf 9371909871923351961676) (lf 15503777987) (lf 15503777987)) (node (lf 136904835915945) (lf 8560009903114404757516) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195197) (lf 990896383438061616) (lf 3195197) (lf 3195197))) (node (node (lf 12416524453) (lf 95663551840302) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 9150666049822886068324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974511) (lf 855785093800067086) (lf 1974511) (lf 1974511)) (lf 3441009))) (node (node (node (lf 122887) (lf 125351036878855) (lf 122887) (lf 122887)) (node (lf 11216124826914795094032) (lf 1117004865827602484) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 855771900465643546) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5436219409) (lf 125351037190151) (lf 5436219409) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 1080990361923141686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811043) (lf 124808529952848) (lf 811043) (lf 811043)) (node (lf 3195149) (lf 1044957170078908448) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 7527109346167288709164) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 9150621000632472748108) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 936825693676208140) (lf 909411) (lf 909411)) (node (lf 3457357) (lf 8117504242315940200504) (lf 3457357) (lf 3457357))) (node (node (lf 11611234443) (lf 1144009971319881774) (lf 11611234443) (lf 11611234443)) (node (lf 1071978771065159878) (lf 124803965485068) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175177961) (lf 999917874062229518) (lf 16175177961) (lf 16175177961)) (lf 3219847))) (node (node (node (lf 1384583) (lf 125353386082358) (lf 1384583) (lf 1384583)) (node (lf 3557187619) (lf 1117015860944044084) (lf 3557187619) (lf 3557187619)) (node (lf 16711885001) (lf 1044959919126413348) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 122058542628890) (lf 2056379) (lf 2056379))) (node (node (lf 1237126) (lf 1144037459110920199) (lf 1237126) (lf 1237126)) (node (lf 12416589985) (lf 8412679170193105797178) (lf 12416589985) (lf 12416589985)) (node (lf 9003074085041039229092) (lf 1022435876628267088) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227941) (lf 936853187104210980) (lf 3227941) (lf 3227941))) (node (node (lf 125355869642914) (lf 963864884297777196) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980235) (lf 8855473100950141190230) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 7674521152677973508110) (lf 1859787) (lf 1859787)) (node (lf 3440987) (lf 122059749982268) (lf 3440987) (lf 3440987))) (node (node (lf 97318390292645) (lf 963865983809404974) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027432137) (lf 124804099702798) (lf 14027432137) (lf 14027432137)) (node (lf 974931) (lf 6789122477532624715798) (lf 974931) (lf 974931)) (lf 117656804573189))) (node (node (node (lf 11476787339) (lf 1035930175722176519) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968695318) (lf 1026922976333217846) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15101305037) (lf 1022424879364341808) (lf 15101305037) (lf 15101305037)) (node (lf 17114718431) (lf 855780696961450016) (lf 17114718431) (lf 17114718431))) (node (node (lf 12483518602) (lf 1144050653854679160) (lf 12483518602) (lf 12483518602)) (node (lf 125907840311491) (lf 8486529196882861523002) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 639588116927201292) (lf 1908841) (lf 1908841)) (node (lf 3260721) (lf 122058542727206) (lf 3260721) (lf 3260721))) (node (node (lf 1384489) (lf 9150593961442522431532) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 1144040757645852762) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 855771899660337166) (lf 16175177957) (lf 16175177957)) (node (lf 3408231) (lf 127558248546408) (lf 3408231) (lf 3408231))) (node (node (lf 61026184060967) (lf 8855464071760653877294) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761491) (lf 1022424877619511318) (lf 1761491) (lf 1761491)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795)) (lf 1080958476085460999)))) (node (node (node (node (lf 548883) (lf 9060139060) (lf 548883) (lf 548883)) (node (lf 8781505959783715651726) (lf 1008908577555300404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419007622332438) (lf 1044959918455324698) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 1044939577221775382) (lf 8523800663) (lf 8523800663))) (node (node (lf 11745222795) (lf 117656804606038) (lf 11745222795) (lf 11745222795)) (node (lf 1414163272303001626) (lf 125351037190198) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101321377) (lf 124807857881148) (lf 15101321377) (lf 15101321377)) (node (lf 3416479) (lf 972881983854805024) (lf 3416479) (lf 3416479))) (node (node (lf 6509830169) (lf 1116987273641361452) (lf 6509830169) (lf 6509830169)) (node (lf 1646665) (lf 1117004865827717196) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 999889286625263628) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 104465953161272) (lf 3547567) (lf 3547567))) (node (node (lf 15637881001) (lf 1080959575597154350) (lf 15637881001) (lf 15637881001)) (node (lf 14966988999) (lf 9372026979807314968678) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 104463134588942) (lf 16040911023) (lf 16040911023)) (lf 3391859))) (node (node (node (lf 1171591) (lf 136347495333893) (lf 1171591) (lf 1171591)) (node (lf 11879702697) (lf 1080981565829988404) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882121) (lf 1044959918857977888) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164280) (lf 8117288053041151606810) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14026940559) (lf 136347495645189) (lf 14026940559) (lf 14026940559)) (node (lf 4094074925) (lf 1144046255204073526) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 16846143678) (lf 1859747) (lf 1859747)) (node (lf 3326221) (lf 7969786163542802956324) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 8412553061706957799468) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 9372062994310682837068) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 122058542514188) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 999920075904090168) (lf 3342673) (lf 3342673))) (node (node (lf 12550758539) (lf 8264979110216524578862) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065127054) (lf 1022435872064864268) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16175177905) (lf 6493947550754970746902) (lf 16175177905) (lf 16175177905)) (lf 3441021))) (node (node (node (lf 1646761) (lf 131950455947318) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 1117018059967332404) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 124805710315558) (lf 50033349713947) (lf 50033349713947)) (node (lf 208914994790460) (lf 999920073890824218) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 3825410071) (lf 1080989262411497479) (lf 3825410071) (lf 3825410071)) (node (lf 104465954111648) (lf 9371909862027747311674) (lf 104465954111648) (lf 104465954111648)) (node (lf 57731273252903) (lf 1044959922079203408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260711) (lf 999906880422182948) (lf 3260711) (lf 3260711))) (node (node (lf 56628003282983) (lf 8855401020266358947884) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140427) (lf 9372062999808240975958) (lf 51132727140427) (lf 51132727140427)) (node (lf 1663147) (lf 6789095451536813932558) (lf 1663147) (lf 1663147)) (node (lf 3277149) (lf 1044956066809086012) (lf 3277149) (lf 3277149))) (node (node (lf 130304007577765) (lf 9150548926545760272430) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206729) (lf 1022435872199081998) (lf 15101206729) (lf 15101206729)) (node (lf 13651122103079349665842) (lf 7305631311597431685142) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94561490010119))) (node (node (node (lf 7453250302387237781643) (lf 1144016568389681157) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813353) (lf 1144016568389681206) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101321431) (lf 1022438073504071728) (lf 15101321431) (lf 15101321431)) (node (lf 17114800353) (lf 8117360113933724549152) (lf 17114800353) (lf 17114800353))) (node (node (lf 1810587) (lf 7895990184446622285868) (lf 1810587) (lf 1810587)) (node (lf 15369576645) (lf 8855473085556978401338) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 675616913946230796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 999913477626265638) (lf 3408183) (lf 3408183))) (node (node (lf 7046766631) (lf 9150611975841031946284) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 8486529217773582450784) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 8117288046444081840142) (lf 15906676909) (lf 15906676909)) (node (lf 3211625) (lf 999920076843614278) (lf 3211625) (lf 3211625))) (node (node (lf 11142328842871013457934) (lf 9150620984139798331438) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1810643) (lf 1022438071759241238) (lf 1810643) (lf 1810643)) (node (lf 2007157) (lf 8117360108436166410262) (lf 2007157) (lf 2007157)) (lf 1144008871808172037)))) (node (node (node (node (lf 1335435) (lf 112155286732807) (lf 1335435) (lf 1335435)) (node (lf 26941189365801) (lf 1116994970222805044) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415303) (lf 1022413883174158368) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 999913476552523798) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731791) (lf 1117010363385823237) (lf 2214731791) (lf 2214731791)) (node (lf 105015911276715) (lf 1026943867054456886) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272273) (lf 124809065988156) (lf 15101272273) (lf 15101272273)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 963864884029079596) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 8855446073854818779212) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 8117360102938608271372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293509) (lf 936853188446388280) (lf 3293509) (lf 3293509))) (node (node (lf 3959791659) (lf 918829986595913774) (lf 3959791659) (lf 3959791659)) (node (lf 14966988943) (lf 1022399588180606988) (lf 14966988943) (lf 14966988943)) (node (lf 1974385) (lf 972881982646845454) (lf 1974385) (lf 1974385)) (lf 3252619))) (node (node (node (lf 139271) (lf 139646432870407) (lf 139271) (lf 139271)) (node (lf 11879686289) (lf 125351037190196) (lf 11879686289) (lf 11879686289)) (node (lf 12691900407449987498008) (lf 90166597746724) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16712130745) (lf 855780696558796826) (lf 16712130745) (lf 16712130745))) (node (node (lf 14027202705) (lf 1026943867054456839) (lf 14027202705) (lf 14027202705)) (node (lf 17114325167) (lf 8265060181606887161914) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 1022438074846249028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 7674674287159932289060) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 9371783753541599313964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638143177) (lf 1080981565830021206) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 999920072951300108) (lf 1941731) (lf 1941731)) (node (lf 3490135) (lf 114361960628284) (lf 3490135) (lf 3490135))) (node (node (lf 33538393350181) (lf 9150422825756193669166) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192781) (lf 1022399588314824718) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 7231817313704694988822) (lf 132506789224625) (lf 132506789224625)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 918836587625283642) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286629) (lf 1144040757645852724) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765561280206010400794) (lf 1022431475763118118) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2089087) (lf 999889287967440928) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 1080990363466727526) (lf 5973155865) (lf 5973155865)) (node (lf 14161600707) (lf 1080966172667232314) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1044959922616074328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 8560280132286187012132) (lf 3440941) (lf 3440941))) (node (node (lf 88859811084653856798556166) (lf 1026915279752085548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688525) (lf 1117015860944044122) (lf 51132458688525) (lf 51132458688525)) (node (lf 925805) (lf 7305604285601620901902) (lf 925805) (lf 925805)) (node (lf 3490145) (lf 972891881472720976) (lf 3490145) (lf 3490145))) (node (node (lf 1062946280693907620) (lf 1080959575597465646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 1022401787874983958) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 999887088273063958) (lf 2007219) (lf 2007219)) (lf 918828891043889196))) (node (node (node (lf 9887797121270128132100) (lf 112159246467148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136281) (lf 1026932871938015286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 101161714024504) (lf 1843297) (lf 1843297)) (node (lf 2040049) (lf 855785095008026656) (lf 2040049) (lf 2040049))) (node (node (lf 14832377997) (lf 8855220876281263800364) (lf 14832377997) (lf 14832377997)) (node (lf 56630687899719) (lf 9372026955618059157562) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 999883789067042828) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 999900284157624368) (lf 3277113) (lf 3277113))) (node (node (lf 3825606697) (lf 9371981911925203976236) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323533) (lf 8855473106447699329120) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 855774098683625486) (lf 7584211047) (lf 7584211047)) (node (lf 3359083) (lf 8560280156475442823248) (lf 3359083) (lf 3359083))) (node (node (lf 105015240155303) (lf 9372062977818008420398) (lf 105015240155303) (lf 105015240155303)) (node (lf 2007257) (lf 1022405086678351898) (lf 2007257) (lf 2007257)) (node (lf 958565) (lf 7969822184643240591382) (lf 958565) (lf 958565)) (lf 918829990555516974)))) (node (node (node (node (lf 106501) (lf 6040223751) (lf 106501) (lf 106501)) (node (lf 62125695688721) (lf 1008918473160097844) (lf 62125695688721) (lf 62125695688721)) (node (lf 8191327264458147414166) (lf 124807321747488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 1044957169407819798) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 1144031961552699399) (lf 3288473613) (lf 3288473613)) (node (lf 1126004372998078634) (lf 1035953265466703926) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8302034753247350751392) (lf 15235530812) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260681) (lf 999913477223612448) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 1035922479140749356) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 8855464088253328293964) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 7674674273965792755724) (lf 909421) (lf 909421)) (node (lf 3260743) (lf 7674728341350577111096) (lf 3260743) (lf 3260743))) (node (node (lf 3959775243) (lf 1026916379263418414) (lf 3959775243) (lf 3959775243)) (node (lf 16040845511) (lf 1022408384273760268) (lf 16040845511) (lf 16040845511)) (node (lf 13577312605488510795824) (lf 7674728318260832927758) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3449251))) (node (node (node (lf 598041) (lf 9060433974) (lf 598041) (lf 598041)) (node (lf 8855234388183685070992) (lf 139646433181748) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101272279) (lf 1022431475628900388) (lf 15101272279) (lf 15101272279)) (node (lf 16712016057) (lf 104463939895322) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838675991) (lf 1080987063388209159) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 9150503897146556252218) (lf 1564857) (lf 1564857)) (node (lf 130307766132901) (lf 1022435875957178438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211553) (lf 936838887815741476) (lf 3211553) (lf 3211553))) (node (node (lf 125905692598437) (lf 8412634126500250615852) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107521091) (lf 8486511197877514797142) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 675618013457858574) (lf 1958115) (lf 1958115)) (node (lf 3277145) (lf 127556100358204) (lf 3277145) (lf 3277145))) (node (node (lf 90673421238059478307651620) (lf 8265060175009817395246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632368042000) (lf 1022408384407977998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958563) (lf 999883789738131478) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 10403029131) (lf 102260621656071) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950764785700) (lf 918836583665713206) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6510321755) (lf 1022418282294476848) (lf 6510321755) (lf 6510321755)) (node (lf 25636626542) (lf 999890387479085088) (lf 25636626542) (lf 25636626542))) (node (node (lf 3959644171) (lf 1117024657037197319) (lf 3959644171) (lf 3959644171)) (node (lf 11953940559313576148996) (lf 8486511182484352008250) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 127558584352872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440943) (lf 104464745201702) (lf 3440943) (lf 3440943))) (node (node (lf 8486285992611741450374) (lf 1144008871808548908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 1117018059967332442) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 8559982882616152113166) (lf 7315693613) (lf 7315693613)) (node (lf 3424613) (lf 990910678028746840) (lf 3424613) (lf 3424613))) (node (node (lf 1062946280693858444) (lf 8486511175887282241582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1022413882503069718) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 999889287296352278) (lf 2023603) (lf 2023603)) (lf 1008900883591462956))) (node (node (node (lf 11611021453) (lf 1026932871938015239) (lf 11611021453) (lf 11611021453)) (node (lf 11511308765289750364184) (lf 117653784674358) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332287299617) (lf 1022435875017654328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 8560118000500578123808) (lf 3162371) (lf 3162371))) (node (node (lf 2214813711) (lf 837764092583641132) (lf 2214813711) (lf 2214813711)) (node (lf 98531217821732469624815622) (lf 8412679180088710447180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 7231844329804901122060) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 972874282441343024) (lf 3440955) (lf 3440955))) (node (node (lf 11879653543) (lf 95661135921198) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 9372026976508780085344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 855780695753490446) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 1044957174105440348) (lf 3539307) (lf 3539307))) (node (node (lf 96218744414351) (lf 123151745204276) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 124804905009178) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2040053) (lf 104463671459862) (lf 2040053) (lf 2040053)) (lf 1026916381612605486))))) (node (node (node (node (node (lf 286727) (lf 1144009971319816199) (lf 286727) (lf 286727)) (node (lf 7010555477762724118670) (lf 918836583665713204) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 1022438072027676698) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 972881983183716374) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 1117004865827602439) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 1117010363385823286) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 107758783856700) (lf 123710025179345) (lf 123710025179345)) (node (lf 3252619) (lf 882809991307231264) (lf 3252619) (lf 3252619))) (node (node (lf 157232310435854) (lf 1026915279751774252) (lf 157232310435854) (lf 157232310435854)) (node (lf 127008023044291) (lf 1008918473160212556) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 855774098549407756) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277117) (lf 122058542809136) (lf 3277117) (lf 3277117))) (node (node (lf 15637749925) (lf 1008901980485484590) (lf 15637749925) (lf 15637749925)) (node (lf 14027415751) (lf 9372026978707803340900) (lf 14027415751) (lf 14027415751)) (node (lf 16175194287) (lf 8117396132835138928654) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 188423) (lf 126450682724359) (lf 188423) (lf 188423)) (node (lf 11216124826914660876304) (lf 1144026463994478644) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777753) (lf 1022438072430329888) (lf 1777753) (lf 1777753)) (node (lf 66528305946681) (lf 7231844337501482516506) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956877) (lf 125353386082394) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504365) (lf 1117019159478976566) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 124809066823768) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 6789194542823244169252) (lf 3244301) (lf 3244301))) (node (node (lf 8338730055520019054755) (lf 7896044227642150830124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 9371981929517390020684) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 122055186415628) (lf 909387) (lf 909387)) (node (lf 3178833) (lf 999913478834225208) (lf 3178833) (lf 3178833))) (node (node (lf 11745452195) (lf 7527109347266800336942) (lf 11745452195) (lf 11745452195)) (node (lf 999913480043151502) (lf 1022424876948422668) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507057856721) (lf 999920073085517838) (lf 132507057856721) (lf 132507057856721)) (lf 3375485))) (node (node (node (lf 1646727) (lf 126452897726518) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 1144037459110920244) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570696) (lf 1022413883576811558) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852630109) (lf 999906879751094298) (lf 7852630109) (lf 7852630109))) (node (node (lf 14362534022) (lf 1144037459715145824) (lf 14362534022) (lf 14362534022)) (node (lf 1515697) (lf 8486466146488078221370) (lf 1515697) (lf 1515697)) (node (lf 9003056068993060733092) (lf 1022438075651555408) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309861) (lf 972881984123240484) (lf 3309861) (lf 3309861))) (node (node (lf 125355869667493) (lf 8265105209906579554348) (lf 125355869667493) (lf 125355869667493)) (node (lf 1663171) (lf 9150621006130030886998) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 8117243010447808053262) (lf 1859755) (lf 1859755)) (node (lf 3473755) (lf 1044949469739221052) (lf 3473755) (lf 3473755))) (node (node (lf 97318390292621) (lf 8265105211006091182126) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206733) (lf 1022424877082640398) (lf 15101206733) (lf 15101206733)) (node (lf 974899) (lf 720658407778156566) (lf 974899) (lf 974899)) (lf 9060433925))) (node (node (node (lf 13624270987) (lf 1035930177937129530) (lf 13624270987) (lf 13624270987)) (node (lf 11437512781245968597014) (lf 1035930175722176566) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843421) (lf 1022425978875985968) (lf 1843421) (lf 1843421)) (node (lf 17114718399) (lf 7231916398394055458848) (lf 17114718399) (lf 17114718399))) (node (node (lf 1319067) (lf 783720896652492844) (lf 1319067) (lf 1319067)) (node (lf 15369543875) (lf 8855464078357723643962) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 855762003921321996) (lf 62129454243941) (lf 62129454243941)) (node (lf 3309873) (lf 1044939578295517222) (lf 3309873) (lf 3309873))) (node (node (lf 2751782949) (lf 9371954890327439704108) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 1117024657037197402) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 7231844330904412749838) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 999913479639531588) (lf 3424615) (lf 3424615))) (node (node (lf 25841409253391) (lf 9150611976940543574062) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 1022425977131155478) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 999890386807996438) (lf 1859763) (lf 1859763)) (lf 1080958477629521964)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102258474123269) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 1026922976333217844) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 1022407286104293408) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 999906879482658838) (lf 8523800631) (lf 8523800631))) (node (node (lf 783705509597364358) (lf 1008923973335646294) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1414163272302936090) (lf 131948912263222) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101305049) (lf 114355853721660) (lf 15101305049) (lf 15101305049)) (node (lf 3449251) (lf 990896382364319776) (lf 3449251) (lf 3449251))) (node (node (lf 6509830161) (lf 1144008871808237612) (lf 6509830161) (lf 6509830161)) (node (lf 4899528773) (lf 1144026463994593356) (lf 4899528773) (lf 4899528773)) (node (lf 136904835899561) (lf 999890386136907788) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 936849882932019256) (lf 3178821) (lf 3178821))) (node (node (lf 8560118009301034123428) (lf 1116988373152989230) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040730823) (lf 9372063008604333998182) (lf 16040730823) (lf 16040730823)) (node (lf 2089199) (lf 122055320633358) (lf 2089199) (lf 2089199)) (lf 3424627))) (node (node (node (lf 1237127) (lf 136347495333895) (lf 1237127) (lf 1237127)) (node (lf 11879702673) (lf 1117010363385823284) (lf 11879702673) (lf 11879702673)) (node (lf 66526426882073) (lf 1022408385884373028) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466033208) (lf 999887088541499418) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11879456909) (lf 136347495645191) (lf 11879456909) (lf 11879456909)) (node (lf 1423171021246464044) (lf 1144050653250650166) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1876069) (lf 127558584090728) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 999895885305741348) (lf 3162383) (lf 3162383))) (node (node (lf 55528894308389) (lf 8486340038001930223660) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012101) (lf 1008923970718351446) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 999906878811570188) (lf 614443) (lf 614443)) (node (lf 3359063) (lf 8560280143281303289912) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 8412553062806469427246) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 1022438071088152588) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057660081) (lf 6789095455934860443670) (lf 132507057660081) (lf 132507057660081)) (lf 3473789))) (node (node (node (lf 109962438246534) (lf 136347495350279) (lf 109962438246534) (lf 109962438246534)) (node (lf 12483715234) (lf 1144039658134208564) (lf 12483715234) (lf 12483715234)) (node (lf 1558296054712647754) (lf 124807321796646) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 208914994659388) (lf 1044957169676255258) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 5972893719) (lf 1080989263955099748) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1008908577555562554) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1022438076188426328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 999913477492047908) (lf 3309863) (lf 3309863))) (node (node (lf 56628540153895) (lf 9150548925446248644652) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 1026943867054456922) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 693632411967373326) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 127558247841852) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577741) (lf 9371909855430677545006) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948553) (lf 1022438071222370318) (lf 16174948553) (lf 16174948553)) (node (lf 2023669) (lf 7674566193072293806102) (lf 2023669) (lf 2023669)) (lf 837764092583575557))) (node (node (node (lf 1155085) (lf 1144016568389681159) (lf 1155085) (lf 1155085)) (node (lf 31339772813337) (lf 963882476215304246) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603743) (lf 122057602654256) (lf 17114603743) (lf 17114603743)) (node (lf 2089209) (lf 999895885037305888) (lf 2089209) (lf 2089209))) (node (node (lf 14832328845) (lf 783720899202629676) (lf 14832328845) (lf 14832328845)) (node (lf 15369609413) (lf 9150620990736868098106) (lf 15369609413) (lf 15369609413)) (node (lf 62129454243913) (lf 855766401967898636) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 999920074696130598) (lf 3424567) (lf 3424567))) (node (node (lf 3288670245) (lf 9371972904725949218860) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 8855464099248444571744) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 999887087736193038) (lf 15906480301) (lf 15906480301)) (node (lf 3228009) (lf 8560280150977884684358) (lf 3228009) (lf 3228009))) (node (node (lf 11142328842871013425166) (lf 9371981913024715604014) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728709) (lf 124809469149206) (lf 1728709) (lf 1728709)) (node (lf 991349) (lf 999895884366217238) (lf 991349) (lf 991349)) (lf 1144008871808172039)))) (node (node (node (node (lf 1597579) (lf 112159246352436) (lf 1597579) (lf 1597579)) (node (lf 26941189365777) (lf 1144016568389681204) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441649815) (lf 1022418281220735008) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 999917874599100438) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473615) (lf 1117010363385823239) (lf 3288473615) (lf 3288473615)) (node (lf 105015911276699) (lf 1080987063388209206) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622460577) (lf 120952923586620) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178761) (lf 999906880153747488) (lf 3178761) (lf 3178761))) (node (node (lf 1843361) (lf 94564040228908) (lf 1843361) (lf 1843361)) (node (lf 5436416069) (lf 9150593979034708475980) (lf 5436416069) (lf 5436416069)) (node (lf 9150634525732254580904) (lf 999895883695128588) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 990896383974932536) (lf 3342661) (lf 3342661))) (node (node (lf 3959808043) (lf 963865983540707374) (lf 3959808043) (lf 3959808043)) (node (lf 16040730767) (lf 1022401787203895308) (lf 16040730767) (lf 16040730767)) (node (lf 62129454063665) (lf 990896381156360206) (lf 62129454063665) (lf 62129454063665)) (lf 3375481))) (node (node (node (lf 335879) (lf 139647037456436) (lf 335879) (lf 335879)) (node (lf 16174686381) (lf 126450683035700) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 124805576097828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114409) (lf 999895884634652698) (lf 16712114409) (lf 16712114409))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866543) (lf 8412634134196832010298) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 124809469526084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490079) (lf 8117396144929766834212) (lf 3490079) (lf 3490079))) (node (node (lf 88255274414891845003001860) (lf 7896125292435443646508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443769540) (lf 1117010363385856086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 6124994650483552600078) (lf 2056429) (lf 2056429)) (node (lf 3178841) (lf 118760007204924) (lf 3178841) (lf 3178841))) (node (node (lf 26941055082509) (lf 9371783754641110941742) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 1022401787338113038) (lf 62127843418129) (lf 62127843418129)) (node (lf 16174948529) (lf 7305604289999667413014) (lf 16174948529) (lf 16174948529)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 963872580610506757) (lf 5033271307) (lf 5033271307)) (node (lf 93091568025198314593337380) (lf 1117024657037197364) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1558295504352788506) (lf 1022435873809694758) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 210015244697710) (lf 8560027928508030550048) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 1116994970223067194) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 124809469722716) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 6789194543922755797030) (lf 3457325) (lf 3457325))) (node (node (lf 88859811120682653817520134) (lf 1035922479141044268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 1144037459110920282) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 7674539167076483022862) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 990906279982235728) (lf 3514795) (lf 3514795))) (node (node (lf 8707655931444491223180) (lf 1116988373153300526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 1022405086409916438) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 8560009908611962896406) (lf 2056439) (lf 2056439)) (lf 94564040146949))) (node (node (node (lf 9887797121270329483268) (lf 1008918473160097799) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 66524279119913) (lf 1080976068271767606) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555800657) (lf 124806918275128) (lf 53332555800657) (lf 53332555800657)) (node (lf 2040033) (lf 7674674284960909033504) (lf 2040033) (lf 2040033))) (node (node (lf 1810573) (lf 9150368781461153497132) (lf 1810573) (lf 1810573)) (node (lf 56630687883331) (lf 9372062984415078187066) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129454227497) (lf 6051252709085342334988) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309881) (lf 8560118009296671146032) (lf 3309881) (lf 3309881))) (node (node (lf 7046832169) (lf 9150666019036560490540) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629957) (lf 9150621011627589025888) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523751535) (lf 999889286759481358) (lf 8523751535) (lf 8523751535)) (node (lf 3391851) (lf 1044957173300133968) (lf 3391851) (lf 3391851))) (node (node (lf 97318524477583) (lf 102258474139700) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810629) (lf 1022407285701640218) (lf 1810629) (lf 1810629)) (node (lf 958517) (lf 8117396137233185439766) (lf 958517) (lf 958517)) (lf 963865986829303854)))) (node (node (node (node (lf 303109) (lf 9060433972) (lf 303109) (lf 303109)) (node (lf 62125695672361) (lf 1026932871938015284) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 1022424878290599968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 6493974574551758274586) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957261) (lf 1144031962157006934) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078618) (lf 1080989262411497526) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 827491) (lf 127550328954940) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 8560226086891635212320) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 1080958476085542956) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 9150611993433217990732) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 8117396131735627300876) (lf 893027) (lf 893027)) (node (lf 3293511) (lf 8117450199120411656248) (lf 3293511) (lf 3293511))) (node (node (lf 11745468587) (lf 1035923578652377134) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 1022413881831981068) (lf 14966907023) (lf 14966907023)) (node (lf 13577312605488242360368) (lf 999906878945787918) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3473785))) (node (node (node (lf 598057) (lf 123154362794038) (lf 598057) (lf 598057)) (node (lf 1466419) (lf 1026943867054456884) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 1022435873675477028) (lf 14564384969) (lf 14564384969)) (node (lf 16711884985) (lf 122056125939738) (lf 16711884985) (lf 16711884985))) (node (node (lf 3691175955) (lf 1080987064931844192) (lf 3691175955) (lf 3691175955)) (node (lf 12819243169) (lf 9371864826031473524794) (lf 12819243169) (lf 12819243169)) (node (lf 128108474179749) (lf 1022438074980466758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 122056797028388) (lf 3244321) (lf 3244321))) (node (node (lf 94569275629730) (lf 8855355984270085161004) (lf 94569275629730) (lf 94569275629730)) (node (lf 6107521035) (lf 8855446079352376918102) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 855766402102116366) (lf 2056431) (lf 2056431)) (node (lf 3293529) (lf 936856480001851452) (lf 3293529) (lf 3293529))) (node (node (lf 90673421184014633310388236) (lf 8855355985369596788782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12396716465226405969936) (lf 1022413881966198798) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 6051252714582900473878) (lf 958547) (lf 958547)) (lf 3506559))) (node (node (node (lf 11476770955) (lf 102263641817146) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 963872580610506806) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 96763667513392) (lf 6241869901) (lf 6241869901)) (node (lf 210015244697710) (lf 8560036935707285307424) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 6107127819) (lf 1117024658043895920) (lf 6107127819) (lf 6107127819)) (node (lf 11953940561512800755716) (lf 8855446063959214129210) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8781695141208057757862) (lf 5903597691702104670220) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457327) (lf 990883183661121574) (lf 3457327) (lf 3457327))) (node (node (lf 1035920284480454790) (lf 8412724198492798189612) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 1144039658134208602) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893005) (lf 6493974567954688507918) (lf 893005) (lf 893005)) (node (lf 3457381) (lf 122060287754328) (lf 3457381) (lf 3457381))) (node (node (lf 1433647) (lf 9150593962542034059310) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1022418280549646358) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 8560027923010472411158) (lf 2056419) (lf 2056419)) (lf 1026915279751708679))) (node (node (node (lf 13758505101) (lf 1035940073541779532) (lf 13758505101) (lf 13758505101)) (node (lf 11511308765289750265880) (lf 1008923970718318646) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1585320401323098192) (lf 1022438074040942648) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3187075) (lf 104464342548512) (lf 3187075) (lf 3187075))) (node (node (lf 2214780943) (lf 918828887084269612) (lf 2214780943) (lf 2214780943)) (node (lf 13490512067) (lf 8486466156383682871372) (lf 13490512067) (lf 13490512067)) (node (lf 108807751488355205353373736) (lf 7674566187574735667212) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 990888681219260464) (lf 3473723) (lf 3473723))) (node (node (lf 12416524455) (lf 837765192095268910) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 9372063005305799114848) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 7674638246268285353998) (lf 8523735087) (lf 8523735087)) (lf 3285391)) (node (node (lf 105015105904783) (lf 125351036895284) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 1022424877887946778) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 990874387568099350) (lf 2007269) (lf 2007269)) (lf 1035923580867362862))))))
set_option maxRecDepth 524288 in
private def p32594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41363ce87baa097192c0d990498c1615ec32c44d38942134a823c4a90b160c2431084e2a08b10f424e5043868240aa820c18102f6131281fc4a9095a057281ec5c90a611dd634a87750a613e1e25385d51f0e3f540c084c48e931a4c3a4501f8c8a0a8c14e80d708ae16fc2e49011121a407c81dc5610c99407e32485310326407a0f5c7ab0e8506c60f58ff3023605ec09f81b1040620c481b5039868a0d0c00d503786920d1c00d503585620a727dbcfb70e8540ce27384d0a063406c3dd502f8b8a195a80ac4ab095a006a801c56b206a2932392c7890e491d9e80a865683d707ac3b38a53095206c481781a30352243481890030c02183426d8309145d400e0a49002a063263c10c857702921394810502f895215dc32281b1029240c4817829d047e1774501860f0cb21ed43dd86950d1e1e04377859b04d21394819502f8aee084c322829d1406183c15080d70246177411f84a90362052441886590f761efc34786930dde1adc1348263205e09ac26d82cd0302042c0ad820d010a041281ac5f50c9940ce81784daa06315442ab854f06822892817c309018228ba816c59b20531ea43d5878283d740540f550239f061e02810c559202e166c36d87b70f0107ae3b38a53095215dc0d8814920121ef434886df03d629348119029144a4084815c56f1fc940a62a98a3b204a4022810d0211219409e060840ca04b0cec756502383d629342a9900906720d045128ead1475408680b901e83d740243b38a5303d60ce41a08a251476155c756c7b90d1a1d0c3da86950f4e117c32585bf089d07ae80487bb0d1e1ccc377814903d60bcc1848a2f1406030413485cb08191d9e2bb81490942182c80487bb0d1e1d9c2688ead09ce129c52650098aee1962756cead0c1612842bb814909a2134c27284e705e6293480481eb8362080c48685590aee19643da87bd0d2a1a443c086df03d6407e158898ea01314e48034ead8c16132c2bb81b1029220c480485e70bd23e1c0918ead02fa06a4106808d0036407c34787bb0cb1407e1a384a10ece134426984e705e6293417382d6a013182c3228149053a400e2bb8191034606a4486898f04323fda756c12302c51a260d4820c83d706c40a48203121a064c10c859d03d60ec421ac0850751080e253856d1fc906c6299900902f605f42a181b10ac2157c4868a250102075a0d9cffb0f6906c6299853d201206040bd901f0b1e296c80a817d02ca15cc2a181490cb21ed43dc87bb0d2a1a3434787a70eee1e34377864d0c9607544869007149a127c101823f0b9a280c1318269019a0a0437b86890e7e28ec224845d07be14c45228a2f086a06c40d9843d1d59080e299853d0a7e150c804818102f6407c2b9858f14b6405432c87b50d2a1e9c326817d03aa24341558a150f7a1a4436f8149053a080c4c790172005407e2f685f5098a293280ec6dd20371e743b35017832608640f45009a02e40227c5cf8b0a6140661d8859ca02f077c418858b02c140563078a029fef197c7fb81e8a02714c43a387890ef5404604081daa01f162c529500d848e0a2a805c197048e0a4a804c593131d401e2ff84c4a00b163c52d50038b0a295a800c44f06ca1d043db87229fff0b5c00d4ffd8e823fee3db87a69ff31e2436f4ff78dbe1e243de4ff58dea1a763bf869c9fe705ec08d81429fe31e9435e4fef9fde39840bc8e709fdf05d40bb8e7c9fdb046c0a04feb8062067c0d0815c9fd33fa474c83171d3d3fa618f831b1d293f9e191832506f53f9632281a30a9d3f8e2c583410a9d3f86018817f009d3f7e3d286e09fbb00cc194804e9fb712a4321861d0bd53f66199863d0b6214627ebc7a50d853f560bd80310236057a0fac1f5006205f40b04fd38f461c627e8c3d3009d3f3e7e68453051a1d042e086950f4e194a7e6c6f90e021a5434987a70e92114422985bf0a42194a7e5c283009d3f26307865e9f8f0ccc0274fc58f1e1e7437e4fc38f6e1be27e0c2470c1e0a4c7dfcfaf0cb13ef67c0847e9f771edc3a84fb78d1a1ee2799cf331a460d6479a4f978c8a3e5a7d4c49f0bf215747d44fb3894e130a552caa517193e6607082929f033e0c3a84f7f8182040a552caa515da3e0434a87a71efe3e627d0c52305153e667d98fa10c9d3e0637c87b50cb619742e38529052603845b04aa59f021e9c34a87b515493e067cc8fb71f013ee625382ef09913e067c08fb301ae3ee42dd85bf0cb61ee43468b610e8611427c0c6450546068c4b88fb31f013ee606b8fb30c961474290865d0f721a345b0874308a53ede14b829514a217dc7da89711f66192c2a8855f164602040ec82bf08d603e27dac5f70ac20ab43264f99954a29443dc85f70d1a1d0c7d98f9916c13ece22e8b609f63196c32e85bb0a3a19327d7c7b90df71eac37d4fad84860a2a7d5c49f1f5304c425c4fa78f4e3e9634a87b50cb53e8e322829c9f430aa45284f9f8e821d0c34a868d0f4e1ee47cec64b1f37147432b4f998c8a2a943da86950f4e192c290856108a625c406b8f9783460a827cac0e1032e11442e582929f27196c3dc868d0e860cec2b18f910b92113a7c8c57f03263e3e32c8f8d8a621ee47c5c7ab0eed3e262f7855f0c993e1e126815e9f0b03841474f838f6e1ed27c0c5610c963dfe2fb8a50954b2a94289c60f0cb51446288804d0a25) (ReplayFast.packedGroup 6 0x28ec2a890248eef1ed437c86590ecf171c14547238c1a195a34ac5950cf503260648a3a853b3f0c3d340c98192285414e868f0f4e1edc37c8695121a0aac0ca8f848d2b032450a829d0d1e1e9c3db87410ade289419d84228d1f154432586510bea0aac526856d12191a361ef844e8847038422940c99476032414ec45d0845032629d80c90cd214dc14e80d705410a7629d8a3b019211c451783df08de291429c86690aa214dc29a883108a23fd43a087ab0f6e1cc439187a70c9616ec2fa8a4d05420a74338856b0bd2093452b8a2514060cec1da80c106be103416c80e305e63ffa33fc7ab0ea5121e24387430d1a1ee422644878d1e035c3b386950a7219fc4c782b120be291422c81a90192191441880e3053a28ec2f4824d08be006c51282e30e32121c075837c8d87030413446958d86035c34a84590ecf28ec393d06720091a5636180d70cfe263c0d486451062038c51d90150d2a114c22b845d08be0f741ef8a45144a28bc21e90350e33175412686df87fa1b4e171801a8d8719fc4c781a90c8a20c415185e7049a280c2898a3b1d5a289481c86908d2b0ce4348c5930a9d1a3e33f9077131d19fe33f8a3a8d070f241d4467f8d0619fc06b86878afe419c32e46838afe032434185330a72417c22f8a45144a0f1c2b3856f14ae24340c982190cba1eec3de846d0d1e1a4451787330dbe18341ef81ed010a0ea4179902714051a0e33f905f148a117c51283c71062038c80a868301ae15fc322865d0f6a1ee434a868d0da61d643c087a70e861ddc3438a570d86020448681930ac21c6419c904e8e3340f422b46c388be289422c883107020e1419c903905b20bbc22b824d149a16fc2e4901f0ab61b0a343c45f144a116441885550d0e0e041c2833920720b641778457049a29342df85c9203e1b0e09484b88d0f1554322806f010224340c982190b3606fc2728129200e0d04526854f09ce403a341c4590cfe20c429d854d035606b422f8a2500360b8c07583828cff28ec82c845f144a117452284590afe0324417882d0ece045c3da87bb0f7a03e434a868f0d2201bc04086d30f021ccc36f890d0326158433c8a570432405c0f6859b037e167408c8167010e0c7c1de846d0e4e1ca43958a2f0cfe1a0c343860d07be1c64361869b026e010424f84e7017a3e44206833d05f542061a0837aa0eb0cbc02747678afe1d9a82cca3b0afe191432e87b50d2a1e043d390591d5a289483a890d034615bc04082a101f20afc0ec5075a0ea158432585ed0bea0d048408a4ca0b315fc32e8a3b1d5a4162840c56b05de130c1bd84e507620f242cc8a56a0ff1a74020507d8d7e1bce3ca86f2a0f7061c28c50798e7e1bde3a786f6a0e30f7c204506b887a41aa7c9c57720991dee3bd85308897161c10440c9819228ea082c68d0f5103268388a5b020a035c064844b1406144c2338ead144a020408b80f89d5b0cec2af8eac88970324486844b144a0cec2b1845f1d5a119c7c98f628897041406b9075019220c4234844b0a6614e408b907701f20f1c1d5807b00fe023a83ac6450a8e179c1514c6f8d2a1e9c326444b819211a4486810501ae112c33c8a5720ee263c10c8f0b05823d8a225c105089641c452d907501ae03242b0867914ae41dc4c78219032619743dc868d0eee14c465482c118dd41de32281a905620a8283ac6450ae615fc4c7834120e706a42a750718ce60322837c64503520adc2c8866b0bba0a92831c2ef06f5041606486730cf2296c52b85550aee413422c8104a09b419c8319004820b03243398a5b0cf2295c2bb87670192117c512810502164134836c3c7093941363dd868f0e661ee43468743020a042c064867314b619e452b845f209a28944188427087a12548368a2f00f601fc30683df080e115c1798339074a0e9c2c9808ea09b28942bb80c90a6614e41e383a5093a0bcc213843d145e18341ef84070cae4134399506d87e60e12082c0c90ce60412835c3e5083d419632281a9056e164414e85dd0cd506c62b781b0820b041452d4693834606c604081d8820b032433c8a570aee06c408b8e5d1d22197415882c10f7e263c737869303c61adc08250638e82195c34a85bb20b71e9c325502f8f6e1d02802c45308a2149c8174ff58e861ea48314f938566296c226c513140503262268645148a032482f8831105e20b415982b105820b0c15e8a5b0cf6263c50185130f6a1a543a88ff51f2624340d18569054607642f3824d00f2006c1a385851fc93e4e501860f10623e4c72680fb018a38627c9c46b14763e4c5124ff59cde3fd473d444d819229147cb890d0ac232a4722864505420a7c2a181a90bba263c3358a031476296c22e860f1f223d8c226905a8193035c522905f1476419c06485730cba4012064c0d7148a417c51d906720ca19144188a030a26296c335861f145e0324834c0c11c15419e3da87b90d2a1a343d3874320c51d5634987549feb05d42418481014a0c7406a80411fea0a02832c0d70566296c158898f0afe19743da87b90d2a1a343d387431476418e229906188a214842df864aa0bf117451d505d84d6084c166505b8352263c2bf84590cbe1ee43468743089e0cec82cc46b1449415e1f3801aa0ab03040a88de2a0a71914159866a884719cc522441d8846176c20e50518afe3f22827c5850a9d)) (q (ReplayFast.packedGroup 6 0x138628184e0a08304ec00d44e189b61384299858d208244cc0ad513b884e18aa89cc1b30c9944de08f813ea26b15c42a7513382361312898c243055244b2897c335088d44b6326912b853a0a323bcc7350ef144a62c4861d064e0cd426d51278b12187427184db0302146a892c3e507f9448e082864b0ab617fc54f51218302056a88fc7b10c954476091815aa2371c3416f511983d6113a88bc2db0e16010288ac5f10969444e3c983a8a22318ac887c7570f2d0bae2b582eb1f6544363c687b8a2171d243bc510980c6023a883c0c5084144160828798a207063428a51018be213a431650ff83460a8a87ec18d0a3143ee2a182a0a1f31ccc3a250118ad64042112c6990dce089287bcffd0ca543d60d48fa2a1e717fc7d950f188ca0bbc1f2843d0bfe0ff2831c3c7068215ac2329062a1df15ac83150ed878e0d041d250eb845e08b402750e988b60cec34650e788b64322872c46121c7157c32550178ad6405a870c5ef21af157c22f90d6a1bf3ff432550dd81fa120a86dc411088d43663aa847ea1ab0f7c22f90c98676113a860c183028d42be0c58514a14b08d4119804ea13303142125025818a107a810c33b08a5405e2ff901185de3eca7c3c6990dce089a3dbc55f08c2412a3d5c4290c551e960cb8292874f15041d347a385a20c2a3cec4e90c551e6e00e90988f2b065486a4793805a43221a4c01106911e4610c90208787028c1e1478b8aaa40923c4c4a121811e1e25090a48eff15a4857477d80623e1a3b7c579202d1d8e2b79010896b127c25a44cf8942133a09ac01f026904de00f81368267007c09942db80420b6a16ec02105b901d600e807480e300740384073803a01ca03bc01d00ed030e01380c2811300940444155805205520abc02902ad054e014815285bf008416f42fb80560bea17ec02b05f90be601582f889a31284268475b8f561d6a350c7b70d411d5e3db87628e5f1edc39746eb8f6e1baa366c77f0d991aa63bf86a88dcb1dfc372471d8efe1c72342c7950d091c4e3ca876e8e1b1e5438946f18e1a1bc236cc70d0db11ae638686b88e6b1d5c39a46b78eae1ada3bdc7890ef51dce3c487868ebb1e743cd46e98f3a1ba238bc79d0eb91c2e38587168ee31c2c3b9472d8e161cb2390c70b0e411d3e3a787708e131d3c38446e78e9e1b9a367c74f0d9d1b1e3a786c68d031e9434047118f4a1c42382c7a50e0919f63d1867c8d931e8c36445cd8f2617323bcc7910b991a863c585cc8a631df4298469f8ef214c2020c6a100811a6634f80408d2f1a64020468b8d2e0102007c68b001d1a16342800e8d031a0400750338aea1284819474381c20a342e5828f0a5e171c29486570f721eac3a18456896f127c25b44b9893e12e2283c4a90a0d1a4e2b78692a083129c8204fed82f63fb27ecc18d1fb1056e018815a82bb00c40ae415f8062057a0b1c03102c50c2e019830a8cd7190c335416180620582152c6450549049e256812685af12ac16b44e38952138a063c02f018d023e016808e818b00bc06244c5894e1312263c4a7098d138625484e089bf12a426f44dd8952137226dc4a909b50a7e322829e8543191415042a38c8a0a8a264c4a70991130e2b284c2a07f00c481f50d58556435286bc33b0c963ff434650d581c23f347c250d3923e43467da8a00a19f03ec24050cd9d5a197a33ec67d001d432e865815101822d12865c0c113954326047806500ce153a863c547035a06ac2f590c587d2006a861c5470a8a01b480a50c18af6134285fc02d0062082a85ec55d026206f2848c0330839197e2be860b0cbd0d2600b8349212142ee1a083aa9c4f011400981429acf359c6e581011c4d38b67168dd3020235b285ccf830eb11ea6250857d0c2642e233fc67f0f5142e60a884d0a03b40740f450b782a23b727fdc5f50ab6193236bc7890dad3eb60cb8fac98df0f7c22847778c9a3fec3bb46f998de1be285ac54d070542ce12785eaa163065c14550af846e077236ac75d0f3a1b52856cff90dfd3f167e285cc8db71edc36d50ab826230da854c16718b54266020909900ed141e2c084dc8987129c2fd85070985429e22d84228ebf1e243af50a58af6133a34dc7950d36010282cd0590081428e17983a8a1431d743ce87ac8f1b1eac3c685cc9fbf117c58c46a58d4a3f7c113509f855224aa84ec90f055224d284dc04100e242668458698a12f1afc088509588be117443c50938de61b8a7f8cff10d49424618583ae8ddf1e74377508f8bf21e3e3ce878f0b991cee3ca873a8d5f1e8c357508d8c1615ec21082f30cbe40c4267508b8f4a1a92844c0b3009d421e03e81d8914f229c0275085916e013a841c43b0d3b010434e873ca0b3416434d43c3863a034c23e843b0786417e39d90598f2a1caa362c7950d8940f6056804ea06b08ec11c804ea04f0654155828ea03f161c106500f851e1c0c22b5007834a068400d42d585aa0b441fe5003849a40e27ddc24701c23e6422887038e061c343a5474189063eec3a046c38c2a1b0a399c79d0e653ffe05a804e8f6b1c34381476984520822347c2290419121e3c487688193032452d8487142a28ec3da8a570ace15a4512890d0556065422f868f1feb1e9c3db86f91f091ed60648a5b0aee19740648a5b090e28542a887b50f6e1e9c7fa8a250ade400c155890c9feb) (ReplayFast.packedGroup 6 0x144c3ca87bd0f723ab406b80e1090e041423585fd08822aec83b8a23137e17dc7da864b127e156c7cb8b1d057a1904272850322f12e3633d8459109211ac59583e50bfa11042af833b171a2bd40708fcf055229625c6c33b0c36116452c82410bee43943d787ad0f4e121c377902f08a6113c06b85c520ee27cc87c864104d60af413182a1029205442a184dd171943e64f986450c3613943d490f9171946062b0893ea2f73ab428951798f522c8a8b9c2a91f9d45c61568652a2cb1284309878ea1f312a42c583090a0a17ac271824d02b51e56833865a881719bc3328661109211ac3ca8b5316ce2c2c30485ef21ca1eb437787330eba43e44ea916515aa091c2388b35018210a420586c30c560bcc2669178a2cb03b483b50f98c1245ec2e58471166a03042148408a1a7182406083df085243e48744a77835a0a823cac46b0cde19a4332845914ee1e5456f8b1516f603842af833b0bde212c32547958f2a17bc86587a71f8640bc8cb8abb21aa4592865d0e50c96465455d4795a19627c457982470f2a11c48c050cba2e645c253bc46b0cde29dc58a8b7b21c211c459f4a7788d619bc22c8a77219617bc86987a7205e11c48ce80d720ee26fc87089caa2c703ec13250d388b2439432589bf0aa215840d49077127e03bc8c450cb965227c483b8a5701ae17dc8b190d294ef11ac33786690cca198422c81df14ee17bc238919b0f5a1e9c377875d205e467406b829f047e432c1388a2321c228b2865c60904c6099431681492196467e27284dca33b114c228833b07be2c028cdc5ef0c1243943258b010a4203041ef84290d1a43e687c840894ef2ca453b91998bee295a53bd0d714ed465e12380e1052614bc21151958a42148c12380e105261c0c21151938bee193a869d0d308a146460ca82ab2019463e3ae862ea31b02042b7918b833e462611481d8a30f1a843d351858b921dea8c1c0c1085241c28c0cb29169225dc86a819f04521d1410486ef02921b0a8bfc33b0afa1dea8b8cabb22e22bca8bec5f7147145ee30485ef21ca1eb437787330eba11c459a80c108521b0c205862b02a20bcc8bcc4e509b62d828bbc2a9147145d62f790e4a2e703840cb900b1f761c041ef874908460cec2388b00a2e343848b2516f8482284a8b6c0c120e145ae2a681d8a2d3030430a9070a2cb11c45645161848e0a328a2cfcd0519441e0cb8fbaa1a70f7c53bc47116912806297845690973ff42294849951e458422f8a77109619cc55686771556180c32d87b9020a21242ea85ff153e28047fd82a91f6a29a448f869303460b047d14849909619cc5568a8f22c219dc55586030cb61ee437d81050f76045c22f8a770bde2124233884d22ca434c5428ca91d220f7c3c7823f22d217bc30183df0cb61eec654878f047e3cec8a2910714d14516426829f1f46038c0d591450036109c17183fca2d3031c70580ff01f63664722806320ae03948b3c1ab1f45434e16090d314d2441c3a150d38d26434a8b2c43d20d945864258677155617bc3398aad0c0621242338f9f0e4e045c7518a9781f626860628e189097212c54b8849151e11744d0867b0c4645847b151638e921ec48725161857a0b041618f2d1e163a8c7a580a102ea043413f86f50dca089c1568a009343268454750fb8c3e424a4d0ca9708ba212c42489a11ec5424e2c7866a9343117415e82c105860acc7968f0b1d463d2c53480a102ea043415582a904f6424c113484b952e212454789a121f6212a4d0ca97151e11648b08aad13422a1430683df229a28028b0ca97151e212487dc66f155617bc87d515f8c3e19aa87dc45908d629dc19d90e521ae1e9c542902f0c3e114c21180d714d20acc87d866aa2bb163c1d55155858219aa8a5c4952296369670b80ff1b49452e24d84951d41448e15a866aa20f0aa450050d183463e8a424ca8f21a221243398aad08da452a82cc56f01020e12424ca8f152e11748688849109717f433d4849a1a217b454791230f321d4c54b8849109619bc5558471150a181c8708429090211fc317862b021a043c18f8179077f41641df50d1951e4554868845f14ed43468838673091612142368341150a2ab48a3891f22ba1ee408290d0a2bb183432d515981ae41da8aaca8f220e19cc5568677155611b4542915387be180c2f79142a20f2a3c54b915508e611744d0ca97151e268453b867b0882186c1f28aad1d5a41245528309220d2686547834107ca2ab454b867b0882456406b80e114d211ac8a9907707fa2684177857f153e19742fa915b8f7204143255159955a1c9c833874920921ec45529011153e455e2ad85f50c95455654b8a8f08ba19bc55585ef08e22a141ef860721c210a453b834122a6192c3d687a70f621ccc8178755219f10248678450a2a711ac2a8855b0ac22a7c48f82ef01020e0a8a8c62106120f9421e841a89c31864270514f86120e928a6c45d0bee450a808c5032021452e54283df0c1a17b486b914314ee11641e383410bfe451c54f8a01123e156c15681311f6a1ebc3d3875f0dae3e0c25c865705b214a41be806f0385452615890f4a28f15bc0408380a28b1ee408287bb0eba17bc315862f09ca404454f849f0ab61e3c32682511401450e7cf844f0a42149c8a0c64b0366195a89fc38303421b4a89ec7530ea244ce0828f831f39))) (q (q (ReplayFast.packedGroup 6 0x3e1a95ac5d90bca10841c6841ea5674acc23e847b199d4ace663847919894ac62978454a55f129c25692ad830e050a3a7c74f0d31104625484ab08220c2a1b6c36d25570cac17852a984c22f5a953c0410e160b7a45ec32b01620dc41ed48b9894e12a402380450a2922d625384a9116a22e427388bca54b057c10452a39fe60822950c185028533066608cd108062fba94fc05d20294a762bb86030cb11a7634e8432a537048c12752998ada3eca94bc17f02bd4a5608d813ea52717dc2fa8988a2cf09348b3529189c6448426d528f8992061c7d9528d8ade076a91cc5f124714a2e6938ebf036e3c02944c5b705994a1e0549108a50b0f7c22b518fa31e1eea941c0c11c314a0622e864aa4ff18341ef927aa1ef435422f90f6a4fb44e432b527b88ba450a93ccffd08a949de303845d085249d632591050c5549ce12086150d4149c6267862b05e6109c20d526f86124262936c2f307620e92935c7570f4d49a63d787730b31428e851840ca4cf0c24310841aa12f1a6c84b52658ada0762931c3b124c313942cc525f89e618aa7f1c4a91fc5497616c84b4a4b71eec3ae862a9f7317fc7dc5259813a088c038908b0dc1495e32c85290515495631692538eba1e12928d1db0cb1493e0c38146a49b0904350524b8a061902924c5770aae0ed42cc5247832a0a2a922c2130b35130e17784c2a487046c0ad52238aee180c27992230cb149061e39080a47f0b8c16b522fa45e1ef291ec75b0f05479e8f387baa47713cc25b9235a46a18b291cc4f3096948de85c84b4a46b1d6c3cc51b38ebe46ca919c56b06f60e0c7d980b10a1e1434027523189ce12d2917c7730b35413606b904ca45b0ff4915c5db0c8148a62fb82a90c99489e1f98fb2a44b408c32b5223a0461662910caa516e91dae3b586f104d14476282911d09c5487e1ed80ad075d48767f1830aa437069c0ac858d04110e1628a91a30a350df61c2853906f9486612681ab05451c563638714a42f04ec90ac56d0989484e0028072a42305fc14243ad8a7615341c043a7874e0eb2907c02b004e384a906c5890cd5482e16d870b0d59482618d879aa40f02d41ed50bb8b1e42ea902c5330a820e02816c555205947fe18a869a86eb14e42a681d486d70dac1ba854ea3f3111c2fe86190bd547ce1a083809d1347cc744830f23f147de0c68284a3e747cc74591f71d1a0c5c8ff51e9814e47a2901c11f0285480625f851aa3ff0fcc74351fd882e031a8fcd1f91d0d47ee36386aa8d8b1b143538070a3f347dc1f98e8ca3ef0c4c744831d23e63a2a8fac2610232055a8f9c38d1d2147c60298088a3df19648f6cfaf051547ae0c18142a05b40b432551cda06e47323cac45d0f29003683f80410d6a1c84061800d05f147a602d808288d30d042349146a3cf1d743164f9b8be2180c316879f0f2e1d7c7c18f9b0969479685084b4a3c7025c04a8e688783028c04c8d5e87770eec01d83c0a3c30c7466643bf82ce0efa27fc6990e9e13fa8efd0c5083d4776305904920621e1a3d1c3230f45476e3ae87baa3b3046409941cb839605028ebc5f5209547563078fa6a3a719748e8cf810905473e179840ca39b162c2a74d65820235928e5c6e904b1471e83f91c6a393180c32d51c78e7a10da8e2c55f0ca1470e2e28527089d47061208264a37f1efc3d891bd8cba196c28e85bb0c9546ee0608264a373065c7c251b7a34a1c9a8dac6031f4d46963a587490f6a1efc8d24ff78afe3fda8d9c129096d46c62c586210612136a8d7c1310bf212da8d6c2410f1d469e2978292a34b197432d85290b8e0a4a7d6c2a91f5946762bf865ca32b18143c75183832e3e628c0c1970e961ed47cc5179833e07628b9c0e1052145c60988256a2c7157c8c0514d8ab615844b550698b220adc3354fcf87620ea2361c1510d852e3681b854e8b9b1bc42e6440b90922e342058fcf16d2119c8bc4fcf90920acc2c7866b0c3e2cd406390689f4f3e9c3254b8d90922e3430786550cb63ab4233846b0cf62c547e78b0114460f7c8a64ca987ca186c2209024971b32a45c6914f88ce19ea883c4a90c4217aa87dc58b229d2e366548a590bee19dc5be846b1656435c5c68b4a89c317ec27050d38a56113a865c5f70ac245c2805c4e50f5132a620584591092460c337867322c632a4891861f21a603842359173233a17bc3a487b1219532a622c910722de32a423591730bde432c3d687a70f1e3f0c1ef90fb2015458e339916f08b20af416182b5220e11ac8b985ef21961eb43d386ef1f8640bc8ca80e1142609c48b18e7aa32b114c297833b05262aea865d0cb0c9646262af8b14a2e72ca419d8af314ae03848ca9172a307212420582b30cde46948c4867308b2031c8d385ef0b1e19ac2ee8fa3053e068c06b9182a34b102c15990faa1a72b7c5798ac921a646928d5c05b0035448e2c89122a20f171430489f1220e2bca8c1d18308d646728c1c7450e921ccc3d891832353158432551a7a0d22d228c1c94d12c6460c4bb51a588d62aea8d1c61909c5102e233840aa3430b641b3519b848217dc8b2516f848e45ba805cac91396038480551898c2a18245a450f78abe43da8bec5f721f33e7c393440b8816212487c8b6922f3144c3dc810516a611ac585917d21c943e62058473109219ec7e78b8d16f93f3e30d84590c1e) (ReplayFast.packedGroup 6 0xa4a9e6c07901f14f2e29c854d03b54ee61a093b8a793052426e434f869e16729e3c3c723e5347e79283591a3d46b630491ac8a0f188428353c5815e020a9e1ce011b1f03fc6c753c19cf636266c48df88333066433e53bf848209629dec15127494eee276859aa7730f1c1d553b783520a8291dc55324754ed6299854106f54ece2bc859aa763140c9d7c61909b94eb69928040a757139409484c48e9f0c7c3a7430780660c1c00d47578eae1e029d4c5930411444e2a185470a9a444a9d3d28f0a323eca9d2c6050aea13b4268910f0c594e8e81c8380a7431324947813ea2331c8c1ef91190f7146ce27985f10aa648bc94e82130f7a46cc0ea539f8ebe1dcc25b81b50b354e762ad85f5096d3f462b7838290970cec22f884b22ad0f5e1eb8fd0a737154c279875f0ee648e41ab8598a733193414e900ca72f068c0ea539589e6479e8f3929ca03b054480e9382a45f15dc2a9929d09e648ba9c9c4e90f514dde3d3852926ed4e460cf85690a9d403e070865d0cb614a429385c5201d11a61e38468a71f19349c6c1b30a254e2e7da81b323394a362fc84f3270147ae2b7928d23d6076292ad2550b351d6e2a984e70eb64e0a8edd38123b64a729c4c2ad032608647da90bd270f1b643d953858aaa17dc301929d09e61ef43dd87b90ebe1d7408284b70c5a09543264fada4520a747d6538389ce1ea2923c243054e491a9c0c2710c1218b2140c0d5050148ce2fd9232a3f312a48fc51cd89524732000c02700014236250908c8e3317a438c515b8aaa456a9bcc55526f1030e02580c2a6ab062c9aa5301861e4c0203ac16700e944762ee911ca297122c8a550c78c8a431a800c33b20013efe3078fbea6bf0c849af53378c064cda388c09b0e211e462bc8790a6ff091c923537b8b124dea9bec5771f9110ee190843aa11300bc844534583124d1297ec31b25f94406302910087f7061c1fd5361830e4d829a6c32b269948060c39200a63f060498f50698c3e41a291cc55324714b9e29a92e6a3e3024c8f841cb8306072a8f1c09923c50f0605283c0a2c715548b150118bf640428a6c55522991e2630587888f0f182c3c351fb814e47ea921c17b2485483630e920c9f7f3efc806537b8c3a4a427c6c4a11f1a4122035c06b01c9362607f8d88a2b7456c7e45379a2723f229bbcfc305154dd67db8656a3df147429191eea6e70624027537185e2005c041536f830604fa991c3330b6a062c28d46b58bfe131a1fdc32f2645030e2e785db26060ff420a820e801b0fbc1fd85ea8007164c0474001801a000c00086b501854db601380cf0d354dae0b684b126d3046409a53678bf613129b2c53907554d8e2c983a8a6c312fc0a1535f82f24d7606a869aa6b715a42dc443b81aa18a421d400980421c3434d800905b54d660559108a6af150c2a683aea6ab16d49038fb90a353fc67f88110a24f449c28846e58a66150c0ea46c18dca1b027e3c18b1f8d4d4e03580690a9d4cbe2ff932ea6a302cc1ed534f80b202229a6c36f09820bc29a5c5850682159c2a7435f8abe0cec22f835ea693038c80a534781561e4a9a2c18503a5083e0258446840f083c2a18206a68715e40f65341894215d43ba533f9efe1ae499ec7c11f9148c62a99230a03f08c480f533b859616e299cc55524514cde2f7927ca66b065c7e053338146425a998d08b262d4cbe2b284c48e9f1d3c27e532da0f20c2a995c05326553ee62b58fb8a657024c03953298ad613120e4c1c90a9d4c9e193804ea64b1cb41de520b80aa4c620eec35924164c620e9c1d30a760772991c4bf0a2d4c8617e92dda5ba0b7298fc4d502bd4c762ff8142a63704fc94c8142a633027c1ac8072a62f015403953158c3e11c48495313831a013a988c6bd02214c3e0c38fdc8e23422c388930c892f0cc424b8446a61b0d7416d800b00e547fe01591fea617047c12753098022013a983c31107794c161ae807285a70b4c17853038c361864185530180560b3c88b52ff831a145a5a7cb1108be2d3a83cc58b09b9017e02f80610a9d0a0621d907905014a560bd9294a5fb0b3c26682faa5f70f9421252f987160e5c2a752f7866212541ed42f9861e0b3c17c82db25bb1c4438d51fb8b264b72834c47120d147661cc83a10a9d07ee0f981fb0a9d01d603a91fb23b148061979200a5eb104c06346f78d321bdc13d52f382ce046409b471d831a061426240038e3a41fc00182f89f8f02d47e352f180420c6483f475b896e1d6c3b252ef975611f45d64ca7994e11f465252ed80c64052975cc0508fa300a973c54725cd4ba604a8bcaa5cf076c96b81d8a5cb165c61152e386b2027c03b4b2589ce2c92969c4a70952292452684ed14954b469688cb9062e3332854d2d321523112970c5b30a214b7e05392dd80b6023a96dd07f0c521bd414052d980aa01c296bc4a7095a47aa961d2c314a54b56648847d19294b4e0b9816d185d4b4618f831b19654b3e04d80a317554b3629e854507494b2e666847d19a94b269648c7302d2316a964c17702da311a45ac029116a316a208c327082133466148cc908fa3342963c1e317a54b16663859718d9488e2a99222a587139c52b52c1949613a452852bf894e12b495052bd98fe18a46674b75a57a2db42798b74a57b13a42768b6ea57712c460f52b98056009c5f352b78142)) (q (ReplayFast.packedGroup 6 0x286a340ca1b282628e2296c45d1f4d118e0ce8a3487c7157c1b1c4611f4d067607087948337182400785ef22b60374230845d08b2499c1548a35143615b404082ef1f720e0c09d881f2071037694e87bb0eba488c23b925e801f505c94e87b9020a4ce406e800f292503760078a3301c218242f7948f001e4cd44c3918d1439003e00780e1001e091ca0b929d0f761ee437d82930a5a18242f7878f07be0f841f1948f0a46041491483630336067499a80dd0fe6463440940dd848e182494e87bb0dde0364a3886810e72037427284ed08c611a450f4463a02e28848d88a1886c7091ca0b929d0f721bec14981950a46003c08286090bde48a4a4788ff0f96091c94e87bb0a5a18243c783df07c20f8c0ca819b033a148c37780d928e21a0439c80dd09ca405c48340dda53a1eec3ae87bd0ee615dc30485990c56479c18e827508650366014802704d1003e08b9417253a1ee408284670bde4de42aa915b24521d3423191b301ae0a2407c8081143615b408b846701ae03e403c806f0bfe4a743de87730aee207c007834d0b3213947d984c505ce4102007c81d103617fc94e87bb0eba1ccc3de87730e4a15dc3048f8d0ef6172425184a506c60ec41d9922708da28a406c80dd0182003c20687218e420bea913c5ff27fe1274272922686c716649fe8362a367118ca0b874d0aaa4a743dc8105245217bc37d87bb0c12091c99a8293032214b43c783dd0ada207c4c2822903aa076409d813d00fa01e4027903700360bb417f82d688c7505c08b874d0aaa4a743dc8105245217bc8ad84670f7a15dc8d980d701f2020423151b3a82e1d342aa929d0f72041491486fb048e4cd4149819125e246342b791b313114bc62f7915b253a1ef42bb8463946a118c9cd88148e9b155494e87b9020a48a4a46890288c717bc8ad929d0f761d743de875f0aee18249179395244648e492f939b014a09d413992f10e9a118aa38d29d0f761d743de875f0c12091c24f85f1245e4e54911923924be1e3c052827504e60c641ef869ca82f499c15494171486505c93382a90bde182408b846729225254a478a23231a02044c6947101f152568bb9266a923505c93382a9291a242aa0bd267055217bc3049497291e19e4a4a9491282e2872a48d495292e19e430485ef291e52642359491137952660709335282626f2a4ac6792929469e8d38456a92f499c15486791465525693382a929275234482549181c24cd238ec71d0509523e2af845f1f4d52361559266a14f0cec853548b8a820e0a9c0c5f32701497e2f8925ea9130ed423f539f8be24e7aa43c32b07f94c7e98f820aa90b067c0ea415582320552807c42908fd1f06190869a8e871d0c3da87c1201d520e3da87c10e021d241ef86572903149c22b547f8a9a082a933c6090bde519a880c43d24cd055636786c702aa440409a547d86121092a33c24723de1934a339468a8f7067c10554798736153aa3bc6210b1a1372a3ac049050951ce0e281cd0a9d51c606b93358afe4cd29ffc62b0b32109c9ff546f80f60d141c0546d8a960832932c1a324c951ae082914ca88715d4a21478789da1e1a8e0c271238151a68f7927ca8cf1e9c2948fc32019519627681510f2114960cb8524837f064c10c81bea2834e049d5825a8a4b14941454f9d85564644292c29d0ca5147e7ce851f0a4a45029ecc4f327b14de62bb9378a793162430e93c8a73f13cc9cf468f8b221a3aa31c5550c95404e250857d2025518611b8692a30f127c8c39156a8bf0c0c16b545da3961eb2a08c6212821516e390800e9d6704c475950d38f5a1e9c3c7902f21a55166156927ca2b715dc8ad54579faa0822958d2b1052549be310926ea8ab05449f64fc58a5e14ac7e28f989f3b1e343c787b90f5a3e723a2c24701c21d12a29c4ed099d3ede7db8722a17b15dc39146d58daa42f2129c4b704a618b2a28cfc30eb1513e4b382ad148d51361188206a89715b47f954498a860762a23c5651f6551162b481d896db13cc5b6544389da4fa482e859aa88305f411e514da29a192aa1fc11f0bd550f60569108a877187c2f55439861218842c59290a86f39946f580ff1af950d62bf927ca8670a94a18c5dd0cd550be3d890e28a0314048d8542d8eba4fa2a15c15109a550a62c283c90b71509e2bf8658a84b3e0c94e4fe18aee155493e43d987b23f82a11c58720e54e462c39390a843190c2c89072a83f14042dc541d8ace0f248f9541b9b2e382407f8e8ea8330f241a0837ea82f08aca0ac19f0361504e1e48341228d50461839290a81f4f2c1c1540d856e43d2926c6092499502e2c484daa813187c20d540781521e4aa02c4e5236146562509194a807084c0ec54018c2240ca9ffc3b1093948ae2cb8f648ba7174c91551bb8c2a46ea9fec4e505b23eca9fdc61909b507be014802503dd4fe62ea85dd0c814fde2b59366a7eb04046d353f3806200cc27153bb8aea4eea9f8c33b06c94fbe0a8876ea7db15d4276860509a14fae1d89146a7d313b4302862ca7cf26a48d889b0a7cb00648595341a6821e029f1c55d09694f8604083ad03614f7e00c82e527410a3e22a852f051d4f762c983a4a7b734741ab8d1aa7b348e49ebd23d0b314f56295878ea7a73fe43b981e90b36467e0a4919ea7a3162430e84dca79f163c9dc47458e8a1d2c3c787b50a5a) (q (ReplayFast.packedGroup 6 0x2304071916729c6006aa72c2e50705538e3be94e327be2dc2a71c5ff16e1538689c8b7f0566117c3be896501da3ce41568a44a27329143be89650ac20ab42fb913929c12dc65b891670efa25945228145055a04c475d54e18a262a62802d02f1f064012a40cf83205e0f7ca408722a2870f7c3069142a8d30b9c9d0477d95321df45bf860f03462d5432d946916f6219c7568b16a8d329142fb946916e223043c5915b162e1164a4c477d953251a45b8856d0346230415990d11f2e53745bb877d0ed2277c0a880ed16aa51a45b888c11dc6117ca4c8b168ed316443b454dd8566459c2b681a30c8a4732a34cb55153253745bf860f28d22c5ca6fcead0cb55376a348b1703460acc15080d710962d52a34c56f03461d8c0948a450bf21914a30918d15322dec4ef875b1fc62dda8ebc55b23ad50160a494050f214dde8f7946926ee193226ec4e30a361372a6dc29d2161467e2bc85550c961ebc7fc82190ede467c81654d985664c528b9c0e122e6172c228540f8ade503aa6bc75f273953561ef80e108ad533ea678456a9571deca5554d38556409ca68c29d1ff5533e3a586b9021153363d38ffa8f57181c3d545818b024a42a65c57d099d49c63029270a99315341bd54c7a3622ce2a62cf8320a1530e2c283a4a98305c49ce507d892a126474e427b81a2044483e827aa97f46c426154bd83661972a33c2ab28cd52ee0c98f8a8ecf197432d85290ecd52e610e83b70b3952de4a7918d160552d62bb865ca967064ca58c21926854e660ca82ab273152be2739416a9571ebc8ab53758c1e519a935d02f1f863e5228dc329030e146a8f3c567284546fe2dc85390749447e2b385691279437e302855509da49d27d5c55527da49ac3254af18152023a577d37518dd2bb630191e695cb163c1d24ad3864e0c2a55cc1a70411130e2618ad290cf08dc0d84863846e5112261c4c31572218c4338af095bb03cc1fe48679d5a219a563c55f08b617142dd90df21cd2a5e22d8ead237e196c3a485c521cd218e431866f15dd218e2618ab910c62b7422d8a6721d2439c56383dd0c3e19c45769175076a1ec43aa847108fe109c8124a678e921ec48ba4a11a6a603924d8d0670e4e1e5432e87490b76147488f49a18bde180c497c5551f4d219e2898a668987218c56e845d08d6130c43382c31ec5219e4318add08d611742618ea310ce369c07f89a090cf218c56e846b098611747518865152e3932432c06301c9130e4318add08ba21943d3902f1f06130c2df85bb0bde113c57785270cde195c57844c388d6218c56e845d10ca1eb43ae87a7205e130c7c187af0ebe219c572892f15da159c3388af1233a16141e48341136208c428f492f88d6218c56e845d10ca1eb43ae87a7205e130c7c187af0ebe1654a558af108e619ec8ce83e5088217f44d883fd231a28447d5892ea957218c56e866f08e22bbc56394ab24ed219e2358867202e15ac1778fb9030e0d041bd83cb295b0f1402744c390c62b7422e85210aaa156c2278aed15ca0f742df85c509861d34577486588d6455c572901705de219432591a90aaa24bc57680810b620df2432c5f71421218e432886308ea19cc33b867915e22bbc57685550aee180c2f7929d0f7a1eec3b9875d15a63ab455c94ab0b3218ac316859b063a05d406a80a527593eae16c82ef1f562b921ebc5ff05de0df494783d6a6270ccc98954ab89ca13cc80b8ae4a95311ac3a654a788ba455aa52c32b243d528e027832706620e9aa50c3e50882107aa4fc473074952761a083c906f5526e3d6864ca93315bc0d1876301020bbc09d903907051a460d48690a85f1d24a175497a73a42848ab549586320c741af54938ee64982a48c33b0ef5508e3229422a7bf15ac9ef515188da45423f9c5650fe550662b39418a35f15748d752a1823e4a82a47cfdd009e00b41d35485845252128b2c33b08b60d9234fd1650d3d502e30e940a9f3b15847ce548d8cd2385aa44c755291151f60908162a8ef0c14948547189da13a4525468d83d61a32a0fc75308fd505e2ba8598a7ff3a3407f8d94a727455c9359392a7fb0ad498a53958c3e426299ac24721614bc608b906d88da41b2933c62128f94976190869ca44f4284325422b84564d6a8d9c14928ed469e272939ca3430b44178513b8df607ac8d351338bfe4a6285ac585075141062e490e69f8308647c6c3b50aae16725c6c5770b311a061c9854e898b139426281290dd2096a0cec56f05de066e1a08382801f18242f7800f08b2066ca46819d0d011fce2c0941e833b11ac007c6090bde52340cd819d001e1924340cfa70a4614742af8fc101c224e200bc01701c9192622e8461127106760cd800f033a499c154948d0bde1824481845d24f60d8c1ee874c833b182400785ef291a499c154819b120e0674481451f8b720dec272925c833b156c296419b8bde18240cd84590d0206721b1c79922661e5a0cec6090336499c154800f08d6067450d419b8bde003c30483e306c6499c15485ef0c12091c0cd85230a3a192432c851f0f760f743ae874d143603847e0474d8bfe405c17784e522760ff20cdc3630336499c15485ef001e1824296856d1472286c11b808105de42d40d8473980de4682340c55f1f4d118e2c28b8c86c7066c93382a90bde003c30484630ab614b41b1868108d6) (ReplayFast.packedGroup 6 0x548e1548a54aa1f543c25384a915462aa427484e7155e19d45565521aa1e14f416385472a320af410484a70952548c4f789e90cea13a4a905527898605444db550f857a543c6575525818a2fcaa91c4a7095227bc4f984e713d154865c78aaf02a227d2a8fc09b212d546ea8d8c20a3c34784190831f198947868f08cd4aa3b0c541898cd486db129c255836caa3730442668c2caa3312a42569296aa2f06e40dd8c30aa2b0d743cd5513a57630b2a7ec5470bce14d415180eb29f94e662a385e72731544650282a914d9543e31e91f6aa1b1b640e15451a35e5144923550b866a062c92b5111894e12b48885509987a2e6c1ac8c38aa0f2e9c1ad8cb2aa0b30540da8c1aa13b427415682ab142d540625384a9031a5402a81cba519120d646485501865e145a9a4c809269153fe5cc8c15036e303aa7ec1db29f71fc49a454f983b205025dbcbd5176e03fc5fa54f78f5a3ed2a7acc0f182e095460d54f3866a495aa62c5350a8e0754a628c72a9e3012c0249256a9df0ab407894ed986e31840db8ba4a9d331b4a70cc41036e2ebaa6ecc5d186606dc5d054cf82e205d461854c5990231146508255036a243aa5dc5d90ba216c4320549982ea0284113541f86e20bc220bc4a90956105c18553b18abe118432853a7855a42aa9ccd34905454aee95d8c0ea6cb03c407390c2a5ab4b5460d533f988a09546505327894e12a4993533d82e2425a7efd33d08ba3f7a99ecb5708c22c3a3bec5450a6a1df21c2c33507094c9e52784e714a9489e91384b4a5cb028413d52c784860aa412b52c5830240fa8b6c4a7095244ae02580490a2944460c18140a1bf4b1466d50a3985a4b9460a5099988212c465a44d18c0a17c4274911109a140f69638c5aa0630904131502b866240f27cac53326c92e462b6850326cd2e2ea2e8652970b157c2f784ed24d2438a5bdc3c7074d2d9e2f790de96ab163c1a083ae9693117458b941e965341242614b1783d6041487385bf22711a0e2c28033005a0d04341479d8c0a1e722c4c5890c3a4fca579c32706620e92555d0e915aa42f456c4a578ac252ea4f8c02f006610924bbd3b10ada140c921936683f707ec3c948df867a115a46ec033264d1dae0548721a8ea0b32172c10916cd0976098825c8213295c390897705ca2e44084852715e50426084845d11be2d543dc8ead020a2ca48ab8b850d7311aca4c42e58bee042422e876b05522bcc0d182b31f460a842f380d70d72114c3a487b10566068c1508fa301c6237c8b3801b0bd21754084845d0c96455c89c8551170a2ca4a6e82e5010240e416b837f064a4e9a3b5c10908ba1dac57981a305663e8c15085e701ae1ae49cc84528ed7042422e824301c24512390ca570212117415687210212117486587a71f8640bc156876b15e606548b9476b8ed627c415a810908ba432c3d3902f162e41da3b5c10908ba432c3d38fc3205e0ab439088dd1f2a2bcc159876a91bb3f0c817931505663e54579476b96920f7c22880d71556031c818472197222d540d9912a8d730ce419d8b290b1e40aa084c1091555149e1548742842f17742f4909882131dac30786f90cb61ee40848b49022e295c08286f916ce17dc21e846720da44e4594410996ce085c4f8810901ae038483b8af2821303045b383df0ed61c8408494cf0d72149c99e472196ce0f7c3b580850e42115c3a487bf16a9236e1a083c707511c8610b89f10b26030437c8b6707be1dac30783390a4e0cec7e48b290f760f1c39990a2842f03045b383df0ed6183c46e88db0afe196c3dd87b90f7e1ccc0f586b722da103418994c502a2052c10b933f08ae042404a80d3067a1c84020421796ce1dac30783df0182196c3dd8733081a0bcca6281511716162c0a484e30bba052c8b683130f7e1adc3dc81eb0f7a3fe42bf88dd11b6035c0708af321fe25dc0c98b7b010a041c0f680d3042e425a5bdc6f916ce038457980d7054615341d483c716f553163b5860f0cb61eec37780c104d2090452b476b8df219cc5c844d38ed6134a460c57d1181520e155819527e315fc3bb53999ffa44aa8ccc56128b144e622f90e2a25746643274a77811e442453b5031969203046d980e115e63e5c4bb8a57055a37f25bdd0d516512d562898aaa85270f7ca41913b05261ee42948656962f035c5b3845d08a20f7c98a8b488f134124818878895c30c941854a998b821932522c6e904b91be637c8b5493bf15849cc477d80f60e0a37cc6f9148a1df422f8b17231a2dec4ef477d8efa2b8452282a904860384895877d15c22914154919292cb1e9c32846f98efa2b84070877d15c22a6412389650ac20aac0ca82910f6a1ecc89c43698df20a421b0c3690a420d8292bc4a9094e145a5bfc55f08be4fc25bdc77d15c20aa42fb8a991f5a15545bd92570ce22dfa92bc77d26ea2b828f6d4c50f4d44e63be8ae1245229123bbc777227217048f651398cb216ec3bb50ad8aaa19325bbc60f24ad2dc622f865291834cd40a890ad03d11da60cf87688efb23043be896529c241dc90c89df153244e45bf82b316e22914a7482ad16ed53ae0c38140a9d3486414f82a10baa177429d8543035a4e8494882d100350a9612681ab0549539e0608deea9c353845aa54e3836e376a85bcd8d1cfe03fc6fe4b7796ee058c85b54e1a9c22c5c89c8b7f0566))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc18a443589524b0c96943158a8a129c29a84ab05e211ac18a4419895200b40188bc917a62f3c5de84cd2a1d0c56078838082bb15e42a993d880b31ab402c815d18420c541c68c28862b129c255832305e200cc18a929f08322fd218ac5450a6a0fdc1c0415d8d5a057418a8085086a2f9c0179364886b04040738c00862b2ffc04280e7057f00cc861415d8d5a021404440598d5a328c02c8cb0811303c40798c1e80b30164044854505e614f421a40898112057415f82c50576318a15fcc5d057e31e20aec3f32a3a16d425384ab06560bc41a5932b0d461abc8f881df21161a9c049801d004a12b40ae9089207e050c8548697196e03345f5415d810a01149b240898b6a129c255832b05e20d2c99586a30d5e47c40ef86a72116024c00e8025010a12a425681e3011240f40ae817f02ca320465b83f319a9022618a81770d2e2ffc073808917fe0fcc861803118ae033c5ed45b581ce2ffc5cb85b502022e522dac085011300bc861405985e60cbc02c8093012e2e845ff8c4f173d016625384ab065e0bc41a582f30b6a1a9c359932b17422ffc6278b9f173a022402c86b0973b077c0f192c517392e860428cb28b6b0bcc04285b500a601646598bff0d63039c5cb45b5810a0bcc2da84a709560cbc178834b004a0224358908b00e632cc5ff85b1094e0cbc2548515220605940c38ba11736007c65b83f3175932ce29e8545075116d60ef92c50b6a31540f18ca598d20afc65245b583be4b141978bff189e16d400e8b9d03c62e7a627c4a7095232ca2dac5b503be4b140128c47189e0aec6248175196e0fcc62b45b5804a078c65a85b518c632e415d8c5c997305ac65b83f318d532de189935c996b129c19784a9215e0b0c6314cb1894e12a42558c2306562ffc1788b9906960074029809300e61a9c35186af0112077c65892c51822078c60a8cb38b6a42ba658cc2d19620fcc6124cb1862a00949af8c17257e303c0b9936d018a2f5a651c2f3010a14f42a28fce9913333c2018bec98a30aac3294c1f8a8a129c29a84ab07020bc402393648833021429e854509521e8c1d58419194d2ffe25384ab0656507a5f2c5f50ab6489a5d3c02f253d1bd631d85108d5b328c37a848919461bd424a86ad0e5b151429e83aa8d5b1ab45f2802d25da2ffc07d8c89183d1ab665b8cb3005a328c6288cb50dea11d480a805100b62e9ca83809f00e61ab439693071962105e1938416996f328c24a86f499473144a624c89822e1bd2628c6f5090a32da37ac0c50dea53ea61cc5d90bca00bc01984208deb1bd40188c51008a011c6518cb708262f949d38cb5082232c4254950f0882133492b8cb88deb328c65b841317ca4e9c65a90150efa1bd460f80f126ca2e9c9738c89072a30e4a8395238c9224ea37acca3196e104c37a8be4aa431b3437c550f9152117445d4ca3996e11cc3348ca2a9fb2d4422f8b12a9f72f949d394c58bca17441fe53a781e61bd460f4bc78b6e481a5bac331088d1bd607d80ff17fe31945e346cd894e12a45ba427f819a09840a9827f0d9a1bd29a4c5b10a21444656782a91465319601692ec95c312a42558ae0987306ec0dc8c392222319299fc17d03ee40fa993c055013a01c2954c1f9221149661ad80768317062c2d9851482a705ac1308152a15708448a2820ca0534cfc6404fd5812a02845df4caf89d2139c1724ca79faa03ec07e8bb4955b00b4018821084f7166c81490ac83eb12a40fa8aa9094e2a8c13d86770cea2a6c55684e7194e42ac094949708ba2a4a653c1f504f619dc54d88530c7632bc16082cb1f8e30766538c1c84f7129c0fa84a9155e09ec9708cafa55e129c55185470a6a496213dc4a903ea2aa430284a7154613a42fa88532a1e32bc64082c1058642ac6508c73185a04a40ba80a1273a525c3af879f0c564e6423c8a6d055209ea92cc1d512464e9c5025145895212b40be815e97072e0c60b475b8eb6311a7eacbd702022ee263bc05524b13136070845d22891d6e1308bdc89d712a425684d18302057a0fac4d10eb64aa464294c51faa543c63b84a7095212b40138261019a31340af8163040207d40b28181178a318465080971066293c99384eb04493f56a878c77269212a4256826d29f631340b1820103ea3f545e28c61186e03145f1810117fa4a7c5d281b700a64962a7dd50f18ee0984a62c0c517c54d2601780312a514aa625392a91c4e20dc15682a929fa21c2954c4d10a7a151c29a84a9095a12ac9a492e7255208a4a7d81d4a553151c2f3899105524aa44db53498a8e179c84e914925534d2415150abaa1e32bc16094c497074aa4608475b895213444f7875b2a4212a44ba84a7170612b40a290ab14a9548625488d90a7a151c29a84ad095608a40ea81d929f73f548d5820a8eb712a42f391492a46130a268d521095212b40ef8163094e54ac2be8151189e0b041618c1129f62baca9385f502521d6c57a86750cf22bdc571939308f21342a7dcc4d188e151c2f382a32a5e03ac5ce81b929f554be2f38547054614d4a96c0eb03b154aea9084a911b24e64261552997c6098462655278a8e14d462681d5213954860ef84a70952548414384a9095a058c15c8c4eaa4305445c1855b1f5a2952a87d519057a313c15e8c85057a12a429e82c70a8e546410485e71f465484a8781512a4e) (ReplayFast.packedGroup 6 0x1084201810f167500e604a88b912e22f4c04a8bb500b212c445c80390122129c2549145177a4bf4266871f11961b3c9b991f51781294604a81f9071a2f42149c60f048e0a4a0fcc05b072a22e404881f892e30ccc62741f9811e07e465548b981423f540518c690deb0e5463845b582ca05dc0b985b48d5b129c25486ac8dcf129c25493488d5b16c437a46ab8142044202cc6ad07e60162335c4a7095a4b240e590a88b6b151c2538535095a53e4618443b81564aa21ecd3310d2d0f0ea8c897080b31ab41fb8058877f05dc0b78175188a4afc640431582f205cc63d92bf1879088e201843283170c741de905f0865016602c86ad094e12a42558315065e0bc41a592af04462ffc075807f1172062c92b85151fba00bc01680230062188c2ca875b06da0f0c6628c3f197a315c188801f077d0f0e1e18c0301f62fa2111c31509561ab425392af065e0bc402c85450a6a0e042da8c4f1662088c6358c6d1862034c23c84eb07b2106e0b38c4687b30cbc6278c6b095213ac0628c47256a2f7401487a30836319a111c0c50d5a0c5419784a709560bc495785350a8a0e041ec843b00b2313c59885b5069612a495a875b0f4619ac5f58c3f036e01dc35586e714a231f4a4c82230b2a03fc07d81df22da2f348848c0494a312a47ec43d9989e129c2548165299e05bc0b4851518660f64617466ba57219ac0db8c4117b230ec23c841a8cd74ae43cd80770626422c65f86bd08f2044221dc059062a1ab41978535094e12ac178854507022eb45d784790875106e189841a88771ab41978c4f173e4abc5cd816f00b2034c59885b508762e4c5ce8ba5036a044436082228877016406986ad065e313c5988391175200ac1899096862b031435683150656129c25582f117fe151c256843b0cd647ac0a2466b80b2025425486ad256a1e8c528875b25722ffc2da866b17662eb45d78b9517522e6c23c840302e61a72335c6ad17fe16d402c8095094e12ac19582f1069612a4256932b0d4e1a6c0b2815f215110ee25486ad062a4ad43d18bff00b2129c256866b18ca10ec351d2e7028919ae02c86ad17fe12a495a87a314a219ac25386a30876389c86146a380b2026c00e84a90d5a0cac95a87a32572129c25582f106962ffc256802d015a006c027805102ca1a8a335cb93172a31943354b318142026c5cf46a38eb61a8a528d51d197a0c84661475b81a6032c5f546a38d2e422c0398b950cd703ec5cb443b8b6a4ae45e98bcd179e2eec5c98bb517920c84069847902e6026c20dc4030d390c5602c86ad2566478445c86cd062a0db4528841b179a2eec3ad866a8837016435683150a7a151420d80d301962fac01786a28837294402c86ad11721b3418a836d0836478421d8b3102e605dc1638c3096631ab445c86cd1662009402c92b3212d2cc600f85b501d62fda528c059062a2f4c07f95248d471a8c0c5466b81a6007c3354971805600a46294945991232fa20dc6ad11721b3418a841a91730134022818a8d9b129c2568142883701641b686cd23c24acc356841b17a62f045dd8179003e425c3adc02b00462f24191818a8d9b034c358c0d118f9106e02c86ad0a7a15142538535095610ec20d80eb07020bc4351c323075119ae0b990968b6b007c00e8b9a887703f402c443582ca40fc854441b81fe03145ea436d81464ba218acc6500b2042c01684ab095a006c02d80f88317129c29a84ab05e251bc80a40598d5a10ec0c5805906da0b2420d832307220c5220dc3f301e24b9c29a85d10bb214f42a284a7095a19040a282cb0586106c814843506560e042dc8117094e12a4a7785b505ca25cc273896c8b6b4af432486cc886b0b0c08b80f10bb214f425384ab05e20c541ca843488370b2c08b85d907e6174432080f10a7a129c255841b06560e5417884358cd6507433d441b8bb21744320853d0a6a47842dc808919aa336c6408ca1198633346398bb301aa05d401580a5083306e41ad879a86db03cc21d408989524b4c21a8caf09e6294202cc18b0876016404486ac857f240c22e8904811303cc04480e701e2126c9b282bf0831062e21d86ad031602249b285b11171062e356843b0b6a10ec356832f0316129c35184e50bb217942a3853509520db45ff849b0b620e4428a8511072a06040c3863b0836075c0638c6519821ac4a6e84a7128a2cc459d8a8108ba53843ad49458a8e179c2fa93e30e2e1eb47fd8fb505560a8c50446b1928e25144a4845d17c910ee02c86ad08762ee2351c63d2a01062e25384a9031510ee25384ab08760cbc178802d0a8a14d425683f70d4646ac1c046a38956129c21d83f3184a0cbc178834b09522ffc2d883911fb2313c5cc85151842305c60a86a302ca00ac18980d5174110ee3588be7005a14f42a38535095212b41f98c250876428c2dc8bdb202a016ca7f81d712e24a5c25385350956546c19183f728de0bc221dcc23005a12b4255843b013e46ac5cc443b97ce4cfc608802907e630946168c23063e303c0b9801f180241fc39e82c7182e0fdc21d8477184d30061f98c2501aa0b1c60b4bdb982e30b42ec85d1084e18a43208bda97cf0fdc95f8c17185a1ac42ec84a7095a17441f98c65184a19043148bdb039603e25edc53d0a6a428c2dc82e4974302743cd46b1872a30a2351c4a7095a06bca7594fe8b6b)) (q (ReplayFast.packedGroup 6 0x386c7cd8311013205440a680cd00010376019802d06820ea42c58bc106f60b649b1868303ce037445f87fb1176197c3de875f0086011402383e521de2efc84292390df10376019802d06820ea42c5868303ce543c30583e521de2efc0218045008e117445588a701ba22c20f3c8c7116611740f3888b179a16144708593101215040168043005e01148a387f1047a08646c08ded01fe3c141618e6c97a311cc1d341e7979a16144708557118e0ed42c588d90b2620242b9802d006600c4459845b06763bac7b58da1099a079c9a08598979b231c0168033074e00bc02283a906720d0444584731166116c5e488e522ea1e9c817845310a60a1441b82711b0e04046fb4bc9806600bc30d8441178f0f942104bc18a6614e41d44bbf806600bc2208bbd8c3610825ddc0d301a218ba5dcc4771d392ed61e390ed074e47ec9024bad8356006a5d4c3a328f12e9e0dc932687b300741ec45af8b5e15c25d0c3170042028c0688696973b0074049868a972f012c0248518972b0cc45e34b9381364c5a5c1c75d0dde1824138938104c613949e4434980c60d22522c559032608640de42a7854e090c09885f9148a1eb22f1c5e3200641ca5a1c24104e20d4259dc0cb01a234ea598c5dd0bd227c4a2f801a88ab1c043da87490f661154290865095c3074c0ec811d0285294615e90d092e300841ac8317222d2306299854303b51d86a68828a8db335c40f18e5e8a4b17dc15485248a6317dca3143558aaa3eb21a9c19711810d462fc917083870ab42af849f0262070c7d4835121961ebc36b83530ef50d461a8835d2a1a14c20e1c2ad0abe1d643b087170eea1b643d681c306aa432a1a9c35303852336306927c9173065c9f8477785561dda441c2410b5106ce0d994628fbf17ec26347d39f863e0c3b347798f7a1dcc5c647418c1e519a38fc5770b351c6e19d845f2231095e138824104ad1bd615587428dab0ed493446c5855a4cda2d4c49f211d169e1ef877922d1135e0dc8eae89ab1d0487444c18aaa194225ec4230a5e45ca191c1011ba907f6235837c839b38946b28dc882ab059c0aa41c58bde49da099d1af054e1b5201bc555209500d6018802d0a9a15041084007805200949078de71a9200d409981cd19e20c8c01b85670ad63fb40fe8ddd1c3a04846f781b70fca1f7c00384b11c2a0dbc70741218156510201bc035241e00dc2b28121038a38540148de7064600d401b85651fda37740e68cf106b21f4c43e81b7096237bc2d48e1c838b00a46f38323006a00dc2b28fed1bba0734678920f064a16bc2d391a11bde387470781b709621f7a01bc0251a92483c01b81c51c3a001c26041c5838a0c8c0e68cf1026600d40128d490052379c0c084bb097a383c6ee83590fa606dc6f780ab047913060e28323039a33c401a87e511060d6470784c11bba06ec70041c58646073467880291bce483c7f681fd1bba387400388cd110612c40e291a11c1d0c8e0e68cf1006a00a46f3920f0ade15a42b681fd1c3a0c8c19281c51c2a001c4414323806a15b42b780251a92483c8d08e0f006e483c0148de7006a15a42b681fd1c3a15bc0e68cf1000e0d6444141fd83020ca426a8514839b00946a4813325bd071619283231c2a0d647074133804a35240148de70402382a090ce0f01170c8c8d040378722385201ac0251a9200d404580251a9200d40568e15014e33c40558def009200a46f3920f02b60584921812109ae13546ee81d71c3a16e40db80070fc900d60128d49241e2fc45f7803507421e4a003c0070b2e37ba01ac0251a9200a46f3920f17e22fbc0fe91d8800f16540128d490052379c9078bf117de02ac0be81f7047a001c8ec8feb0052379c0128d49015607dc5f78bf1241e001c26b8792800f16540148de7004a35240fb817d015608f400382c71bf1001e0e78cf1004a35240d78005006a00dc362920f000e2fc45f781af039a47640e28132839b06bc0e681339c02377412a8132858b0fac1fa85ea83f305d497240918072024407880eb17ea072c65340918072016416c85e50ba207e404e8091058a2b7460a42c58dea024495a8ae10072016416c84a7095225c438d9145058a2f5c6128c2d2a3630842018b43257e4aea38dc6f512e2024495a8ae10072451438d82cb0bb217443208c1709523094616951b0c522a9a38dd14505962e0a37ac6f503f102460fc80910deb027c01c8c23013a3292048c09103f2027404986f5177d0246048805905b2151429a85b725ee11ac1c146cf8e6e10ca1b6c05905b253120fcc1f9175602945cf803905962e620fcc039173207e45c9809705962e7a01cc039013602545c992cf03f30e545d8403980720db40e5c02d00b6405201cc059012a07e45288bc9059e22e44b88bd3095a129c0e58bbb096200ec0488039005e1b3c198804f05ba05f43878bbd1fa64bf2367c1f9095a22e425381cb012a2eec5288039005e2f244b88bd300760244367871b177a05f4027471b80b20b3c25892dd25f91b3e0fc84ad1172129c0e580951776294401c8ba7179201644b88bd30962151c2f384a9079a0f3c3679519177a2f1415192fd099a1c6c2618fd725e60a9c9b546cf812a07e45e688b912e22f4c2ec85d10c82548423c80f7179d00e604a8bc900b222e44b88bd3096217642f284a7176a00e419883cd179a) (ReplayFast.packedGroup 6 0xa4a7dfc0b326253ef60cf8fab894e15b42a745e38bce178a3bbc1950eed2dde7e18f83048e2dda7d0c7a71f8646427cdc2a71f693e2e07181ad05420b0c07c4f758ac2520a7b7c19505563efa7b5c3b5067616743c181eb20823e2a7adc02d20553d4609285ea9e0b0cac9034ef1823a04fa775c5d50bd20ff270fc53f0a920ea26d6c84904e20b92191c0fd0645352e6a58e1f01fe36b2757c0c11b59397e00a824e82bf048c0af4e1b923203044a34d59817238b407d80ff1ab137b674a835d19fd36f61218247140936a67ad8ec509623d426c3c77324912a0e307860b0c1a2a0a6adc2431ab5360633784729ae70d042c583a89acb139c5894d5b8482298a684cfaf296906060188181009d33967de94b497d3047c0a2496b97d225aa670d28b09af135c0da81bb1a2d135e26b8d0c97d706ec556c4b10a0d25be025804d047925b630d94a092d73af40db8d2492bf2fac6b981b719c9255629d853315592526010801f003a342249ec149125b183c131491b9d2612c474349079b7a03fc6ad44ff89620c6c27f48f394ba090450347e194da090450b46478a4216fc323844e8a0f25544b5892d0fc233844b782b111e6246c2bf8fc9120e141c756893c8a0f1f844b5892d123633844b782b111e615fc7e487bb0e662524283895f08ca0f1c161849c9293141c4af8427087a45a44a449078a0e257c2368ce112de25ac49687e1056223cc2bf891b1f921eec377860f0a0e257c4a480c1120e090433b826504e225b2283c50712a9342e1da91d0936317dc154937492d733844b789070bee0aa49ba891a92d303844d847e192aa1f84283cce112de246c307850708ba25b433a896b20121ee40828d0b22991f86670896f1236183c3f0895f0cee119c33c896d12d6003c2f7892d12aa25a449e8d8112920f7c85e87bb0f72241c3ae87fd03d609c4317852b08ae109c6b24d8192be19dc4b6846712aa25a4667893c9ae310f48364d6581ae0a7c15081ad0e31141e48d8ce112de117430785ef24f63e7c39380d719c225bc007892d20ee23cc283905092d317bc670896f08be44e48a987a712923e0c8a8904912d13386670867312bd3386338866f12da17bc6b2892d19c245343d3902f1f86246c8cb89549acb2554159866f12da17bc338845d229a1eb43d387b10e6640bc3aa931512920f7c3038429219d342e2fb890699c311744aa4cd582ea425a33fc4830cfe1942283c90707be25242e587b9020a1eec3ae86ef0c0617bc66a845d229a45f406b9077123623cc138938109ca098c0a481510a0e25a266ac3df129217bc3dc8105227224f4235895f199f10f49784cc182ee1a7265ec5eb07fa0b6402c44cf89ce46ba200c60720361d748ca84cf080218aa65cc305075132de2be942a996b09c4304862e8eeb15e43ba4cb18e42020a655c33b08b6114a652c557076a505a651c9030556282a0d9c1b3217932269f988d698fb110421e86f88447033c1898222869f155c3b9834f0ef5118e15192190bce118a084c2a9021131e69cd87bc98e34c540634c6b98ae196c32e87492385319e0bc94c098c715b49b34c578f7e1ec422e91bc98a7172c1464c5181aa1bda627c33b2272117c93c405f80be020a623c33307b531163d183a8984308649d94c1f81024f2c8a341bf8ab206fa1b0c01d00420d82602c45f23890d9e2af836697ff007c010855b17fd3006a3f936286cf0074010833b08be0d9a1b0c3b506c12ffe2fa84b8837f007400f81be95df15fc5774bf783723e1a5f5c1b9036a33825f4c1b9036a342a3ffd3810ffe1e5a5f3c643287517e624f85f904821e325f2d4bd21592f761988ffe8317100c0c5476b81561daa2aec55d273d1496121852497b700ac65b427f82d609fa577c60d15dd2f662fa918692e3152c4b846918c8a1a42099c19502652f562fb92c6979b15846284bbf8bde3eaa090c1f70241237e1f088de87d30fa4a2f4769856a1da25c9c565223d0c4615a8310800f009c003451f8ace147a4b8c53b2225233e2f991da914f15d480e484581364c323ffc5f324991ff62f991ac8f1717c491d468f86664d5232fc02126010c460cf868e800b0d6400486a700e60014005897083cf0d645c94109820a1bec1218fa1245103768f690e2800300b401983a708e6037400081e7021221d41f28bbf11621184301855f0bde3e9a084c0dd03ce117418887490f7e4124289919d0212164c2c587fe82130424423431183ce000406e83110e4e191401680331782010c01780d70cbe38b483b911305860a8232fc02d005e03ec28bc0fd1a8d0c461f28bbf08ba0c4419d851710d6180ca6f451781c24694211431190aa03848db40dd8002079c0168033114221e406e88bf0b0a0ea408488bb062243343fd43118a9a08c485f40dd914215dc06e8593021222ec305878b0cad042631093f281bb228400880130ff6037445d858b282103763c5865e80030d0487780dd006600b41d4858b0ae62f041bd82d926c61a0c0f383e5177e0ffc000810910061ff40a6d29d217248e2084c3e5177e011c0228517233a1ef43af8109119648e446b4109a33a1ef43b984870ebe0f945df802d0c16053408488d0829b154c27390330b36078c6d44109a47251544224001808e011428b8033006200b401788ab10024884467810909d23dbc6d48f751de2))) (q (q (ReplayFast.packedGroup 6 0x14442b88ba1185233246d1802d00c64d6434880e4985316549068511185216846c793591b55363e3218591224641942ec8a10985311ec7b148c1985223049e58235046608a446e9109075d30a61f9837d0b2a15c432185951852163c849931526a61774792940d01c9360e1f8806101f133e67f78cdf19f239826b2ce4f01f63872333cfe91ce23a646828dd71d3e001221ac5971c9102265f380610cde16541f583f101f202242889267225d02261f583f5011212a49e88fdb024639a2044c3f31292190c2ca82b30cc60fac1fa83f10582074c15a866716ea4bec1c88dc101ca17ac00a8059012210d40b18d371aca4f040688d831b1e02240fb82550d2e2e6c3888c409b1f40fc5e94d839b1e2f8a6b2d51329fe141a630c05903a62e7c6308c7317d630c2333c2b30cce0394035806307552f9e339866f17ce0fcc2ff86b5099244bc299915e97cf19cc030866f07e61ad419a82b3088e17fc25383e517ce397c1f88d5d81ca03e25cbc185050904ce19390da80c304cc03086730cde2e062388b6d888e13be0268284826703ac09941f789ea13e42778b8083e736fc0b881791da904de96f81cc8267018433482cd00c219a4339866f211e01841f9866f01ee0fd41f58b6d25be190c33081cb0bd600b405782130cd219cc2138595045241dc0f9822d03ee43ac8f488dd1c4a44dc6b293d105d647a41a58ba90aa204cc09b82df123736a41dc42df9e2a38141308ee0826f04dc1dc891b05bd0ee65468a9d172e2a8209bc3b9026e246e23d8d5c826f246c09b80bb1d263a1c5ce8e5282671be42d08d83026618149dd925324bd04ce4b08a410266130a6c1c507147e2a5456d8fa11f69357672180fb1c112e5e22e8b6696db018433481cc80c303ac339866f00c20af44f8c285009a360a030c67307e619bc321859501ee0fd41f58061059a3bdc333866305663cbc5b680b125ee2dd403d89f1202a006c7a8836a96db42ec3218d6f1c924f041918b6d1aa603440ba85971aba0cd48978b9700fa060469b8dd308f639325cbc5950756499c29c8545172e017a030c6730cde0b04030908f217600b48fd92df21d60d04579508fa62a2dd2836c53b2991246e2ca8511123613c473e4061815e19cc5ca8061046608a446e92df074d37ce06580d11be53b460b88ed09e5f12ac9f24061a3d24f14030915c9e4b25bc2234d5da07e3572724ce4901f638526dad29522663fca69bc0271a6d354e6a980ff1b693c86091801a9e1f028c18f90969ba700840518dd29acb009c6b243c181420f0275cc55509e6422275bc09707813a6e07d8e449cd3190c1598663216535b698585ea812f029404b4d13863612c4847906c8013002475b800a800b3fbc2ca8005019a371c73b92f7015a4f043348e74800b009c2ca8005001639a497b80ad1a260fc46b64e6987e23a6a005c0210d361a9c1ae93050016445a689c053003a1a6c35786a7043201c267cccf91cce370c7f48d131cd13ade35392129d6b2fa40a28de5895a17aa6e9c317212d372e0da85069b8f39842cb8e7c9a3b37cc7878f291e3a3ad468e8f25004e032c0dd831b02e6026ca8a4dc19cbe03925cec01f09620c6c95346af8d5e2e72168c08b05a248726b2c02b0052379269bc029004a34da68dc3b106fa3c8468d8f1f06b611ec6b28b109b7f3adc0b98f2e825f11ec1ab8a1d162213dc0978eb8826f0ec47f48dd31bae371c09b491b82e205e472b4715a5ae060ca1f931a85bf246c72941379b7e37046e5811909620d5c09b871505bd377e6fd80ff1b1535e60b881791bbe03fc6bc4dc79b7e371412a8dc69d5f1be41da9315161a2af453c8b0301c23aba77bcef725bd428e71a81011bd5423e88d86a6a0e7069c0cf813ea06705e48194e25866a18ec839867a9b074c5422345a18b421be26bfc01501c92e8607f8ba11be1352e98480e49a27033400244f189f613dc2788b808d5f1abc8f841538232054a0e6c1cd1c49337e66f809b0146344a66fccf9013e39a22cfc59f1abe024c67c4095812a352c04f809919bd352e67f80931ad5025604d80a3012a33a2671c0ff1b052db61918d4a8783478c1e08d7e8b4313b45b6459f813602546714115822a013a28ec5a10a3a167a13dc5550bde09ea0cdc19b07b542267fd85f523c91bde13086f6a10b0ed41af4097812e35aa839c5190b12013a6dcc0ff1b713a7e05080a51d3d41b60db8076a0bf00946a1504b836e2ab2820c097013a337a81fc0ff1c3940f607f8cf09c1b03fc706503386424b6a77bc2cd056a19ea76cc567293933662fd8fb299973b64665847d08f6334c1f88cd8981703ec6054ed99db230aa76dc021222d3b661618cac9daf190c239437f8a6a15141bf4e039c063b5c0bb81691db53b5e7018ed702da3bda701c16b02f205d476c4ba1804a33bc7018e0d1c0a014c0bc931921162e82815c36b0105056e0be815aa03b3bd479385971e61400e21491689fff36b45114fed8c4210827f5c27102a224b2717c27504ca033c317469185621a44711d167206d358e6b18e230202371a712cdb31c4a03fc6a841cd839a03f407d8d3e864735bc19180fb1a9135be71783231add3f7618b80048eeb065c3ba4f8586560f6a54cc2d700350a2e15581950ac22a641454a0181c240bc7e18a011f093f5627692709f9f17e43dc429381c2) (ReplayFast.packedGroup 6 0x36fe6e38e769b7703440658df69b73369c75180ff1c3133de0da81b919ed0496985824f024a07526dac297057136ae6b98c448c7318e433d4c63827a318a6d4c45f159d368e0199079060a3c826c9c0b325ed35e6912859c9ad3154c2ac850699f335e410c8d92988b0d049028c4506f933ce67c8ea2964b2c9458f44c982761322676ccf301f633b2041c0831d4935966b28ea499c7338c737459f9ad2167a6d0c2350466352a671cce31bdd2b965728e6e9b3b0cc41be4d938a0e139c4b04cfd86b60d5c67e4d8f9de2153a169c08b05a60ea2508c56d1421362e4e8845f1379360e4ab845d12c135e64ee84e713b535b688483a89ad70d049b14ca796ea0fcc1be42bf994e0aa415f4ca7925611744944bb7994e2eda6b4c0a12081355e2b781d89a8b14cca4543c187823ada5c0cb811a8a03f46dc4d459aae03ec6a24d6790f2117c4504d5f808e111a0fdc39b03f5354e070912c9a83359c6a980fd01f635026acc33107b5351e0c391369a7335a46e681011c51347668e80fd01f634e268ecd5f0202370a5c0cdcf1ad6040471545179702356428b8e2c99f3393407d8e1899d300645694cdf8aea130a614c34121dd020e81f8daa80bb0174041434586f603dc1bf406d868a01b21bdc5350a8a0dea5d0c5350a8a0e0a278c4f11d091b4e81c86d313e12e5e2a390aa970335646dd44359aca10d45724af386363c72572cdef01f638da4b5c04d088d246e2088cb292130d047e8417d82fa057a0e7c5350a8e076a0e3c1c7039e153a460c5350a8e0762278ce630b2e3a0224cc53922d50ee62999448861b13cc2768b1a841b48342c89456824715bc1c0411d823a0512002c0050592048c00282c3262907462ff9214824719bc0914133a06e0ea2091c133000a12644608427088e125c023804d064e0cb489482cb0586048c07983f507d603c40738d6d12361644484859115ca0df42ca81470ae2074466f83b9041a3c0c186896b09e224321dcd0150c8619841cd8ba90bd604944f8430d9e0625ac59d8ba104e23ca2106c30d077230a47bb41d19a8e07441068af304e23c6a579c6f9172e0ed47608b1f026225020e8c1d1076a0ee44898a5d18525142572c01500ca4a9248dc0050932083c2238047009a0c9c19691290586048c07983f507d6039c24b80f106fa35b416581331182190c213808f002a019c72f858f027e2bcc35a86610bd60164630891b19be333461e8beb1755246e6a385972051242635a929520e60822278c58f15ca424c2a686010412052452485ef0c561e7c3cc8487020a4fb427890ad05562422106c5971df20aa41568ba11265048e0028499041e0b0c165844722520cb4193804d008e125c09988c11702190c21380f307ea0fac07880e726ca0df42aa8d6d0b1e528c1d48bc10cc2153481b90f30bd60834091814719d20b7c48d830c99d3351c67c8d1d04e233a45d08f0c9adb3e2c8b382a10a9a27c26a3cd470df20ed451241338cde001424c88c107e644cc07883eb07ea190c10784470596011c02681d31b6a21140998769002a198404794a29a8f351c5108d1b16cd351e1da86f91a4b28cc8708a2a9a3b1be47578b971292165c7a64cf999f234747d68a5c9a3b0ed437c8a8b21c229fa68dca1b08ba287267cc995076a266a0e8ca9514c63e6c48c41c983a20722674cd8b1bf6040471d4cdf9a4a3d1c75e8f3f1e863bec04e8cf894931654a3884f314912e8627682a909852e5e37c83b505522af25c0c005058631c259dc2a912652a6609389f18036415c16b494988ba118458648c18c7644ba422d31d26351c5631d81f2800b0314002466788f63d2a2d0c5a10432141c279890c8b432624279898e89e3130c5079401141101862fb90ac800b19bc0028b97000a190c2ca8061091219a433083f307ea0fac16692d703061c542f58e25046a44da030c061059a01846c183f507e600142ca866f241a07cc0c1931b002a459c072430d8b4227f453182a91e8d07ce19a907a80c3001403083f507d6198c32181f31d6a0acc9738d6c83e7198c32184a70bd60acc9854133a636480c6f2408982fe057a002c66f000a02242448b80825f23043334005811219a4244866f211e022433080610cde0fd41f583f307e203e46d480051b1e11c424481330b2a27c4a058669088e011c1868a9906fa252442284f1025e3b4468e412f83e635e40978d1a908b2cec66f8df300821a6c3858ba10d4e36846ce884519d12cee6a38ba11675351e6c98da3212e2e8423d8d469b27009c84b8ba108f6365a035c0ff1b250016030808907d60fcc1f880f90cde1224099837d0cca19a42ca8d8f13e200142388447008e2a641d48bc119664f2c03586911e492a6603188650736459c54c4d8f8cde022424483f31b1e1ad26d4c643012202542f5802d00c60e7c432824d07362a626d1c02b20bd363e238912e9a2738d407d8dea99ff0e7c0e64cdf8056009c70849f1866a04cc89340898cde022466f867313e133e61ae8d1299bf0af4044c67301112f9e16c805905a644d20b0c16502c2380a460c0a119bd199e66f80a5013a33fa044c3f10cde022484788c0800b3fa43338cf90b2e3a5467f8dcf013a0012460c089059a19bc5f380891b0601844604c2989ce13cc55348c1918230a411a82330452442446e83a698530fcc1be8595241a)) (q (ReplayFast.packedGroup 6 0x132407180c289931914158822922920b340e9849907723ef4950436b81d60a340d186930d7247ac160916681870a340d1886308e601747ef8d8b06d64d6488481d3093207641dc804b009202b409492430ada0da40a183a5233a2d3c00c80c30f7a4cb43af91a686d701747ef857f06920a340d1864508e630ec33d85fd06d60e9c16a801b17220ff469784c907ba2bec539872316210dae2fe8e770afe0ec41b58eeb07fa15548ce8a510f7a524c2e947238c1a3f3c391436b9e0a074c24c83b904060daa61dc237093230ea5c8c08b0f4604ec5c84bdb8bfa0bbc2b58d08851b11cc5ed8e83051a334c71f4bdb97b6017415f4bdb851a11cc5ed8e3f1d06334e06380fb1c012f6e146847317b6031c6794bdb80ba0a3407c808117b50a3602e828d057e11cc74180c710ca4f0a146c0d708e601746808f7119a63d2c73b8fdf1b520a341a44d019afe02042b79039034a4e8c7b38da099a72f6c4328f2e97b736a41548348953317c42798577253a2bb43de826b0ee6491416646818bee456a264c56d099116b62f7938e8b4716b4166450586de1a021cbd34505090da6045836b075235b41b4910886d74aac7c28369803201240a143499466117c68d42bf857e0ab484f42bf941a0aac48242998bee090c1b441c9819e03546e241b181a2032c6fa405d818e11cc790847300ba03e40d88bb907160e5c1c8805b0162023c10081ff19e62ee4669836b1c4218dc2d181c91e4a3bac54c41b180ba11cc483405d80ba11cc0d880c71d820d2c0758f211a6a00745dc82bd0582340478581b900ee3de479686a702ea2f6c6dc83911ed906c606384731e4203ac2398ec100ba06c45dc83c90cf60f141e5834105820af415f829905620a5c88485fd009e0d2426bcd4507fa0ebc1f385d30a0a0c2a1a4cd3319a60f241b783ef05de3f8c31883490372338a1a4cd830a0e11744ac84e701050afe5dc83c90cf60f141e58d7f01ca17f498482bf1a8a0ff41a485050ba50afe177814509ae0afa669ccd308f230aa6bbcd771bba03fc72a405d88e62ee402e8f7701c63cbc056838b011e0ac487a869122ce17a42d5801b1e8e0f6a7bbc86508e60174797c0c71b7101760d884731772017476086491e5e031c69981b91e420b04158943d19c534ce68184791a651fce04587f30f4506c67c581b108e60af47904d9d8bb60ff20d8cf7701d619ec2fe8d9d034a3f1c85285d3290d06962b78499034a06c26cecf770cf617f407583b11f2612641dc84731f6e3f9410180c70aa23c941fe85d309ca311c0568f9b0ef236746dc4fb788e6074c1dc84990bfa21941d7832505aa4c0c1ed830b0c8201242818fa19afe050a7cdcfdf1b713e4e2fe8f051f8e48b27c5c473177106960d2913e9eef08dc2b48f71034654b27b8c2370ad203ac0ec81a501c9049609285ea9ecf0cac1c146378b263ef2318c6370c6217aa3bcc77929693d0e49882ad14253a367468f4308ee11e47454f5781aa40ca02ec0b100b93d560668dd095072a0c32d496f92de481a7a8c1a90562407a7a3c32b064a0b5a74cc5611d313a367a18f5508f63a326b6c2f10116012c6b64f439eba3d5c23e8e8e9e7f17bc8da4f2f88c23cbc50382ad12493cbe15482ab11fd3ca629d820a9e1315dc7db845697732ee47844f2581165292760cec11e953c867488f5f08f23d8a78ed12b188d0a36121828c9e371bec082828a9e133c2475144ff82e613fa784cf7308fa3de25dccf0917723a82784c47908f63dc2760ce8308f23d222d1c5a31d8130ee2b4904e973b01645ce865f18753c0e3018ff69c672dcc56d800f152935466a881e31c653bde2d193b49de315ac9d04ee180b20d741ab8baa9cef2d4c22f8b149b77310463f817100b2309c5d78dbb1cee331a76ac05905b202045d0425d8dd209726d4cda915693b4670c93f51c993b062d5854e9c4302c48154daf88c211744dd4d4d9b5e353407f8e209d7b0cd419885b89b3b118468bc45d16153456050809b1a2d340668a8e6d013a340268ac0a101363452196c32d1b393ade02c831b061e330a757c6030be6144c138918e9d4f00b401983a6951f2b544ea9335151d191e32886470c9d3a962c291be9d3f182c88690489d3b159ca144e998ab6141a74ac30300353a1e2c881a902fa0842742c5551f2536de1ca81cc9afb428c6be4d6f801e266a183c30725f5355618b93ac9a8740dc9ee42fd9fa60bf269ccd391a86355407f8db69a8703f407d8d42920f0c8c4838d6e9d0305cc0bc8e031fe63a9a21ac4351b9d39de04f8fdc97cb15dc5f24e69a7863a0a727c09f24b10c8e06b83229c77156c84447e19b7a1f824b4c45d12d130862ac8c209237059c8fa472d92361cb271bc46f279d2e5e29e8b96812f028404b4e2d82ce4da25cac4951729318e2878c6287d30d1c1f44e2b8af24f4a1ecc09b07b12e2e2fb8b8a970b15d45c24e29a9c633ba684d23300264e82146cd090519152629b8549070538964b3821913c113f618f84fc9c3b4f5c25b4b259a5e3dcc69a83591ed10c361868b249c23003c5464dfba012408c38f4df781a2032c6fc4df39eb248ac7834deda7b60d6c1ae8f1c9a5f37b469783571a6137b61ad835d1ecd3796299853b0411373e7528e6f0b2e3a7267eccfd1bd937366e680a301423c226e6ce6f014a3a726e3c13d03a1) (q (ReplayFast.packedGroup 6 0x13668f4872c86db016418783171975079e2ef8b9101da177c5c881e709b219dc25384a906da52ec2358f1c86db0db428482c1183914261b685470bce0a8c33b850905820afc642450981ee4b9a1b6ccc50a8e179c15181e70d6213642538535095a2fe41b692d501ee076461994eb17ae1f6c6118c1729ea303ca828c150f9a14223edccc500b200849758c3f00aa06ec03886a70d361f6407087d086db079c5fc8cc50d62136433b805905b2151c2538535095a0d1407b81d929d62f5c5cf87db10ee2084a6e950904aa540a0f3cbf506da079c07b92bf0c7a3d540628bb7072a2fba45ac02f005a2eda0f3cbf51ece4afc02c84a70c7a079c61992d5039e3d549658beb187d079e95f8f670c7a19dc7aa8039039e151c2f382a3198a546433a82c7057e22d461281e69eab073c02c84a71ea930fe61f847d18793d9e2ef80f717213d3e02c84a7174a30dc8258ca0992b00e460a809d1731317602c92d925c6300a619d2ef17312fe601c8c23014a30525fac5df01da2e425cfc05900421a5c84b908b18462fd49058b9883cf01640108111212e1af4617908b173e31a40f38bf8984b306c0698c9497af3174a67816f18651d6e3ad8bd68d633d3c3588c24998b016418b831919893d566078c1b17322fac6164f4f81aa034c60b4c5da99e31725ebcc25019e2f5a617c16f02d230ba600c59318013d26023804307b539f62f78f9c9cf313344484e5b8df222dc27488ba9c1b011c022925697bf2f7c60b80cd17ad2f7e06580d117bd35360688d4c9ba30ee40e984990406050a6e2c9a3132e10a44cd4d618aca4e826a6c0cd01aa3742689cd131cc934ee6a68d3b1ac204046e24d3b81fa03ec69d4ddf9bbe39f26d8ce7504c2396a6a0c5171a820d5c5c04d9b9b3638347494d4f9b6203fc6a74e3d9cfe37f407d8e3c9b1b19a416641c99b1a37f40808e3c836307240d88f551cf13d062a581d89e7b0ee424c83a89e5f0c247f64f258c0649443174aa98c122aa2790cf0d1bfa098476e4f09887e0c0419b4f0592b608644eb41ed8afe07b2758c42101160ff20b9c17902e63ac26ccc61b08823662778c47924b93b062f48420955b3d3c75f8f4119c22ab2554c60515512bce18f8af28d1b1a347a44e71883a00cc8ef4e6b9cd618a47384de1804e37820e4c0d303910c1e31083069d3f3cdc78686291e792fa637c8a4713fa003c506411f97d2047c7784e9b830e04fa4f1c4ed09e6278a740c31d0d3910e618e84389b1f4b041724ae18ade2b82685d24f030e15ac6c744d5876a135265acd0b21791eae2148cb48d1b3d1423e8e82838b1eac0e287990a421a3273bc3df21a5390e2148b669c8313b46524e1d8be632d2708d0170a0d37d680b926318510bae2fd850d05d537762a98e1c9b670f7c7844dab894245fa6b6c60d1ad9369e2f785f7145d368630a88829b3317f432043d58bde518a1c0c3d50ace0e022f1c9851f6a23ba2c6c58d0bc535b63078d6c8e4317bc6cc4235846a1c826ccc5f714b507062ac8219032607026cbc4a11d3d365688793e89b0717bc3154d6d8c062a1a6a2ce1116b916a6301942684a71d742f9855309e6094c2d447578eae4eea629c5ff288d2e0e1208b82851f314c1474d3da7d2097c2004d018ad63402699c7570b3134be2c593ae9a131d243d891c49a030bbc2ff93a099f313cc8d74b918bb22e42679cffb0c9a15842834ceb8aaa17bc2bb927c99a717dc2fa8a3e997b18642fd924a98770bbc9194c099e32302470546af804a1aba604c2611dc92fde81b89f0838f071c7484bef981203ec5f74509803a05d40dc850897b705dc740437f80b20b641bf4b918ba2179c2f28cbc830b061409f4a8380d203923f9cd971c120404721479ba76e29da36fce411c0e04046ca450b9f7a067c9514509814a0eb41da8f8689b317442ec864089af05d45fb43ef813a05d41e243cb8a16142402743c583721a945d343ad814a05d43cd436b9b3239140808e0a838f071c1b5439984624d621b5ce9b1b650da62aa9188851b0ee49ad42238a76150c2dc41c781f6382a061c0fd01f634f2057c0af038e017a02ec36d00b9026e82b86de80bb0a34239805d20ee03e406392df120d0176146847300ba030c7a58ea31ef2034c111834b01d634d404d81110d7a422c99580771b4e06e4785843b1ec5088e7bc8ea301a603ac0638d351c32026c08886bd0d7e422c39d82231eda0dac1b482b11ec50da67518d350136031c70c8f4b06d2386c79781b926b23c2a1b4cd350c8a06bc0d1807100ee014c6d3935907220e848ec839903a62c942b6836886d734d47a58f2f1ec60ac49ac83911e161fcc7b981b925c63da21a4c1a310c5030e14680e308e60174061834906d61c648a4436b97220174239828d01d6030c1a480e30c8a1c641b5837d240a0eb417482e305de003400d83c522120d0402483a5028e1e8c26c8126878b19ec9818daa86d70a3407580e306d50dbe681903d19d50dae06383cb011e0f141e5804f06820a3438c864508e60174734867b289e17f47e58bdb06d63e8c1608ce309ae0b641b783ef1fc618c454180830f7a33e43af896316de3ea45214b9180ba11cc14680eb018650741a4cfdf06922e441568f3b05624e2c6c54b9192a6117c49d47239b32382c07f8e9086d706ac9ab82d50035030e1b5828d01d6) (ReplayFast.packedGroup 6 0x316465f8cdb019605b416784cd05fa1a2a004c17300b20b6439684a7095a002c272800900721a8c7aa4039807205ec230817b007200241e1800b02e613941a284a7095a03e497386491a3631940a285e5055a4bd45e280ff17c500e600483c302f6002c272939925ce0142004c1e7068a0f0c0bd800b00122dd41ff84ad0956006c272807927320144324846100b20be468d82ad191a104464e4009878605ec00584e50a7a14d403a8ee107b213642dc82c725ae3d547708059063600e423d8315175631ec068800880eb12b425583c302f6002c00d84e500b24a7c0e580792732014432480751846306c1ab81cf855a346a03ac47b180603f45e54051895a129c0a282bf09622d3a005c17b068a0f0c0f38059095a12ac03a8b75039e30b401c801b00a2075c5d9835d00e61a9c38681dd19ba2e54208841318e63adc95c83bf0015077602c803d01960b6c5f982cf082e330a0ebd29f0396303407e8bd2839f079c3738075868a05ec1e181e700b2151c2538535095212b425581dd185a308ca8581cf066a13ac0c0831706ae2fe497f8165030e304460b8c0f0052006c02881f5173253fc0eb800b00ea09e44a041f5878601e4a82952283bb016416c84ad095600e40ee92d1199a0d5c23d801b03ea2ecc3888729077907d603c84e91941077601c81e700b2129c254950b0a22073c19a84eb03024bfc0b2818703ea3b84105847b1992315463d8bab082200a406881dc8417151c29a81d703ce016425386f910ee2c4449d8a1d29ba09e40988dd3187907d625684ab003614f42a381cb00f24e64105867103ea11ec3248c69187a06d464841f583ea016425382bf169e36a46c58c37096622e20eec36d001505ee1a283c302e6079c02c82d9184e05ec1a5837b17422dd494f8c0703ba03ec5f641dd87fe05cc02c841705f232fa0bdc173068a089425384ad095607745ca817b0036208403c814482f705cc5d781dd00b20d141128cdb0636309c01c83c3004231b427f92bf18fe0344366804902f6356462c85950052135c64c44ff82e6016416c909909fd13a69cc82be83bb01640b98345044a336c18d84ad0956331c00d805119ae104465f82cf03ba2ebc0e58cb289b3079c37c84a709522c442748b12844b05cc613803903ce016416c84a70952542c28881cf066a13ac2ca92ff030205940c38c7f01a2136476c822489b305cc02c830f062e32fc66384110722105c6dc422582e631640148c6d00b200847c38225035e53a48f484d889d7079ca79441b9872079c7068033006200bc0b984a919b6316465f89451cf10f0e1a28495068a12a425583c3087a2b4a1ecc1e70952129c1868b1d195e2c8a1e1d2cd09120d162ef8b9102e703cc0b9802f005a03b45db417382e617641ec846703ce14f41a280f301ee4b9c1e143458b6e0d121ecc0f301ee05cc2a384a70a6a12b40ec83d9028a151c29a81d90bc90f6607b85470a6a07641e181e70dcd0f0e0b9939908ce0fc466882bf19390d168aa867a839f079ca78417387864b5c1e1846702e603dc16085b7039e11ac4b78395172d05ce07983c325ae016416c846707864e64275834501da03dc20d82c107e2073c2848ca102e60f62284cc1d057d13ae16383c28837079c25384a925c10f0e07983f108b2119c07b939901da0f0c20d80ed01ee0e54861441b83ce14f429a85b90efa14d429e85b90a8e07640f384a7257e31841bf83bf0a1219ec334841b0d2e31c43ad441b83ce12a401487e50fc62efc3f443c383ce129c25485110b62151c29a80f703b212b425394eb03ce12a428884e501da11641e186b117ae1a5c014867103ea1e2441284c30fc6514446443c383ce12a425385350a8e03dc0ec84ad29d603b497f83290786106c34b80c50eb5106e25684a729d613ac20d4697998a325402c80210d2e2e7c84592d51866545c62e477d9b1a19ea32fc2ad0a0d0f667aa805905b2129ca818c25096221f41ec441b985e106c618437f86fe079c02c82d9094e12a4a8184b119420c3458e45e79ace425423088748ba303c40cd41e783ce0b2c2f385350ba2079c2a384a7095a18ec32f80f103b2051232fc1e70a6a151c0ea84411b0203c42f2cc9d00b2129c66e8bb117d6310a2e8c5d103ce016416c85e515b9179e08b81e689ff151c253853503ae53a428344d998da31640f18bce83cf13fc32f81e70c7613640188827005e2f7c96b83f10bce0d2c5ca88b501d63b846dd44b180b230dc2588ca089b31f6c0f384ff00b20b6426c8b950e5b1df480a44d983ce1cb426c87db01f1136627f87db00b20b641bd81e7088a429426c4827904e05e40b68c48904f32040b58c5a87b301646508ba517fa0c6c1ec465f8c7e079a2f3c09100b212a425584410cbe2b4c66192b9173913fe0f384ff00b20b644138ba101d611040e585e6904f11ac27f4825894e12a441291d7104d13fe27f81e7088a110433b8675095212ac0f38ad30a7a15146c0921e9043151c29a81d500b20b642538c9918da336c62090991b9513fe25384ad09fe051471388c100f2405227fc1e70c7618fc25484ab08822b4c29a87db0cee188c2a384a703aa13fc26c8c611dc23d3c28495228e5b319439644d989b2079a27fcbf900b200846138cdb18fe437c65f8c4101a200ac27f47db87e2079a2f3c0c7176d14260da81b91735)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b427581db05164b7c03c80eb21fe4864062801b120e0b9c2448eea85170b040ec41db8bfe15b40d18f9722ce4344071801b051603ac17382cd214a076c9478845066a3baa24ec46709391ac630794348d5b117425e469794de1ab434b8b0515f619bc5818a1904e217dc57c867108ba2c0429887ad0eba2e0c9f48afe8d2f29bc57d86970c1e2ac435890768d5b29bc3568b050d2e183c5588afb160a26e450c938b126e1b1416082c3034617dc57c84730f2a14b42a881d9018e4b7c19146c59f2e1ac606b879515f11ab653789b9143217dc57d8671160219bc5818271277a2bfc5c187ad0a62117457c46a388ba419a34bca6f13622862348d1ef16ee259228bc0f925be031428b44818c3617f41f2841286f31d243aa873518de120407d907085a30f7c500428b81d64d141638dd0829b17dc7da82ad28b9048e8318465078e0d0433c828b278e048c1be855105b219cc33b82d106f24a4c34886971ada053447a8849131a0ab49c7414d829a15dc47b9459131d0de64e989d513b205344eb42d188ca333a145c465022e35c423486770cf2418c14589d311de27544eb898505333ed48508cf8851701fc03d86730cee19e4145906308ca0f1c1bc829920da25c41718033175a0b421bcc64505a31a8c4d74299a5be0b44075848908d219cc33b86790516418c232829906f23bac15186910d4726cc4db89b50d3f4e144bf429988d219cc33b867920c611949208fe305b20e0414c42d1a0c611941e38341176a0eac7ca8fe70a7e150c16893b485330a644f288f51c760ab44c642999d324a4c3488697096a42e414c4381870232bc4f584f313d91a5e24f89f313ea273c27983df134a1ffc4c846919d3227a44f2850713ce26242bb86c48cdb11a4283438193ce278c4f2428b8516418c1c086790cd90e061c0828b0d221a5c23488f88d2f03842aa819504162642348c28b0dea0a2c293846911cd19b64f280e129a611a447a43818516418c23283c7068219b471b92df02460df41c082d90d220654155869713ce0384a6946978bde3fd4679469191ea141c47b84f31c760aa4473428b88ca0f1c1a0828b1c6e1a4496f82ab024623ba145c9d90d3e27542c2834108ca0e0496f93b908da2714306865b0f721bec082828b0d2d1a7e2bb800b0d2f11a44774691a0c6274c23283c7068219b471b89d725be0df41c082d91d722752345c4031e4519ae02491088c6317bc93a45eb97e2302c615400396f6000c87645e582fe4ea22efc55f0ab62c722ecc569083505660ac81f48ba3128434f41dd8612077210bc2b120ee45248b380e31d2a085a2e6c4e523622c9a2ddc609238116d606b8e84878b18541e245b189ca13b4a5f45a7932e50e44cf454f87ca50222a3d4250f0115166a28ad080130024a03453d8012342a092c009024902be00480ae8a0b00242824535801218c2284c0091c4113fe0048a1083f700240fd42d180120b42275c0090d21017e004805e89d300245d444d98012479a26ac00928e50b1600482c4899b002482144b38012508a258c00926a512b60049420895700249a344a980124e42006c0090019129e004934a88c7002497c444f80121e4a20dc0091fc9105e004854e882700242f544118aaa2e321ecc5611f210f5e5dd9096878b12842e686c2878716eca31422b8b0e08aa1dfcd851af6098469f43bda9ae1ef21dbc62d198218ba03ac569034601d2167c65b233a4724167437f8bee17d450f43158bde518c3d6875d0f5e1dcc2aa8b67177e2e149dd93e9005205a41db831486f70cec2aa9463189e46143d7436d8c0a13b43ab94ca868b36541a243598bde518c3d6875d0aea13b469e8bbe868b181417e43319faa130a18ac0d51d010bf62ba945285b7369475042cf8c1a273214cd29d217a2732112c45b09a9082e154829883eb3a9c6a141e784823faa02cc46500b1077688e93fa823f175408f41d789ca2f6a0e5c603155105ee22f8ead201216ec19d85c5285e113a0b9c6150b4d05063048e2e8123155c7b540758c8a118a02cc56b07ad01466d78d8a807317746d1400b8ac21dda004c5350a8a016416c8173001200e41e1800b01e20e0c2f340398072002425384ad00a24d9407892e7028a0e542f2405180a200e4004853d0a6a4cea028c05100120d141e1817300b20b6429a80b306621742028c1730072002c1e1800900b20b6425384ad06f603c49738ee12a46051468d82ad06fd00e60048345001603c401c86ad1dc100e60b9805905b2151429a83c303ce0d1400480f107064b9c27581872a16002c68d9523055a53b2005c00902e60d1401c8cdb00a2165407380f10016301a028c1730072336c004805905b2151429a80f107062ebc6c983d906b2331a01cc00902e6079c25384a90a22542c19a859518da4bfc63f80e701e2326460383ef175d002e1658173175e326463685b5013a0f12004c17303ce016416c84a7095212b41e18009008a00c40198e0d0016309ca8d8c2d1176232c95d814108c23b5443f400b801200bc04881e71c1a00cc0188023008a0f0c0b9805905b2129c25484ad0072396c005834b17423b54335813f021a2e72005c00900160f0c2f3400b80120f0c0f3841b00160ffc6af40398012079c706802f17e600b407f8bd28017079c70680331d6e00bc0488031004605cc02c802117da) (ReplayFast.packedGroup 6 0xd8e2f786030cb61ee40828363001e20fc872883886c72184872885485ef21c440488530fe2091c2b0857c83970af416082c30ce2072c01680330062300415c41cb8066004c0168f5105ee18042c081ca85ef0eec00084590bde0f047d383630abe0f6423982f7084e11ac317883904e2205a1ecc043006625c415143c1805a00bc4298d3b04e220da1ddc0ed00010bde019802f0bba3b0206dc9710541025e753846f078219dc82487bb0eba1ef43b984870c16132c2468489090a11d40198031004600b40178045008e036c2ca85550a3211b417b85ef0f0e4fb49f484ed277635343158213012e30041dd83130fee1f1466a86d8877717bc3ae860b09da18ac9f4857b19d6100412f8251080607e46eb42f78aaa41243de87730ebe15ec458817b111211a46fa87eb11a2133c05e40db9d4e11bc1e0904901b611b4449888d0d063ab443940db88de0f042bd80db0e36091633c88aa81b711bc1e080db067241243dc8105006600b485a888508d21f9c7da882a81b73a9c23783c10cee41243dc81eb0f76182c250848d08ea0f6444485ef10ea1f0c011802d005e0f7c94280d713c6037c06d8b8105ee0eec39591950d0a091440b43d9806600b434184691ad61f9c1ec8800878319dc3398ea7078211b444f43c19d4e11bc33c88e50bde238427686050aaa15d43e480450996011c28c848d091211d4011802d106e20a413582bd058e4e941a292551ec23a4c1e0816905ea211e2179096905320a41388852905300b40178dde88df19e433b846e903300cc01888d90b16468a237cea7006600b42378589103223942368d731166227c870888a903320a43018818905300cc01682e51ae622c40bd888890333a9c0198031005a11b46b9858b09be13948e487bb0f721d740f588291032207c86a8816905317bc31693811b5a20f40bd883888df235446b846f08da23644488603253a1eec377884701824704414468b8d1637e24f5c5531531279e2fb945893cb10f437a49e3806600b40178d3893bb13b401881511dcd184e3098cb682bb0b641d8815c9373180c92d929c931f39ec6fc80fb1c7125961f2926e928b26a44d58937a1c2269a494d0e90676064c80947118e22130a47ac2711de5232e1bc87b08afb0aac41044d38afa134a418c34110611ece3d993388a7b0d040ce853c9183020448448b9805a00cc7538b551e9114f680b853d1f71138618484e0906315bc20b482d8c2a1c0622e8e7689a7184c0a884d28b1b48a48828e1c89ef11aca09419d810211ac0ce444d855623ea064d0d508be342205ec831017a24343808a15030628942268a5b0ce602f44868701142a28ec06488310df219c4159820d05ca3e5c8b3898f0aaa035c2bc818301c6289400d8b17076a212c3c18599149a139417390f2817b02f417288f509ee2894226ca3b1d5a113227bc0bd05ca06bc3808a150c8a28ec33c86710df2296c2b0845d094e06ac501860f1f4e17d441640bd8b2a13dc33d8701142a032441880bd095a0adc71140bd931e08642bc819309ee1be405e81af0e02285451d8091144a16343a487b10566459c417d157105b3404526458d931e086451d84f70df2064c2bc8091144a02f43808a150c8a032441882b322ce163c1a09315082e28bc00281ad18de035c14f85d50fc513de33980bd14b61c0450a8a3b1d0a035c2338117089341dc28b40bd947611743808a151476032441886f908be289408b80bd042608644c782b1035216348b382cd252e4ea205ec701142a1be43398a5b1476117c51285770ab220b441780c9106211343de87bb0f723fe43b987330e3e1674272831f202e293424f84e709ee294c2c6898f0326295c9a18449010a021c2c591b111b64eb45178d6d05e602f4206458d8562163487a4701947622e4155890d1196230438087b50e921ecc07090610845232e51d845d08be1be42348a24918328ec07088c1236e296a460c8b90556243451d80c90ce20b942aa820d131e460c93585c120b5083632182b50622067c11484e9041a075245cca3b11821d0c0708a5b119622e247ac67114b5232e51d86f908ba1304464c7a7205e3f0c14748c1947619cc3a18a5a917319c417248b59d2e367c07f8e0e90ef3a2c035c06b1c0905e60ba81790b351c0e38190a6908b4a6c0c7482787ca3ac2412ce0101f63a0a410d4db0c991fa616a84208fcb14ac94247e388d6026a3edc5cf1b391a6618e80d50d311f062c288bc8237080408d91208f4b034c3e0479383a60ee424c850a8efb0ccc0c0427789f609dc92a4763946a117c50f405f80be15949b844a9a5be0e2c25491e88d171a2c7954183830613322a0c2e906f9060e2a0818308d6451a0c1c693016a068c3b1818329591dde0c982191c551d6e2bc84ed1a6651523abc46b214a0692268c4d1252e1902313ce151e4e0984776440984ca189c2044735818216ea396c44320691ca622e8247032e3eec2df845d01c249ac3d287a70e02192c3a4852108451c4627684e715d11c3665182ad055224a21a8c2ad06a106f62b0903b270e06f237ac02f21210d661ac89dc8dcf31f4366c2ef08d64492362c12917a9076e0ed8b050ce61a5a145c5ef0c063f820edc69703b619e458041db94de1a5c439937d0f72041450c89b10a623ed45588459126e076c57e93850cee2c0a0edc1a3022e)) (q (ReplayFast.packedGroup 6 0x46621eccd151cde027468143d1890a1244249848f09390f2e173801a838b11742f781c48783127c2ad94aa8003000439643bb80021f8a0c1c00103050e4e00087568713000480342178002085a03ac00100e90dce0008fbe82670004099436380022fda1a4c00118750c8e00083ca8137000404d405d800201720d2c00103490c1e00089f085fb000436942f5800213aa08ac001022909160008bdc80b3000402c423d80021ae2112c0011f8d053e0009074827f00048e641038002431207ac001218d025e00090a4809f000481a404780021c62022c001206d010e00090568037000400d40358002013a019c0011f9500c66d88dc8805f3d7c23e8f58805b11d4637845306761a5a011c57509da0bf49368598802315643bb400180020042009c5771af100060008013022e00b401782b100621c8a000c035006618340098001008a0f1c01183df0086011c804817b290236cc3dd87a70a56205c2fb8061092a122c33b878f04a20a1409f40478086008c0098001078e0f4401980351002221422f8aee8047008c021c013022e0004016802f09160c8a011c0430aaa00041d880350aee00cc30690090f7a1dcc2ce8b8d02ee1efc35b8013078e11d4011802d005e1fe443a87c7043a19dc8a588b1044a10bc1909097020500460008013022e0044016802f01ca122c4834043848a004a019c097002600d400083d1078e076c449817b111900c60008031005a0ac40d483930421004e0098035006625a41834013806a00cc009823d115241243dc8105077619d445540338066010c01a8307107a49fc2fb880c8087025c41d4033812e00d432a8473060e00b4017860f006622343ca845d152e076c06b846b1da100ce01a860f012e195423983070026000411e83b1005a00bc0608d49006622a462b879508ba1d5486e4033812e00d432a8473005e030470580311bce0544019885f05621fe2019c03520921ee40f587bb0e6600bc04b865508e600cc0608e1305ea00c46f38151029e382c0168d49060e00040218045008e45a4874842708561abc67880f50562352c42a845d06e63b4207ac097006a1954239830700021fd422e837301e90c1e009823d012e00d432a8031005e223c45d883f060e218423980c11bce382c0a882b10ff50c1e41f8097111e00d445083df002608f445d84a10c1a091c82487bb0f721e3c0f586fb0bea43548c888b710f206743ee40fd8aa652ba009c035012e004c44c86030bde223c32a80010762223422e913d21f2120c06b810b08e60f02009c035060e1be445091530bce208c01a80130d0622fc9c280fd116d0c1e18380350c1a025c1b188b124f617dc05e4307885200d4306800107620c1c23f8fa50ea10c1e01a86550bce1a0c33d4097812e27941a48035060e144c41f430786922284019802f012e107421380350022004c3dd8ead0eba21e45e483e508d631f418386030bde360c3a68e5a869300d432a8349006600bc04b841d084e00041d88031208e1a0c2f3847f1f0200d400083b1209222a45a4887e86932f2433d409780020d24000838907262f2401a8655000219ec1e480970bce180c2f78f3f1f3e14842b0855f10ea1f5421185d910a90f06016802f120d0d2624a848b0de908f62c580330062468a07ac033005e38647b684031ef100d6000802d005e03d42458491093608f401a8db8847b03d41e38000827f00cc017868a806b00d4445845f116503d607a8675000200d407a8819118e010c02383db006a238426580010762155409f901711a652bc3c18105294e22ca09fc013008a011c28a80fd833a340207ac03511ca231c00083b1002600b4017804501ea16dc2f786831116439423087af0f4e1ec4392902f0eaa120c08588b3214e0cec5bf887108a601bc1a48d1d01fa04fc4af87f081eb19ec01ac031002200b40178045008e162401a86730ce219bc45c85190cd211c40728447039a1b7c165820701ea1be4428880310d61ca445840f581ea10a44488893107627743fb40358ce619c401a858900020ec40218031005e011402383db1172163c33484cd047a19bc14282cd02160f04426882b0fce0ab479043c1802615541ec83c1117620fc3fd875b0df10f0622e83c087b322a441e87f90eb622c21e0c4830ea60414a3185310bde20ba01ac2b700690d8e45883df11310896060883d21c221420e5c2ef20b2340201ac03512aa12b2074c1931b55025e45888891d5a412432d8601191101ae2e283df0cb63ab434b4001812e3a9c019802d005e03a40e5800106c619a4332866f0df222c423883a911320d0444483b500d608921b1cea7012e072c1b1867a87774ce440f4363979211ca0e5c0e9012e19c433a88e503961be217bc2a90179072e3418889152e22c2000c2e50cde238445f8001081621a44b488aa81d3025c75380e90c4619ec33285ef006600b423883a90682179c0e594630f621d5417b88791142438444742f78b120bdc43f8e4303b50bde1da8b85201e22420e5c8851156438444940f5917e22ec41f89dd0ff503a604b81cb0d060d8c3388623077603a407a82f681d3010c01980db00020114074828505990eee338800106c608dc17b80ed008600cc06d4363806200b4a2642f78bde0d8c17b40f58ce208dc00083bb006600b40178f3d01ea07321ddc01101c9072e04b81cb1d4d) (ReplayFast.packedGroup 6 0xa8c1cb843f03a651140ec8d5709320ee49329149229e19ec23a8ff303ee380c06280e701ae154409482c50032050c02491091a6e167c9e084571ffe3fcc30085db0b9e020c18686d30c42137c1fe81db05e6109c203445788ae020c6dc851b08be0e161c28a3c8a37180480487bd0f761d7c3ae845f0bce146c05e8a9116ba22b413784f50972425c1ae8d028a3713cc3148a351c3a2a3222bc6011b5a296451c898d1d5a509a162d14f0cf63fcc0fb8e03018a039c06b86010aa206bc162849d0b12109c1f983a505e6001c59281db080e3cc480e8e7b1dea2bcc4408df7256d101e28d83df080e1cc439981eb0f76115c32d852b144e04142f3864d04a21e3228dca1b14e209c45864385952609c45b542c5892a4d343ed41f79fe6061c900851b070a03b43ed41d78346511421f81d705420b0c8a780f883af03140d1944524ca074c1dc8ff309ba14440eb8397087e191407382cd09920a5c33d82c5093a50f404141d7834651141dc926503a6075c7f984dc83af068ca2292650da210fc0d1944503a649946ab83970cf611d48a781d71fe6191408b80c5059a132407c8297058a1274a1e859f1a6e07dc6d693c083ef06c40fb830d278236e416d845f0c5222b484146d3a402022c26f443f87720acc21f46d1899a363a367c04900323742365c5fd08260fac320443fa8624342122c2df0cf208e4122823b11ba19c45e842df887e013a05bc03105be11ec05b402f805e3a42335d1670f2619ac6e846c1a6b203e235cd3ff1c0d1ad66738cef01fe33ea356c4e71bf51a46303842906f119f60ca82ab01c23f3435682910e9217043d88bcc8bc33f343d3902f0d59177e123860f0d211416301857718f240220c7c145031d113e2c2844e880b1014309429586960a521d1c5ff0dcd0c3e1a08504834b02040d241fb874607ea176c5ff05d90136026830e84af17cc12b450b8be21e72275c01909d50d0e1a1923e89af15542ef44d583a62ab2252c09d09ad094e38b825289470adc743444d89aa142a0d2c46b034907ee05581fa887701145984403888a00d21c9c0e300350e0e2a683aa86370c6c15682a912210dce48c82ad13f90dc60738f9686471174386431b889a27da176c2ed0646511a18bc991055a23e2187c5ff05da4c6c35a42dd8102074c60f940f0656025a112c0810725060619a8187291d046e2eb85e1083d02de7718e0904c23c5a058c3350301017e2b585ff05de4a3c80b834108d60e0c84080b1066600d2020d08b0ed900fe1b8832b01621f0402f88bc807b00f401f86b9007a03145f08101087500fe33e8c18807b00f4649803f07e6321a01ecc8f0082306408d86f5044a0c7401e8477016e1b3a112c01d0d81046e0208c19018a2f8408d8bc302021ae208dc11b1935010664780c517c203ec5fd80ed192e03ac0208ba2823703145f08403073e322a020c47d01460c7400e835b264a010201fc11b0946127c01f8c9f06360b7209ac7710da100fe08d84a3093e0b74252849f007e0c5c1878c8f1916089462f867d18320dcc05986cb261e3f5c61a8135036e1b0233ec0c517c203fc21dc6df1785046e33e8c1902360c5c1878c8f191603145f080ff0da5046e33e8c190e160084020c0c517c2009c01e80fb01fe2fec5e18c830876317c050804102d205dc0b78c4b193e046c61a4373818a2f84250831706360c3c6478c9f191602cc3be8373261e312c63a891b186919f63878021016f03145f08027094a128c07880e717462fec02a80b70cf91bd60798c968dbf0e5464d46d387222f0a01ec6d31832032c5f080d3192600f425184a1093e031c8fe83ff07e6322c9908c868da70b2463a80cd018a2f82360c0f117451ae60738bfa8d63031407881cc8d5f37f41608de88d3f526436086aa87871ebc3de83c320111a5e6578b8e8d170cf419f867c8d0b11b48804683948e0ed451340118b160042323c7090d3118be10c8dfa8c5706b407182a088b70314413429588b600b207ac29501e915f6339857d0c564ff4561462b8ce211842be862b076a4ff43378acb22ea1eb43d387b10dde40bc3aa84831582282419d845301f616ec52f462b8afa4ff4564457d8c5619bc1ff85e70af918ae338867321c22b3c56a8331885245d423083308bcf17dc2f780bc8afb2b2c86b8ad6866352243d8412393560cc44d4857d024626b42148607038a251427285e7202e26ba2f3c45d1196529a2dbc45d0c8d110e221803480ff01fc01a412393560cc44d4857d024624da2c0c47112c90cc62db89ad0b0226cc2aa857d0bde0f944d5845d0c961ebc3d687a7090e1d747c1929d136e11c4198926f19bd0cc630f847124de0cc22ecc31522a2130a2dbc57d0b6e16044d989ab02f6269c878869f135d16de33989b68b13119c82245818b0219e44d645818b0219c44db45818afa17bc30189ab24f60f742c489af0b021eec756875d2952269a2c4c97f0afa26ac1ff94a70f5a1e9c3ae8f8320924f9c2729381132516062808b288afb26d433b89b50cde26dc4d6857d136652d43dc810512fe14c422e89aa8afb19d44da452187be365a28cc4291ef513ae2c59476899f100c7a944cd949202f2256c3b127c1126e3b987250aae0d942ce806f042645e2249d48d1c0d12461ef91b103b5123e15686b088df0ec48f9442f8fa65332211c5f30c06))) (q (q (ReplayFast.packedGroup 6 0x43a45ad46a592b211744b1467d964a548a299c45d0cf90eae2ee86330755074650b85f70a661164a3181d10f5914ce2fb8533157e07443d6871883a309c412086a50bee1ba43ae825b27024a3409484e503a22baa299c27104821a942aa86090bee0204484819d05b214ca38cd13915b114ce2998aea8e1f0fcc0fb4335866a00d2385c57d15751bde4128e3e8dcf340c67880fb19e9027604e909a8dbf26c456146a5926a053450b4093818a071a029c05301261a9403841619ada40220acc6f5123219e448f85550ce6248c33b89210aee4cdc36f850702b20c6c48b845f02c2244c15891671a011b7e37b892082b31bd448c8159078e244c387891f0e16248c0bd891682b31c3c48f87270e16248c0ac8719122905660ac87b9020a1b7a0acc70b1246056437a891922a2247430586e682b31c2c491870f123e1bd448c871b122a056448e860b0dbe1e9c395cf8320111b7e38786df123d1c6e387891f0e361c9e3dc81050dbd1c6e38589230e331c3c85e891e82b3411c184846d02b11c3e37a867912311c2e37a867312311bd637a870f123d1bd648b870b0dea187c238912302c11c3e338870b922e1174491870f0f4e455c283870b122a017c489817b1d5a247c824850112391c3e4b4891108ba40bc7c18727233a035c83b88e88e17248c48b845d228617dc47d46f5922a19c448f89170da619bc49046df8a6223ea369c45d0bde181c21488cb28c5058636f8677124217bc1e886d312461bd43dc81052272244c1e38c2902c21bde9c288fa8deb1b4c49186df0cee248430186e7a84e23a236fc6d31246246422e817b12261b7c2fa805f02c11b7e4748579297a518a369c8e90ce619bc48c89210cb61b4c15989108da711742f794630f624c54348891480f701ec3698d11036a341a369c1bb03723aaa03dcebb1df206dc691406d80f601b2368c0e321fd1b3e01380cd0ded1ab62b180e88d4346bc1a2402b8056009c2064689a616104a335c58f1061196e22e80e124d61e9ca3185bf0b82460422846578c161ab22f8d405208d0d3e0c986d7069e07022ebc44108b5174e9bf8faf0a2515ee250857b292107fe0ff8e7489472f0418284a28b6b0cbc89345478aee151c2cc45439bda347c78f453f85b20ec491c923d0a3914d62f885f31495136e3ae86e927024eac12b438385421e6c2a18382807300e426d4523855a02f226ec2410be6182406083df0b761bb40f587e50f19115604080f9034b0b2c0d244438bfe006c02182e707fa4a3c2214139827200d2148c64f0ca216fc2e0852308aa0a42199c5110c3a1372059c333016600d2299c4f3074914ae2be81228a3740bc1ef94d50a561a8228ac2470a29146608486ed0b7514561ef8fc529aa0f7c3a245098af252e2032d06f0152023c2c78065286508162c8868883ff361407f8df080b74b7c02d820503fe142226cc6f9201231ac3078a908967259c252c6f91232003c49544578a7e51b221fc1231ade27821a2c34508ae10fc551445782c219c454f4345952a058433c8a9e82c3115c551800508ae2a8c3378aa1094a2a542ca8161133a0ad41a29123241a187c54e8511150213b428c416182c20d1622b8aa30cd219bc55085ef0aaa129454a931515022a34303842908ba232c325416183be115c551866f154217bc2aa84a5152a1654420884309661364218854f05e64c542c082b305820af454e851114ca0d141b681611f5a087462844d98966115c551866f0b022a842ca84d88967115c551866f1542129454a8595150210a42598a650566483426cca9d0a2213b47bd44b38aaa3eb44ff44a588ae19cc5514457951a05ec53a89ff08ae141c0c1852714c9115e2bb8555087e2a5415693370cee2a8221fca8d087e299422e845714ea2b1c75686570afe26744ff915922f9115e1a0845d087e299422b919d133a136483b85b51091115e3dc810513fe060c226cfb50a0d10fe4b48a8c880f449402e43ed8c8a0e2c05684b3089d0ebe2a681ad03560c1a1d5c5d70902185c02e43a5a46a44521cbc5331e510ca68b38dd0864b354471a430b840e47ec10442bb833e076429b87928287386477782611e59006600c83f10032075c21f8645074a0aec26480f9018a0fac2fe8441088a050c39182970c66104a0a1c499077249940e986450cd64424a1e82970092527c8fc8ce902850aee0d18d57003251146c984990772074c32282c3089a3e5c94383aa8033068c93281d300324a8415d81a324ca074c00c92a105460c2c0eb843f018a12744b681f680330c2c0eb832505860ca40628018864b074c8b3832521a10ca60e981a324320a8c192cdd1030e4fe2185c1d703460ca4185832527f20b0c7d1432583a649940d1830b25420aee15d8fa286170ca40eb8645072e4fe424081d707720ca40e99265072e3fcc9d781a327f20a8ca228d5709320e94264943d075e0c9418586cf07b50e9633b81d6872f49940e992a114a10ca693281d3030e0ccc0d194450a2a075c21f8d570c8a480c194811526a10ca633b853507da259402e4019859a0a5c0eb8677087e068ca22849924ca074c3228019030e14d41f6805d083a0ca487d85148033075c26481d324ca3fcc24c83b9275e174c1d581d709320ee4884804b00920e946e880192606107c18542c5803a12920fbc0ed00b9075e0d181d70bba) (ReplayFast.packedGroup 6 0x175422e83bb0059059e7da87af0ee63fe436b82ad0aaa064c2bc82190ede4e245228c2129624fbc79b8dfd0b3a059c04380cf0e9d0f8e2128da7150e35b4225894f03060f8c0ed444b817a4e347da4425884a1be43398b4d017a369c59b8d6d089619e4172444b9fc205ec15694b6884b273405e86f90ce62d342bf8b37084a253c0c181db0abe117c0bd82e5209a01d2212c6f90ce64e2c5a6440f83d604142db43a188d611520c8cdeb1a7e33bc7148052816f19cc30b80b70df217bc1d084270322187430f85dd0b9e0acc8a48fa322ce031c0d6947d07760fd454590d714e50fd61fa90d716a241544e843f5937a415458943a18566185c05b86f90322187430f85dd0b9e17bc1d08a8b1f46459c86b81ad14e60bf423583bb0f462dd483643a1816e17741e983a107ea1e6408289531f6a28ca1fac3a10c2e02dc37c8e1d14650e8630b80b70df217bc0c8861d0c02435c8b4872f0f2e38746c18a4109ca185c05b86f90a160e8480b8a1c874328fc05bc0b7084a1bd420781910c3a185c30f85dd0b9e112c2148aa7056645247d19167152237140d683a107e9112e33086631ebd10962ee83d2881f001405b8671109102de33085dd05660a7c7d181ad0a9a459c30e914902c6187c06383d30c2e176c2e7867101da459c00d80b716da0b245dc8f47077651d41ed40b7a2ce039c16680b712de2dd41dd43f5877629e21d0c5631251064630f85dd03220e84339894707a70acc86843a18bba503415981910c3a185c30f864307a6076c3398a7f0df22cf44e3815128ca2cfc2c18567068228ac20b82ad07410f4e30e81910c2e187c3398a7f0df22cf44e38b2f02a2117c5df8671167d064630e86170c3e18042ee82b321a219c40c88159129e252c4a683d3281a23b21e9c4ed0aaa51543ad8151090e2efc3cf84771b05064630b82b30c3a187c2ee8191150e2d1c8a48fa3139a51f40a886611dc9064633882b30c3a187c2ee85cf0bde0f4c5a2800522923e8c8b3829f139206440d680d70af20fd459943d38bde19c430f83d3081e265c5428579043213b4816845d14f9103e33883d30566187430f85dd1f46459c14f8191035a51f406b840f13962cd40a8845d082b102c771440f8bde187c2e780050aea51944e283f588ba0dec1dd81da87a71774a0643bd8f5a09c4a1643a1a8fa3b72193c5f70bea283a17cc64d1ff617dc507429994ba094c55f860f05322adc2fa83270742094c55f832705322adc2ad85f50c1e0f4c26184e705f212d4395875885f3094c55f8299156e0c9c1e984c309ce0ef41ff82f923b90f4e8a883bd83b62acc1298abf064e0a6455b860f07be42f43dd8883140d0ebe2ad85ad0a2606d41de432784a62afc55d8299156e156c2fa860f0cf22ad42968ab285330c9c55e8299140e17dc1938abd04a62afc307867707432ad4559838388ba24ba193c253157e17bc3078a0704e20c9c55d85770cb22bb43dd85b10dde0cb639a81da864f0c9c33c8ab4864f281c19389251f6a0ab43d686e90eba095c9c08e1d02521394214932f03b616c455d4327940e09c42ff856d11e617bc19387bb0dd21d748a0432784a6144c55f425384a619cc55a42538cde2af412981db156619c43698aba84a7094c3378abc853319d455d425384a619c455d42538ce615542f78ab3156a117432587af27fa121c09185810986515452e424f849e19dc33c867315ee2bd43908abf15b2435c3398ad908be21b423a85d91599093e1e886770cf219cc146824f15ee24d457a8a170532418c575424f87a20a3433b8679049e24c41728a131f6a0ab43d686e920c62b9c5a18a68849f19dc12780bd07a20a344998fb50f4e3e0c08b90bd1ae22b2a127c24f07a20a34386828a849f0f44146824f04a50a36040822507a61502129c3d1022e418c6b88a09124e0a64562424f8aaa15dc1a583d1022e42f41ef87bd0f761dcc14680811bea15dc2aa93370c06093c129865e851b15dc2aa9337217a1eec3de83df0c060d2c1e8811700b2093c12982ad0cd9093e2bb8555266e1dcc5038a0f0aba27ac27988fd058212b420841d189ca3842058caf715ea0744536407b821a471a033c067023e4c54220867a80cf031407980e7023e110407883f302260e0c1fa83eb064e01ec058806706d501ee193837d051a3a9462984151d6a3d8c03d867c80cf047c19693150cf6019c20783f5049d0cb630f84150cf6019e196806729850cb6047844b0a9a530a127c413084a397c12783a11572023a193c5370a96332c0ec82be823f044c08f41c59dae332a08fc117023d066e1d782a0828f3c1c7228f1907de34b208fc14701e2039c07982cb05860fcc16486750c6618ec0e2845506fa0cb42a4819b006a1b2c29d811f054221120e2c1470c7619d416480f101ce03cc16582c307e635646c08b25038a37cc111cd17162907167968f7d1ee63d2c7268d351e16165c1f7414781e2039c07982cb05860fcc223896b092e44bc65383f5038a11cc592867b288e088c14682a1028e338426a8925055223fa0e2c327092e109c0029129059219c40e281db145a36b42a141c58ce20b2c0e29299098e01347d99295002a2f046f2808e838b0b9429a84d7038a2c8c86b8b6089af2c5486b8b52838b135c1728719163a2c2c65781c48e330b94303917508c21e9c318902f195e)) (q (ReplayFast.packedGroup 6 0xbc7388e1a8a5b0614670450d816e424a285c865012513f62ca914e89eb031400340af815e32c226cce990c95135e21e8eea89ab14944f044c98bde277a263c5d31362242a242cffb00c2293a23bcbe909661be411882ed053a430471982711d65112e5238a3302f62872212c9490df1051e0a38f3a81b741dc06d412f924e0aa4480411d825e0e542cf40e981d206ac0d1842512f611dc05e872102ce43dc5968d01171204740988ebf0cf211ca074c4770e42112c596855f08be194c3d3902f21aa03a40b3447785a219ea074c72108962cb42af845f0ca61e9c81787af01d2035c81040e98abe27d490c8075287225ec0748b8e889719140c1897b00ae129c1724425817a05ac37c845d034625ec0d591930f5e15844fa8aaf28722e3ca3e80e902a22cb42358ede85a319e4172816b15ee02f4168835513e90b46557816b15ee19e417280bd26721ebc3b9875f0552179c8a7844b12f6463459681d905a22e241728b8f0a221a5c21242d182d62bdc33c82e5017a4ce43d382a922a22dac168816683b308a40cf856d290a076409d8442889705ac24b8af68887119c03e8079088505ae0b58679022e0b945b5844b01c611dc158914922ce175411f85dd090a02f44bd8fb50f5a0ab400d872104ba2e249ef8b2d018a435c8358166890b11dc0b58679022e0b9422580eb099111de0b58679022e0b942aa8b6b13ea015c016857912f6060c596845f0bce518c86b87af02ce1dcc80c8588889741dc02b802d12f63e5c06282c115c905ae0b5848516d619e417284890bce435c596828d12f6015c83b914901c6011a0fbc0e703ed01fe244907c80b301fc02c443f87be0cec2e844399ac6030c6a7442b8856548a08acffb0a0d01362b6846721e6371c02682e7022a006c07193cc8857192422f89528803346c22f846114650b8628682e119b106de0db809c87a72eec787434f8af20d3a1bcd09d001e0c6a14ec6f9087e12cc5318f75153509462c589768047181401141698daa439201bc5550c0a13b42ba85f3253a1e2401b8dfb0a8e2bb44dc87bb02d211dc052827904a21004740427d82121ee41548767053a3ec2137c5c90b8a3e3a0ebc58f016e414a03dc7031f3100b604f80bd04261a4c016845900f6270453c8b0d110e086c10e82410aaa17dc4a486f90ce6045c596937d0f7a1eec3dc875f0dd207ac0eb81d324ca03e40948b1f01ae096c25b84b911be09bc27a8eda83af027c109869300f629e4016845912921be43398b2d26fa1ef43af80bd0bee4de408b8555034601e496f80c501d6241c90c82a105460af42458489003634ec5c08eeb05ce09542cb84b7163d01ee016809f04261a4c4a4802d013e084c05e86f90ce601ec4eb8a9116d6086c10e937d0f7a1eec3af86e904fa03ac54882410bee22bc45686f9022e155c0e981d724ca04a45ae825b096e12e413784f505b2425c2458cfc84fb027c016845900f62a4437c867316d64df43de875f017a17dc9bc81170346486415080f900f24b7c062801b120e0af42458d3b1702350412a859705ce4e745ae407b88be00b604f82130d2602f42fb85310f4e40bc03d8a79161a456c596867305661be47cb80d7262a00b203dc09f017a14c43d3902f0f5a1bbc03d80b705660f4c7cb9167047e035c071801b098e408498a84eb02ce2d8c3618a9080f702f42fb807b1346456c4fa407b813e084c05e85310f5e1e9c7c187b10eaa40bc3b987250af2086c10e807b03da035c13e846d01d6006213ec16702c231bc5b541ed822e119c28b407b8aaa1be426c8361076a2dac4718599090611fc86a832100f505ae2368166813f015c47b85791e0a027c499816b12f619740bd87bb0f72250448681050a62117437c811708d635c483181670a0e0f7c6d0815882d719cc15981590df2117448685e7048214c498a882d02cd027e1aa890c80af015c04f821913ea268c9be87b9020a135a0abd2df0d8104ae0b586ce81ff394c6ed80ff1ae9027e29180570b2a055c095867b0916122424682bd058211d477d8efd1de6398c05180d502221afc379873b08720ffc0638de901822abc4d1809f04f9055e2ca815683830314a1b41578cf63be4165813526b2024c71e846d018d04d606290b682570b04780409f832615e410c85591f6a17dc9c487af037a3f847fc8773025604b430581e91842167427e813502ad01060c98579043215647da85f727121ebc93e81bd0dae3fe43b985c30c1604b40e081ed184216741a7932b008213f2039cfad0179015e2259315017a13540c98579043219cc37c85591f6a17dc15693890f5e1ec40de803d0dae3fe43b9801f025a0d3c3bd81c11842167402b809f00e60c7c353871309fa059c30893ef109e2a4434d845d08560de226bcfb50179135622584c7934612d633986f9262a275c256c16708ba18542f394630e02090405e444b85660b04334844b1346048c24bc5e713bd112e10c85231e010f8e0ca85612922117c37f87af216217045e6416787c62d340b38acb017a26c45434425a46203f41ab8f4c87c70a5459b816715962a1c12380bd0552313214ac6730df1059e2128da707c62d341598167129e060c7cb81db01ae2cdc8728ffd0529059e21283e3169a19c405e8fb50f4e40bc54382e5000a0acc8b38897112a031c0b389cd20ee452406b80e3166e) (q (ReplayFast.packedGroup 6 0x1e9c935898c8333037422e80bf050e07cc06c82a901c2157c853884b0e961d2452587b50f6215b4325820d0b82460c4c640d9817e0aa40358a58817f01ac06e80bf08be036457a8b2b0306066206cc0bf01b2037422f845d0ce6091411140d981ba02fc22f845d08b22b7c129828d03e502fe05f80d904921c2c8c681f2849302fc06c8231049216045644249909203741ef86150cde0b94870820722de2f62118c8490246130c11882490cde0b92124c0dd21c24e4c1034231909203743398ac915be0f9433782e52726081c58b87650c2611c4179939481b319bc17285ef01ba212430494d901b2503483b823f01ae0bd42a8864b0f4e434c81783df0ab228b40c182ad1299036615994d9018e459c33782e50ce60364906937b08160e7c18283930fe5036606388490bde459c06e81630462036486b900304921cc402f818328d503664e580d9168909264df80d9164508c659f824507e9036642484cb02a2058c20a40bf80d62bd405f8b7d01b201ac0aa80dd14b20ab44bc81a303062124595824122722c5c56387a70dda1d94817902101ae41dc151921913e650e455281510f52098c272826b1b5a11049fc40d980d6055406e8b4b21ae2cac23580d883332964156897882ab01ac2fb8a5881b311cc0358b4b018e4a0c42440bf80d6045c2338af501ba29642fb82ad12f2060c595833b22721e9c817845301ae1122035c231057609240358231087a045c06281b101ba212428987b9020a1eec3ae86ef0dd23ab423a83ff0c1e188c2f7824b04823ed470e93810b7636b406c892d064210cc05f873f0e6e1b1c12d8e2d003e04640aa855b11061a2c2bf83e1033209ba125c11708ce35c45114249818a08c40358117087a11b42c4841d057a0e4439142319092037428987b91d5a04141188b1500be2dbc7fd824515be09f452142459486060c124423181ba21242898ead12d21ee408294a7040e102c42480dd0a263ab43dc8105294e183c3ca80d712d2081c118805f20ee103c22e851714460b2c156893f01e24992118cb1d08d61154122850680d72124118806b08d60d2c06e865508e6183c28987b9020a092c22e89690f2a529c7b180d7040e0b0c15885168497037442485130f7608c4035805f167e2dbc1ef8da114850926156896280d7183c06e851300d61ee47568105162a529c93d85f7047508c6118884901ba144c3dd8ead0dde076c5118735057508c6233884900be092414682310a261ee408281f3098e0be2124c1830462017c1a584751092183c06e85130f7a1eec3dc875f020a097c1ef826704760924633824a84cf04142fc844c84bf28b47da894c849717d424f87330c1e03741ef80c122d236843c7840d121608fc12f831322920a044c6862903260ebc781424981ba144c3de875f17fe17d424f87bb0e661bbc374860f04ce00a416f83df018245a46d0878f081a242c11f824904960c4c8a4898d1f22054419e833f28b60bea16fca2d129a09041a842678c1e24b41338241018228b214ec0dd1ff630140f342459f6a08ea103cae700be0a620afc20708ae057c240423184623a6211ec05f15cd079e595805f170d03761228b5301ba2cd40f382e5109217bc14e823d0f5a1d743d58a38853b079c1228b5301ba2cd417285ef109245dc56a8a39055a1eac4ac8799030604148ba8b0a848b19cc5b4884901ba2cd40f382e50a261eec37787351471079e0f3867716a5079e0f3823d0cde2da41228ad5147217dc15690e512b2060c58541e790921e9c7c185130cde2da206eca390bee0a7442480dd13aa0ac483b914922ce038c2ea85dd0036079c5b4830116a60b7c28984410f720eec08290e516150c061f2843d08ce03143f442df83ce0b944248b69053a03744ea914920ee0ac48b380e3003617742ea8a3907ca3abc21380c508161fa20f3c29d01ba41a44ea40dd853a0374a6c8b6881bb212451c85f7053a037402f81831d32123c4ac40dd909228e42fb83e51616079c5b080dd08c21a145a941e7909228e42fb87b716a641443dd86ef03ce0aee33b82e4853b2b548bb829d0ce62d4c11e87a71f864ff4547429d95aa2da4122c849136228e211ecffb27622d6c02f8b0a8477288c02f8a4a8473156c1b4823780be2dba118c05f22c507ce7a182a90556242a0e2c64507ca405c7dc85ff0d9a08f422081f31a8e441a092c5fd08820f9430d9125024a03dc7a040e586160aea027d2df01f1000616081c50b66000402782cb25120b7c33c80e50ce208dc33a823b06023c2406d847707ee3a320e2c04f0cea13ba072c04f00020b7c160823b04620e640628585079e0c045e08e1f12e22f1c25885dd1f460392000c2c10ac60004118823b038a29dc12241c58cea08e414282c10ce208dc11881c50df20afc14e8be904e23c320e2c2c1059619d411c82850b464a24118823b048a071422745638ce2031c2b182c10596160c07681c68b07158c23384728ac70b2c338867900b915668108c6f03b5150629185408a9338c472880fb1bb10de614383788a87243c47d82af1206183c3828795262110c62f7843108ba192c31887b1063e43622a0cb3b017906de0b781b683c7378c0f18d3e8a6b28ac15689468a5b0b2478c450b8712355a017c50b14ee02ac166809300c64b7c00c80ad0092459c062852d1c160a1431f86770c6a) (ReplayFast.packedGroup 6 0x42121b4c4e506d10dee350815886ef15848ea42498ada0bd201cc24900710bfe00d82ff074e07d4047404380860f2c1fe4371887a119c22d82e707f903960cf80e486db08c41e3869481bb157c5b840518b2a0142006c595001901ae2ca80dc8003000403540b18b2a02c21b4d32f00d508ae115806a86b316542da43338b2a0cca1a8c3ed00d50d0e227806a85db0bb4035433f8b2a18e219ec4f700d50cd6254806a80eb01d403543299ac201aa192cf5100d50c2e2ca896e860b218c03543019dee01aa17ecebd00d50bee752806a85f33a7403542e58b2a1c5216fced900d50b562ca8c468243165409042bb8b2a2aaa15bcb9300d50ace433806a8547140403542a18a3e01aa14ed46100d50a6ea0c806a851f504c035428d894e01aa140d35b00d509be2ca92f684c7165487e425f8efe01aa129c67500d5092e2d5806a8493169403542458b0e01aa11ec58500d508ee2b4806a8473159c03542378aca01aa118c3c900d50846338806a83c7165428841d78cf201aa0e2c5950ae107062dc806a835b19c4006419b818a010c05ac17d07e60fa2017c62b22ce19bc33a806b0cee00bc2fe8043018a039c7cb829f054208fc2ee804b0a76063405a402f8cee00bc8b3862b053e19142fe8043082603b41d5402f8cee19bc31585dd0bd2012c062818d08e600bc391418d888205f618184208203117463540b793d204c44c840b5816a27844cd898711e215dc2aa860f13cd02d6a348d69016a27644c288ef138a15dc94982ad119902d605b929308ba24bc0d980b4816f269418b89cf090a4a4c41640b58c1e265a028c06b016a52d43dc8105130e14c47da8051030623c205ac10100d615541ff8645016e05ec22e89a107861dcc38f802d0902093405a85f7252607144c040b780d60ffc322817d038a060c4c280b713a623bc240938500ad05f602889bb1b0e0f0a080c06b020201440be817b13321a044c2417d80d6265434089808203139403583ff0c8a405c05b84e5090246c41c040b78aaa093494980b5133226149c782ad030623ba05ac45d0706456c30585a6815f27444e390e11379022602b88f6801b0acc05b9093011219cc006862b22ce02bc05a801b08b2014417e82e3071a036e075837c816b0acc05786730112070498a806b000a19bc00680b51b8a12d406d842906b1036e4c189c91b4e0ef4a3140b581da3d72057c0b5056618ac14f85d50542153429d8f97262a031c8b3806b000a02dc849858f0cde19141dd80af01f20fdc67f819a816b044c07380f3056618ac14f804b0baa01ac002867305aa066c0238f8501b5022615993b701ce5034159862b009617a40d490650b2219bc322806b016a0e6c1cf84e905ae001406e8039020202242b883770c56026e2ea9167013502263b4822901120b32080c62b05ce012a06ec4bb0b6902d6159862b281a16440d482b3042206340be804b0bd2459c337804505ea0c1401c84a305ae12ec991404b849a006a024ca33143a212c51f400d801a0acc16581df018a075c332804b01da0122025c06b000a0acc00691670596012c7cb829f054203e42ea81ad01364f12025c1d70cca01ac002800d018a0acc8b381df059619bc33980e326b20704075801b008611c4022804b1d1a0b2c37c80dd2835012e05a838d1e8e012a06ec2130266311417994fd0aaa0db2024c6450542073429d84aa801b0acc02481df22ce02dc07382a1035a006c00684eb02c50036035800d0432012407382b303be044c53b80c501ba05641648325077e04040f141c1a2ce038c00d80b709d50376159837080930acc0628049039a003433981df016e19bc0719167059a143400d84eb00d613bca3a90fd1b36165c43b838d009703741ed40498cde077c3b58a76801b0acc11881c10462077c05b864525be31c468980e32212163c849839f0736012c02491670652006c18382fd05ce2f9c14d800c8463077c11880a914ed08c606280e71af9088e073870e841b154c32b40398bba00e20c4c1890bc9072e23581ca840f17fc366420588ca35c20f3c5570a110666321866a831b0adc1024155831a0cd206ec3e7068503660698ef08193117c1bd40bf81a21a7a035c0dd017e01ac06c829d0f5a1ba40648155033219ec52c8849081609042fe86451e9611cc1f284810882186c12680c504b237fc797826109a23b7a0ccc0bf0cee03640aa806b053a1eb43748a59109236b49df40dd817e01ac06c829d0f5a1ba406e845908ba117c5be8b2b03ce0a344bc867705ca29645a1884881b3032405f80dd0ce619bc17285ef0332117422f8b1501b2017c0c1884914861eb45b786a50dd22d0a0ccc0c9017e102c1598f38819302fc03580dd01920a7457a87a701c240bc7e191b913e6066422f828e83331e9c7e180dd00d62bd40708b2b231a409c4bc40c981ba0834064845d0ce62b7a064c20d0192081c2fa849f0332088c3d380dd04622b241ef884924e6284a118d3fd041a08c2064c0bf01ba117c2be80c9159208c623889650461088e05f80dd1ff6194422f8206841b02fc06e820d08ba117c11c8ffb0ce608dc111423981ba038405f87a71f864584424420d81ba038405f81f391920a420ccc55b0abe08f412940d9817e0374327864d08ba08e205fc0d90ce602fc154828701ba07cc521845d033208ec51194a7231a))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff403940f181c20bdc13a40cf819e19cc37c80f108ba059c2aa800d0bce027486b87a7205e31bc06b80e107420a62078c555001a2b5c078807380e6275a078c0cf231a003456b82f70ce61be458683b51292033c2aa867f02160ad43b4822924220b32067c00d01e2051c499829501c211740678274828f03c400681470ce61be42568a6a828f15540708195041602f2078c95b001a2b5c24b8a90819f0aac154890c816727d47d68af681530c9c1c1409d8bce192a033c2c9038d019603280f3038d01960e38117059601941b58cad013a3d7c08f82c91e76019c220869506da0cd40a3406780ce071a04ec0a91c16033c0e382cb1e0e39141b583911ea60c4c059809d01e234b204ec4f5003a015404e81b91e7502ce0b2817701663d92054ce0b019e071c1658f0709ea3d8c7ac831d01e234b479d835b03720eb42964065838e0b2416593150cde084408f806506d63d7c7058f651e3237cc3148391099e059a032c1c71e760dac98a811f05960b2403280a91ec613d47af8e0b1e323c1c067817504563d6418e80a501e21064696422b842219cc059877d05aa061c60482dd063507b611d822b068505ae158802c82c3092c1a8413f8422003488840e584524d6203ac633067e104a026c4730e4500de0d18037060a03ac03a40378306179c09f800d01ca058401b8a93070a05aca318fdf009a1e5c37581ed0e6a2ce20f6c00d152645442368b65042e4ef44ec404d801a2a4c9c0928d09ca01345af416b801a2a4c3d686ef0eba4e049f484e516ca1cd4a63403782d6035c0c185e7027e00340728161046a00dc29887ad0f4e1d748178c6f03d908d689c845f046907b653d81db04e24e049f485cc82d705ac0f642358f4e40bc81041ed81ca04fc00690ff20ee08fc90c81830bce05844e1803714f614c40f6860904e22c649de8701164e50e40ed416ba0ee003422f81ed0d290586006816b0d29039609f85e70306039411a90d11f2e459c31585d5047e17742f480d700360c344a486f9022e0dc40b381611ada1eec18a86ef15222c348dd905d04910c561ef93d51b650c368ad8e85152108d60068555056200b434a84fd058608d41248b0d14f2183c9be8dfb0f7613940268b1f061a124444142498aee155422f8a910c1e09049be93791bf61ef43dd84e50ebe1dcc377804d0b3a2d741ab84e7110612e45b183dd04aa1a148dd8166846b14c48ad85170f4e2a4406b900481cb08d4158929d0f761bbc09f9385046a434411f824904520d140728271127908d611a85e7062a4a743dc810522ea44e43dd875d0dde1ef43b9813f270a00341608695065a4e041a2856d066649941268442865b139427c84fb009a274c45283451146079c12081410e6a1a7470e4235801a1a543159167003643442f485dd0baa179c18a929d0f720414a31845922721eec3ae87bd0ee604fc9c2855503060dc40638117288608d404787230912010c2758b58862b179c94e87b9020a00dca31428ba2a2059a09fc0bd001a060c139813f006e26845134273801a1a5209fc5e708ea003409f8833147a117c86b83151462454452a413f8aae060c14381af0c064a7414587b9055e0414384913928c6206c40e85050ec627ec02681d909ca261457689b91bf6151c10e82730d3101362ff9217009900de2f78397065a0ce43018183050e06bc01b8815102627e42aa82731fc226e46fd8547055e02943234037865a0ce41388037270a04fc1a24397865a060c27284f3072e287c1388344865b0ce457684f309ca15dc22c8183072e287c1a2937d1e4a1eec01b84270dde17542ee845b06590e5e2ff813f2266485c36883ca827f093419c86030aee060c14381af0aaa04fc2008815102627e402684e515da09cc0ec898124fa26e46fd8547055e0874323413f8aaa09342b686030aee060c09f827114e20e0ca5a8a730f7a01343b984e50b36084c2219264827f08fc2ff856d030604fc538937d15da13143dd413f849a15b43018183034619141c18aed09ca13b4026813f16250ce6006818303463f7c51387210aaa29ec304827106722c840ec856d0666270c1268579009a139492a844328050ce60c1800d144e29ec13886090aaa2c3c3908fdf08b2127c27987ff074a0f7c16c803709ae076a01bc00d0306434487f803705820ccc53d8b210c1209c43c5812901d6074a01bc5e7030647243dd86ef05164e14301833310fa2c2443d8345006e0e0c39a8b1b162245440ed4333a1a20b0487f80eb24c903360668df71cf50a3e07e81a5834a19bc23485fd08d6089422282e9080d03f60c1819d01fa283c8c68469131228fc32d8a3481fb02f42f7846b0306127c2798553072e03f409484b70eb23e0c8c6929d142e264414787751bba0ce49f540fd817a06742f7846b010215bc1cb846f017a13cc2a98129096e1c5c3c28ff31bba03f428e85730af2084c199941527a2262a1cbc4f30102074ca078c1f042614fa147c579051d0e4e5718a9b13be259a1c6c3f706c5034606280eb120d033606880cd018a37521a6d17903a6512c1cb431f8772074c7d592ac84eb1784260418b81ce394c07680eb01ce0314763847d01a6028c07f839f1a0e3b247618ddb06b6062a04cc7730b3a0c7c7fc81ef0dae064c0df876f2966015c0a5809907a6304c730877b04ea0d349d6438185b2) (ReplayFast.packedGroup 6 0x4e2c50d404b8136012c22c8053016a260447589950bee0dda05ac0b502b24e2c4fc40b58136004c0258459243241443dc810522ae02d415b850707ee0fe49d040b588b2004c8d485ed06fe0fdc194404f8136014c8ce85131329012e04d803300a6004c07c851723d2031421c81d7039e10aa009c04f08ea026ca5a87bb0eba004c1bf8be5006200cc33b803700960ab44a08159251a141a027c01306fe026ca5a87b9020a518c22c8be500620b0401980530caa013c20082ad0856028c239803f0031028e2fe861b0bad004e2ff809b0c8a195400994b50f7a1ee43b98105014611cc027861b08821204126805300620144160809509ca3084055842b0a6223fa055c0450ada106c9cb9265073a12fc03c8306814711d400994b50f7204143dd86ef0136045c001803b00963ed40ac867712821cd423681da809723fc04d89f90c1e014c4c082c10f7204143dd875d0f7a3fe42aa857701264fbc10c876f09ca28840a48d2f057a179c04c809c8027155404d94b50f72041400981db0146119c33b80f1013a045c0298003018e0b0401f80f901ae02ac4fc804b29cd02ae04d8037296a1ee40828fb51272250426e81588147004c0ed860d296a1ee408281eb0f761ccc377809b009e028ca3185310b7e170450d845100a6035c4fc898124320304361840d14420bcc0b240a38136195422c8d1b1f6a10ac019803100ba068c2b68c630582421c201404f8aaa15dc027809a802752d43dc81050aaa15dc04d80131952013e01b809d084a10ac2118d1a8027155404d8467087a0314654841d20d600dc0788601022e014c24e803f07620e4407c836f002606e4027409b8532026c4d88a1b0532026c4d8800f017a19dc04d8299136225a450e409b853227e42938a70812b0af432040938c1e18ba047c1451d3608dc0e040778052378203ac2bd0e45014e1588030809f03b40198031056200fc0ac82bd058203341ec804f00a639a46938f4b287a3d143338ff11c9d014e01882b1057a00cc01f80ed019a0b041ec8159009e014c14b80d7035a1914143854304aa09c404792430286024c03b86bd0dc2044423a847908f6189ca1e8ce305b652641f5807502d501de84580770696117c215867712b5024e67882611a1d014e6908d891e5a50f40298f26811f3b4c6868d77287a3b3c029ce4f08f63fc2027c031057a0b040198e6f1cf637547418ea304c2012c72e8255252a3952026c6e701da34d2025c0c5006600c4158803f0096035c1608019035a0a1c02682af12061c1c22f86a907b201dc6818cf10196150a026c0c5006600c4158803f00960b040dc836f287a0af40dc803f018a33846818cf11a623484921847b1a1e09840fc404b80620b0400c82b1006606b414380f90dce11640dc82af04921c1c3548ba6807f4b7c0684033858600c601880390006013c0d680330c56459c166801b0c6a031431f81f7020605f2019c00322ce00e40d6862b003600cc23981030c3603140c64033847e459c000804f01ca0484055935926de0bd429c804f00c6452402585e903be459c01c8623007e085c0638e0b1dca3b2c08c827f00663c6201fc003035a038c2394039800606b401c8695000100e6018801d009e00fc0319167059a1dac88481a92752452412282f500724a5a01fc01d064a00c401b8003035a19148b382cd030a031407f8723286e42dc00f816f036a0564315804d047a006ca08830307d204cc01f8fd9023a1ad40c88d9b044e014c05d86e323fe3642018c0e7009d00761398003809e000c00e862b022e075c8b3801b00620b3433b848b018a08bc43b94370b2e366c04783470b1632e2047c4ef04c500c6018803b8cee00da018c04f01d6013c00e9359022e03148b3818501fe06b4001813502b6035c14386b503760564163848b091206c40478031012a150a00ec003046a08b41149149226e17a416581d722ce119c23a804f01ae06b432282870c56006c2458489058e03140d880eb0136024c00e8189016a00ec73a8f151a32028c0dd8542816b062c762403b82e202d401d8e890a8606ec695831d1a51062640e881502f620d205ac01f016a3a2ca8f8d28816b007c9998e8f19f60d6c0dd88fe803b06c473f8f351e6e37f46918f0d1d76028c18e8027003a4cf2049c08f07360e7c0fd819b05ad023e07f90b704aa07fa001c117047e013c031867700061dac04740038312045c00180ab045a459c11581f48007013ca1e8189009e19dca1e81a90c8a118c0318391035a459c8a485e90006012a027c09308ce024c06280b520ee045c02740b581260dac24681cc812706b483b862b053e012c2ee85e901262bc4062836b016a11ca049d0770496024c31582a5018a07341cf838c849703e496f86b08493240c487868711cd06160c2936f059908fe0628722845f1dac884400380021a540228229045e07d416b800305ce16ba0c4c6770352045c0c44235835219dc2468189859a0624142422b8722237424e419b85ce0712019c0331e8e0bfa071d16720ee038c8a485dd0336006a105c4590e9905962c586192521051e2f9827680a705bc02940f18bce1932067c0e107be181c1238515018244ec3768731081101ce14a80cf001a01cc9fe8471024616042618a6b0c3e0f94002854f017a107c17982410172134a039c07308ba03c2039c0cf0aaa)) (q (ReplayFast.packedGroup 6 0x471a011c12906d10056138860902a240c2002c0050421003680b801280130b1c142817f0411001633980050046003400484710cd2031c02488651c7900260028023001a031473488650ded00160348669000a19bc039802305923a7c00a806300120234034839f0cde0b2c0f1835924360d8a00ac06300120234034839b073e0e54011866f000a01cc2c782c90c8614f431b801323d23a7c00a81a7082e01ac79940158bfe03cc021400980d2018c1cd839f072a008c337800500e6163c16482cb0226190c96f8af1001225c400a8e9f063e01c40358d011e66004a038c35900e1018e03f802300c501fe0348471018d01c60fe81c480d30b0c0118f3a80ab392c75080fb1c2d008e011866f00e5008e3398069004600342f7805502160b2c03880a7055228ac519828f00fd029e2f78ac3159e435c009918d033a11ac9f088c10246057456d40718c4601c4053845908ba1184009918d033a4f84460812302ba2b42053c555013a1ec43aa848307620ed4009846b27c101c631185550552029c22e80e1013a1e9c817828f0ab10156339858f00d2008c0068643015a015415486230aaa00343218071014f28a4198828f002501c622e80e1013a1e9c81780a70ab10156311858f0aaa02bc22e809d0f5e1e9c3d887250ee640bc3aa869108ba00342f78555035e216442b80b5002615641da852b1692459402a84830af2079c03881690d4e13ec3d240b58b1e190c05340af801a190c5608331014e004a056c0a7002602b41548d24815b2b0c8708ace814f02042b7846b1aba12c407c406987ca187c23880052049008e00680ad001a1c3400680af08ba1554053800d00d20f543d787a7090e1dcc8178fc30b1e0d04238858100460c6c8cb84c2814f003404180b50cde150421480c7014d02d600680ac815f19bc2a040a7801a0c6c0068083000a03042494069801a029c04180690159029e006870d014e02b633982be814f004c00685ef22721e9c81787af0ee639048538581098501a603487b10eaa004c23083b5201d020e09782ad05562822034d1750025018e07381c88093007423986690b1e19bc039800d039a35fc05390b701ae3b5c03182bf027e13fc024846b010201a2024c00d002602bc02490e106aa2b0a034c1cd001a3574a0d80690332117c0094063803a11cc334858f0cde01cc00681cd1afe029c06b86b91dae10a4031808309fe02b405a941b1182118400940b5801a116423580130aaa45d43d3902f0ab227145148fad158102b600b832b05e22a0c187408380c61ae421490b7039a0614097808308f203fca0d81b508d60c2ca1b40a7a16e073435c866f001a0c4415f8185085204bc03180a708f203fca0d81bb01de1ad2053c1cd0d72020e041943701d633da041c2c70d1e07fc3148e9280c721dc74683b501690076002801d091211ca00ec063018e047c00e802105820af40028695019a020a031c11f003a031c483849501c900860638722803b031c08f801d058200c443281c6803b047c00280210c7e0af434a84fd003a071c24a80631aba029c0aa8df280ff435c009405b8cee0b444c780f90dee4b7c029824f2a220e1415480cf1461008608f82cd000a008424a80ad071609bc34a840308d618ec1a4807f0bd603e422a805a80ff50f40298201231a35fc0c74021823e00840728ae48043047c16680cd004203944c74021823e373427a800502ea046434a84fd08ea044403f8ea307e63a5c01083571aa9046608f863b01ca10d2088c17509ea047c35586bb0d920fc41f980e501f210d472492df014e374c0ef82010302383c77481531d99039607680eb07e60df40724083823e4f046718175120e19dc31d8083020603ac6dc8e6919c6241c00383d906de06e411188b506ba4822081c0ed120d03c66db81c681cb2c9400940e3a022004a02cc2eb1f72405c0c38058819743943d38fc30f5e1dcc39283b508c215547ce900d22c214a42978f8d02d2032c1b240d187be185488590d4819705dc63b40b588d6004a04dc0e108ba1784148404f818a2f1a025c229069900ee23680c520d5004e01d804b0ce6004c51381d70532004c2aa82430bee0aa46a98b0e809700ec0258013161e004c58c845d0532038451382a903e5012e01d82990096013c10881db013619bc0398a1d0bce181c12193390a361e9a04dc55501c2117463787490f6219bc04e404f8532012c0708211009e117432d827505524ff44c0404f943a0d549fe89bc80970a64025821114360d549fe89ba80972c1c14c81db009619bc0398a71085215542c68a1a80970a641298b0d14e2030428c8a1a8077014c0258013035a00c458c81d7035a004c58c82c114f6013c01d8943043219dc59682bd144e0ab447a404b8026012c0d68b0e8097013c0258013035a250c0d68013144e17dc01b845d0136518c129409b835a004c53d8031144e09042fb80370c8a20b43d781db090e026c6da8480813700dc30d81ad002629ec01890ff24321754a1c8441164e402c04a404f802606b44e1404b802606b453d804f165a289c02587af1ff2004c2fb8241105a094c0ed85f127de2c9a027c013144e0904138814c8097004c7da8a268027004c04d804b04a600da025c01303ae004c129809b00a6012c4de893b143a1be42bf84228097026c02580d700a6013c35189bb1272) (ReplayFast.packedGroup 6 0x11ac11c823105be0a34a3782e30356006a020c0050072156c2fa8045000201045718049002611ac53185130f7a1d7c11e823106820a82024c00500220104571917b14c5011e1298045800a01040228ae3007228340238005008201145068ae30aee24ac7da87a714c63e0c7e44047808e4e1437c4047800a01040228ae3002206940244045800a00c416080530c8a004401c84af093e17d40238a9b13c215e403680131fbe01a4311807112ce068c52385fd048203445a08c7d0c3612040518095049a011407b831e80e3004419d803903260f02036c069000a011c54d803900a6278401882c10d26259c0c98e25114e2de430c80330c8a12bc23585fd00fe291c03583e502623ad47544047807217d401882c100661914008817b17ca52d400987bd0d2611ac03886f90bfa01fc1f28c7d0c3632a424080f5018a2ef40238297073e01b203fc00500fd01c62bb8039270a15744824011800a010401c8b57159e17d40298a8b13a202348ad937d08b21ef4243938316a200cc008862100fd00460028041159e2a2c01c808d00a627445ab937d0f7a121c9c18b5100e200c416086930022254a046c00500e22d5c0208acf00a627442bf8a8b0c1e00e42ad85f5053a254ca2c8a3280e301045678071006e094c0028041159e01c40198037151600e42fa8b57095e456c22c80a300ff007402e4071800a004c5ab8041159e014c4e8857f0072254c0c981c314650106002804100e22d5c4d88a3280e300140208247007201c403f808d034a463437c89e1032e3e6437e875d067a4a3407e408d800a00e4038855b0bea3f7c52382a90ca61e9c7e1902f097901fe002807112ce0aac0ca80390082091c3b04071807217d4020800f0df2094c3a089b122b601fc482404193fa024c020404982f6004a020c005153500e600280410df200e47198b7300a600dc4ed85070afe108c51f403585da00d201cc00500821be42f780491536291c01c8ae3055201c40ce80130abe526c039c24104e2472a038c04900721be400285ef072500e6002804900721be42f78053006e27844b3806b16ae1a5402f801301ba1ebc35682a316f10126002803907ca1be42f7860300922fa44fe8053006e261c4828a3320a215848bd87bb1e7e004c3ae820a80931be430185ef00920aa412193768093001401c85ff0df201240388a6300e6004c2b5819d09b653dc259407394c617fc7c487ad0eba136c9c085b1046d01c637c86030bfe17bc0298fe1046e017c009855f1f1249f43d6857f09b6266a024c0390df217bc156804900a600dc478815912a615fc138917b1e4a004c213820680930afc0ce801314c645ec5674039800a1be42f7803917d2012415f82a9033a2b0c00990d7159d0126002803917d2356c03482370bfe1be42f7807100e6298c26d87ad20763e2402484a480e7180c2f7937680e300e437c85ef000a2d0454d861515c614545ab4039800a01a400086f90bde014c01b8473007200cc038803d1e023a0c0508073118a230c54d8a47168227844b38b57048205cc10a842d108d01ce0008f010df217bc16787b9057a0414789903b017d01c6002803308e600dc0298069046e00042ff83730a6a0304063803f0e3a37546788df91bde06e405f406b800a513a034c0050d290106034804118c615b403581a300620b040ea9265027601f403c801b05c200d2035c25300d60104311807109c201cc1d1808d1362024e154874315150236009817b159d01ce4fe8a0d148201cc8ad807f834a1002039d37d0f721bec0f587bd048e15542df828f002628cc200857b0bbe0a249584071800a094c0208071051e112a038c06b00e21b7c53f40718bee094c03580410c1a01c47f082a9159d01c686b804880d700140208a9b148e17dc120806b168218545ab83df00e214545714071800a2a6c02989e104a20f145bc406b800a291c2fb80410ada094c2aa862316ae01c40358013067601cc57182a90a4a194c4f087af0452462c3928739024901ce3118c7d0c3617ec3228481049a00c402282c1012a080c372926501564d8403c843a80d700145238183231a13545714041800a094c2aa862300d601045238967055a01cc02989e1007a15e40c98b5700e2432c3d794910746004a039c0050082291c4b3825315c6491c3da87b280e300141d18fde80830104129857700e20afc03985f726f101ce4828f6f141901c6020806b04a6188c029937d0f7a1ee47fc810500e224144c393ef09c22902038cfb50a620e8c2154041800a094c3118a9b02b20dcc4fe807100a601044cd4071800a094c54d85770016298a035c00504a601ac54d815914fe27f4306807080d7094c035860f00e628ac29a85f71fc101ce129806b00e624142fb824122b6254c215852120222582039c2530aee183c2aa8f6f00e22834029937d130e1ef40c9821901263fe40f484e527de05246978a4080e317dc1568fe080d700145238967168217dc12082ad00d618642819079252a4fdc0098005007a03445ab406b800a2d0430a8a470482259c1298b7900d62b8c02989e127de054436e86ef2036466c202826880d700141298b7912ce017c00281950aea291c12085f716821554009843f16ad01a61a28253000a2dcc51f8cd322b64de44d882ad15b6141c0c18b4e80c7041478d8114809306740094043a92a))) (q (q (ReplayFast.packedGroup 6 0xaf42728e6107e639aa042caed01aa26e201fc01700921ee408290ad28c601e430187bb0eba1ef43b98ff90dae15dc2aa8069022e11d47da81bf04321dbca598c2103de16740b6808709f20f4c73282bd1cc204ac0628dc2801b005c02487b9020a42b4a3180790f761d743de87730aaa01a400680851f5a1f443e7803f09ca233c18d408b82f61c3201fc03f04360874301811708ea00ec5c68aed137209e412a831d26661a6c72b86a7252a393c36c92df1a0900ee27c8143007500fe3018577022e11d46fd859d028e13941d883d31cca0af401f4085801a01243dc8105215a518c03c817d11f9007e576826b02860b32006c01700921ee408290ad28c601e43dd875d0dde1ba43de87730aaa01a423a828702b2003410e821b010a05ec009801f0f9a1f2c1578709004e2e3457686991371009e27290170b41007e10e8603119e1cd42dd8271048213e401380bb076e007c12d4085843a180c3ec87d71206233c39a85bb04e213e405d83b6801b005c02487b9020a42b4a3180790f7a121c0ac945500d2000c30187bb0eba1dcc7fc85770aaa045c23a8dfb03de167415e84e509f600343eb895707a63984735848912ca0072006c6030aaa37ec272922f0a0e05ec0064079802e01243dc855500d2015c03c860f0106027c6fd84e512b605ec009890d202e141c133820d07be0a2c4b94083802e00dc02d801302f601ca03cc159006e0bdc535407385ee2b5a024d4b5002f005c02980b1002e014c0b585e70aaa0124154922922621eb407086e902e60962024c069002e179c0a489df014646340ec8013007202fc070884a802f01a40bf85e7002e00dc02480fd014602fc03987850f5a308489c8079002501ce0248069002e02fc01b80a3000603f415e814902b6054c08b82c128ca02ac30485e70e661d7403987af2272004c03c8c210f2218b43c082610db652cc04282050b16048446d83df239d01e627284f3202e00e2039c06904320f4430485790aaa045c23a8ff90ee61dbc610859d029602641e98e6c809301a400b8003058200dc2f38117009204cc09d814502e2023405a8271215a00f43d683d1057a1ff43ae8ef31ce63c441ef93811c3a087c11080d880930b042aa8069022e11d42bc8049032608647da82ad057a06f413d8e630f5e1eb4779801f025a3fe43b9875d0c4a07bc1e9859c809311d40ac807104e24ef403580492272004c03986f10f424e0494681d080e71cd48a8806c809309041388609009205443d787ad0ee61bbc3ae873520624e0470e8141251a01b40a584f9084e1a74283820703ce004a00bc0b10bce1554034828702ca01e400b80fd104205f423480730025005e2aa8fad055248a40a280170f5901e605980bc80e717bc2aa85791f5a065c05f80e10191012e0ec8344807f373c6df84891cd500ee27d811708ea08742cb83d71d16122c74840178be601ca004c08308521502002c05b002600142308010800b001408b80b900b6004c00480eb10ca012c0a186b506b6122c43b400983ae116402d80b9000a005c004801d022e12741e680eb10ca025c1a681430e45002608b843d08da00ec24e811b083a0e1c3ed838f07123eac9554005822e02e422c80f9007e07640eb800508da454433b81810ded00160eb801d000a02e408b845901f200fc0c48008807f050c09b400983ae19dc2f3805b0026117c08b849d0aae116407c807900fa02e40cf822903b2164c004808b031600fc10082d91dd60d8c19b8139024d022e009808b073e350201fc593007e062a004c229033e0024166403f8402137c01f84cd0e2244c415480fb09e100fe07880af02fe181401f418b8b2651ec1d48ff306e9062608b849d00b602e422c80f90cee004c8fb8189039a35040a1832f03b2164c169418989ca075c33b85e700b6004c22f8557022e116496f91fb073e08a40ec82cd03c6080427186010fb60b6401f80f1a96a48dc2a2403f82fe05cc1d28040800b016c05c811708b203e40eb86770026155c1d8848b01e20af437b8907007e08048fd839103b2060426f84e50ef200120c0c1e31aca1334154871080b7116402d823327c206940c0405b8306020422c805b059603e40ce8fa105b9016e2b7808108b2126428594e515c10016002805a830f00140c440b3800a02ca0c2c005057502c600280b0830300141b640b7800a02da0bfc00505a103a600280e882fb00141bc4175800a07da0b9c005070905c6002831682df0014341405d800a01720b5c0050fc105960028dbc82bb001484e415b800a20d20a9c0051065054600287ec829b001449a4149800a28120a2c0051349050e00282b8827f00144f7413b800a201a099c005100904c60028acc824b00144e74121800a28c208ec00511390466002889a822b00144fa4111800a2bda085c00516d503fe002847281fb00144c840f5800a2a22079c00514d903460028ad8819f001443740bf800a28f205ac00513b102be0028b64815b001454940ab800a2952053c005142d028e002890e812700144bd408d800a23e2038c00512b901b6002895080d700144ba4049800a1fba023c00515d5011600289e8808300145af4039800a293a008c0450082004400d80128023011c37c80390bea004489c87ad0f4e1ba47c191c9000a010402380370df200e454d8a4712ce01ac5a1401b8c8a) (ReplayFast.packedGroup 6 0x5e016801100260ed400f80490a621e9c81787af0e4a009400180170c3615540ef822900324594873806f07ba462c0e985fd0a6e1a2200cc5f7001600640684049801600940b5802d0022007c0a480a7017e1ca407080fd231a004c0b7807b214e0cec42585290e8e126c2b68038804b000c00b861b005a00440058053030600c4009802501fa15e405f83b50aaa000c5a48b17084e1e0c2fe85990053139404a4025805a00440c18013076a014c00b801f001e002c00186230bee14c43d787ad0f4e1ec439286ef205e1d541b080250276051405a847f090609048108ac701a6525408780fb238e09b41324025805a004400983b50062000c30d801f0aaa15e40b484e508fe109c2fe8094802f00b4008801f001e155400580030c46048408c811d0bee14c43d787b10ee61d5400b813100a6060c09280130af2079c1da81690b3a11fc241817701a60c848e340178bee003c00580f5005a004400f85550552149409280cb002d003e007801f800a0092007c0290aaa002c01680110c961e9c8178f83001e077c029918d0026007c874818500330aa406580ac801f00a42aa83ff005a192c3d38f83205e003c00e80ff018e00cc018805d0582006496f8102801f00b400880030aaa002c0d2801321d2003c0c2402b801e034200fc01121d2007a014c00b0bee02fc01285f50bee002c1478013007215b42df8555162e0ed4874878320021d1c037872523160d7c07e82d90af24984899401f817e002e2bb801f004a002c00280490052183485e81b30f7a1eec3df85bf0b821dcc37787330eaa00ac147881b00260ed465a92491f1a11fc05089fb1eae46ea014c0490052007c51440498bee00940058005036600a400f915b14f9001623080048017007c2bb94b50f720414025870d00920184005890280970094a5a87b9020a1ef43b9801f005211d42bb80530066178c03f845908d614c40098fc112050126a5a87b9020a007c3868061141500a6012802900924df43de87730ebe0b04001861b0aaa007c2fe8441012a13949248b8d00260ec4235820727c2449416c83e50882186c0628bc7211a0c245ac89571f5228da024c0290582000c30d8555004a007ca5a87bd0ebe1dcc2fe8441012a13949248b8d00260ec4235820727c20dec4fd402987fe00a40128013076a11842aa85770006188c8e983c319ca1de4a5a810d021e1c943b98321086e1ee41b08f8d0e7a04140bb907f0a62061a014c0030bfa11041f2846b040e0ff41748225003e00c438694b517ca1ee40318326804b009c001401f804a00b4008845d1d0a035c0ef817b002611ac00f80330a2d0096012860b005100fe02f8012804b00943078029805200fc091803302f6004c001846b0cee014403f403f82f6004c2bb800b01c209f4742805b11cd00a6014817b0026014c01680110706017c193403b800632f4270801c805b19dc0014029800625a4013c677002100960bd80130aaa000c012899f296a19dc80887b900224a4c0829280804b05ec00985770006014c8c681590016130c4fb8677202217dc1568fb5002202a41a287ad0b8e097200fc00308ba2a5c08080130f72069402f810528c6455c94983271eea141a00bd18d0025003e05a8fad017d0036051821901f9001602d80128007005c0018053001a4634009817b000a2b5c00280490f72042405e4005802e000c006918d0026179c0348005001e01243dc810528c614140254005a31a004c029801f28c607642bb8005253a1ef43dd939b0dde283c2dd8344803f50943d3400d802e00342f3929d0f720414856817d0bce005c001800d253a1ee408290ad0f761bbc30180530aee0c6c00f84e509da13cc261802511fa09c439a9031236604ba012c423141e405c012401f8aaa005c2f380690006003494e87bd0ee6014c3dc8105215a1eec3ae831b00521efc35b860303be15dc23a859927021c7c6c180851022203c052831d0d364ccc34e86b31efe03049a78106801b179c0018053002e15dc006800b0a8242b43d38f8326fa29aa006c00300a624cc02487b902122432001c5e7018a01a408b801f001a005c02487b9020a42b4a31845902ae084c2aa87bd0ee61c7c1608003058e07fc391848908da1ae4314805700e6059c0418159052624ca012c08b0025007e00b857700d2012401387bd0f761ee41d886ef020a42b4a318459003e00dc0448025002600ec01f9385005900fe473855d131100ee0e582ef01b64862016c42302b2141c39a90f111d9007e09182a9003e02f2013c0170aee155402487bd0f721dcc082859d215a009c01682f70245009e02487b9020a42b400b87bd0ee6104427285770aaa1674911801f006e0094009802708463842012c17b0bc5007e00b8123001e0aa44be400d802e15dc2aa806900921ef43dd87b91ff21dcc3ae8105215a518c03c8603007e003401b805b002605ec00f84110b3a021c012803a803f155400b80490f7a1dcc3dc8105215a518c03c80290aee00fc006805b002605ec01b8ff9010e009400f40298aee05e427d8aec804b00a401281f1032e2172043c01700b6004c0bd803710b60aa4007880a803f005c02487b9020a518c01f800d00b6004c1d983570f7a1dcc0f38037215a01e430187bb0eba01a408b847507ae021c2cb801e810f005c301855500d2045c6fd8e671cca)) (q (ReplayFast.packedGroup 6 0x8e4235805d07e6111c18082fc80130024005c00501fd002600180050002002416680c701ce0192004c0030062002411d800504a60b24063807500ce2db4a3a910900ba03bc8c54009800a031c0328003000200241668005023e05d2004c003000a094c00082c900420024107896b02aa3d6c46e82fa8013000c002825300223cec0048f5e800b000c129800d000a014c01b800b0216024c29180e88017000c002800d0022002c8ba87a7205e1eb437787af001e094c01b8053002e009465580d7243250e400a80a30d5a02aa00ac2ad02b2005403540178006001400680110016003c2af846104a6005c05680bf02e609045c54017800600f400891750f4e40bc3d78725047a157c1a5803300a60004563843106ce32ac06b80df243250e40b180171cc639640f081e52921005e06b80fb002e0314061401780060044086921904a600dc019800102c247a4062808f19da1abc2a48077036d003e0018031057a094c01b803300a600440a280b5022a2c5c8ba86ed0f4e40bc0b880fd195609c42dd80fb1ce5002e00d80058006094c000800f000a004c8c682b30102068412f82f9053650e41fd40058006003c11d800d04a600442af800501a2042c8ba87ad0dd200ac05f81730d8a5212002c0030abe0044007800504a6002c85387490f620272005c0030022003458b87990dda003c129811101e645d43d787a70ebe1c94817800b0032005c8d884c3002a029a00bc00304a604442729381014d002e001823b000209148c5948500de01f40948b7f00160ec402391a70501003e006801d001e005a00ec00304a602b4068810b099201c200bc011002e057404d40178006004422e801304a60444079814d0bde158432587ad0dd2017c023815d1686029a007c00304a600340088461002e007408891750f4e40bc87385cb01e62c5c3cc80030022094c08891750f5a003c0a6401d8006094c0088533214e299c0494017815a03440858e7d00e1003e00186e90bde0574053825d04ae4e040118046801b000c00882530bce003c0068005231a004c2af90e50f4e3e0c2898a971e7e2a42005c0030015003600182530bce0074008800d00be004c87287a71f06144c824831b0fa60a8c261400d803a3a6400f800300221174129800d002d007e0018e9904a6179c3868545271e10bc530400f8006094c2f3801d0022003c3dc810521ca004c02f801f09b20c8c679401f80060cf200ec00300a6003c3dc810504a600442f390e50037004c001801a801f144c00740178022040420787b8801f000c129801102022a442d48998801b150479f815c801704f401a40038016003c0208017003a15e4013802d0022117426c87af0ee60034001850704320ab47c6801308d6013a001c029001e002c00e8041002e009c0168011001a4e2422e84d90f5e121c00f80030c8a05641209383105a01ac036858b03ba1202014c00d003a4e24021400d8082002c00b8027005a004422e800f003a15e400f8003001a028c01c902d09ce02ac30c858b233d009e2fa85f70071007600180270016003c00f808d002e02dc022929301fa000c02085fd08ba1364a4b82a709ca139c091813f005e186404a91b10039005e020801f001e002c0018017005205c407e8145005e17dc33b82410022103c8568783105a0af402f81250076004c6cc84e5009100a60148219032615e400b80030bf6010433b80330022024400990111f7211ac177901705ca449403f4029802e000c2fd8041001e002c05181590bee090433b80310022117429887af105a017c3b9806d0026186c22084e10052012200bc00f0016057400f8017029a03cc05381230bee00fc261804b0f5e0182025cff927dd00fe0c985790082155400190110026117c06e87af0f4e524481785c92191005e0018041002e117422f801100b2004a00bc00f00160574020801f000600fc2de85f7001a052407e80a30af20d4c1f180e3002d00fe0058555003e05ac007815d0006194c3d787a70e4a3f0c028803f002e19dc0018503001e004402592951a5d0146858808c807f15d425080410aaa0654a48803e809f3bfc1608f388097000c2fd804126521f7c1c080128093007c2aa800b02d232942bc813e8087007c007800b011a0d540a64041808600f400f800f001602d403880bf04324e2403080410f5e017c1a780128087003c005802580e20ab405f401f8006007c01280430cee11ac03f4043804a007c029800f001605742aa8013005a004423086510f4e40bc7e18043018e012406b8cab017e0344923807080931bdc1ca8438808700b40088053001e002c0ae8025003a007c07f868c804b000c220861b018a2f1c4b6839f0006186c22080c5178e003c029800b02ba007c0128d9900860b0421c8dc11afe12042a58593263d010e00780530016057400f8134804b000c220861b05060af431e82c7195200948d8815e804b0e7c027401f803e014c007800b02ba045c00882c90226000c2fe8d9908820f942728add05b2053c71d850f0a0e011c2998040803f014c007800b02ba045c16180ff1e75005e2aa800b098604fc29280aa801f000c0d2801f005a004402485310f621d543d3902f0f5e1dcc3928025001e155400580030c46004c1da8361002e00642bc835503ce167406780d104362d24021810d0905006609190a70169) (q (ReplayFast.packedGroup 2 0x75a000c00b0006002415e82c3000a094c00880c7019a000402e800d041e2dd4072912f199607b448340018006001c15e82c3000211641f880ed07ee03dc026805515ca263c37b800307de0b1418c8e46801b000c0068013000a031c161825300ba2dd41f980e5164a47a4483400d80060b0c00282530002) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32594 : (runProg 6 (evenMask 217) (s32594,get4 s32594 0) p32594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h47 h62 h64 h74 h78 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s32594 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4240,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1172,(R (R Z5323 u90 90) u91 91),Z1172,Z1172⟩,⟨Z2191,Z6266,Z2191,Z2191⟩,⟨Z2999,(R (R Z7254 u47 47) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z274 78),Z4497,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1420 u32 32),(R Z5475 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6526,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3319,(R Z7447 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z716 15),(R Z5079 u90 90),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1796 103),Z5676,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2693,Z6789,Z2693,Z2693⟩,⟨Z3595,(R (R Z7649 u47 47) u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5196 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,Z5854,Z1974,Z1974⟩,⟨(R u117 Z2833 117),Z6978,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4287 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1198,(R Z5358 u90 90),Z1198,Z1198⟩,⟨Z2239,Z6322,Z2239,Z2239⟩,⟨(R u121 Z3039 121),Z7296,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4624 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1497 u94 94),(R Z5496 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6562 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,(R Z7480 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R Z5099 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),Z5697,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z6836 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3651,Z7710,Z3651,Z3651⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5218 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2022 103),Z5986,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2885 u64 64),Z7023,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4345 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1239 57),(R Z5398 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2271 106),Z6386,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3102,(R Z7365 u31 31),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z512 15),Z4664,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5551 u109 109),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2605,(R Z6642 u47 47),Z2605,Z2605⟩,⟨Z3472,(R Z7529 u94 94),Z3472,Z3472⟩⟩,⟨⟨(R Z913 u66 66),Z5135,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5801,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2744 117),Z6909,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3733,(R (R Z7745 u47 47) u94 94),Z3733,Z3733⟩⟩,⟨⟨Z1100,Z5255,Z1100,Z1100⟩,⟨(R Z2054 u39 39),Z6058,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u57 Z2918 57),Z7189,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4396,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R (R Z5423 u91 91) u109 109),Z1349,Z1349⟩,⟨(R u62 Z2362 62),(R Z6454 u94 94),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u128 Z3243 128),Z7423,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z615 15),Z4720,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1741,Z5569,Z1741,Z1741⟩,⟨Z2663,Z6717,Z2663,Z2663⟩,⟨Z3546,(R Z7599 u31 31),Z3546,Z3546⟩⟩,⟨⟨(R Z968 u91 91),Z5173,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1946,(R Z5828 u109 109),Z1946,Z1946⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6935,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,⟨Z3783,(R Z7789 u31 31),Z3783,Z3783⟩⟩,⟨⟨Z1130,Z5297,Z1130,Z1130⟩,⟨(R u57 Z2100 57),(R Z6193 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2940 121),(R Z7217 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4252,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,(R Z5331 u90 90),Z1177,Z1177⟩,⟨(R Z2212 u47 47),(R Z6282 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),(R Z7261 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4504,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1455,(R Z5480 u91 91),Z1455,Z1455⟩,⟨(R u128 Z2486 128),(R Z6538 u94 94),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3326,(R Z7454 u31 31),Z3326,Z3326⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5083 u90 90),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u103 Z1808 103),(R Z5681 u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2704,Z6798,Z2704,Z2704⟩,⟨Z3603,(R Z7675 u47 47),Z3603,Z3603⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5202 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2005 103),Z5861,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2843 117),(R Z6989 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4296 u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1210 96),(R (R Z5382 u90 90) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2248,(R Z6338 u47 47),Z2248,Z2248⟩,⟨Z3072,Z7300,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z365 68),(R Z4632 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u62 Z1507 62),(R Z5502 u91 91),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6589 u31 31) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7502 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z864,(R Z5107 u109 109),Z864,Z864⟩,⟨(R u68 Z1854 68),Z5702,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R Z6850 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3690,Z7721,Z3690,Z3690⟩⟩,⟨⟨(R u117 Z1064 117),Z5226,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2026 103),Z6002,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2898,Z7032,Z2898,Z2898⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4353 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),(R Z5403 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2300,Z6406,Z2300,Z2300⟩,⟨(R u62 Z3178 62),(R Z7385 u47 47),(R u62 Z3178 62),(R u62 Z3178 62)⟩⟩,⟨⟨(R (R (R Z545 u73 73) u79 79) u91 91),Z4675,(R (R (R Z545 u73 73) u79 79) u91 91),(R (R (R Z545 u73 73) u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5555,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2611,(R Z6662 u47 47),Z2611,Z2611⟩,⟨Z3498,(R Z7535 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z917,Z5159,Z917,Z917⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5811,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),(R Z6914 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3739,(R (R Z7760 u47 47) u94 94),Z3739,Z3739⟩⟩,⟨⟨Z1108,Z5280,Z1108,Z1108⟩,⟨(R u103 Z2059 103),Z6074,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2926 57),(R Z7193 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4408,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1367 u31 31),(R Z5427 u91 91),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u78 Z2389 78),Z6470,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3247 128),Z7428,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z682 78),(R Z5058 u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u106 Z1749 106),Z5574,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,Z6725,Z2668,Z2668⟩,⟨Z3566,(R Z7609 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z976 4),Z5178,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1950,(R Z5834 u109 109),Z1950,Z1950⟩,⟨(R u117 Z2783 117),Z6939,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3789,(R Z7812 u47 47),Z3789,Z3789⟩⟩,⟨⟨(R Z1151 u31 31),Z5302,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2123 121),Z6210,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R Z7228 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4259 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,(R Z5335 u90 90),Z1181,Z1181⟩,⟨Z2220,Z6298,Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z7272,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z334,Z4604,Z334,Z334⟩,⟨(R Z1472 u61 61),(R (R Z5485 u91 91) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u128 Z2494 128),(R Z6546 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3335,(R (R Z7458 u31 31) u47 47),Z3335,Z3335⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5088 u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),Z5687,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2713,(R Z6820 u31 31),Z2713,Z2713⟩,⟨Z3633,(R Z7693 u94 94),Z3633,Z3633⟩⟩,⟨⟨Z1023,(R Z5207 u90 90),Z1023,Z1023⟩,⟨(R u103 Z2010 103),Z5870,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2847 117),(R Z7002 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4304 u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1217 96),(R Z5389 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2259,Z6354,Z2259,Z2259⟩,⟨(R u128 Z3083 128),(R Z7310 u94 94),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4640 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1581 96),Z5523,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3384,(R Z7512 u94 94),Z3384,Z3384⟩⟩,⟨⟨Z882,Z5111,Z882,Z882⟩,⟨(R u68 Z1862 68),(R Z5790 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6871 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3718,(R Z7730 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z1078,Z5230,Z1078,Z1078⟩,⟨Z2030,(R Z6018 u47 47),Z2030,Z2030⟩,⟨(R u128 Z2902 128),(R Z7178 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3878⟩⟩,⟨⟨⟨Z175,(R Z4360 u91 91),Z175,Z175⟩,⟨Z1289,(R Z5408 u90 90),Z1289,Z1289⟩,⟨(R (R Z2318 u47 47) u61 61),Z6418,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7401 u94 94),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4684,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1689 65),(R Z5560 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6678 u47 47),Z2635,Z2635⟩,⟨Z3506,Z7555,Z3506,Z3506⟩⟩,⟨⟨Z935,Z5164,Z935,Z935⟩,⟨Z1929,(R Z5818 u109 109),Z1929,Z1929⟩,⟨Z2753,(R Z6923 u31 31),Z2753,Z2753⟩,⟨Z3758,(R Z7770 u31 31),Z3758,Z3758⟩⟩,⟨⟨Z1121,(R Z5285 u109 109),Z1121,Z1121⟩,⟨(R u103 Z2064 103),(R Z6090 u47 47),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2932 121),Z7197,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4135⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4420,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1398,(R (R Z5446 u91 91) u109 109),Z1398,Z1398⟩,⟨(R u103 Z2444 103),(R Z6482 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7432,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5066,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z1761 u66 66),Z5580,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2673,(R Z6761 u47 47),Z2673,Z2673⟩,⟨Z3579,Z7628,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z984 4),Z5183,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z5840,Z1963,Z1963⟩,⟨(R Z2805 u126 126),Z6944,(R Z2805 u126 126),(R Z2805 u126 126)⟩,⟨Z3799,(R Z7834 u47 47),Z3799,Z3799⟩⟩,⟨⟨(R Z1155 u31 31),Z5307,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6224 u47 47),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u57 Z2948 57),(R Z7239 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4280 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1186,(R Z5354 u90 90),Z1186,Z1186⟩,⟨Z2233,(R Z6309 u94 94),Z2233,Z2233⟩,⟨(R u121 Z3027 121),(R Z7287 u47 47),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4612,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,(R Z5491 u91 91),Z1487,Z1487⟩,⟨(R u128 Z2499 128),(R Z6554 u94 94),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3352,Z7466,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z5095 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5692,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2717,(R Z6830 u31 31),Z2717,Z2717⟩,⟨Z3642,(R (R Z7702 u31 31) u47 47),Z3642,Z3642⟩⟩,⟨⟨(R u53 Z1039 53),(R (R Z5214 u91 91) u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2016 103),Z5970,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2880 u64 64),(R (R Z7006 u31 31) u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4324 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u96 Z1226 96),(R (R Z5393 u90 90) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2267,Z6370,Z2267,Z2267⟩,⟨(R u128 Z3090 128),(R Z7350 u47 47),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z493,Z4655,Z493,Z493⟩,⟨(R (R Z1605 u79 79) u91 91),Z5527,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2585,Z6622,Z2585,Z2585⟩,⟨Z3467,Z7520,Z3467,Z3467⟩⟩,⟨⟨Z891,(R Z5130 u109 109),Z891,Z891⟩,⟨Z1871,(R Z5795 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6905,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3726,(R (R Z7737 u31 31) u94 94),Z3726,Z3726⟩⟩,⟨⟨Z1090,Z5249,Z1090,Z1090⟩,⟨Z2050,Z6042,Z2050,Z2050⟩,⟨Z2908,Z7182,Z2908,Z2908⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4387,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1311 u10 10),(R Z5414 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2348,Z6434,Z2348,Z2348⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z7413 u94 94),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4708,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1712,(R Z5565 u109 109),Z1712,Z1712⟩,⟨Z2659,(R Z6692 u47 47),Z2659,Z2659⟩,⟨Z3534,Z7576,Z3534,Z3534⟩⟩,⟨⟨Z956,(R Z5168 u109 109),Z956,Z956⟩,⟨Z1937,(R Z5823 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6928,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R (R Z7784 u31 31) u47 47),Z3775,Z3775⟩⟩,⟨⟨(R Z1126 u94 94),(R Z5291 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2072,Z6178,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R Z7205 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4159 u109 109)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z4488,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1410,(R Z5451 u91 91),Z1410,Z1410⟩,⟨Z2467,(R Z6498 u31 31),Z2467,Z2467⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7439,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5072,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1787 u39 39),(R Z5672 u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2683,Z6781,Z2683,Z2683⟩,⟨Z3589,(R (R Z7643 u31 31) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z990 4),Z5189,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1969,Z5846,Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z6957,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3805,(R Z7843 u47 47),Z3805,Z3805⟩⟩,⟨⟨Z1163,(R (R Z5315 u90 90) u91 91),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2181 74) 106),Z6246,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u57 Z2955 57),(R Z7245 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4244,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1173,(R (R Z5324 u90 90) u91 91),Z1173,Z1173⟩,⟨Z2198,Z6270,Z2198,Z2198⟩,⟨(R u57 Z3000 57),(R Z7257 u31 31),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z277 u66 66),Z4499,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u96 Z1438 96),(R Z5476 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z6533 u31 31) u94 94),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3320,(R (R Z7450 u47 47) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5080 u90 90) u109 109),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u103 Z1802 103),Z5677,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2694,(R Z6790 u47 47),Z2694,Z2694⟩,⟨Z3596,(R Z7654 u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5199 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,Z5856,Z1975,Z1975⟩,⟨(R u117 Z2834 117),(R Z6979 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3827⟩⟩,⟨⟨⟨Z88,(R Z4288 u90 90),Z88,Z88⟩,⟨(R Z1203 u32 32),(R Z5359 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨Z3052,(R Z7297 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z352 4),(R Z4625 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1498 u94 94),(R Z5498 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6570 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3372,(R Z7483 u47 47),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z851 65),(R Z5101 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),Z5698,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R (R Z6839 u31 31) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3671,(R Z7715 u47 47),Z3671,Z3671⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5219 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2023 103),(R Z5989 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u128 Z2893 128),(R Z7024 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4347 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R Z5399 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2279 106),(R Z6390 u47 47),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7366 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z517,Z4669,Z517,Z517⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5552,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2607,Z6646,Z2607,Z2607⟩,⟨Z3489,(R Z7532 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5137,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 Z1903 117),Z5802,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6910,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3735,(R Z7755 u94 94),Z3735,Z3735⟩⟩,⟨⟨Z1101,Z5257,Z1101,Z1101⟩,⟨Z2056,(R Z6061 u94 94),Z2056,Z2056⟩,⟨(R u57 Z2920 57),Z7190,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3926⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4401,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1363 u31 31),(R Z5424 u91 91),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6458 u31 31),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u128 Z3244 128),(R Z7424 u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4727,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1743 106),Z5571,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,⟨Z3547,(R Z7601 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R Z969 u91 91),Z5174,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1947,(R Z5829 u109 109),Z1947,Z1947⟩,⟨(R u53 Z2763 53),(R Z6936 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3784,(R (R Z7791 u31 31) u47 47),Z3784,Z3784⟩⟩,⟨⟨Z1135,Z5298,Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z6194 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2941 121),(R Z7218 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4253 u90 90) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1178,(R (R Z5332 u90 90) u109 109),Z1178,Z1178⟩,⟨(R Z2214 u47 47),(R Z6284 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3010 57),(R (R Z7262 u31 31) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u103 Z317 103),Z4512,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z5481 u91 91) u109 109),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u128 Z2488 128),(R Z6541 u94 94),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3327,(R Z7455 u31 31),Z3327,Z3327⟩⟩,⟨⟨Z758,(R Z5084 u90 90),Z758,Z758⟩,⟨Z1815,(R Z5683 u109 109),Z1815,Z1815⟩,⟨Z2705,Z6800,Z2705,Z2705⟩,⟨Z3613,(R Z7682 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5203 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2007 103),Z5863,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6990,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4300 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1212,(R Z5383 u90 90),Z1212,Z1212⟩,⟨Z2249,(R Z6340 u47 47),Z2249,Z2249⟩,⟨(R Z3073 u64 64),Z7301,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4636 u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u62 Z1509 62),(R Z5503 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6590 u31 31) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3378,(R Z7503 u31 31),Z3378,Z3378⟩⟩,⟨⟨Z869,Z5108,Z869,Z869⟩,⟨(R u68 Z1857 68),Z5704,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),(R Z6851 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3691,(R Z7724 u47 47),Z3691,Z3691⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5227 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2027 103),Z6006,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2899 128),(R Z7034 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4355 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1251 57),(R Z5404 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2304,(R Z6409 u94 94),Z2304,Z2304⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7389 u47 47),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4676,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5556,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2613,(R Z6664 u47 47),Z2613,Z2613⟩,⟨Z3500,(R (R Z7536 u31 31) u47 47),Z3500,Z3500⟩⟩,⟨⟨Z922,Z5160,Z922,Z922⟩,⟨Z1924,Z5813,Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z6920,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3741,(R (R Z7763 u47 47) u94 94),Z3741,Z3741⟩⟩,⟨⟨Z1114,Z5281,Z1114,Z1114⟩,⟨(R u103 Z2060 103),Z6078,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2928 57),Z7194,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4125 u90 90)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4412,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,(R Z5428 u91 91),Z1394,Z1394⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6474,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3263,Z7429,Z3263,Z3263⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5061,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1750,Z5576,Z1750,Z1750⟩,⟨Z2669,(R Z6728 u47 47),Z2669,Z2669⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩,⟨⟨(R u4 Z978 4),Z5179,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1954,(R Z5836 u109 109),Z1954,Z1954⟩,⟨(R u117 Z2785 117),Z6940,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3792,Z7819,Z3792,Z3792⟩⟩,⟨⟨Z1152,Z5303,Z1152,Z1152⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6214,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z2945 121),(R Z7229 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4265 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,(R Z5336 u90 90),Z1182,Z1182⟩,⟨Z2222,Z6301,Z2222,Z2222⟩,⟨(R u57 Z3014 57),(R Z7275 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4608,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5487 u91 91) u109 109),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u128 Z2496 128),(R Z6549 u94 94),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3337,(R Z7459 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5090 u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1827 4),Z5688,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6823,Z2714,Z2714⟩,⟨Z3635,(R (R Z7694 u47 47) u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5208 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2011 103),Z5954,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7003 u31 31),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4309 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1219 96),(R (R Z5390 u90 90) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2264 u42 42),Z6358,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u128 Z3084 128),(R Z7323 u31 31),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4648 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1583 96),(R Z5524 u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2579,Z6606,Z2579,Z2579⟩,⟨Z3385,(R Z7513 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z885,Z5112,Z885,Z885⟩,⟨(R u68 Z1863 68),(R Z5791 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),(R Z6875 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,(R (R Z7733 u31 31) u94 94),Z3719,Z3719⟩⟩,⟨⟨Z1081,Z5231,Z1081,Z1081⟩,⟨Z2042,Z6022,Z2042,Z2042⟩,⟨(R u128 Z2903 128),(R Z7179 u31 31),(R u128 Z2903 128),(R u128 Z2903 128)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4368 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1290,(R Z5409 u90 90),Z1290,Z1290⟩,⟨(R (R Z2319 u47 47) u61 61),Z6422,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7402 u31 31),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u4 Z564 4),Z4692,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1692 65),(R Z5561 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z6680 u47 47),Z2639,Z2639⟩,⟨Z3527,(R Z7561 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z938,(R Z5165 u109 109),Z938,Z938⟩,⟨Z1931,(R Z5819 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z6924,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3759,(R (R Z7779 u31 31) u47 47),Z3759,Z3759⟩⟩,⟨⟨(R Z1123 u94 94),(R Z5286 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2067,Z6094,Z2067,Z2067⟩,⟨(R u121 Z2933 121),Z7198,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4143⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4480,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1403,(R Z5447 u91 91),Z1403,Z1403⟩,⟨(R (R Z2450 u79 79) u109 109),Z6486,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7434 u94 94),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z5067,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨Z2677,(R Z6769 u94 94),Z2677,Z2677⟩,⟨Z3583,(R Z7633 u94 94),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z986 4),Z5184,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1965,Z5842,Z1965,Z1965⟩,⟨Z2806,(R Z6949 u94 94),Z2806,Z2806⟩,⟨Z3800,(R Z7837 u47 47),Z3800,Z3800⟩⟩,⟨⟨Z1158,Z5309,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6226,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 Z2950 57),Z7242,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4189 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4281 u90 90) u109 109),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1189,(R (R Z5355 u90 90) u109 109),Z1189,Z1189⟩,⟨Z2236,(R Z6310 u94 94),Z2236,Z2236⟩,⟨(R u121 Z3028 121),Z7288,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4617,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1490,(R Z5493 u91 91),Z1490,Z1490⟩,⟨(R u128 Z2500 128),(R (R Z6557 u47 47) u94 94),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3353,Z7475,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z5096 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),Z5693,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2718,Z6831,Z2718,Z2718⟩,⟨Z3644,(R Z7703 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5215 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2018 103),Z5974,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2881 u64 64),(R Z7007 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4336 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u96 Z1228 96),(R (R Z5394 u90 90) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2268 u42 42),Z6374,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 Z3095 128),Z7351,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u15 Z499 15),Z4656,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1638 96),Z5528,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2598,Z6630,Z2598,Z2598⟩,⟨Z3469,(R (R Z7522 u31 31) u94 94),Z3469,Z3469⟩⟩,⟨⟨Z897,Z5131,Z897,Z897⟩,⟨(R u53 Z1879 53),Z5796,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z6906,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,(R (R (R Z7738 u31 31) u47 47) u94 94),Z3727,Z3727⟩⟩,⟨⟨Z1093,(R Z5250 u109 109),Z1093,Z1093⟩,⟨(R Z2051 u39 39),Z6046,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u57 Z2914 57),Z7184,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4389 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1312 u10 10),(R Z5416 u90 90),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2350,Z6442,Z2350,Z2350⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z7414 u31 31),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4709,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1734 u42 42),Z5566,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3536,Z7586,Z3536,Z3536⟩⟩,⟨⟨(R Z964 u91 91),(R Z5169 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1939,(R Z5824 u109 109),Z1939,Z1939⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z6929 u47 47),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,⟨Z3776,(R Z7785 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R Z1127 u94 94),Z5292,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2082,Z6182,Z2082,Z2082⟩,⟨(R u121 Z2937 121),(R Z7206 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4163⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4489,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1415 u32 32),(R Z5453 u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2469,Z6510,Z2469,Z2469⟩,⟨(R u128 (R Z3311 u126 126) 128),(R Z7441 u47 47),(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5073 u90 90) u91 91),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1788 u39 39),Z5673,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2684,(R Z6784 u31 31),Z2684,Z2684⟩,⟨Z3591,(R Z7646 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z999 68),Z5191,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,Z5847,Z1971,Z1971⟩,⟨(R u53 Z2817 53),(R Z6962 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,(R Z7846 u47 47),Z3806,Z3806⟩⟩,⟨⟨Z1165,(R (R (R Z5319 u90 90) u91 91) u109 109),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6253 u94 94),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 Z2974 121),Z7246,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4249,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1175,(R (R Z5326 u90 90) u91 91),Z1175,Z1175⟩,⟨Z2204,Z6274,Z2204,Z2204⟩,⟨(R u57 Z3001 57),(R Z7259 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z281,Z4500,Z281,Z281⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R Z5477 u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨(R u128 Z2483 128),(R (R Z6534 u31 31) u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3321,(R Z7451 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5081 u90 90),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u103 Z1803 103),Z5679,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2701,Z6791,Z2701,Z2701⟩,⟨Z3599,(R Z7656 u31 31),Z3599,Z3599⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5200 u90 90) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,Z5857,Z1976,Z1976⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6983 u31 31),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4291 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1207 u32 32),(R Z5360 u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨Z3061,(R Z7298 u31 31),Z3061,Z3061⟩⟩,⟨⟨(R u4 Z353 4),(R Z4627 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1499,(R Z5499 u91 91),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6578 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3373,(R Z7486 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),Z5103,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),Z5699,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R Z6842 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3675,Z7719,Z3675,Z3675⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5221 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2024 103),(R Z5990 u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u128 Z2896 128),(R Z7028 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4348 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1244 57),(R Z5400 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2282 106),Z6394,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7367 u31 31) u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z4671,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R u96 Z1649 96),Z5553,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2608,Z6654,Z2608,Z2608⟩,⟨Z3491,(R Z7533 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5157 u109 109),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u117 Z1907 117),Z5807,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6911,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3737,(R (R Z7756 u47 47) u94 94),Z3737,Z3737⟩⟩,⟨⟨Z1103,(R Z5277 u109 109),Z1103,Z1103⟩,⟨(R u103 Z2057 103),(R Z6062 u94 94),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2921 57),Z7191,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3938⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4403,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1364 u31 31),(R Z5425 u91 91),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2385 106),Z6462,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u128 Z3245 128),(R Z7425 u31 31),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R (R Z651 u73 73) u79 79) u109 109),Z4728,(R (R (R Z651 u73 73) u79 79) u109 109),(R (R (R Z651 u73 73) u79 79) u109 109)⟩,⟨Z1744,Z5572,Z1744,Z1744⟩,⟨Z2666,(R Z6721 u94 94),Z2666,Z2666⟩,⟨Z3548,(R (R Z7602 u31 31) u47 47),Z3548,Z3548⟩⟩,⟨⟨Z970,Z5175,Z970,Z970⟩,⟨Z1948,(R Z5831 u109 109),Z1948,Z1948⟩,⟨(R u117 Z2780 117),(R Z6937 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3786,(R (R Z7794 u31 31) u47 47),Z3786,Z3786⟩⟩,⟨⟨Z1136,Z5299,Z1136,Z1136⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6202,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2942 121),Z7220,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4256 u90 90) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1179,(R Z5333 u90 90),Z1179,Z1179⟩,⟨(R Z2215 u47 47),Z6286,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7263 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4592 u109 109),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5482 u91 91) u109 109),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u128 Z2490 128),(R Z6542 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3331,(R Z7456 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z765 15),(R Z5085 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1818,(R Z5684 u109 109),Z1818,Z1818⟩,⟨Z2706,(R Z6803 u47 47),Z2706,Z2706⟩,⟨Z3620,(R (R Z7688 u31 31) u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5204 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2008 103),Z5865,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2845 117),(R (R Z6992 u31 31) u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4301 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1213 96),(R Z5386 u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2250,Z6342,Z2250,Z2250⟩,⟨(R Z3074 u64 64),Z7303,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4637 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u62 Z1518 62),(R Z5505 u91 91),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6592 u31 31) u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3380,Z7507,Z3380,Z3380⟩⟩,⟨⟨Z875,Z5109,Z875,Z875⟩,⟨(R u68 Z1859 68),Z5706,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R (R Z6853 u31 31) u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,(R Z7727 u47 47),Z3696,Z3696⟩⟩,⟨⟨(R u117 Z1069 117),Z5228,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2028 103),Z6010,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u128 Z2900 128),Z7176,(R u128 Z2900 128),(R u128 Z2900 128)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4356 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R Z5405 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z6410 u94 94),Z2313,Z2313⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7392 u47 47),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4679,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5558,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2623,Z6666,Z2623,Z2623⟩,⟨Z3503,(R Z7543 u47 47),Z3503,Z3503⟩⟩,⟨⟨Z924,Z5161,Z924,Z924⟩,⟨Z1926,Z5815,Z1926,Z1926⟩,⟨(R u117 Z2751 117),Z6921,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3746,(R Z7764 u94 94),Z3746,Z3746⟩⟩,⟨⟨Z1115,Z5282,Z1115,Z1115⟩,⟨(R u103 Z2061 103),Z6082,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u57 Z2929 57) u61 61),Z7195,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R Z4127 u90 90)⟩⟩,⟨⟨⟨Z225,Z4417,Z225,Z225⟩,⟨Z1396,(R Z5430 u91 91),Z1396,Z1396⟩,⟨(R u103 Z2432 103),Z6478,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3296 128),Z7430,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z5064,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u106 Z1752 106),Z5577,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2671,(R Z6754 u94 94),Z2671,Z2671⟩,⟨Z3574,(R Z7620 u47 47),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z980 4),Z5180,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,Z5838,Z1961,Z1961⟩,⟨(R u117 Z2786 117),Z6942,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3794,(R Z7827 u47 47),Z3794,Z3794⟩⟩,⟨⟨(R Z1153 u31 31),Z5304,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6218,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨Z2946,Z7234,Z2946,Z2946⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4267 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1183,(R Z5337 u90 90),Z1183,Z1183⟩,⟨Z2223,Z6302,Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7280 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4609,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1484,(R Z5488 u91 91),Z1484,Z1484⟩,⟨(R u128 Z2497 128),(R Z6550 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3341,Z7462,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),(R Z5093 u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1828 4),Z5689,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z6825,Z2715,Z2715⟩,⟨Z3639,(R Z7699 u31 31),Z3639,Z3639⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5210 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2012 103),Z5962,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2859,(R Z7004 u31 31),Z2859,Z2859⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4311 u90 90),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u96 Z1222 96),(R (R Z5391 u90 90) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2265 u42 42),(R Z6361 u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u128 Z3085 128),(R Z7334 u31 31),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4651,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1588 96),Z5525,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,Z6614,Z2581,Z2581⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨Z887,Z5114,Z887,Z887⟩,⟨(R u68 Z1864 68),(R Z5792 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),(R Z6878 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3722,(R (R Z7735 u31 31) u94 94),Z3722,Z3722⟩⟩,⟨⟨Z1087,Z5232,Z1087,Z1087⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨Z2904,Z7180,Z2904,Z2904⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4376,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1299,(R Z5411 u90 90),Z1299,Z1299⟩,⟨(R Z2320 u61 61),Z6426,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3211,(R Z7408 u47 47),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z566 4),Z4696,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1700 65),(R Z5562 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6682,Z2649,Z2649⟩,⟨Z3530,Z7562,Z3530,Z3530⟩⟩,⟨⟨Z940,(R Z5166 u109 109),Z940,Z940⟩,⟨Z1933,(R Z5820 u109 109),Z1933,Z1933⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6925,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,⟨Z3762,(R Z7782 u31 31),Z3762,Z3762⟩⟩,⟨⟨(R Z1124 u94 94),(R Z5288 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2070,Z6170,Z2070,Z2070⟩,⟨(R u121 Z2934 121),(R Z7199 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4144⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4484 u109 109),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1404,(R Z5448 u91 91),Z1404,Z1404⟩,⟨Z2454,(R Z6493 u94 94),Z2454,Z2454⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7435 u31 31),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u78 Z693 78),Z5069,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1773,Z5583,Z1773,Z1773⟩,⟨Z2678,(R Z6776 u47 47),Z2678,Z2678⟩,⟨Z3585,(R Z7640 u47 47),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z987 4),Z5186,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1966,Z5843,Z1966,Z1966⟩,⟨(R u53 Z2807 53),(R Z6950 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3801,Z7838,Z3801,Z3801⟩⟩,⟨⟨Z1160,Z5311,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6234,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7243,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4283 u90 90) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1192,(R Z5356 u90 90),Z1192,Z1192⟩,⟨Z2237,(R Z6314 u31 31),Z2237,Z2237⟩,⟨(R u121 Z3036 121),(R Z7290 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4619,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1495 u94 94),(R Z5494 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2502,(R (R Z6558 u47 47) u94 94),Z2502,Z2502⟩,⟨Z3355,(R Z7476 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z5097 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z5694,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),Z6833,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3647,Z7706,Z3647,Z3647⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5216 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2020 103),Z5978,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2883 u64 64),Z7010,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4340 u91 91) u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1231,(R (R Z5396 u90 90) u109 109),Z1231,Z1231⟩,⟨(R u106 Z2269 106),Z6378,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3096 128),(R (R Z7353 u31 31) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u15 Z500 15),Z4659,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5529,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2599,Z6634,Z2599,Z2599⟩,⟨Z3470,(R Z7525 u94 94),Z3470,Z3470⟩⟩,⟨⟨Z903,Z5132,Z903,Z903⟩,⟨(R u53 Z1888 53),Z5797,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),(R Z6907 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3729,(R (R Z7739 u31 31) u94 94),Z3729,Z3729⟩⟩,⟨⟨Z1098,Z5251,Z1098,Z1098⟩,⟨(R Z2052 u39 39),Z6050,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2916 57),(R Z7185 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4391 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1313 u10 10),(R Z5419 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u62 Z2351 62),Z6450,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R Z7420 u47 47),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4711,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1736 u42 42),Z5567,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2661,(R Z6702 u47 47),Z2661,Z2661⟩,⟨Z3539,(R (R Z7588 u31 31) u94 94),Z3539,Z3539⟩⟩,⟨⟨Z966,(R Z5171 u109 109),Z966,Z966⟩,⟨Z1942,(R Z5825 u109 109),Z1942,Z1942⟩,⟨(R u53 Z2760 53),Z6930,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3778,(R Z7787 u31 31),Z3778,Z3778⟩⟩,⟨⟨(R Z1128 u94 94),Z5293,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R Z7212 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4164⟩⟩,⟨⟨⟨(R u78 Z268 78),Z4491,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1417 u32 32),(R (R Z5473 u91 91) u109 109),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2472,Z6514,Z2472,Z2472⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z707 15),(R Z5074 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨Z2690,Z6785,Z2690,Z2690⟩,⟨Z3593,(R Z7647 u94 94),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5193 u90 90) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,Z5849,Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R Z6973 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3809,(R Z7849 u47 47),Z3809,Z3809⟩⟩,⟨⟨Z1167,(R (R Z5320 u90 90) u91 91),Z1167,Z1167⟩,⟨(R u106 Z2183 106),(R Z6254 u94 94),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7248 u31 31) u94 94),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4251,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1176,(R Z5328 u90 90),Z1176,Z1176⟩,⟨(R Z2210 u47 47),Z6278,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7260 u31 31),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z289 15),Z4503,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1447,(R Z5478 u91 91),Z1447,Z1447⟩,⟨Z2485,(R Z6537 u94 94),Z2485,Z2485⟩,⟨Z3322,(R Z7453 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5082 u90 90),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1805,(R Z5680 u109 109),Z1805,Z1805⟩,⟨Z2703,(R Z6797 u31 31),Z2703,Z2703⟩,⟨Z3602,(R (R Z7657 u31 31) u47 47),Z3602,Z3602⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5201 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2004 103),Z5859,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2836 117),Z6988,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4295 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1208 u32 32),(R Z5362 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3068,Z7299,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z361 68),(R Z4628 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1505,(R Z5500 u91 91),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6582 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,Z7501,Z3375,Z3375⟩⟩,⟨⟨Z859,Z5106,Z859,Z859⟩,⟨(R u68 Z1853 68),Z5701,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z6845 u47 47) u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3689,(R Z7720 u47 47),Z3689,Z3689⟩⟩,⟨⟨(R u117 Z1062 117),Z5223,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2025 103),Z5998,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2897,(R Z7031 u47 47),Z2897,Z2897⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4352 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),(R Z5402 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2293 u76 76),Z6402,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u62 Z3175 62),(R Z7374 u47 47),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4672,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5554,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2610,Z6658,Z2610,Z2610⟩,⟨Z3495,(R Z7534 u31 31),Z3495,Z3495⟩⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z5158,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5808,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2748 117),Z6913,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3738,(R Z7757 u94 94),Z3738,Z3738⟩⟩,⟨⟨Z1105,Z5278,Z1105,Z1105⟩,⟨(R u103 Z2058 103),Z6070,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2922 57),(R Z7192 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3942 u109 109)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4404,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1366 u31 31),(R Z5426 u91 91),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6466,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u128 Z3246 128),Z7426,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5057 u90 90),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u106 Z1746 106),Z5573,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2667,(R Z6722 u31 31),Z2667,Z2667⟩,⟨Z3550,(R Z7603 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z973 4),Z5177,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1949,(R Z5832 u109 109),Z1949,Z1949⟩,⟨(R u117 Z2782 117),Z6938,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,(R Z7805 u47 47),Z3787,Z3787⟩⟩,⟨⟨Z1141,Z5300,Z1141,Z1141⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6206,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7224 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4257 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R Z5334 u90 90),Z1180,Z1180⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R Z7269 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z328 u79 79),Z4596,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5484 u91 91) u109 109),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u128 Z2492 128),(R Z6545 u94 94),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3333,(R Z7457 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u15 Z767 15),(R Z5087 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1822 4),(R Z5686 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2707,(R Z6815 u47 47),Z2707,Z2707⟩,⟨Z3632,(R Z7691 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z1018,(R Z5205 u90 90),Z1018,Z1018⟩,⟨(R u103 Z2009 103),Z5867,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6998 u47 47) u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4303 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1216 96),(R Z5387 u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2252,Z6350,Z2252,Z2252⟩,⟨(R Z3075 u64 64),(R Z7304 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4639 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5507 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2560,(R Z6594 u31 31),Z2560,Z2560⟩,⟨Z3382,(R Z7509 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z879,Z5110,Z879,Z879⟩,⟨(R u68 Z1860 68),(R Z5789 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6860 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3716,Z7728,Z3716,Z3716⟩⟩,⟨⟨Z1076,Z5229,Z1076,Z1076⟩,⟨(R u103 Z2029 103),Z6014,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2901,Z7177,Z2901,Z2901⟩,Z3877⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4359 u91 91),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5407 u90 90),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6414 u31 31),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7395 u47 47),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4680,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z5559 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z6674,Z2634,Z2634⟩,⟨Z3505,(R Z7554 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z926,Z5162,Z926,Z926⟩,⟨Z1928,(R Z5817 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2752 117),(R Z6922 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,(R (R Z7766 u47 47) u94 94),Z3756,Z3756⟩⟩,⟨⟨Z1118,Z5284,Z1118,Z1118⟩,⟨(R u103 Z2062 103),Z6086,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2930 121),Z7196,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4133⟩⟩,⟨⟨⟨Z228,Z4419,Z228,Z228⟩,⟨Z1397,(R Z5445 u91 91),Z1397,Z1397⟩,⟨(R u103 Z2435 103),(R Z6481 u47 47),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7431 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨(R u78 Z687 78),(R Z5065 u109 109),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u106 Z1755 106),Z5578,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2672,(R Z6755 u31 31),Z2672,Z2672⟩,⟨Z3575,(R Z7627 u47 47),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z982 4),Z5182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,Z5839,Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R Z6943 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3795,Z7828,Z3795,Z3795⟩⟩,⟨⟨(R Z1154 u31 31),Z5306,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6222 u47 47),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7235 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4268 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1185,(R Z5339 u90 90),Z1185,Z1185⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R Z7284 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4611,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1485,(R Z5490 u91 91),Z1485,Z1485⟩,⟨Z2498,(R Z6553 u94 94),Z2498,Z2498⟩,⟨Z3351,(R Z7465 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5094 u91 91) u109 109),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1831 4),Z5690,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2716,(R Z6826 u47 47),Z2716,Z2716⟩,⟨Z3641,(R Z7701 u31 31),Z3641,Z3641⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5213 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2013 103),Z5966,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2878,(R Z7005 u31 31),Z2878,Z2878⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4312 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u96 Z1223 96),(R (R Z5392 u90 90) u109 109),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2266 u42 42),(R Z6362 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3089 128),(R Z7340 u47 47),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4652,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1594,Z5526,Z1594,Z1594⟩,⟨Z2582,(R Z6618 u47 47),Z2582,Z2582⟩,⟨Z3465,Z7518,Z3465,Z3465⟩⟩,⟨⟨Z888,Z5129,Z888,Z888⟩,⟨Z1865,(R Z5793 u109 109),Z1865,Z1865⟩,⟨(R u117 Z2739 117),Z6904,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3725,(R (R Z7736 u31 31) u94 94),Z3725,Z3725⟩⟩,⟨⟨Z1088,Z5234,Z1088,Z1088⟩,⟨Z2046,Z6038,Z2046,Z2046⟩,⟨(R u128 Z2905 128),Z7181,(R u128 Z2905 128),(R u128 Z2905 128)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4385,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1310,(R Z5412 u90 90),Z1310,Z1310⟩,⟨(R (R Z2321 u47 47) u61 61),Z6430,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7409,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨Z1706,(R Z5563 u109 109),Z1706,Z1706⟩,⟨Z2658,(R Z6690 u47 47),Z2658,Z2658⟩,⟨Z3531,Z7567,Z3531,Z3531⟩⟩,⟨⟨Z941,(R Z5167 u109 109),Z941,Z941⟩,⟨Z1935,(R Z5822 u109 109),Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6926,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,(R Z7783 u31 31),Z3763,Z3763⟩⟩,⟨⟨Z1125,(R Z5289 u109 109),Z1125,Z1125⟩,⟨Z2071,Z6174,Z2071,Z2071⟩,⟨(R u121 Z2935 121),Z7200,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4157 u109 109)⟩⟩,⟨⟨⟨(R Z254 u14 14),Z4487,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1409,(R Z5450 u91 91),Z1409,Z1409⟩,⟨Z2465,(R Z6494 u94 94),Z2465,Z2465⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7438,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z5070,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1779,Z5585,Z1779,Z1779⟩,⟨Z2679,Z6779,Z2679,Z2679⟩,⟨Z3586,Z7641,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z989 4),Z5187,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1967,Z5844,Z1967,Z1967⟩,⟨(R u53 Z2808 53),(R Z6956 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3803,(R Z7840 u47 47),Z3803,Z3803⟩⟩,⟨⟨Z1161,(R (R Z5313 u90 90) u91 91),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6238,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7244,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4284 u90 90) u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1195,(R Z5357 u90 90),Z1195,Z1195⟩,⟨Z2238,Z6318,Z2238,Z2238⟩,⟨(R u121 Z3037 121),Z7295,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4620,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1496 u94 94),(R Z5495 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6561 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,Z7477,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R Z5098 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),Z5695,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z6835,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3649,Z7708,Z3649,Z3649⟩⟩,⟨⟨(R u117 Z1053 117),(R Z5217 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2021 103),Z5982,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2884 u64 64),(R Z7013 u47 47),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4344 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1235,(R Z5397 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2270 106),Z6382,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3097 128),(R (R Z7359 u47 47) u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u15 Z505 15),Z4660,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u96 Z1640 96),Z5531,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2602,Z6638,Z2602,Z2602⟩,⟨Z3471,(R (R Z7528 u47 47) u94 94),Z3471,Z3471⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z5134,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u53 Z1891 53),Z5798,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R Z6908 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3730,(R Z7742 u94 94),Z3730,Z3730⟩⟩,⟨⟨Z1099,Z5254,Z1099,Z1099⟩,⟨(R Z2053 u39 39),Z6054,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u57 Z2917 57),Z7188,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4392 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1343,(R Z5422 u91 91),Z1343,Z1343⟩,⟨(R u62 Z2356 62),(R Z6453 u94 94),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),Z7421,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨(R u15 Z614 15),Z4712,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1738 u42 42),Z5568,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2662,Z6716,Z2662,Z2662⟩,⟨Z3540,(R Z7593 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R Z967 u91 91),Z5172,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1945,(R Z5827 u109 109),Z1945,Z1945⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6934,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,⟨Z3780,(R (R Z7788 u31 31) u47 47),Z3780,Z3780⟩⟩,⟨⟨Z1129,Z5295,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6190,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z7213,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4167⟩⟩,⟨⟨⟨(R u78 Z269 78),Z4496,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1419 u32 32),(R Z5474 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6518,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3318,(R (R Z7444 u31 31) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z710 15),(R Z5076 u90 90),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1792 103),Z5675,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2692,Z6787,Z2692,Z2692⟩,⟨Z3594,(R Z7648 u94 94),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5194 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z5851,Z1973,Z1973⟩,⟨(R u53 Z2821 53),Z6976,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3823⟩,⟨⟨Z1169,(R (R Z5321 u90 90) u91 91),Z1169,Z1169⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7253 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32594 ok32594)
