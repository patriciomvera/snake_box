import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s21533 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131950321729620) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 963872581281824826) (lf 12550758563) (lf 12550758563)) (node (lf 5704933395) (lf 17181671523) (lf 5704933395) (lf 5704933395)) (lf 1711436586065756268)) (node (node (lf 10403029131) (lf 963869282075574300) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 1144027563506270286) (lf 101716973740197) (lf 101716973740197)) (node (lf 2089167) (lf 120958896783386) (lf 2089167) (lf 2089167)) (lf 3424565)) (node (node (lf 29139004465171) (lf 1026922976333217836) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325103) (lf 126452159529056) (lf 12819325103) (lf 12819325103)) (node (lf 1958125) (lf 1153029269094957112) (lf 1958125) (lf 1958125)) (lf 3391859)) (node (node (lf 1564827) (lf 8855401021365870575662) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 124809334964250) (lf 1663051) (lf 1663051)) (lf 958563) (lf 8926494764))) (node (node (node (lf 1597603) (lf 119855693922394) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122169894) (lf 1035930177198932026) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1540295949585891398) (lf 140750105968652) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3162371)) (node (node (lf 1171471) (lf 113255335444508) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 119853210615892) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 107598678076773038304280612) (lf 855787294031331360) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227975)) (node (node (lf 1252047976952643590) (lf 117656066375724) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 5033730115) (lf 1022401787203895308) (lf 5033730115) (lf 5033730115)) (node (lf 7584194605) (lf 140753059151976) (lf 7584194605) (lf 7584194605)) (lf 3506557)) (node (node (lf 11476983971) (lf 9372026949020989390894) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 124807187562532) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023635) (lf 1035923580733145134))) (node (node (node (lf 1237127) (lf 1080990363332509798) (lf 1237127) (lf 1237127)) (node (lf 8781505959233624260750) (lf 963882476886474828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650839) (lf 140750105985038) (lf 16577650839) (lf 16577650839)) (lf 3244303)) (node (node (lf 3288473613) (lf 117656066375708) (lf 3288473613) (lf 3288473613)) (node (lf 1515577) (lf 1144040757645852756) (lf 1515577) (lf 1515577)) (node (lf 128108608413863) (lf 990896382632509476) (lf 128108608413863) (lf 128108608413863)) (lf 3359063)) (node (node (lf 12416393365) (lf 7600896323561772761134) (lf 12416393365) (lf 12416393365)) (node (lf 1026932878448541828) (lf 1022405085873045518) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7449927759) (lf 112159246352412)) (node (node (lf 15503515811) (lf 963869284625989684) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 124809335144496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852564533) (lf 102263507550266))) (node (node (node (lf 1253509) (lf 119852807585820) (lf 1253509) (lf 1253509)) (node (lf 3959857203) (lf 113256140800078) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 7674701299961603538964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490077)) (node (node (lf 1543675923) (lf 126452159528988) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1144031961553010774) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461640) (lf 118759873708080) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424613)) (node (node (lf 18143888236557) (lf 8043708253324154880046) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899528773) (lf 1044959918052671508) (lf 4899528773) (lf 4899528773)) (lf 13577312605488510992464) (lf 139647037456412)) (node (node (lf 11879653541) (lf 9371864826031473524794) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 15235514556) (lf 62128917192783) (lf 62128917192783)) (lf 7986815033) (lf 1144026463994478599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433132551) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 981886979791339578) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14430134419) (lf 990876589812301836) (lf 14430134419) (lf 14430134419)) (lf 1720444884832141374)) (node (node (lf 13624369291) (lf 98964368424988) (lf 13624369291) (lf 13624369291)) (node (lf 101716973625493) (lf 1035941172315209806) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556703776) (lf 1044953871141371930) (lf 193520556703776) (lf 193520556703776)) (lf 3440955)) (node (node (lf 83417800140907063963435012) (lf 1144026463994478636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 17114325167) (lf 139646433460320) (lf 17114325167) (lf 17114325167)) (node (lf 1958115) (lf 140751985377336) (lf 1958115) (lf 1958115)) (lf 3408249)) (node (node (lf 855771900466610318) (lf 8412697177994545545262) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6107521091) (lf 1022408385615937568) (lf 6107521091) (lf 6107521091)) (lf 974931) (lf 810743599498428462))) (node (node (node (lf 172037) (lf 131950321729632) (lf 172037) (lf 172037)) (node (lf 97318524510375) (lf 1144016568390221882) (lf 97318524510375) (lf 97318524510375)) (node (lf 12618104419007622332438) (lf 1153029266142167052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3514795)) (node (node (lf 81605370723237347941498886) (lf 1026933971449659420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416508055) (lf 119855089664084) (lf 12416508055) (lf 12416508055)) (node (lf 128108474179749) (lf 990896382364074016) (lf 128108474179749) (lf 128108474179749)) (lf 3457357)) (node (node (lf 1253401) (lf 125351037239340) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 792710506875322380) (lf 14161600707) (lf 14161600707)) (node (lf 8389501005) (lf 140752253861950) (lf 8389501005) (lf 8389501005)) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 837768493180338228) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793849485) (lf 124809335046180) (lf 121509793849485) (lf 121509793849485)) (lf 1859763) (lf 95665833492487))) (node (node (node (lf 204817) (lf 126452159528967) (lf 204817) (lf 204817)) (node (lf 3288719377) (lf 8486484170782192386124) (lf 3288719377) (lf 3288719377)) (node (lf 14564376728) (lf 990876590349172756) (lf 14564376728) (lf 14564376728)) (lf 3195157)) (node (node (lf 5436219409) (lf 1035947767908483100) (lf 5436219409) (lf 5436219409)) (node (lf 466969) (lf 981902372954128470) (lf 466969) (lf 466969)) (node (lf 1908841) (lf 1153018272770555942) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 14564139161) (lf 837765194645454894) (lf 14564139161) (lf 14564139161)) (node (lf 98530627489893313900199942) (lf 1022425976594284558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449731119) (lf 117656804573212)) (node (node (lf 2751782949) (lf 98964368785460) (lf 2751782949) (lf 2751782949)) (node (lf 12322920481182758551622) (lf 124807187726392) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2023543) (lf 1144016568860000314))) (node (node (node (lf 1384593) (lf 8321859612) (lf 1384593) (lf 1384593)) (node (lf 1482931) (lf 1144027563506171982) (lf 1482931) (lf 1482931)) (node (lf 14832845004) (lf 140752253517844) (lf 14832845004) (lf 14832845004)) (lf 3309861)) (node (node (lf 3422773267) (lf 139646433460252) (lf 3422773267) (lf 3422773267)) (node (lf 12685099188) (lf 1144034160576036954) (lf 12685099188) (lf 12685099188)) (node (lf 1080992019110232232) (lf 972881984928333872) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424615)) (node (node (lf 10805797015) (lf 927837189072076846) (lf 10805797015) (lf 10805797015)) (node (lf 7047028805) (lf 1022407285433204758) (lf 7047028805) (lf 7047028805)) (lf 141303419347177) (lf 102263507337260)) (node (node (lf 15637815465) (lf 8486430117691059191866) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595533) (lf 124809335308356) (lf 132505178595533) (lf 132505178595533)) (lf 206715971502136) (lf 113258623926350)))) (node (node (node (node (lf 1597573) (lf 1035945570965700694) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 9371927876426256826426) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 6493992581253686394892) (lf 46734814781461) (lf 46734814781461)) (lf 17249067199)) (node (node (lf 42334217707533) (lf 927853678659469340) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702859460773) (lf 1144027563506499662) (lf 134702859460773) (lf 134702859460773)) (node (lf 843875) (lf 846773497706709024) (lf 843875) (lf 843875)) (lf 3375425)) (node (node (lf 810731505810817156) (lf 119852807913516) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325409) (lf 9372026978707803340900) (lf 4228325409) (lf 4228325409)) (node (lf 1859755) (lf 140750240579646) (lf 1859755) (lf 1859755)) (lf 3506553)) (node (node (lf 6509830169) (lf 1080959575597514798) (lf 6509830169) (lf 6509830169)) (node (lf 13758980235) (lf 1022425977802244128) (lf 13758980235) (lf 13758980235)) (lf 679987) (lf 927837189810274350))) (node (node (node (lf 1220741) (lf 1035953267681312868) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 927853681746493516) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384919) (lf 140752253452300) (lf 14564384919) (lf 14564384919)) (lf 3211529)) (node (node (lf 13892968591) (lf 119852807913500) (lf 13892968591) (lf 13892968591)) (node (lf 16577454247) (lf 131948912312404) (lf 16577454247) (lf 16577454247)) (node (lf 9003074083391570215076) (lf 140751985180704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 2214797333) (lf 1035953265466703916) (lf 2214797333) (lf 2214797333)) (node (lf 55530505150531) (lf 124807187365900) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177933) (lf 140752253927494) (lf 16175177933) (lf 16175177933)) (lf 3539327)) (node (node (lf 1026913085091496068) (lf 927840485727911988) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130306155323533) (lf 1022425978204897318) (lf 130306155323533) (lf 130306155323533)) (lf 1024117) (lf 98964972666932))) (node (node (node (lf 598057) (lf 139646903238780) (lf 598057) (lf 598057)) (node (lf 132503030849705) (lf 1144026463994642508) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 6493992585651732906004) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 14026940559) (lf 126450683084828) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 117656066457686) (lf 1531963) (lf 1531963)) (node (lf 7047274569) (lf 140750106181670) (lf 7047274569) (lf 7047274569)) (lf 3539291)) (node (node (lf 10404224881745549475850) (lf 7600977388355065577518) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 127008023044291) (lf 1044959917650018318) (lf 127008023044291) (lf 127008023044291)) (lf 16175194287) (lf 125353386082332)) (node (node (lf 3825541157) (lf 1080962874937835572) (lf 3825541157) (lf 3825541157)) (node (lf 14027448463) (lf 140752723574840) (lf 14027448463) (lf 14027448463)) (lf 8523800679) (lf 112159112298572))) (node (node (node (lf 1646761) (lf 95663149137948) (lf 1646761) (lf 1646761)) (node (lf 1466531) (lf 963883578277150798) (lf 1466531) (lf 1466531)) (node (lf 17114554583) (lf 140750106050582) (lf 17114554583) (lf 17114554583)) (lf 3260711)) (node (node (lf 14161191059) (lf 981880382318559276) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1035947769384976474) (lf 1564735) (lf 1564735)) (node (lf 1007725) (lf 1153035865627951152) (lf 1007725) (lf 1007725)) (lf 3457387)) (node (node (lf 12819112087) (lf 1026916379263664174) (lf 12819112087) (lf 12819112087)) (node (lf 14564270279) (lf 1022431474689376278) (lf 14564270279) (lf 14564270279)) (lf 141303419314353) (lf 117656670355500)) (node (node (lf 3020251171) (lf 981886979388637242) (lf 3020251171) (lf 3020251171)) (node (lf 941365585509941392) (lf 140752723689542) (lf 941365585509941392) (lf 941365585509941392)) (lf 1007675) (lf 1080977169327194190)))) (node (node (node (node (lf 1335435) (lf 119855693693018) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 102262903668794) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308434414017740820) (lf 1153018271025725452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2105598)) (node (node (lf 79174300680324) (lf 1026932871938015260) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759972) (lf 1035945568885194836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859747) (lf 1153018272367902752) (lf 1859747) (lf 1859747)) (lf 3195205)) (node (node (lf 98966248267908) (lf 8322187308) (lf 98966248267908) (lf 98966248267908)) (node (lf 175926021652512) (lf 1144040757646032998) (lf 175926021652512) (lf 175926021652512)) (node (lf 1941613) (lf 140751448539216) (lf 1941613) (lf 1941613)) (lf 3391869)) (node (node (lf 2617548835) (lf 9371972905825460846638) (lf 2617548835) (lf 2617548835)) (node (lf 14698504331) (lf 1044959918857977888) (lf 14698504331) (lf 14698504331)) (lf 2007267) (lf 981880385204600878))) (node (node (node (lf 188423) (lf 1144039658134208517) (lf 188423) (lf 188423)) (node (lf 131403384938639) (lf 112156629172300) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 7674638246268285353998) (lf 14430134471) (lf 14430134471)) (lf 3178765)) (node (node (lf 2214731791) (lf 131948912214044) (lf 2214731791) (lf 2214731791)) (node (lf 1107989974287270038) (lf 125352647884884) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 108203214782563847118798886) (lf 1153018272636338212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 10805780631) (lf 131949717749804) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 124809334849548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523751535) (lf 140753059414120) (lf 8523751535) (lf 8523751535)) (lf 95666571690012)) (node (node (lf 10846892702916925472774) (lf 1144013269855010868) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8117504253868195217548) (lf 124807187660848) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8389566565) (lf 1035926879268028468))) (node (node (node (lf 1253511) (lf 112155286667292) (lf 1253511) (lf 1253511)) (node (lf 131953275027600) (lf 9372026965513663807564) (lf 131953275027600) (lf 131953275027600)) (node (lf 12765696388194831515674) (lf 1153018271562596372) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326231)) (node (node (lf 11879587985) (lf 1080989262411497500) (lf 11879587985) (lf 11879587985)) (node (lf 11585104751532957843482) (lf 1035945570361720918) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258185) (lf 1153022671488221232) (lf 7047258185) (lf 7047258185)) (lf 3440993)) (node (node (lf 12550627467) (lf 918829989817319470) (lf 12550627467) (lf 12550627467)) (node (lf 8486466154191170060422) (lf 1022407285298987028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718415) (lf 131950455947292)) (node (node (lf 11342766245) (lf 8043699252721969889338) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 124808529936464) (lf 1712209) (lf 1712209)) (lf 2089207) (lf 112159112527948))) (node (node (node (lf 1812045835) (lf 95665833492508) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 9371927887421373104206) (lf 1482805) (lf 1482805)) (node (lf 2089179) (lf 846773497304055834) (lf 2089179) (lf 2089179)) (lf 3522861)) (node (node (lf 12013756563) (lf 1144009971319816236) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 1144034160576266330) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 118759873773624) (lf 909355) (lf 909355)) (lf 3441009)) (node (node (lf 1564833) (lf 1144009971320127534) (lf 1564833) (lf 1564833)) (node (lf 15638012101) (lf 140752723296278) (lf 15638012101) (lf 15638012101)) (lf 9445818464107210014896) (lf 125353386082348)) (node (node (lf 3959775267) (lf 1080966172667183162) (lf 3959775267) (lf 3959775267)) (node (lf 1080978823225868432) (lf 15235514584) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1711436586065756268) (lf 119855693643860))))) (node (node (node (node (node (lf 286731) (lf 8926494804) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 8486466146488078221370) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 140753059471464) (lf 6107619411) (lf 6107619411)) (lf 2089087)) (node (node (lf 11476770955) (lf 981883680853491740) (lf 11476770955) (lf 11476770955)) (node (lf 103915996995733) (lf 8486529207877977800782) (lf 103915996995733) (lf 103915996995733)) (node (lf 139652608213198) (lf 140750106083354) (lf 139652608213198) (lf 139652608213198)) (lf 3522869)) (node (node (lf 46732801122323) (lf 102262903357484) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551866543) (lf 1144040757645852768) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941731) (lf 972886383511781432) (lf 1941731) (lf 1941731)) (lf 3424627)) (node (node (lf 1237135) (lf 963865986091106350) (lf 1237135) (lf 1237135)) (node (lf 5302231115) (lf 1044959918455324698) (lf 5302231115) (lf 5302231115)) (lf 958547) (lf 9060712492))) (node (node (node (lf 7158066364012550996100) (lf 1144034161046044762) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957880799342247591950) (lf 9371981919621785370682) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1540295949585891350) (lf 7674701295563557027852) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3195139)) (node (node (lf 43433863553039) (lf 963883575726948380) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819308723) (lf 1026940568519524436) (lf 12819308723) (lf 12819308723)) (node (lf 107598678076771388835266596) (lf 120958896832544) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 1237139) (lf 119853210615852) (lf 1237139) (lf 1237139)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 8389501029) (lf 120960776126526) (lf 8389501029) (lf 8389501029)) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 1144009971320455214) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124496039062568972) (lf 936838889090973732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023603) (lf 1080959577006932014))) (node (node (node (lf 1368199) (lf 1080990363466727526) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 963882478765523020) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 7674701296663068655630) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260687)) (node (node (lf 5435957261) (lf 1144031961552699420) (lf 5435957261) (lf 5435957261)) (node (lf 3825639465) (lf 131949717749844) (lf 3825639465) (lf 3825639465)) (node (lf 9076870068535266394310) (lf 1044953871812460580) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408215)) (node (node (lf 14563877013) (lf 837765193840148526) (lf 14563877013) (lf 14563877013)) (node (lf 1026932878649892996) (lf 1022407284896333838) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927727) (lf 113258623778844)) (node (node (lf 15503581351) (lf 981883681256456244) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1044959919931719728) (lf 1695823) (lf 1695823)) (lf 7852433461) (lf 963872583899070522))) (node (node (node (lf 1384581) (lf 6442811420) (lf 1384581) (lf 1384581)) (node (lf 3959840803) (lf 1026933971449708622) (lf 3959840803) (lf 3959840803)) (node (lf 14832845004) (lf 120960775782420) (lf 14832845004) (lf 14832845004)) (lf 3178785)) (node (node (lf 1812111379) (lf 1144040757645852700) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1035947767908532314) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1080992019110461608) (lf 120958896963632) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3457381)) (node (node (lf 15944730714125) (lf 927837187193028654) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436416071) (lf 140752723279892) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510992432) (lf 95666437472300)) (node (node (lf 12416524453) (lf 927843783457488954) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192781) (lf 127558584074344) (lf 62128917192781) (lf 62128917192781)) (lf 206716105818216) (lf 1144026464598868044)))) (node (node (node (node (lf 1138821) (lf 139647037456468) (lf 1138821) (lf 1138821)) (node (lf 90673421184014633310388236) (lf 8486484160886587736122) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698569923) (lf 1153006176397639692) (lf 14698569923) (lf 14698569923)) (lf 1720444884832075838)) (node (node (lf 7453250302387237781643) (lf 1144013269854748700) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 9371981930616901648462) (lf 134702591025317) (lf 134702591025317)) (node (lf 193520556703776) (lf 140751985131546) (lf 193520556703776) (lf 193520556703776)) (lf 3473723)) (node (node (lf 83418980732527781374738436) (lf 113255335444524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2089151) (lf 1035953266943115364) (lf 2089151) (lf 2089151)) (node (lf 1958091) (lf 140752253812792) (lf 1958091) (lf 1958091)) (lf 3424633)) (node (node (lf 1318945) (lf 8486484154289517969454) (lf 1318945) (lf 1318945)) (node (lf 13893214411) (lf 1022413883174158368) (lf 13893214411) (lf 13893214411)) (lf 974899) (lf 837765197128482862))) (node (node (node (lf 303109) (lf 8926494816) (lf 303109) (lf 303109)) (node (lf 105015240155307) (lf 927853679062138956) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564384979) (lf 120960775716876) (lf 14564384979) (lf 14564384979)) (lf 3547567)) (node (node (lf 9961593105863866925062) (lf 113258019799068) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16577405095) (lf 1144034160575987796) (lf 16577405095) (lf 16577405095)) (node (lf 9003074085041039229124) (lf 1153025968949411872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3490125)) (node (node (lf 1677910037) (lf 131948912312364) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 1022413881831981068) (lf 14161633475) (lf 14161633475)) (node (lf 8389500973) (lf 1044953873959944260) (lf 8389500973) (lf 8389500973)) (lf 3441023)) (node (node (lf 88255274414891845003001860) (lf 837768495059386420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121510062301381) (lf 1044959919126413348) (lf 121510062301381) (lf 121510062301381)) (lf 1728691) (lf 1144009971790233646))) (node (node (node (lf 335889) (lf 1144040758115811430) (lf 335889) (lf 335889)) (node (lf 7583703087) (lf 981896877275037772) (lf 7583703087) (lf 7583703087)) (node (lf 119311374549144) (lf 1153006176934510612) (lf 119311374549144) (lf 119311374549144)) (lf 3227925)) (node (node (lf 9731956877) (lf 1080983764853276700) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 8412697199984778100822) (lf 12416622761) (lf 12416622761)) (node (lf 62129454243941) (lf 972878685722312742) (lf 62129454243941) (lf 62129454243941)) (lf 3440987)) (node (node (lf 1269787) (lf 8855274920576303972398) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 936826794463068174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194343) (lf 119855693643804)) (node (node (lf 3288670247) (lf 1144013269855109172) (lf 3288670247) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 124809066774584) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1040503) (lf 927853682350473292))) (node (node (node (lf 1646737) (lf 139646432804892) (lf 1646737) (lf 1646737)) (node (lf 12550840499) (lf 963883576398102606) (lf 12550840499) (lf 12550840499)) (node (lf 14832845004) (lf 846773497035620374) (lf 14832845004) (lf 14832845004)) (lf 3162407)) (node (node (lf 10134659219) (lf 927837185984806956) (lf 10134659219) (lf 10134659219)) (node (lf 12685099188) (lf 8486529214475047567450) (lf 12685099188) (lf 12685099188)) (node (lf 1080992018976014504) (lf 1153025970023153712) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457383)) (node (node (lf 10805797007) (lf 963865983540953134) (lf 10805797007) (lf 10805797007)) (node (lf 7047094345) (lf 1022408384944848918) (lf 7047094345) (lf 7047094345)) (lf 132507057856721) (lf 112159112134700)) (node (node (lf 15637881001) (lf 8855364999165921312826) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579145) (lf 140752723673156) (lf 132505178579145) (lf 132505178579145)) (lf 1024123) (lf 1026933973664432206)))) (node (node (node (node (lf 1138823) (lf 117656670666838) (lf 1138823) (lf 1138823)) (node (lf 34637904994347) (lf 1026922976333529146) (lf 34637904994347) (lf 34637904994347)) (node (lf 1531287650685304900) (lf 846766899294666764) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 9445881521099734106302)) (node (node (lf 42334217805837) (lf 112155823800348) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460757) (lf 981902372551442516) (lf 134702859460757) (lf 134702859460757)) (node (lf 1876195) (lf 7231916398394055458848) (lf 1876195) (lf 1876195)) (lf 3408193)) (node (node (lf 83572884127876) (lf 6443139116) (lf 83572884127876) (lf 83572884127876)) (node (lf 4228259873) (lf 1144039658134405220) (lf 4228259873) (lf 4228259873)) (node (lf 2056363) (lf 140750643232836) (lf 2056363) (lf 2056363)) (lf 3187075)) (node (node (lf 6509830161) (lf 95665833902126) (lf 6509830161) (lf 6509830161)) (node (lf 13893198019) (lf 1022431475360464928) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586) (lf 95666437783598))) (node (node (node (lf 1351813) (lf 1080989263820882020) (lf 1351813) (lf 1351813)) (node (lf 105015240155279) (lf 9371873843126332932172) (lf 105015240155279) (lf 105015240155279)) (node (lf 135804250415303) (lf 7674584203072756809742) (lf 135804250415303) (lf 135804250415303)) (lf 3227913)) (node (node (lf 7600842263877932630150) (lf 6443139100) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577257623) (lf 8322285652) (lf 16577257623) (lf 16577257623)) (node (lf 1892455) (lf 140752253616160) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 3825410069) (lf 125352647884844) (lf 3825410069) (lf 3825410069)) (node (lf 55531042021443) (lf 1022425976460066828) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676941) (lf 140752254009424) (lf 15906676941) (lf 15906676941)) (lf 95666437472263)) (node (node (lf 8412526037914533249156) (lf 963869282075836468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793800333) (lf 124809335062566) (lf 121509793800333) (lf 121509793800333)) (lf 958565) (lf 963869285229969460))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456508) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318457376912) (lf 1035940072803582028) (lf 97318457376912) (lf 97318457376912)) (node (lf 1558312547387064394) (lf 846766899831537684) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3227927)) (node (node (lf 10805715085) (lf 8322285596) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115739) (lf 1144031961552781398) (lf 34638576115739) (lf 34638576115739)) (node (lf 7047274537) (lf 1153025969352065062) (lf 7047274537) (lf 7047274537)) (lf 3318163)) (node (node (lf 10404368996933625331722) (lf 918829987132964910) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 127008023109831) (lf 140752723230734) (lf 127008023109831) (lf 127008023109831)) (lf 17114718439) (lf 126452763508764)) (node (node (lf 7046766629) (lf 1144013269855338548) (lf 7046766629) (lf 7046766629)) (node (lf 13893198023) (lf 124807321976894) (lf 13893198023) (lf 13893198023)) (lf 8523800663) (lf 1026932874152804428))) (node (node (node (lf 7379454317793767374980) (lf 963865983540641820) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466515) (lf 9371909873022863589454) (lf 1466515) (lf 1466515)) (node (lf 1794263) (lf 140752253534230) (lf 1794263) (lf 1794263)) (lf 3309863)) (node (node (lf 10403111059) (lf 95663954444332) (lf 10403111059) (lf 10403111059)) (node (lf 4228341807) (lf 9371981937213971415130) (lf 4228341807) (lf 4228341807)) (node (lf 893003) (lf 140751985311792) (lf 893003) (lf 893003)) (lf 3285391)) (node (node (lf 1319063) (lf 1035923578652622894) (lf 1319063) (lf 1319063)) (node (lf 15638012103) (lf 124809066496022) (lf 15638012103) (lf 15638012103)) (lf 132506789224625) (lf 119855693643820)) (node (node (lf 3959791659) (lf 102261024522298) (lf 3959791659) (lf 3959791659)) (node (lf 8855378520966094717072) (lf 124809066971216) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2089211) (lf 113258624155726)))) (node (node (node (node (lf 1597579) (lf 1026940570734198874) (lf 1597579) (lf 1597579)) (node (lf 34637770743823) (lf 1144016568389992506) (lf 34637770743823) (lf 34637770743823)) (node (lf 12544308434414017740820) (lf 990893082486964236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249059056)) (node (node (lf 918813498284261508) (lf 1035940071326973980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 1080981565829988436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 972878685319659552) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 1237015) (lf 139646433132588) (lf 1237015) (lf 1237015)) (node (lf 175926021586976) (lf 1144046255204171888) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584194661) (lf 14765719740) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 3422871587) (lf 1035923580129165358) (lf 3422871587) (lf 3422871587)) (node (lf 1679437) (lf 140752723378208) (lf 1679437) (lf 1679437)) (lf 2007251) (lf 981880385338818606))) (node (node (node (lf 319495) (lf 1144039658604183652) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 112158508220492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134423) (lf 1153018271159943182) (lf 14430134423) (lf 14430134423)) (lf 3195149)) (node (node (lf 3288473615) (lf 8322187292) (lf 3288473615) (lf 3288473615)) (node (lf 1107986675349635222) (lf 1144039658134208596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 108203214782563297027211302) (lf 120958896865316) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473749)) (node (node (lf 12416393367) (lf 1144046255204073516) (lf 12416393367) (lf 12416393367)) (node (lf 918844288368394372) (lf 1044959917515800588) (lf 918844288368394372) (lf 918844288368394372)) (lf 7584211023) (lf 98964972404764)) (node (node (lf 88859811084653856798556166) (lf 8043744285419708792884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 138001327194160) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566549) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 113254932512796) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 1144026463994871884) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14832853203) (lf 972878684514353172) (lf 14832853203) (lf 14832853203)) (lf 3162395)) (node (node (lf 14027071633) (lf 125352647884828) (lf 14027071633) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 9371981935014948159574) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047258153) (lf 882808892869345328) (lf 7047258153) (lf 7047258153)) (lf 3473761)) (node (node (lf 14698373275) (lf 9371864819434403758126) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489772093574) (lf 124807187431444) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718383) (lf 8926494748)) (node (node (lf 11879653543) (lf 918836585008037946) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 14497054819) (lf 53331750412365) (lf 53331750412365)) (lf 16577781975) (lf 112159246745676))) (node (node (node (lf 1812062219) (lf 1144009971319816220) (lf 1812062219) (lf 1812062219)) (node (lf 31339638464533) (lf 1035941170838765646) (lf 31339638464533) (lf 31339638464533)) (node (lf 17114521807) (lf 990888685379911706) (lf 17114521807) (lf 17114521807)) (lf 3359023)) (node (node (lf 14161240211) (lf 98962489376812) (lf 14161240211) (lf 14161240211)) (node (lf 12819325103) (lf 1035953265466703968) (lf 12819325103) (lf 12819325103)) (node (lf 811083) (lf 120958897029176) (lf 811083) (lf 811083)) (lf 3457393)) (node (node (lf 1269911) (lf 8043744282121173909550) (lf 1269911) (lf 1269911)) (node (lf 14564335817) (lf 1022405086678351898) (lf 14564335817) (lf 14564335817)) (lf 8892402629997261095088) (lf 126452763508780)) (node (node (lf 11745452195) (lf 102262903570490) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 127558584303720) (lf 1728595) (lf 1728595)) (lf 1711436586065756268) (lf 8926265428))))) (node (node (node (node (node (lf 548875) (lf 139646433132549) (lf 548875) (lf 548875)) (node (lf 837765199679471754) (lf 8855401027962940342330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698602707) (lf 990873291277369356) (lf 14698602707) (lf 14698602707)) (lf 1720444884832141422)) (node (node (lf 13624254603) (lf 1026919677798285340) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1026933973060452430) (lf 103916265447573) (lf 103916265447573)) (node (lf 23623114832) (lf 990896381961420826) (lf 23623114832) (lf 23623114832)) (lf 3359035)) (node (node (lf 46731190542357) (lf 112155823800364) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 131949717749856) (lf 17114325179) (lf 17114325179)) (node (lf 1941707) (lf 1153035866164822072) (lf 1941707) (lf 1941707)) (lf 3252619)) (node (node (lf 1564823) (lf 9371909855430677545006) (lf 1564823) (lf 1564823)) (node (lf 6107537483) (lf 140752723329050) (lf 6107537483) (lf 6107537483)) (lf 958515) (lf 139646903238700))) (node (node (node (lf 1089541) (lf 125353251864672) (lf 1089541) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 1080966173472718906) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104419007622332438) (lf 990896381021896716) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326211)) (node (node (lf 9961448974183116652550) (lf 981897974504865820) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819308695) (lf 1035947767908483156) (lf 12819308695) (lf 12819308695)) (node (lf 134705812644037) (lf 140750106132512) (lf 134705812644037) (lf 134705812644037)) (lf 3342663)) (node (node (lf 14429642899) (lf 1026940568519524396) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 7315693645) (lf 1044953873557291070) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 1351717) (lf 837768492375031860) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 936838890701586468) (lf 121510062301387) (lf 121510062301387)) (lf 2056419) (lf 1080959577141149742))) (node (node (node (lf 1630343) (lf 126452159528965) (lf 1630343) (lf 1630343)) (node (lf 3288719405) (lf 9371909871923351961676) (lf 3288719405) (lf 3288719405)) (node (lf 14564376776) (lf 1153025967741452302) (lf 14564376776) (lf 14564376776)) (lf 3326223)) (node (node (lf 3288604689) (lf 119853210615836) (lf 3288604689) (lf 3288604689)) (node (lf 466997) (lf 1144046255204073556) (lf 466997) (lf 466997)) (node (lf 9076870068535266394278) (lf 140752253648932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599)) (node (node (lf 12416458905) (lf 7896044228741662457902) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 1022408384407977998) (lf 1630279) (lf 1630279)) (lf 8523735119) (lf 113258757996572)) (node (node (lf 8486285992611741450374) (lf 981883683135504436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139599) (lf 140752723509296) (lf 44535523139599) (lf 44535523139599)) (lf 16443547829) (lf 1080966174076698682))) (node (node (node (lf 1646725) (lf 125351036813340) (lf 1646725) (lf 1646725)) (node (lf 3959840787) (lf 1080977167783460942) (lf 3959840787) (lf 3959840787)) (node (lf 14832845004) (lf 1044953870738718740) (lf 14832845004) (lf 14832845004)) (lf 3211553)) (node (node (lf 3422724115) (lf 131949717749788) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 1080983764853325914) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8855486620552901755048) (lf 1044938479454978096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506533)) (node (node (lf 18143888187405) (lf 8486430111093989425198) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028807) (lf 1022401787874983958) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510795824) (lf 95666571690028)) (node (node (lf 15637749925) (lf 7896134307331279798330) (lf 15637749925) (lf 15637749925)) (node (lf 101553310987325458780586000) (lf 17181728956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1693418338862825528) (lf 113258623828046)))) (node (node (node (node (lf 1204357) (lf 981902375437156438) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 8855419042361449857082) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 990879888347234316) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529086)) (node (node (lf 1155085) (lf 1035930175722176540) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 1080977168588996686) (lf 134702591025301) (lf 134702591025301)) (node (lf 193520556703776) (lf 140752253567002) (lf 193520556703776) (lf 193520556703776)) (lf 3522875)) (node (node (lf 83418980840614172431630340) (lf 981897974504865836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 17114325167) (lf 9371981942711529554020) (lf 17114325167) (lf 17114325167)) (node (lf 1958059) (lf 118760008024126) (lf 1958059) (lf 1958059)) (lf 3449251)) (node (node (lf 2214830097) (lf 981880384600621102) (lf 2214830097) (lf 2214830097)) (node (lf 13758980291) (lf 1022418281220735008) (lf 13758980291) (lf 13758980291)) (lf 811091) (lf 918829990421299246))) (node (node (node (lf 565253) (lf 139646903238752) (lf 565253) (lf 565253)) (node (lf 97318524510351) (lf 7896134317226884448332) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384967) (lf 1044953870201847820) (lf 14564384967) (lf 14564384967)) (lf 3383707)) (node (node (lf 13892722831) (lf 1144027563506122780) (lf 13892722831) (lf 13892722831)) (node (lf 16577405079) (lf 125351037239380) (lf 16577405079) (lf 16577405079)) (node (lf 9003074085041039229092) (lf 1153029267484344352) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457359)) (node (node (lf 2214797335) (lf 8322285612) (lf 2214797335) (lf 2214797335)) (node (lf 8338874188302428700867) (lf 792710508485935116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 140752253911108) (lf 7315497005) (lf 7315497005)) (lf 3473791)) (node (node (lf 125906229436579) (lf 927840484922605620) (lf 125906229436579) (lf 125906229436579)) (node (lf 130306960662733) (lf 140752723410980) (lf 130306960662733) (lf 130306960662733)) (lf 9224480056518695862450) (lf 1144009971319816199))) (node (node (node (lf 335897) (lf 131950321827952) (lf 335897) (lf 335897)) (node (lf 7583703085) (lf 9371927886321861476428) (lf 7583703085) (lf 7583703085)) (node (lf 119311374549144) (lf 990879888884105236) (lf 119311374549144) (lf 119311374549144)) (lf 3277077)) (node (node (lf 10805715087) (lf 119855089664028) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 8486484176279750525014) (lf 12416622745) (lf 12416622745)) (node (lf 7047274597) (lf 118759873626150) (lf 7047274597) (lf 7047274597)) (lf 3473755)) (node (node (lf 50031738724379) (lf 837765196524503086) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114734831) (lf 119855827861532)) (node (node (lf 3825541159) (lf 9371972909123995729972) (lf 3825541159) (lf 3825541159)) (node (lf 14027448519) (lf 124809335210040) (lf 14027448519) (lf 14027448519)) (lf 974951) (lf 112159112200268))) (node (node (node (lf 1384601) (lf 810743593928343580) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 8412679181188222074958) (lf 12148170899) (lf 12148170899)) (node (lf 1810636) (lf 1153018271696814102) (lf 1810636) (lf 1810636)) (lf 3211559)) (node (node (lf 10403094675) (lf 95663149137964) (lf 10403094675) (lf 10403094675)) (node (lf 1548474) (lf 1026940570130219098) (lf 1548474) (lf 1548474)) (node (lf 909421) (lf 1153029268558086192) (lf 909421) (lf 909421)) (lf 3359083)) (node (node (lf 1319067) (lf 981880382318870574) (lf 1319067) (lf 1319067)) (node (lf 13490512069) (lf 1022418280549646358) (lf 13490512069) (lf 13490512069)) (lf 141303419347121) (lf 113258623778860)) (node (node (lf 1400875) (lf 927843786141843514) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 124809066889286) (lf 132505178579089) (lf 132505178579089)) (lf 1040507) (lf 1035941172919189582)))) (node (node (node (node (lf 1204359) (lf 117656066375687) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 1035930175722487866) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531270608053633044) (lf 846773496364531724) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249059056)) (node (node (lf 81000833945388945089052676) (lf 963882476215304220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 117654187327572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892579) (lf 990888685782564896) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 810731505810817156) (lf 125351037141036) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825606689) (lf 1080990362728530022) (lf 3825606689) (lf 3825606689)) (node (lf 1663147) (lf 140750777450566) (lf 1663147) (lf 1663147)) (lf 3219847)) (node (node (lf 10625756950164750401552) (lf 1144009971320225838) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13893197963) (lf 124809066577952) (lf 13893197963) (lf 13893197963)) (lf 2023669) (lf 963865986695086126))) (node (node (node (lf 1613957) (lf 125353252061284) (lf 1613957) (lf 1613957)) (node (lf 131403519221903) (lf 963882476215369804) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441649815) (lf 1153012773601722382) (lf 119311441649815) (lf 119311441649815)) (lf 3260681)) (node (node (lf 1187857) (lf 125351037141020) (lf 1187857) (lf 1187857)) (node (lf 855785096216887446) (lf 139646433230932) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 57731273252903) (lf 6789194542823244169252) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 3825475609) (lf 1144039658134208556) (lf 3825475609) (lf 3825475609)) (node (lf 55531042054213) (lf 1022431474018287628) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 17181671640) (lf 1957999) (lf 1957999)) (lf 9060057116)) (node (node (lf 1026919682161262724) (lf 981883680853753908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629901) (lf 1044959919260631078) (lf 130306960629901) (lf 130306960629901)) (lf 958549) (lf 98964972765236))) (node (node (node (lf 1106053) (lf 95660598984732) (lf 1106053) (lf 1106053)) (node (lf 131953275027624) (lf 9371981929517390020684) (lf 131953275027624) (lf 131953275027624)) (node (lf 1558312547387064346) (lf 846773496901402644) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3277079)) (node (node (lf 11879456909) (lf 139646433230876) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 1026938371106963542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7584161893) (lf 846777896827027504) (lf 7584161893) (lf 7584161893)) (lf 3375457)) (node (node (lf 10404369013426299748362) (lf 8043699246124900122670) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7896134315035445444742) (lf 1022401787740766228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911055) (lf 126452897726492)) (node (node (lf 7046832169) (lf 7600977394952135344186) (lf 7046832169) (lf 7046832169)) (node (lf 13893165199) (lf 138001461510206) (lf 13893165199) (lf 13893165199)) (lf 7986798679) (lf 1035940073407561804))) (node (node (node (lf 1138699) (lf 981880382318559260) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 981897974907617358) (lf 12550824099) (lf 12550824099)) (node (lf 17114554575) (lf 990879889286758426) (lf 17114554575) (lf 17114554575)) (lf 3375405)) (node (node (lf 12013723795) (lf 1026916379263352876) (lf 12013723795) (lf 12013723795)) (node (lf 8523341883) (lf 1080983765658763354) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 140752253747248) (lf 892971) (lf 892971)) (lf 3375473)) (node (node (lf 12819112079) (lf 1080959575597416494) (lf 12819112079) (lf 12819112079)) (node (lf 14027399365) (lf 124809334931478) (lf 14027399365) (lf 14027399365)) (lf 141303419117745) (lf 8926265388)) (node (node (lf 3020251147) (lf 1026922976333430842) (lf 3020251147) (lf 3020251147)) (node (lf 1080978823360118928) (lf 124809335406672) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056411) (lf 113258019799047)))) (node (node (node (node (lf 1335443) (lf 1035947769988956250) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 1026922977944174650) (lf 34637770711055) (lf 34637770711055)) (node (lf 1531287650685190164) (lf 1153022669072302092) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 17249059056)) (node (node (lf 112159649513604) (lf 112158508154908) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002839869819446395028) (lf 117656066375764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 57731139018789) (lf 990893083829141536) (lf 57731139018789) (lf 57731139018789)) (lf 3260741)) (node (node (lf 1252013892092182534) (lf 117654187327532) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175925618933792) (lf 1022395190134030348) (lf 175925618933792) (lf 175925618933792)) (node (lf 8389533805) (lf 17181638844) (lf 8389533805) (lf 8389533805)) (lf 3441021)) (node (node (lf 11208532131) (lf 9371981913024715604014) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 1022408385884373028) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 95666572099630))) (node (node (node (lf 581639) (lf 1144039658134208519) (lf 581639) (lf 581639)) (node (lf 8781505959783715651726) (lf 1144026463994544204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16577650887) (lf 118759873429518) (lf 16577650887) (lf 16577650887)) (lf 3244301)) (node (node (lf 5435957263) (lf 139646433132572) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974287171734) (lf 1080990361923141716) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135805324288199) (lf 140750106165284) (lf 135805324288199) (lf 135805324288199)) (lf 3490133)) (node (node (lf 14563877015) (lf 139646433460268) (lf 14563877015) (lf 14563877015)) (node (lf 8412634141899923931268) (lf 140752723214348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584210991) (lf 98965106622492)) (node (node (lf 15503532199) (lf 963869282746941492) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132620) (lf 936845486160740400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566517) (lf 98964972994612))) (node (node (node (lf 1646727) (lf 5637505052) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 963883575726997582) (lf 131953274978448) (lf 131953274978448)) (node (lf 14832853195) (lf 120958896734228) (lf 14832853195) (lf 14832853195)) (lf 3195163)) (node (node (lf 14027202705) (lf 1144039658134208540) (lf 14027202705) (lf 14027202705)) (node (lf 103916399583387) (lf 1080981566635507798) (lf 103916399583387) (lf 103916399583387)) (node (lf 7584161865) (lf 891816092124102704) (lf 7584161865) (lf 7584161865)) (lf 3490145)) (node (node (lf 981886983751221386) (lf 927837186387722286) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8486466157489704943750) (lf 124809066479636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 9060712476)) (node (node (lf 12416524455) (lf 8855355991966666555450) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 15235481788) (lf 62127843434573) (lf 62127843434573)) (lf 2023655) (lf 1144026463994478597))) (node (node (node (lf 5033385995) (lf 927840484519739420) (lf 5033385995) (lf 5033385995)) (node (lf 11363446580124630417428) (lf 1080977167783559246) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1761487) (lf 1153018271965249562) (lf 1761487) (lf 1761487)) (lf 3457327)) (node (node (lf 7748434236364146507923) (lf 963872580610506796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 1080989262411497568) (lf 1564859) (lf 1564859)) (node (lf 614443) (lf 140750106329144) (lf 614443) (lf 614443)) (lf 3482023)) (node (node (lf 12819062927) (lf 963865984212058158) (lf 12819062927) (lf 12819062927)) (node (lf 15638077641) (lf 124807187480602) (lf 15638077641) (lf 15638077641)) (lf 9445818464107209818288) (lf 131950321729580)) (node (node (lf 12550791339) (lf 1144016568389894202) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 17181728984) (lf 5839167571) (lf 5839167571)) (lf 208915598884980) (lf 125353251864660))))) (node (node (node (node (node (lf 286739) (lf 139646903238740) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 963872583160873018) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1153002877862707212) (lf 14430134467) (lf 14430134467)) (lf 14093884496544902529086)) (node (node (lf 11476885643) (lf 1035926877187244060) (lf 11476885643) (lf 11476885643)) (node (lf 134702859493557) (lf 8855473096552094679118) (lf 134702859493557) (lf 134702859493557)) (node (lf 23623114784) (lf 120960775831578) (lf 23623114784) (lf 23623114784)) (lf 3391803)) (node (node (lf 46732801187861) (lf 112156629106732) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 1144046255204073568) (lf 1564847) (lf 1564847)) (node (lf 1941675) (lf 1044953873154637880) (lf 1941675) (lf 1941675)) (lf 3375481)) (node (node (lf 1564815) (lf 981880382721572910) (lf 1564815) (lf 1564815)) (node (lf 6107553867) (lf 1022407286104293408) (lf 6107553867) (lf 6107553867)) (lf 974947) (lf 810743599364210734))) (node (node (node (lf 106501) (lf 126452763508832) (lf 106501) (lf 106501)) (node (lf 91277957943849737030778894) (lf 9372026955618059157562) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1540295949585793046) (lf 1153025967607234572) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3416479)) (node (node (lf 9961593089371192508422) (lf 113256140750876) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16577454265) (lf 1080983764853276756) (lf 16577454265) (lf 16577454265)) (node (lf 134705812644005) (lf 7674701306558673305632) (lf 134705812644005) (lf 134705812644005)) (lf 3375437)) (node (node (lf 1761431) (lf 1080983764853276716) (lf 1761431) (lf 1761431)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 140751985426494) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 55528894341157) (lf 7896044232040197341236) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724082829) (lf 124809066610724) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 95666438111278))) (node (node (node (lf 139271) (lf 126452763689062) (lf 139271) (lf 139271)) (node (lf 62125695688749) (lf 981896875395989580) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311374549144) (lf 140752253468686) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 5436088337) (lf 1026940568519524380) (lf 5436088337) (lf 5436088337)) (node (lf 466985) (lf 139646433460308) (lf 466985) (lf 466985)) (node (lf 9076870067985174806694) (lf 846773498109362214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 14563942553) (lf 8043618181331607306286) (lf 14563942553) (lf 14563942553)) (node (lf 56630687948871) (lf 1022413881966198798) (lf 56630687948871) (lf 56630687948871)) (lf 8523735087) (lf 9060384796)) (node (node (lf 1384489) (lf 1035926877187604532) (lf 1384489) (lf 1384489)) (node (lf 44535523106831) (lf 140754334122032) (lf 44535523106831) (lf 44535523106831)) (lf 16443539636) (lf 102263507877946))) (node (node (node (lf 1253521) (lf 131948911886364) (lf 1253521) (lf 1253521)) (node (lf 11289668610479358230546) (lf 113258019848270) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1810650) (lf 140751985082388) (lf 1810650) (lf 1810650)) (lf 3195173)) (node (node (lf 1812127763) (lf 1144046255204073500) (lf 1812127763) (lf 1812127763)) (node (lf 9224227823600260169882) (lf 119855089713242) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1049465172316979368) (lf 140750106263600) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359079)) (node (node (lf 1279039888305635340) (lf 8855364992568851546158) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5436416069) (lf 1022405086409916438) (lf 5436416069) (lf 5436416069)) (lf 132507192074417) (lf 98964972404780)) (node (node (lf 12416589993) (lf 927843784262795322) (lf 12416589993) (lf 12416589993)) (node (lf 101553901283135817486237712) (lf 17181925564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 206716105818168) (lf 963883578881130574)))) (node (node (node (node (lf 1335429) (lf 117656670437462) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 981886981670387770) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 981902380672499858) (lf 1153009474932572172) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249067255)) (node (node (lf 24740957921293) (lf 102262903357468) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915996881045) (lf 9372026966613175435342) (lf 103915996881045) (lf 103915996881045)) (node (lf 827491) (lf 6493992592248802672672) (lf 827491) (lf 827491)) (lf 3350935)) (node (node (lf 99516071190675) (lf 1026933971449659436) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228325425) (lf 1080989263216902244) (lf 4228325425) (lf 4228325425)) (node (lf 1859787) (lf 120959031279678) (lf 1859787) (lf 1859787)) (lf 3473785)) (node (node (lf 6509830173) (lf 9371927869829187059758) (lf 6509830173) (lf 6509830173)) (node (lf 14698520779) (lf 124807187529760) (lf 14698520779) (lf 14698520779)) (lf 811059) (lf 927837189676056622))) (node (node (node (lf 1155205) (lf 1035953267547095140) (lf 1155205) (lf 1155205)) (node (lf 105015240155303) (lf 927853679867445324) (lf 105015240155303) (lf 105015240155303)) (node (lf 16577667287) (lf 140751985016844) (lf 16577667287) (lf 16577667287)) (lf 3178761)) (node (node (lf 11745222795) (lf 117653516222492) (lf 11745222795) (lf 11745222795)) (node (lf 12819161239) (lf 126450683084884) (lf 12819161239) (lf 12819161239)) (node (lf 8707908163813707907236) (lf 120960775880736) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211601)) (node (node (lf 3825410071) (lf 139646433230892) (lf 3825410071) (lf 3825410071)) (node (lf 1613893) (lf 1022418279878557708) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 140751985492038) (lf 16175177957) (lf 16175177957)) (lf 3506559)) (node (node (lf 810740302977712260) (lf 7896134304032744914996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301325) (lf 1022413883576811558) (lf 121510062301325) (lf 121510062301325)) (lf 2007157) (lf 927840488210939956))) (node (node (node (lf 598041) (lf 1144046255673950320) (lf 598041) (lf 598041)) (node (lf 7583703057) (lf 112158508318796) (lf 7583703057) (lf 7583703057)) (node (lf 14564262040) (lf 1153009475469443092) (lf 14564262040) (lf 14564262040)) (lf 3162391)) (node (node (lf 11879456911) (lf 1144034160575987740) (lf 11879456911) (lf 11879456911)) (node (lf 101716906541208) (lf 981902374833176662) (lf 101716906541208) (lf 101716906541208)) (node (lf 7584161895) (lf 120958896881702) (lf 7584161895) (lf 7584161895)) (lf 3490139)) (node (node (lf 50031738707979) (lf 9371783754641110941742) (lf 50031738707979) (lf 50031738707979)) (node (lf 127007486173379) (lf 124809066430478) (lf 127007486173379) (lf 127007486173379)) (lf 16175194319) (lf 125353251864604)) (node (node (lf 7046766631) (lf 9371981916323250487348) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 1044959920468590648) (lf 114912858267791) (lf 114912858267791)) (lf 974935) (lf 963882479369502796))) (node (node (node (lf 1646745) (lf 927837185984806940) (lf 1646745) (lf 1646745)) (node (lf 1532083) (lf 8855401038958056620110) (lf 1532083) (lf 1532083)) (node (lf 14698602703) (lf 118759873495062) (lf 14698602703) (lf 14698602703)) (lf 3227943)) (node (node (lf 12013707411) (lf 963865983540641836) (lf 12013707411) (lf 12013707411)) (node (lf 1548468) (lf 8855473103149164445786) (lf 1548468) (lf 1548468)) (node (lf 893027) (lf 1153030368069730352) (lf 893027) (lf 893027)) (lf 3391851)) (node (node (lf 10805764239) (lf 95663954755630) (lf 10805764239) (lf 10805764239)) (node (lf 14027399367) (lf 1022425977131155478) (lf 14027399367) (lf 14027399367)) (lf 141303419314385) (lf 8926167084)) (node (node (lf 3154485291) (lf 963872580610719802) (lf 3154485291) (lf 3154485291)) (node (lf 1080978823360118984) (lf 1044959921408114758) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1007707) (lf 1080977169192976462)))) (node (node (node (node (lf 1204363) (lf 1144031962022789206) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 1080966172667281466) (lf 26941189316623) (lf 26941189316623)) (node (lf 1531287650685304852) (lf 990888684440387596) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 17249059056)) (node (node (lf 81000834017446539126980612) (lf 981896874993221660) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936804533563976614036) (lf 1026938369496236116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1859779) (lf 8560081971703559094304) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 98966046916740) (lf 131948912214060) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926021652528) (lf 9372026979807314968678) (lf 175926021652528) (lf 175926021652528)) (node (lf 9224444023323630321834) (lf 120960239239248) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3375485)) (node (node (lf 10805772432) (lf 1026916380874407982) (lf 10805772432) (lf 10805772432)) (node (lf 14698504387) (lf 124809335013408) (lf 14698504387) (lf 14698504387)) (lf 2056437) (lf 963865986829303854))) (node (node (node (lf 122887) (lf 125353386279012) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 981896874993287244) (lf 105015105872015) (lf 105015105872015)) (node (lf 135804250415255) (lf 846773496498749454) (lf 135804250415255) (lf 135804250415255)) (lf 3293449)) (node (node (lf 1140973581) (lf 126450682986524) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287270054) (lf 1035953265466703956) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 108203214782563847118798918) (lf 846773497975144484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829)) (node (node (lf 10268893333) (lf 1144040757645852716) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 124809066414092) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584211047) (lf 140753059381352) (lf 7584211047) (lf 7584211047)) (lf 95666437472284)) (node (node (lf 1368103) (lf 98962489638964) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 140752723427366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 958517) (lf 1026919680013271092))) (node (node (node (lf 1187975) (lf 98959536521244) (lf 1187975) (lf 1187975)) (node (lf 1080961229026295952) (lf 1080976069077368908) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1558312547386998810) (lf 7674638249566820237332) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3293463)) (node (node (lf 14026940557) (lf 1035953265466703900) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957909018) (lf 8855473100950141190230) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62129454227529) (lf 7674674293757002055728) (lf 62129454227529) (lf 62129454227529)) (lf 3408225)) (node (node (lf 12550627475) (lf 918829987938271278) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 1022405086275698708) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023) (lf 131950321729564)) (node (node (lf 7046897705) (lf 918836584202731578) (lf 7046897705) (lf 7046897705)) (node (lf 8781587041621250719886) (lf 124807724630084) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114783975) (lf 1080976069681348684))) (node (node (node (lf 1006739467) (lf 95663954444316) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 981897976786665550) (lf 12550824083) (lf 12550824083)) (node (lf 1794255) (lf 1153009475872096282) (lf 1794255) (lf 1794255)) (lf 3457325)) (node (node (lf 14161207443) (lf 95665833492524) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (node (lf 909387) (lf 1153049059767681072) (lf 909387) (lf 909387)) (lf 3408241)) (node (node (lf 1319055) (lf 95665833803822) (lf 1319055) (lf 1319055)) (node (lf 14564270277) (lf 1044959918186889238) (lf 14564270277) (lf 14564270277)) (lf 9445818464107210014928) (lf 125353251864620)) (node (node (lf 3959808043) (lf 1035930175722389562) (lf 3959808043) (lf 3959808043)) (node (lf 1080978823360086160) (lf 1044959922079203408) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2056379) (lf 117656670355540)))) (node (node (node (node (lf 1597587) (lf 1080983766262743130) (lf 1597587) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 8855473085556978401338) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 120958896668684) (lf 1761367) (lf 1761367)) (lf 2105584)) (node (node (lf 112159850864772) (lf 1144026463994478620) (lf 112159850864772) (lf 112159850864772)) (node (lf 9002857884217955877012) (lf 1144031961552699476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 107598678076773038304280644) (lf 1153022670414479392) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211591)) (node (node (lf 10256777027746147745798) (lf 1026938369496236076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 1022398488668962828) (lf 4765294659) (lf 4765294659)) (node (lf 7584194637) (lf 17181671612) (lf 7584194637) (lf 7584194637)) (lf 3473789)) (node (node (lf 11476967587) (lf 1080959576402952238) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 1026916381478387758))) (node (node (node (lf 1171591) (lf 1144039658738401380) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715618958) (lf 8043744298613848326220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430036119) (lf 120958896685070) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 2214731789) (lf 981902372551442460) (lf 2214731789) (lf 2214731789)) (node (lf 1107989973884518550) (lf 126452159529044) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135805324288167) (lf 7674701308757696561188) (lf 135805324288167) (lf 135805324288167)) (lf 3539285)) (node (node (lf 10805780629) (lf 7896017207143898185774) (lf 10805780629) (lf 10805780629)) (node (lf 1026930679425286276) (lf 1022399588314824718) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735143) (lf 102263641554972)) (node (node (lf 11745419427) (lf 8486466143189543338036) (lf 11745419427) (lf 11745419427)) (node (lf 8707854107422429315212) (lf 1022431476434206768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564565) (lf 1144013270325116980))) (node (node (node (lf 1187973) (lf 117653515894812) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 981897974504915022) (lf 1466419) (lf 1466419)) (node (lf 14832853147) (lf 140750106034196) (lf 14832853147) (lf 14832853147)) (lf 3244315)) (node (node (lf 1204243) (lf 1080990361923141660) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 9372026971011221946454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789404901) (lf 936852088397889584) (lf 132506789404901) (lf 132506789404901)) (lf 3514795)) (node (node (lf 18143888236565) (lf 7896134300734210031662) (lf 18143888236565) (lf 18143888236565)) (node (lf 1646665) (lf 124809334915092) (lf 1646665) (lf 1646665)) (lf 1974385) (lf 139646903238684)) (node (node (lf 15637749927) (lf 918836586887086138) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 14765490275) (lf 53331750412361) (lf 53331750412361)) (lf 2023639) (lf 1144026464464650316))) (node (node (node (lf 9597722763) (lf 98961684070428) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 113258019946574) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2089175) (lf 990893083426488346) (lf 2089175) (lf 2089175)) (lf 3277107)) (node (node (lf 1220629) (lf 102261024309292) (lf 1220629) (lf 1220629)) (node (lf 17114325179) (lf 1080990361923141728) (lf 17114325179) (lf 17114325179)) (node (lf 109412288176133264657432618) (lf 1153025970560024632) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091)) (node (node (lf 1269903) (lf 8412679163596036030510) (lf 1269903) (lf 1269903)) (node (lf 15638143177) (lf 124809066528794) (lf 15638143177) (lf 15638143177)) (lf 974965) (lf 131950455947308)) (node (node (lf 11745452171) (lf 8043744288718243676218) (lf 11745452171) (lf 11745452171)) (node (lf 6107603027) (lf 127558584336488) (lf 6107603027) (lf 6107603027)) (lf 208915598884972) (lf 126452763508820))))))
set_option maxRecDepth 524288 in
private def p21533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a415b4e3b8a4e069c1044e3984de0bf41ca4e378bde17b457c4cd38ba2174c56c4c45988a085c6694e358a8e14fc4cd4e33828e065a604c15f02ca3022718c54f07d215f26f6c2f91c611c666f687189c63151c342c5eb0d09378e2dc85230bf717ac2fd46778dfa19da65eccbd18be09ec67e4d53870e351a63bc16316f519ee6f1867a8cb7196c0a845fd8bd617f2627c1f71aa5303e6278c0f02c631da6c5c40308a91a162fd8d8b0d091ab637e86ac9c5f0bdc17a878a9c5b1c8c31583169c570bb414f4e17848a385a714c50d0af9389e393867a9c4b07245da4e23845a08cc1734e2183fa0bec1204e1f80be018c1294e1d8a9a184a629c0310066041c1778c529c37152c2624e199ac61a4270bc1ef04411b1e36387270daa1212371c6fd0dc518ce382863300a5382670480528dc31b84386871c845f08bc0e2464f8e26193a706c1451c191c0638d87010b25192638a86489b03038408f463b9b0218ea70ac04100860afa381c70d0e06164a31fc7130c7d384e38a863a9c23061415d4e0f824e0aea706c0d900e5382e02080430575382631987050d61381e2fb82ec9c0b00fc1204e03907620fc0394e0181a201ca6a1cd43062d37fe0a480729bfb154411e4dfb825e108a300cd470b7618026fcc52b0bfd37062f9855b1b8137de34686970da11a562f985d70aa6184a0fcc6950d8d06a60f981f903511b1638686c49beb1a5c34646eb8dfa1baa392c24504491a1639286850c0f17b4303858b05a937ce36b84869be3358c38b4def8806114a6f6c71b0dad361e2488d869bd7174429f86049bd30d1c25b4dab8dba36aa6f3c1e7059d0e8e04983370745379621f82be9bc71c9c3484de187d20f5a6efc245063537761ec84c90aed196e389865a8c6b18d40294d3b8bee145410082031a75376e20184229bb313042734dd78a6215da6eac62d0c09374e29c86048de315442be44ff8de213fa313c6270e3136461ee85648d9309bc6cc462d8bde1c94394862d0c4e1c5c3648d9109e617fa6e8c14b1a95373e0fe85169b9b36cc28b4dcb8dba1c843678daa9b931c9c3634dab8bde115c22a84f71b55182e2f6860a9b8f0d4c2714d698e321c6c34946dd8bd61c94394862d0c4e1c5c3648d688c5318a436e4d518bee35426e1c2fd1b4d352e2fb826f05fa0b82377c5f71a95112617b86ee888b14ac6e1860484b31114037844884ab09640348254872b177c09382be87270e541c980228bf317b42fc8d971b8b17b42e8853f0c0d12ee24884ba9b87365c2ff4dc18606184a6dfc3090c2536f624a849903891bb631686ed09fd36ee27f87170e4e1bb2367c6290d9d36e629485ed1b6e17e4543c7170c5a1b1c3928a869b6f0e1c2a285ed0afe160c30283f508a536d638d86c89b2717dc1378d929b670e441c680229b6318141fac3f50d910226044832b01f6008a6d7c24d0ac536b6374872a9b5716243024da9892e12640114da78bee09bc1734da58ba61812354c6fd0d51368e2b18da18e321c6c37b4d9f8bda181a6cec0b11b3707f4180823c9b33177c09382b89b2f362c392460d8bda1832374c70d0dd136560fb82209b0f0d1c25d460d83de0bdc122860d1b0e08826c9c2fd05bd36462f784530b0617f2302c5ed0c091a9e36387270d4d363e0a482ce9b1b1b1c6c5c7270e2d19f637e867c9b1317b40fb82f9044e18346c3c67d0dfa1cb231ac6f30c69361613985ad01ee0ae2150c03303b206740d94297852e16741504d8381b2065a6c0c7150cc935fe07880ef0b5935f613582de8133154404f80990a6202140ff85169af709a415c4111806209a4139811089c717742714d79885610bc2d64d77806205040394d75833a06c40d785c505350f4e0ce81b0864f0f4c19383549ae703b40a081109ae30e3c28b443d887a10e42d64d6f86de0f341fb4d6d808a0dcc0394d6b805e0262333c7150ccd35a622a84570b061806279860089df13bc27a859305aa1c0c3868688822f03ac08b4d6780ce111a6b2c3fd0841358e393868495df356c24246958e4e1b521fac6270e510fbe1f7806b07e9172658b88df031e172457786951a7f1c943168d3d8daa121a56bc2451a7d172658b88df0b9218b450fc6d5108517062f682f90b81210e0c784868b83151c0fb860b1ab20b62251c48f0b82149c25145c98e4a1b1c2f68843157a0ffc229845509ee052c0a686050c16287c2e485d305e217dc1378ad705ce049c15f820103fa34f2255c4930955358632987050c81357e2ef85ac9abb090c1064a878bda15141c386050b12114a34ac5ed08e611dc56b8a870ba61514302462b8c561a526adcd410da935562ff84f505a9353e2de852b0bf51a1e2fb826f05bd0b5e2f68d550c5a1c5c16b86870c4e1ca4304860b0afe13b42fd42d785ae16146a74d598e52355e38d86869aab17b4342872505ae162c3044d5384c20b526a8c26f03fa0b7a251c1a70945353e16c84f50bf535362f686c70d9218b431387170e5217e427686048ddf17b430487290c4e1b241c2852d0dde16342294d4b84de0b82377c5ed0a8e07bc30384ff0e521c6c3774d498b9e16de2db82c50bcd351e2f783ff08a53516122854705ee0c5c3038d438d22350639387249a7f063c18d4d3d857207740e24d3b88c2102c206802289c712542ab81c3098d1386270807109c5) (ReplayFast.packedGroup 6 0x161c2c78f139b3e35666ac82d49b47368c2fd4f118d1e1792787c547130d3c3620183fd15513c2e2e784209e13162c16a4f0781ce0472782c141050a0b3a781c07b014d3c06329811c8cd3177426340538cd2014a77fc18f11b93bf60348067059d3bee20183fd155519ee33d83169df3179473185fc9def0c2c30c422583ee0892629c36d18a508ce347872a819f08cc06782529a13349c684830f19e53bd61a284289abf17dc1378d5e9de7050c08c4ef19b2e17fa777c3831a053bb61378ed29dd7365c2fe4ee9820e3b9e1fe8416819b033411e4ee581a6027a771c1091dc319243284edf8196027a76ec5471b3d3b6e13782b89db316c42fe4ed78b76393a2edc26f05fe176c3094ed584de0bfc1704ed385f63b460fe82e69d9f172c3044ecd8db2121a765c1c3057d3b262c484f708a527764f583db13b93b1e2ac86138bb20bfc30945db8a1a0b9a1a9c5550bb60d4c2614e7f87fe172c73f4ec58b7617f2761c2c105713b062ec86ff8ab61bfa75fc5c50b593af61ff84549d7709ac72183d287270e4c28b4eb98bf6365c3044eb78a663ad62e284aa9d6701fc0114eb18b7a17ea757cd4d1b553ab613582e09a0715246814eab8b7a17f2754c5930e2d3a9e31986409d4b01c4036844e884f0d142134ea387fa108a750c0d307753a7e6c6845687f3019c1fc4e9d8b763a6e71e8d8d0e4d3a6627985fa9d2f0ff42094d3f8ba634fc3044e9584d616b2749c5bb0bfa3a4638c84869c1338241f34e8f8b9616c47434e8d810635aa745c3ff1cfd3a262dd85d31d073a0c2434e879a9a114c27984f71d0b17ec6cb86049cff16ec3008d4d08a61ca473f4e838dae1b543138d410bf613b43024e819a82114c73fc4f70c0939f6371849e9cf70cdc29286bb8b7e0ff420986bb0d6a1b8c359849f084239e62648345098539de6cb85fa9ceb1aac3904e7386460d52734ce3d07b637be6f787209bf316e42918df89cb716c42e78e5b1a8e0d143658e69098539c62d984031cc939be367872f1bd539b66da84529cd716ec71e46b98d721c1a734c68f1ccf13242f14e65866e3602731c6270e1139860a4844e9cbf16cc26685e49be718046f94e5d8b62180438485e69cb7100c6a38e5988421b143654e57839e18ca08ac141022939560fe82de9ca713346aac5251aa936066c087269ca31ca46da87269c9f14ac2fd46019b6a189c3004e4d823e193c31241f983f2121a725c49f08261aac3724e3d8a5217ea711cd8d0bf938362d885291b7e37e66c685fa9bdf18a42424de99aae1bea6dfc4031b170e1422944e583d213926c4c38708a53606209867f0d9535d62da85e2819b03340394d55866e127a6a2c1e1035d340e0f784fe9997332c25a8d0298a70c8c1ac4c4f899a178a393c3851a8d1c6e13c8c52888b17ac22247158bd63552300c5eb0c010266017809889e300cc6ba44ef89e213ba389c5ed1a891c362ea8de88c1b151c306470b8a8e3622382c4911c791bfe2f98dbe8dfb17dc71146fb8be2313a379c0391b0108be021822e8dcf079c70646df8bda362a0d4c02b03511b4e2f78dee8d8317ac6fc46bd81aa097216cc5f105b1127e247849e821300a408444b7892212da0d5c02b03550ce60168338812f009c04b4095804e025208fc039023d048601c8120823b00e408e410d80520432052c037014902a601b80a8814f00dc05340ab806e02aa0ddc03b037506e601d81b8821700a4085434b807a0d2a1a6c03d06990d2601e83488c1317b430444b9892212e235bc71b0d6d164e39385928d731c9c37346b38e4e1b0234ec6f30d3919c637986708c871bcc32146a38de61aca350c6f30d451a6e382869a8cdf1c1433746538e0a194a325c7050c951a5e38286a08d071a5c34146798d2e19e2355c6df0d791a9636f86aa8cc31b7c33044ff8dfa13fa34cc6fd0df51a3e386870a8d031c34340467f8e1a1ae2339c68f0d4919ae36986728cd31b4c33446238e2a188a32ec7150d3118de38a865c8c431c4c31046318e2619aa2c9c6ff0b25099e33f826680a718dc029462f8c62014a312c62f00a5002631280088c47188c004468d8d1a1a5c3988d9e85ab17c416a42db8be20b6a2ffc5eb0bfd115e2f7845688a717bc22944558bde115222cc5ef08b1128624784a09c3b17cc70e4e1b892a386a718c5311c61392606a8d6a9b3b15746ce4d7d8a8a36921e9c5f71af90c9e022832683b307641e94d73806235ca0e2c04303890d66022835886bb01141ae4357808a0d5a1aac04506a90d6e022835a8c2717cc30941b1806606c2173c5f705cd11862fa8460813b00bc04e41a38932068a196c4970659044e0188112816700fc05944c7892a131a08bc031022d026e017809a813f00bc04f41158062045208cc031023112b624984ac898b125426244c3892a130a0d7c033035d06ce01981b2836b00cc0da433d806a0cf219dc03506750d0601a8340867f00d419f4343806a0d0a16fc5f705bd0b862fb82e085c717dc17142e58bee0b926a7c5eb1a9d12be24984ae8963124c2584e378bd638da6dec0431b79188631080089c8f391c125824d11ed391e4cf8245127139161ac8497065216b2720c5ad01fa3902721c511040608042d68407880e10240114e418a22143c0458da89c23384415b4e3f994a33f418a8ce69c7b14fc25c422b8456)) (q (ReplayFast.packedGroup 6 0x33840a4837f0566107c203811f0b5a195430386a119b60c7c1a684b309ce3afc7ec4fef82c63f7a7f6c379067d363e6c782ab0bbe331c0e78ce5056633827f1c37306b1363e5dd8bb91fc6071c1408d8f19c13fae22f846a9fc7102412c8ce0897b0ecc04d42b382920dfc22542a1897a191a07ac1c717722eec07a8cd505520ab466381cf039233947f18cb681eb03d45dc8bbb039a07440eb8cc7196e339415982a09fd30e6c069809a85430a847a240f5838e03ac7f48297003a03d414d85c503613fa67f58ce51fd2071c5dc8bbb055217746638fe3039232da7f4cfe919ca3fae0e781d7198e0aa466a4fe9838e2ee45dd8fe91e8a17147f384e69fd303ac07a8595055a0a6a7f3c37f19c13f961cd839f013630527f1c0f7003a3d141408f229d7f09a475f4fe181860e7c04a4fdf80f202527eec1eb00e53f6e03b80b7014d0a8e15382a30b593f660f582ce9faf02046b54f1b81da3c6a795c03d1e553f56006801500e535fe005801300e50a2e6bf811285030a2c14085ac9fa7019c035844e9e4300e409586250c9e3c8408f4fd186f60f3421683549f9f0ecc19d4fcd83d6139a085c1310215021604180850a2d3f2e1bd8fc9827a3f1e21884469e3b0de478e4fc5878e029a1a5c31f096a0d2a04bc077073e025a7e1c0cb1ad53f0601780d300e508d617986fa845b08b411a8516894f038c13d81088543129c150401b86b60d74035801b01653c6e0a181129acf01ac6b341ab839206640d5437586ea3c6a7dfc07b01490a361468f929ee70ffc7b94fbd96b62f22712c0b9169905d609580e1023905be2cf85a902ea05bc15f4b9d973a38945d54fbb8ae213827dcc13116b92df65be816116613cce0a1844e9e5f01bc7994137826e3cba7dbc13f032d3ed60bb824096b72d6c13d8ba09f672ee41898bd29f630ebc04d4faf8926125c5e14b9d83a6073c5ce4b3582823c7a44dc0bf018e2cd244cc89b099a22627d6c01702252f0e1d9834095fb0a2457e4baf975e2f0c0e58bb4975f07540e78bae8e7b0dc439e4fab91be300a7d4c06f1f51237e249849511bd3ea603882ce823304fc08c48df91be235e26784d511ad18ee31d819497a30dd47cf4aff892612540f584e700de0b3a57ec49309322f4257dcafd15f6135457f4afd899a133c57e4fa7825a047a45bc03d00722dba45ac8b7099a22d27d2c13b1f47167c2d38495092e110c1e6835691bf124c24a88df099a23627d0c18f11ad392e29283371c953e7e2498497067d1cf624a8497085a0d6239dc73b0e7a01ca7cec7370e7201ca19ec3ab06ea0cf2705c59f0b52382a7c5c0311f153e6e0cb806d02723e662cf85a9092a126415c82bb060e07127cbcbab16c209ec5e74f9580be01840cb4f93828204627c8cb3902ca2d7a7c7c493092e0ddc19f4f8d81ae0fc25e8c1e303652f165cd8bd1062a2f127c5c0ed010236a27c4c069032d3e1e29c860a9bb30dcc6ec4f858a02141c11e4dd983be3762191c323067d10d621a8f5f86e2112a332c6650c920422785c4031e153d3e13a820105bd25461f183e112a13a862d98f4e9ab7035406e83ba90f7036c75048798b96356c243487781b238ca439c14b10df100c22c485590aa21dc439887910de21ea7a9cdef1e8d21be2e586050a8a11f443748799ebe21de43b887b08f2120443a886f1ea621e27c1c7070bcd3d4e2018f531c46362243bc8770ba6181442ac7290c4e215443c4f818ba6100c7434f7d88b21b3c3978d7c90ef3d4c27684f71f0221ec2a2886f08ee21d443b84030ba63df27c0cf5308f2120443a886f10f23dfe2018f749efb114c36586cf1b921a3c39786d50c12121c7bdc3110bcd1c36248870c884f046c2134f798a9a184a205c5ab08153dde6da8d889eeb17ec6c68d889ee71b1c6c44f719c9e36846d74f6f9cc6178a7b6cd8d08a510367ac85608817102c206815b05ce080410180229ed713542f142e381020b8a7b4c47308cd3d9e197849e9ecb35046f54f638e561a3c2f144cb899614dc6d74f6183c2094a42acf531c9e215225bc5e30d7212da7afc47f10e53d766cf84f905a93d6e34785e69eb31a3c37c4daf8a4236ba1a1c37906853d5e6c486cf0e4217fa70cce19062d3d562f985d91e493d4e2da88709ea317742d64f4b9e961cb2788cf110e553d3e26a849e9cfb39f43874f4d9a82367a7a5c6990ac53d2608d8d7a9ab7356c3024ebb8bee3aea7a3c5bb0bf517262e48afe9e8b03dc07a85ac8c8b19cc3224f43897a18921e0c5010a160eea1dcc3c10a0a0ee27a0c3b50752145a79fc13f02253cf625a81ba897b193c08e4433897a10cc1ac4f3b8a0e14541de410b81c6057c0854f398b8a12c2003c11d000e06e279bc145032d3cd60a38f311e6701ac0cb4f31828e113218cc69106313cbe07581129e5b034c7194da38a3a368a795c3650c65168e28e8eb0876317742ab81c309890e9e1d383b10a2d0af60e8802b007204bc31a42b5857a168c15a4f29885a111a07cc0f90b593c9e070810a9e4b09a42d6429583ca00746bf82951e47129c0d94f21883e111a78fc0ed02253c76254833e9e370eac19d4f1986ae137c1fb4f178102026a770c1091dc2047a78ac27300453c0678086408d17039c0a9811f0ca6197a303c4a5067d163e2d4859f0575161e2f8858709fe1a2c39686068b0f) (q (ReplayFast.packedGroup 6 0x2f431e86390d2e18fc1a48005015112ce06a8fd68953035c1d78f168937036c71940d181a202ca21bc3d101a20fc221ac54f071610ce2988516874314a41c283a086eb17dc74a435f87060e8214ac24d1c9e36842b242818496158a136c36f06ad08fe78180e71e0108ee11f850d047506ce23f8a6a81e304fc0898f1f01e21182086c5b11d0903ee2a584c281f3069c65b40f582563c9a076c27301f9032e07d80f8809b01dc026404f80da3e22026c0b70129007600e806d00e203d200fc1990371007602680df003e00740758c6b007206cc648812d009e337c1368c370172338407680d7182a009c0868cdd05023e9c32a863506c2032c66d4281883e359a086c04f19be0434670426d809e337c068801d009e337c67080ed802a00340a1837b00e5032e1ba8ce2809f06cc648801d01d631ac07880ef009a037c00b801f052a073460a8281005a336c07680cb009d03b600e81b31922031c0758c6b025a03b463c80df186e09b466e8f01054109b6140802d19b6007c1b6833b050200b466d80df009a00740758c6b0366324400f80ef01e20a540e6826d18290a0600f801d01de03c414a81b31922031c0758c6b025a0a021a6c37100e50a8603d8fc4852b0d7c1b5836319ca0a5466e41cd804e031c09681cc852b2ee45dd836719b60a8467041b3803a06cc14a42a18c0e10cc2d642959e6633820d9c06b1f6e007207bc13f015b036c0cb40518c76025200ec01d19c1013e25e8ce2803b014467281b319be0dac07b8c91018e007466e8371009e3154014804d003e10b41aa83c3052a31ac079813d18f23f540568c37006e3a9c7814295818e12ca140c04d01be073601c8f428367007466e810d803e3f4200ec10d19be00747e58c6a803b005c62a80f71922043466f81b306f6013c06f8015001a00740e680b500e604740a4865119aa1924084827904f606bc65b41cd98aa01446728365007a013c25441b382ca3054671818d81ae3ec2086c0f71922043409e818d18d5043662a8029007a01446728365009a013c07b8c91018e18bc32e86350c9a037c00b801d021a3f541bb8cdb063e3f9419c849b093a063465b8c6b036603cc13c8c7902be04220c6c03d009a01446728365009e315401480c705290436035810d050231aa086c05119ca0d9462a80f71922031c014804d01be3c8207bc04f00a2339462a8029009a063466f80f719ba05b40bb8c79186e02f403d83c71e56190405340f786e2051c794404f80a2339462a801d0252013c098812b026632446358ce119aa03cc07b8c79021a30540b180790542336c21a8cdd063e073466f818d86f60632150c3770503049422541cd97722eec1cf8fe10c7a1a6c19c849b093a32dc0d98281086e0962086cc55025631ac0998cd519c204c4648804f025201446728017002a00747e0837106ee0dec66e8cdb19be0c7c0868fe9039a1a7c32e8339093612740d88cb6839b0d2c1548cc6821b0f1c0c18c36820b0a84084405199c204140288cb718aa0dfc0868fc918d5043609580df021a042413c827b1fb23352086c1cd0c8d041662a810d069a0412155c147089d09b61d98ce2820b0414014804d01be005c00f8c9102be059463c8c1519c603cc1368c6b00723f9c6708fcf19b60aac66f83670c6a19547d384bf883e0962155c0d71ad504360288cb718aa3f9c1558c6b021a3382259c039095300a4026829484db02d40638f17075e337a086c12b01be113c13681490ca23354324827b02190d367f380f5028e3382155c01501e631e40af81631922305409c8fc0821f0dfc227405180a231ac670813d06fe01447e38c6a81eb113c6704051803e03d466e805119b6043c1b38ce11fa2337a0c6c14701b63f52087c0f519ba3154095803900520134670810f03190a5631281cd8c9e09b20c6c12b007200a402680df001a007400f8d6d028e324413686510caa192431a81cd036609e40c6810884db037c08e41cd828e32441b980c70172337c61b83cf1e31043e06f80b51e8503d607a836100a2336a07acc55025600a4670805119b6096418f837f0072013406f8015001a107c08f834d0ca21954259865d0d4218d41a480b5078601cc0a38c9109ce02fc063849b182a337c19c839b1f19014600f8f1c809b0aac66a81d719ca3f9c1558cd503ae33940e88cb7039a331c07a8c6b00a2013402581c701be007400f8bb9177609b407680f1052a31e42ca84bf1bb208442ef84e706b2126c2548cdd19b60c7c08e86510caa197432183391f7e0e6c61b8edf182a0e7c0d78cdf021e03447ea426d855633540eb8ce503a232dc0e68cc7038e00745dc8bbb04da3c8c26081c504e6338427885ad0cb3177c12c44f184220aac66a81cd198e03d4635804d0096037c5dc8bbb0b4203ec6c28c79046e30dc7808fbe8983338400f82ab19aa074465b81d719ca3c7466d81cd198e130466e831f0966096407a8c6b00a2013406f841f069b0d343398659023d09b61558cd503a232dc0e68cc7038e09b42784dd9803a07141398f509b1f12a427346658cca0652159c45f08cd0aae00b8015001a007400f8bb91776363c65b81c903a6331c67282ab056613047f184071bb23afc6708fd982923f62159ccdd1b1e32dc0e48cc70556074c672827301ea31ac028804d038e037c00b8015001a007400f8bb91776) (ReplayFast.packedGroup 6 0x270c7c988c4861b119c2da847f061a229c2fe8f498e3a1c5c6e485d906161afc81f48a784b2261c179830b1a450c3623f85b5061a3d242fe8717114e37248104f498b6a2b241fe85cf0bfa1c742ec8f48a083137c2bd49b189021c7438b868f1b9240fc80182c51386354c4d844dd8b6a393c38b8dc90e3a1a3c36285d908fe0c2c26e826f207e400c16082c50572270c4de811b0b9e376a81ac2d105d216d472787171b921c74347847f090240fc8019035058a354c4e144dd940213744d44bdb85a20ba42da8e4f0e2e372438e868f0d8a17ac2ec830908fe096481f83fd0b9e400c5ed842305821c0c08d825f057140fe5648d5303653d2634786c51e92400a7f8c53107d23fc27a4c2c11e92108a81ec6c10e2e372438e85d90612354c35f81b3890206ca35fc68f0d8a173c35f4b0187fe120423f8a7f15a2354c2e78e59068a0d1c2718b0080a316d481d87171b921c9c48389db00a2255a81dce4f0bf614a448348a78b6a234c46285fd0e2e37242408d53114d40d64b182f3206940e61f4838b077540d6185847f04b2343235fcddb20061aae08d90348d070ffc6da862718fe116474c8a4e84ff16d41628107082e1afc35586830e2209fa81bc24d049623ca81ac2c11af540ce3088188a06307e46a9410581c204ac082502f85320a3414f427f84fe179a816cfd31c65331e1228cc6a057346c7308cfaa0533d647e24e5586063952813c55309853f161258fc4a04b0c2c15b50238d321b6a7fbc24b0a7a15927e1c035006612c219dcfc3067537961ff8de49cc33ea47304ff387fa3fca204c52b1c9e09140f78ff70e3d0496092840901f9014629585bb0bfa1c5c6b183ff05e601448045021829a3af280fc4df076112ae80384ab0825407633f85bb20370cdc20950198b3e09bc17e8dc302b238540ab8da8a02f177c721501586da0f5a809c7171b92403e0a58ebc981b403c2fe498f83de09147f4405183de0142358c2ef1a951abe4c781c315e518e631086388d37046c0db82be8ce314cc1dd466582c6303232ec1070f7d17860fe859382b6370a255c4c9065e12aa140c38309fd02462a484fe80a316ec2fe87230c561c7433f871f0cee377c1228317041a0b240288091050113ee0af8416898f010c02284c6837306e4338865485030a0420b44dd858a400a20dc51d1e8d06760ce81c480a301e405f816100a1066e2dd851d0bf60e6c38b8dc91a8e14f41ff84fd09f60e241c3819a87cb038c084428181c604c43324267805200b420d42238d621a6c19c419b858a16ec28e85fb0e3a19fc38f86990cfa1c5c2f58ebf0502092c26e85e10aca104c20b85930672039432e869d04ce1abc0cd83e5017a088a808c533095d3e4e08382c51f25403e38b8dc91d79068e13881a2a01b0c1c765500b89ee1162804c2f303ee0b62386c70d163116b620285aca00f16d47fc500589fa0b62801c5b51e85400619b8ce49fff02040ae4ffd83860ada7fdc30705690dce1d8837309c53fe62e785e284ff162c13f4ff78cee0832153c2a705193e4e67d8f9318b93fd60db82c1056d3d6e0db82c11e453b462da8f5a895b0ffc768433b9e720cec2564ff38b9e108a19dc37906753fc61c583bc9ae314c46b84fe9812614b41064fe780da019c129409b81aa026a7f2cae11ce2296a7f1cc5d183e05946514fd18a5a13fa7e7c1e704a53f260bd82b89da30e1c22c4d918a763642587cb0f099a2c5264ec3031da131fe1ff8fc8983731fc64e816118353f261c284589f8f09ac7694fc58a7a158a7e1c1ad0045354617d8d509f6f0c047754f438b9e179a793cf431e4e24ea7d8c04506a2008a7c4c1dd03893d4606b8fd69e9704dc14e4f43849a09144d04ecb8bba3b2a79ec4cf16193ca61ff845886570cac2074f27849623e2791c5cd0a6e133c25c86b90bc93c86290820c9e3b17bc1ff87009e3309ac769815902ae36a41808e391b32177c0df8287080e0dd2736cda5080639b43944f17810202726d7cdaf0dda1bd21b9c1eb06e613aa780c1c30bba0ec415b84c905821792775c1fd07a53a861258ea09d7f135414041a383f606fc0d14eb58a4616e425042818a7a0a02758c1c103453a7e1c28e9f1bc53a8629c851b1f0e13547a546878c2614343434cb78e2e13e465b4e9589c60ec4739c37306a9399629285271209304e0498c1285c7027404182e28cf307bc1238d4f1c7619e43914e5f9cee367a722ceb11be21bea721c5f71c8538660228e449bff16ec74b42958a3a0a52140c51d050137666de8dd8821b172c08641cd81ce07326c0c3ff1b0137962df8e64894f04cc25342a1817a0a821a5c369069536862498ebe812f02f404b4d8f839e3cf26b6c5cd1cbd1a7e06a869e89e307942784ce58a363a82386c5410e19337e0f081b08e0b174438246f382561bca117c1db045d1af60f386bc86db01fc7e1432386da0c8a66ec36d1ce5076601981d899b71574058824099ab092c71685a28d0f0bfc3434cc785e6386411a4cb79ac60b52648c14d08ad31e67758d9e98d7244c2958ab28d1b0bd40a6868d05b1315627684f51e2530de1d7857c982b138c0e18de49777079c6ff469f83c2097234bc37d0ae607a4275428d82820a3231dc0d7013d181e1b783cd06b513c61bc8d8e851b0a3414544c180e201ac12d44bd835e3ad40d840a9878e)))) (q (q (ReplayFast.packedGroup 6 0x37b2574cdb50c4e3a6479444f189e20cb2517cd511e9e0712509c6cb1413173c1fe86c50d1e108473c90069397117428b42d784e23c52083c2f505ad0146028810708e611e430c825908da34d24e4c31519e5271e16289a98b961c4a19dcfc3067524be6a08674920f172c0d948d3806600c414f48c588da346a35cce6119f91a1e2368d1e8d0711e430c41b385ee3b7204ece510c11014634181b30c061864083846300a21a1c49688d3012630c404e8f170406370a343c68707fe3a3c0d946878d06041c23181b30c06186402885b515ce38f438f8677118a248c049898f1862261c78b8eec8d0706cc08385cb148e3a2c52741b3920e06cc57485b51d362c220d9c1b3120e0bbc028826b125e16d43418e9b12591a0e08385b50d06052c63f86cd0d9e19dc390903b11a6263c58089928d07327439386cd0d9e19dc390903b11a6263c4c941b3920e014408384630d0e0a3435c83850bde041c2da8d511daa052c63f868317be1b3436787090e4240ec4e48993125a0b1429690031a0606ca35cc10708c63e4c343c10708c6241c35c828d00a209ac17882e10296041c2da892f18fe1b3c390903b0d0e11fc8238ad0925f041c231805105a22b9c23f90448d73041c23186b90519241e0838a51020e291c2da8907149e393c38b8dc91aa6120451748ff88ca4082468cdb10e4d218e058823a80a30bb402844dda06e24ac122899080a3041c2318051051b186468f405180a20a3443188d11432137447f48d1858a041c4688cc705e6241c49685291c8923464c9903511e5218e4e489a9206a23ea146c10708c60a34162902a851b27244d48bdb11f5014635c82690bb2041c2318be104f217cc4688cfb051a218c02840d381a63cda028c10708c63174028892f1395014608388d300a22312431c10708c62f842f985d904d21ae44688cfb051a218c4e389cb99023c5c0b68fe2938f041c2318be10be6176413486b911a233ec1468c5d10c624be0b1815f183e3b94651486391a6231481e886291a30bc41608311057205cc65146b9820e118c1858d0e8d63056c769419b82b61ac2083c8d1138e0bdc35c85cb020e09640cd85b50c3224bc2c981fd141223cc29584770b0e3a124e3c6b905fa041c12c819b0c32349a4e1c619138526563478f00925f119c69a48d5860e3c02468c10704b2066c56986b9125e235417e83fd0b6a18645848d270bfa14ac69a871f0e3a119c33b867f0d1e164c0ad8417200607b46458163061e083235cc10704b2066c30c82ed1a391a261f490151fe1161e2a38586820f11cc08345c7860e35ea277c2f50b960b141308ed10d121cac7ae44a58582179a21cc4cd1ada1ae438241078bbe066c30c84a50abe284c277826f1c720bf470a8d9903ba3bf47d48d77020e096c21c847d0b8d10e630c843919d6092c4c941078b6a0bf41378d99058238e40db8f23024e119c76589c711a2041c63444ef942613ba21cc5b50a3a30044e584391329300673b8f8694373ddc39449b18a720432252c19b207e284c0cd86190bbe26c4277826f1c720bf46cc804303ba1bec6de89c30b8e0fa42a7838b0949171e2e38a0996120bdc4c945c78b6a171c2e582f71d16261a4e1c4671a511bee02185f70a62154477681fd037e055c80c8dcc89df11f40cd8a091436368437d84ee8b0f15144b144ef8b6a2b9c4e48b0914fe264c1ff838704c2172c2a281f709de161a37dc6fb0b9618247458729130e37a44e146fb95d2265454089cb1aa637dc37d4a1b8336282430c85b5060e286c17a8b090b8f2ba44978a811aa6363472744a58bee14c428b85770afa390c0f482530b8e12946ad4a1b85d23442509c19b0c32119c8098c01136216d48248a1b1c7206dc71b85b508fa335450983ff1d1e17f44ca892f15021c7c29583871a05286e50c8a1b129241362e58c798a8e0bdc63c4dcf8aa2373a825c52b1cbd412613485df060e38545048f199e323eda504ca09143239fc50d503f960e2b9473f8b04a027066c30c846705a20bb468f4f4986ee113a6d1c31519e9284e584892d1426264a6d0c2f505e6265266acae9130e248c509c5cb0c1928060ed8252936320b44158e7f10311afe2f9855b1b9d15661258da284ff11d474a419b88f2066c13f861f0ab1184e6598c6902ca30c22accb051d82119c3098992833709fc30f85b508ce066c4d885590a3a28042fd87171b921afc80785da940311fc7a449b188ce187c16886bf85d6347a0cdc27f0d7e187c2da85590a3a26c40cd85fb2026176a4d8cec108ce261c309c24b04aa33d22accae5142e184c2fe85590e2e29f4453cdc91aa51afe30f8ec50e3a1c5c6e484671d821764185847f207e1afc4534439858a33520cdc27f142e3b044a4853d049617642f985b50a3a066c2fd8da30e3a132426a84cf0d1e284c50a90031b42409c21c8a0084ff09fc186c5d90616387213fc30d11a611fc56883fd136209fc4e449b188f20c344d88a1908fe2b441828ae7208f183c2408a7f1aa61afc36549b188f2119c573847f06162c0412c899305e6348a186c4790b6a0c3423f89b10bf93d264e188c515920ff413f430d861a119c23f90451e923b12822c2590b6a2b2450483050bfa348c38e868f20060b041888caf0bb205cc6bd42dd85ba145a186c46705a20c34175904388fe408612c8d1a9f27) (q (ReplayFast.packedGroup 6 0x40246f885fe8da7171403e8997106d12ee03e88370b8a265c03e85c5132a2aec1848595106e16bc2ce84bb182a2a5c2e785ff1cc63c0225dc07d0b8a265455d88370b5e2adc2fd84bb0e2e13dc2a08dc914c611fc23a8a970da62a8a25dc07d0b8a265455d8595106e0c2455b85cd0b5e16742fd871f0e3a1bac362868f139606dc25d89f50572046c23f8a97068e376c5318475154527d603e85c5156e17342d784a493971c74347807d0b8a265455d859506122adc2e685af0b3a129415b44b98e3a1a3c38f86eb0b9a16bc2ce859509723fd42f24995860e26524cbc52b1229265603e85c5122a20dc03e85c5132e27d417a85cb0b5e16742958e4f0bf21c744ca8ab6932f171441b807d06722adc29f89150a56043203ec8371d8a16bc03e85cb106e014438e868f0bce1c5c6a085cb14060c4430448c785ea1822361c1b714450ce617d8d51050e196a072c5af0b2a396c50484f30e3a17ea03ec05101ca20dc03e83390aa617142ca847908fe2b2c504871d1d891a761dd846c81cb171441b807d0672154c240847f1d8a37cc30086d7090a031c74e85af0b2a1c740728a0907c229b232dc59d0b2a3ff21c4c2f30c32344219cc8370b8a16bc46e89351c9e1c84314884300a108ae2e588370b5e31e203ec051106e16bc2fe807d0456171439086291dfe121a115c5c5106e08ac03e83390a860bdc2e686c3106d0ce62d7904d1619088e014802d083903961ff871d0e2e19fc6e484131b12351c1b383e70712088a03ec22b106e09e42d780510672039403e433980a211e441b85c5118e0c860c78e9281cb0bcc072407d9be6063c0c88ec507fe1c7438b867f1b92105c75e8d4701c6042403e865b0c8d039630086d7090a37cc0c8818f1d3a0ffc0fb8ec50e3a1c5c33f8dc91ac6105c2098d4705aa039408483670642193434e8338845708ac0284989850e0ada4bfc2871f91118e2988dce845720dc2e2822b08c62664501818f10a9118e11584630b9a186441b85af0b3a3b1438e87210d1e18a42f3848705820c441838d9904b2349a361cd9f0adb365c76244638b8a2c3441b8fa1140508ae11585c5132e1c5c6e4847909022bac6a98a82845720dc2e285cd04560c2c23182c11cba15b2231c59d0b2a0ae408d84630adb11e44c444638c021b0c7f9847f12fd08ae2e685c50b5e16742cc85970b2a156c76083090c3e265c38e87170e421b143478dc90c5235d42f38487090a1324160831506220f6415c811b1fe6286c50e8ce91a4608ac2b689cb08c5287621882589437156c2ce85990b2e1654298857b0456145c6b883811a8e11fc5654997906e16bc2fe48db9426354a41bc8db0b8a20dc5898ab908f211fc2408aed15aa2a141ff85cf1aa61aac36548db8b8a20dc1858b12906f171455c8051106e265c2a38879031e236a41bc5c50b962ae441b8835060e2c2c56a8f1908fa2874542847305ea2bb41ff8a1a961717142e58ab90b5e16741fe86ab0e5637ac5858f011d961c1c08d86b31d451aae2d785950d8a1a3c21186ab0bcd388e2a2860494470b0415d4a218b963c446e94a159586135455c49df941e27ec50e8de513bd280e2dd85cb1d05097606c825c93ef0df47ee49e9831e32c2446d0491406288450a89e9144627dc4468e8894170f8428e84850e3217ea4f4ca210b624124501848108f227a45058e232071413e2e58604a09311fc5119049209e172c30287291b6a11cc8288a0aa0ab119c1db50539a8206ca828cd5313ed413e23f8a230a8a412623e89e8911b063c446504781620f5a003c6530cde001a822c077014939f66b684cd1cf933fe1898cfea08314c481fc6190af140f638487111b6a1adc3148ebd1d36057c2434dd787d2153c6eb5039880636227d6cfad1c9137762428ddd0bc53d9e293838b07d23fc42a78f67011a357280cce631bc535de2498d769b9f17dc6e7427f88e209fa6b8c5f51ae13a8617b8ea081530d8c0544fd18a5e3f427aec5d31eb92c262e88b089d6314c481c4d558a2240622dfc5bf1aa909c61388eb0a077132426684c3163140de26484cd09862c5a813c5d7204d40d61ec84849eb33d646f1502b866e0d7a810c4df095d0fc603383f09eb31334810435f87b60d7a2b0c4d51ed63d642b0440d8a6e133c20645618a760f842b050219cc635d2206c40d1ae93b860708ee09b23147c6c8501594fe063c45550138dc217ea7dac1791f6937b62a28dec9fa3152c8204f678af60edc2648f668727153c1c942818a520a027d4c48f0a4a3e4e2f8854703ee13fa7b5c5b31ed53dde2a288789437286c7ae4927924e05344334f5d8a8a367a791c5470a8a25a278ad00109aa401c52244ab8b6a12aa19dc52f0b8a0cea789cc551cbd1a261c586889da3365c6f14ea98a96282274dc5b51dcd3a662478ea91bc539e61038c3094fb14e42a28a7c9cef010401f81889cdf161c3024e5383ee1bb2728cdf105a938de2f881f31bdb0e0c7e84de98b6a394a36fce6f0dbd043e2038fb10886043c2614dd38b96374a6e6c5471b631b7c1fa8da49b4314e46d24d77892a138460144ab87fa12aa67dc40708851a262a783e90d120c8c1db4cd58a9617745044cc782be319a63fc2f90a8e07dc7894bdf8a2a08f2376c54907061bb2048c38701212f6e1778d508e0b13343824b098a7e12ea580c1f30a56) (ReplayFast.packedGroup 6 0x11cc3108af106661a3408484188c1b0fd4422884907460bd4767872b0d1e1b14396867d0446172c2f6807d091e16bc2ce859507fa401c48590031fe61c0c6fd84d909b60c1c160811b04ca266c71a82bb023a07dc0db86550442092431a43f587460bd4767872b0d1e172c03e85af189d0e8e2e5807d0b5e0fd41d1888d099a3d8c6f543a3813a172c2e2859d0b2a0bf438288470c1a1c1c6a08dd303660e8c58a86fb13123eda306c2fd0e0a211c111809d0b9601f42e2859d0b2a129456c90071216400c1198b0f0e560b040d9897107450fd611185cb0b3a16541fa8ecf0e561a3c22486a705fa242c2528983124218347fa8712894b16bc2ce84a48d4f172c1fa8ecf0e561a3c224872d0cfa088c04e860300fa16bc2cc8595129a151c7508a250a963aa450385e3099213148208353036e090c4f6822103da35c40878a0e889316bc2ce88d487eb088c2e585af0b3a0bc417b83f5129a3c040e184e30e0e0e541a286b31aca281a1fac59d05e20bdc111809d0b96171419c83a30e561ca44858db5130636642398287131a403c6a543a38b96374c302899f1e4614c4344847708cd088e2e582230c1206cc6f582f512ee2afc19c89fa8447088c2e5807d0b2a0fd426484cd157e386c0db83b1074625da1fac72b0d1e172c2d785e28747183448c422380fa17142d7859d0b2a28545618dd314423a8439682c112ee1bac1838815056d064e6e48e80821f354c1fa8e22813b25542e585ed00fa16742ca809d021e1ac40ad84771e46181439681930892088c3ed87d90745088e2e58f230c0a1cb437185ed091e16fc8008de90992088c4b4859303da37b2224c15b0f021e0c1d1c593070711b469d42238bda18340f781b71bda2a2470d8a8c8327123c51d89771cca24647778a66821f02744aa85cb021e28ec55482fd0e0a246455f8339089225da087c09d12aa180c17e870508d6043c529833912b20bdc30c8d28821f027423582fd0e0a25542e5860300fa16542928337021e064c738823315e22bd42a586ba83271494567892111821c9c1c286a70745043e2ca859d05fa38540938e391b320a1c0ee82cd1a963edc6c98f4f038a055c0ac850d0c32043c01a8d2c813b25542e2822313be223c11189550b9601f42ca82f50c121cac347896d060e02740c98a53099a35d20c9c9550b2a01f4111888f05ea172c4b68307013a25647508a5703ee292c2a3868d0c121cac7548a4308fa064c028409d8b96182439686e30e5640046f4809d15ea2594754838292db172c304872b0d1e255403e85af0b3a1c1448589651e020e0c52184a5894a36621c1c6090e5a1b8c2df809d09922b3c4c683531f520e0c53b496594a60274578488f844625542e5807d091e16bc2ce8a3b13f62aa4292838505ea1824396872b1f261a3c4b242238446223a4b2c977060e1c147808abe8447172c17a86090e5a255403e848f08ee088c51d8a670a8a38dc48c422388ee172c17a86090e5e18a40288487031e064e2d785cb05ea1824395868f0bce0b2403e8d7509b6133426c84c904661cbc314872d0cfa255413c8595090a121c0c983150446295c5298a311c360ec42a281b71b2a2562111c72b0cfe1cb43548525066e40ac74b82231511223e4aa888f12aa286423b818f1eee27b24aac07d12aa378a4b0c5cb0b5e167418387051e0222324aac95512be01f446385cb0e3a1c5c3478d411bd61814304888d05e211dc2e585af0b3a3c044fa495f8b9616742ca86b108ee20dc38e87171a8237ac30281b30a6a15144b2895d08e628244af495592c225544eb807d0a46172c2d7859d05fa3ae46a68e871b560bdc201814b1a963b4c1438d9912d525864aa89d70b9616bc17e8705154a31e419c896c92ab275c2e5807d0b5e2a5c745896114920ce463c895492c3172c74585af00fa2a5c2918e6b1d721c7c38e871705e20bdc3718d410b7e18142648545121627644c5897b06a625824ecc59d1f6e0ce41438d991599275e03e88c70a46172c2d7859d13ae2a5c745888d13b239ac75c871d05e20bdc3478f01128d275e4f88ab913ad231e2e588c69573172c6dc8e0d1d720bd44f1847d13dd2ade2938d02952f3b446f547059bd61c1439549f58a8a151c4a047058d1e1ba403e859d0b2a1c147fa8d6c92170ff435548c79bc61c5c6a088c6902b06dc0e18705157d1fd629c854712e910062cc8597122e242c4fa88ec8467172c6e982331ed5088e11187f50c5e382432483372036107420081088feb20541a987f4950b152c2ab899e9407172c7bd8a0295071c5c536cd631a821a6e17a869a94c7148c7a3469b8c16182427c8f0888531a6c2144a2380fa148c2d7822a943707dc04849f583fa10d24e5c32f1d61265e0ba80e11dc525c637d82b6906f378c03e44d78ba63a2a1e2c61f1b810dce1f08f52862f404c2df42258b8a0c1c1b9865a839f092c29e85eb0a36123c17981f71bc61c7c38b87230cfa1a6427f8d630c5636541128ff71f8a402418b831b039e02f41e284d71e0604d475346d38bd6123c048871f1bc512ee1ff85231ee908ae1ff8f7480fb01f42e288370b5e1b4c4e58aa30456265c55d422b80fa171425d822b12e1272e03e85c50da612ec4b8847915760bdc03e85c5097625c441b85af0b96151c72f49978902298c2fd87171b9240e423f8a96932b))) (q (ReplayFast.packedGroup 6 0x40ac2378a8a8493186407285c50b2a152c26484c3064601f42368d2d093a33141488d1e81cb01f40f68523099a132404e824907ea03941c18aab15e6152c2008f46884314541db438380fa027426481ed07ea039421084cd1582152c30c85310aee2ad41ec838309111086072807d03da133404e84210a9e152c2a88a8b133a148c36981ef126d108626483f501ca07b403e8de308031c8431486190a6215dc02883d909190396124807d03da148c2f584cd09aa132404e848f15ee2c5c0728a8f1bc61c7c2008a2714360ec44d0440180fa135404e8ac503da092457b859d01ca2a3c20084ad0296378c38f83870a4617ac2478ed31276340c4d0440180fa37e40f640e580fa135404e84cd162e1554264835315be2b140f6824901ca2bda1fac24900fa07b429185eb099a1354264809d091e165420085c9158a2bdc531871f0e3a1c5c3628dc91aa60fd4547903706a60d147858ade88031324124807d03da148c04e85af0c32375c2004419836e29e45558a1114c61abc179871f0a9219f46ca440188320144200818f119d106655a818f11791006028818f045622b21fac5550aae2a3c4d083871a0624ea1c4c0851ad50996769891b1a0625e2124c26500fa133404e82491606063c471426580fa02742668249158207b429183891605092603e81ed0a461354264809d0b2a0924261854b158a0fd403e84d5013a165426482490986152c13288e687eb2c1c1c4ce911e8d092603e84d5013a0924138c1ed11ce148c2d785fb0e4218a4583848704cb027403e84d5031e2c1a124c5c506460e3c26485950a62152c70d82490af6070c6ad8a0084930f6403e81ed0a4602741118f5300a1088e55a8def1bc5087e4fe899512f107b630c809d158e014403e84d51636133458c854b099207b457c821f1522354c6f28dc9039e1b5429890350aed087e1a98dd71fc907b604e8ac700a2165403e81ed09aa2c6c2668b1908e60d142ca854b013a2b1c03e85af15c2173c1fe8421043e1b1435981cf0db21c1c2988ddc843f173c73d41ed899a135458d8b190a9640ea0e7c09d04e228f40f689e10fba1f8452d807d0b2a378c38f871d0e2e1c8c33e86c50d1e358c315822305e20c1c4ad81f7039e0b5452c85910b1609942a58389148a401c80184c909b2136c16484c5098606dc1a28425023a195431a8249063602e410f438980fa02741388a3d14b6148c2d783f4844701f404e8271147a296c6f181ed13c216742ca82231b320e5414381c30712256a111ca4507fa173c38f871d0dc61b143478f15200e400c52c84c90582152c26182231af50fd6200847314990d0e2e7890a84e301f42d782710a460d0c23f848108f228d45158f7f146d0d0e03e82710a46154c2d7834308fe120411580e514590d0e2ca807d04e2298c38e855308fe11e45048a3e84e328ec2ca855308f2292c23f84811486236c51841ed83da027452d827114760144525848114622274196c18f206109c60f6809d08f2296a0f6c2fd013a0cb451e82710b3a24241fa8a450686227c23581ed1dae3c5c38e87231a1e309433f862b05223a6c6608165040e0c6a1fac09d065a167423e8a3307ea0d0c52643f5813a288c51e432d865a11e41fa432d865a11e451b43838e32378a196c27100fa16744828de30e2e1c8c6e4862b0526052c64e895311262b5c51c4271813a01f41388a3d1bc61c5c6e4848108fe11e45158a35207228da149c45508ae100c1c38a3508f628aa138c38305e2027403e83f50fc629343ef8de30e2e37240f6814b02ae056479484ad070228cc196802304023d3c148827083db167403e809d1212378c38f86770a463b4c17382e112b607b4149846b113e091430c8c69191a058c106440188fa08ac51943f580fa16542a98de30e3a1c5c5048dc9090211fc5168d53147d0e0e178809d0b3a11e41a1c7e30fbe056c1c182e6865b15542e2859b0b2a0d3c196834309850f2e17a8e5e87930cdc7358e751bfd0e8e26684b684cf0bc425c42338a72172c38f871d0e2e1a643478d410ac617941878f86844f1b84735422382363bd204ec22300fa172c04e85451da2181204ec22300fa148c4d8822300fa378c2e582230e2e3504302854709f21c7c33b86e3044e027403e85af118e08cc4a187f512ba257c200853108ce3d9a119c07d0446231c38b8d411bd6372438e868f044e0274301859d0b32165c4b0895f1da607f40a58dab046610d452f4233844a1722113c22300fa148c2e585af044e18240288f470e3a1a3c501422780fa3b44111c2270b2a01f411183a305ea3b3c39585cb0d1e112413382330a8e19fc396867d0b5e16742f185e709b2136c16082c907ea06dc7084233930628241198a8484cf172c1d182f51d9e1cac34784490e5236d433f872d0d5a19f4111807d091e16bc2ce8595024e08cc2f185e70992136426d82c105920d4c15d8f23036e0fd43d48a8512d2130c1a28473131a0ffc78e838704c609941e48459079602f40a7826687eb0bd43858d95006e09242e08c7f01d201ec2c8826304cf099c31786230666104a113c3f507460bd4767872b0d1e19fc396867d0446172c03e82790b5e16742ca8849108a183456c8127094a178c2f3830709b2136c16082c9133638d415d81f7036e088411382490c6a18942e08c7f0c9a03a403d859104c6) (q (ReplayFast.packedGroup 6 0x1c746a98a63040b020c240847f14e10276041807d091e16bc04e82050bd6148c1058de30e3e1c7438b868f1b921204185847f0446089452e8a1b1eea25ac2c48449043d0896041830b040a01f41058de30e3a173c20186aa8447278c81c89ee8417020c23c82050416020c03e85af0b3a165452f847f0616378c549871d0b9e07cc362868f0bce178c55282c109920ae42139026843f2a6426685410971082e2408082840b020c23f808309022a740f68f0d0b9e2aa40418a6706161aac365903883e7173c1a385410745027604e81ed88f2020a0d1ce4f1ad2377a04ec07d03da07cc04e8de30e4218a4438884312dd027604e81ed010601f42ce8599193a052c6f187170e42372431481a31162210c55041a39d3e115c149838108c502760f981a3013a25d20f9c1ed010601f40f988b11542063c7488de283e7148c2478de30e3e1c5c3908dc90c5207cc240847f114240e445741f38bd612040f981ef0122210c53041f39086244a0f6c1f303da25da0f9c0830b3a16541818e5512fe32720f6c08300fa2aa42f788bb091e246429381ef1566063c2408a6701221b6c24341a3810601f4247851b09aa068c29e81ed155217bc48c81ef1b5e0e1c2408a6683db068c29e807d09aa16bc2ac41a38346157c0418595078a25da0d1c07d0abe020c6f1871f0d32027417f88ed099625cc072c61f0d29027604185950789020e04e808303462aac03e8ac701ca16bc10541a3813a020c48d8ac700fa378c38f869903da28f407285af03e6068c4bc81ef040a3afc56241a3813a020c48d80e5158e01f46f1871f0dc63ad40d2869903da28f440588070b3a16642cb85951aa20ce477681a305f607f41438ac10572132c25c80f3158a14d46d9843283e702740418ac7117a246c07285af00fa378c38e868f0e2e358c6e485230b3a27f40f9814d05b20b6c10f82f10b22162c7808459158213dc25c420b9bc61c7434784731ff22a7a102c5230bd6123c72784090e3e02343718091093e272c53441ed813a020c2d780e5156a2b1c71e871d0d1e3fe454f81ed07b611f453441ed80fa02740418223158d06a62478ab6826717c472940ff8b9a3d62074c19f0409020e072807d0b8a16bc2cc859701d201440f685231e8e1c7c38e87210dc61a3c314849f0bd20cbc0d48531010604cc07f86970ace35c428b839108ce39241dc40ff81ca18640f68d3704b216bc03e85231e8e1c7434785e30e3e1b8c75a81a50bd20b0433f8589082e03fc14b820b05d904ce02881ed00fa148c7a387210c52121c074805103da01f42918f4701ca1c7c37185af0e3a19fc34790070bd2127c19785e30b12105c16081a90c3208942e6809d04f216742ca8133044e3d5c093820b057611cc18a84188107186429880e50b8a145404183b71a720f6434b8da30919020e28a86190a62020c81a83ba844f09644e44133826629cc0c78315024e265c63640838a1a14c40418e49186d08962cc8597086a3ac471880831c9107b604e805103da2be4072807d0b5e0ffc7258a5b01d223a42338225065a2a42112c5310b8a1a220f6c07d013a039402881ed01d216bc2398ae1200e1c3c38487110dd61adc3148e97065e40d4112854f0a961c345484225871e14c41dd85990b2e021472482218c3215f20f6ca5b08ee14942df833715221b94352835e839f089c2df41a980fa148c072809d0b5e0c5c0e78a550bfe17347b740e980fa08840f680e5013a03a456f82490e3e1a640d48985060e089456d8537097106a62918fc481d301f4110852301ca02742d781a9049e2684074820b0bc6289c2c581f705e639442ff40e98e12189c074424f8b3a185c07285c5060e08946cc84e1050e34820d4c12700fa088429180e5013a09e42d7859504921c7c38e87170dc61a643478d6319ca12842f1820b0bd200b419a858b058235ec13182f1060e07444a787ad05920b5427c81a90ac6199c127862e84c7039403e82210a46092438f86991f89092641b822183da039404e807d0b5e16742ca8b1b15c2146c1248a29024e098c4d1853d03ee3f14179824b0df21bd43478e270bd21b0c1104263813a2c6c2d7859d060e08941ca8d991eb62c62124c07d013a2c6c28d81ed15c2214442980e504921be47e28f1913450926072868f041716bc2ce8595024e0bf476185e883db01f404e80e5200e1c2431380e90a361c3c34c841f0b8a185412c8f471a6e13841128fc5134503a66f18b1a81cb01f426a809d04e2027403e81ed0492039414881cf1d3e01f404e81ed0492039414881cf1d3a123c2f58523070a378c38f80e90b3a052c13289fd029a22f2074c07d0706127407285af013a07b41248291039e0cc46f187171b921c7434786c50e3e19dc74e83850b2a152c26484c3068a114429185eb0b3a29a41a98a9f0b9e3bec74c845901d2052c1d0820b13fa053c131420b9da6246c4bc81ef048a082a1d0c24901ca01f404e81ed0522073c74e891b012622f2131c09d0b9e202440285af0b3a165421285e7023604bc160811d0572194417e862304c627f21c1c07d03da0924072809d0522073c6f1871f0d520e8474e84c908a20e0c77d8a9f06a629a41ed8ab48707378c1c28f6c8523133452a8ac107fe39ac80e871c8493039403e81ed0a46133404e824914aa2bcc5608b031e8e0f2438f8adb0d52) (ReplayFast.packedGroup 6 0x1c740d186770cfa1a3c05f82091c2e179c2db81ab0592014a1abc5a9092612542cc829906ae0b145e441a5893e124c24c8cdf034a2e841768495094235520d2c49509423554237849f08720bb40d284950b52124c2cc829917920d5c08b8b5a893f127c1fe44a1899a212a24fc4c9091b140c284903e88df132428183fd0a1240fc30c846f07fa132428185090aee109c5d6849d17a22faa237c3fd0992140c28486190aee079c12184490926125424c8839107a2c3426884d30b6211bc5f884b5176e0aa40e2823116f22d4c49a8e4f0e4618ac1608be51e0a2d8c070812b023a195431a80b9063911be249883f107603740f3859f0b52169424a859906de380c5dd8fa51c3111ae249883b1aa9115e7168de28893124c24a8b13099a2c6221cc59f0b52125424c82b9045e163a219c27b174d0ff630e8493092a13841fe8c0309aa124c24a8f3c884f124c24c8cde82e3167c2d4817087fb109c30e8493162212541fe8b16884f124c24a84e082e30adc0b882ba88332ea424e8be887fb133460140cd8a1214440668dbc87cf19743af43c186fa0bca1abc9cd099a273a0eec8dd099a238a0e0c5070a1a15e20b5c051156904961bd8e00821f37ac6d68b08812f025c0e082fd0d9205040a4808f1c7207742ef826f1c2a049c173810f024a080c0b5423992de16c463c41c18bbe049c04b82fd0d92052471c826f1c2a023c0ac815702d6077451782cd05dd05ae2ef81c11f6233ea04bc5df05fa09bc2398e390d920774167808f1c2a01f475d90171b860a1413c812708fe05b42338619012e31a463984b307ce041204bccf5012e34a2087ced304ea0712054c2ef05c1025e1898cb2811f09bc17e8473063211fc0478823024e3b2c40e85d10a7e20842228772811f049c17e826f06323b2c23f816b0296023c3a9875b0ebe1b746f5408f824e11cc0178319082638e404b803108ce08c4108841f18e631a46188c47021e1bcc0478d612089025e2098427024e0bf413783191d9600440328d9d06ae084402f802f006a11cc71c841f083208e41e0846b07e634b46188d311a66311c1fe80a9012d0f061fb83c088330c6420c816a884f0c640b58551083305fc6cd441388fe18621f3c3e71861100602887fa87fb00bc0198cc51cf233d218cc2fd0d920b040b58e3908fe0c6402f8fcf029600c40db8473021e0ff43d588230ebe214430c82450b6a2ba42048c590d26059418e43fd87fa1e6473f87a687fb151c17b82450cf6385a18cc8070ede26a43c9416b80be0bf4364826f024e3b4c79b816a837f091412687a282d7017c005847d07f9043e23f82fd0d920b0471c81b70bbe09bc70a8473021e10040b583190ee6172c20990171abe370c0ac8911080e16d40df85e711e2414c3834319880238e417e86c9058206dc2ef826f1c2a172c2098d5f07f6106480b8dc302b2101c0df842710ba23b40c782f703260c62213c5cb0b6a064c7c144198ede3a2c3c04413892a124c6aa877708721dea087c10f08030144489410f85fa1b2471c81dd00fa0b3c0a4814502d618644f4847310c2172c23e885d021e216a0b5c6190f0a09bc17e84730bbe1b2470a886b1386063c160893d0b6217f4391862b063a100403e8f19202e23e42338dc3043232cc0b58c4688033bf41778f3719490ff6059818887eb100c74743e7996605940b08c691e3e32321eacdeb11190f166da86271b16160c71e43a38a9e011401f838b1bc10e862a2904e8723154c2eb84c6846714742d882330bfd0e360f78724870714ac17b8ef11db90d7e3f887ef00450d361898d10868701141a6433981aa037479d40918bde3d5c2c68090866b151c16c4331848a33aa196c36f06b1089e2ea8226862f123c2918dbb1bc50bce24a849309cd0b6634282d90b0a356216ccd9f0afe1a1214bc6cf0e5e1b446fa869a852707940d8427584ea08041734291810a3922143c5471bbe068c348857f1e9909c61c6846284cb370412a42639b92350422b845509ee16246cf424f8386336a124cd411b92100c8058da4844f15046c342258102008a111c5f50b59087e2c885890b060bd462a8f13196e17ea102c3d5047507ce03e803300620a720f6c07d205d02760c78cae81071a5470e8b1480fb020c18581ed040a027403e83430e3a298a0f6c09d00a2020c24081ed040a01f42d7821f04462bc40f98a768447027410f820500fa16bc1128a890446133481e8ff8844b081404e83fd0b9e020c6a986cb06161aaa111c21f040a02741fe85cf010601f413c85af151213341858ff906861c2438386d90d6e1acc2438e9b084606444cb421f840a087c04e85951d521b2c36c82231aa6405424342238b2a081404e821f03da3aa436c8487031e233210fc1ed040a173c04e808300fa16bc2ca861f09021bfc112821f0446154c50942258a3613542b08f6b205225a2111ca8d1aa62bd210fcb1503e62a32105c18f1935081604e8051040a0274041807d0416087c53187210c5211e4243818f117d087e1058205010611e4567420b88fe020a102c205013a354c6e486d50b5e01f425d8083108611fc46042058416027403e82790b5e08141ff867f08260cd420b868f1bca148c6f18df30c021c5c09886d70dee37242428ebd08a6031c27d80e309ee042432686a307ce13542b183150bd1082e04e807d0d96))))) (q (q (q (ReplayFast.packedGroup 6 0xdb45a040b7805e126424b84ac80ff01fc0a780c1016e2d1c02481771715053e21c807f016e012405a814f04623cdc5a0414f8872053c136807f016e012405a8b9505e205bc5a942f183ce142428885751f6a096a062c59f0b4e0314221426d80fe09b406180491726030443b8bbe84db02d4719837b00fe030405b8049016a2d045c583d107ee15d45cd414f80fe030405b80c300922e4c5a684cb177d03161b78fa280ff012459180b5032e051c59b4049809202fc0a7889b01722c740628231164e0d9459d807f166612d4136803f016a2cdc1bd80de84db00ac2498495006620bc24e8b24829f012405f80b903062c72024c0c5009211242724049817201245a780b90092053c5a4802b018a0d945a884990926337c5a1849d005e02d424a837b1f9609b45a284b51062037a136c04301bd053e1e6826c81bf2eec21c407f879e09b2024c0490b3e03cc06285a904621342024c03f005e01fc6d480c504620d9424c849319be011c05a85a905e20f4405982110dfa0124136812301be00ac28785a7092a2d945b48b6b16de0d5c0c68199063e363c4468461029e19b2136c495092e09b2024c0c500fe02d41e880b304220bc401f802f1b52037c11883650932124c66f804900962ddc5da8b83175603ac5b0815f180615d41be81090c8e18c400f437d8932124c66f86bd1f2d053e015802d092612540cc849d0c46053c575436586fa12ea178c0c500fe00fc0178da90932124c66f80df031a0bc21a0c31f06910c8e024811c85e303141188049009602d45d48bb303320f440598211037306e408e40c5818a031c1e0851b177e01fc0c68bc083a70d8c31a41cd86ca18d2015c4a11f1e128424984971fda12845fc8493092e2f0c01582f1039a00ac5fd81d30682071c0ea83b300960aa419143b3892612640d88b9e8647125424c81c5042208c41918b59164a2da45a19045067b35840ba4323892612640d842f1838e124c24c81b117390736015834115fa2fec0e98ba680571284249832306820b041d9802b166e12e42508bf905e22fcc063833d086612dc1cd8f9f09f62dfc0e684f716e618f431981371f7113ee2508bf905e20cf41d98b3706820b040158433096e0e6c25c8bf3018e01bc78f8fb916ba18bc0b28e130c920254000810904f20bbc5ee44f782c23f7a015c0290056009c29a8b1e886713ec15488b6876712847d78bf8868312845fc84330926125c1a083b3166d10ce25c84f709422fe4178833d09262fec29b8b5d179610cc1918bec8867075c25c8165017e009c250803d1e5618f4013862f0c92124c24c84971f3e0d04038839b012a000408481b1086514de25c80bf004e13dc2508493092e3e7c1a0832300de0e6c78f8b7f00f2058404a863d0a6e3cac5f6453783ae2f2a29acb2515fa2cba292cb8102be2d7a075c04101d5146e06280bf165513ee01e803b176113de09a8bca89cb031c71244db955e133455642378b3e16a424a8499038a08dc15c44d98aea187a265c23102dd12e625084cb09721282269c2310b3e16a415f44d182fa0afa265cf2f1f3d13160958ee08977124c24a857309c912e67c78b94844b01640cb40f3808203cc11244b7892e12842498340895b00fc75944a197d6128430c44a582860dec22641558c6e0552250c47908ce2fa224fc493092a2bea075c0eb1b5112362498495113111be1d7863a88d70dec799432d892a125c19642258932125c01782248463076c1188dbc87fb038c1fe444980fe39221fec13102110f0605c80c5168d0de60ef83c086d700fc021824082b3056402185090a220c0470281598b5205621abcb6b16ee12d45b742c985922e4219ecbfb06d62fca178c493092e0cf2172c1451b050b265c484b5173105660ac8ed2856f300c5f5849d175905660ab81591b510a4e0c082e484a335fc6b542218b3e16a4249849506fe3f34179806d03be383c22640cd86fe03320b8c171041305940b08b548357142428185790afa2f1409cc1eb078103360f482f280d33cdc7cd405380d20ff402980cd0926125409c81eb07823c140d585090a06088209cc5090a0604e40f3903e82733c145f140cd82720824066806907fa123406a84b31f9e068e77682ec827303340178d5505da01a41fe81eb0a1216a424985030932166457f83c1053e337c11040cd80d2124c24c80cd02720b2c0d881a28413014c5f141a380d2033409c82cb00a6124c24a81a31e0a2f8c27383c106f2143c28183bb092612545d08b3117ae2f641cf8909040e2ee40d5cfbb17c9068e06681390b521664715413980d2014c57f82e917c503360668069058211ac6aa849510a2212c2dc8e4f1cc635b2066c7851aa901a603480cd0c322f12066c05307fa04e4066417198ee2d5a0b4c37f05e504e621c81a30b5216647a582ee80d3125424c8069087205c40ed81c502720bb40b48eec82730ff40348053019b2f8c2b88be480d305c42cf85a903560ae409c8f95032e01ac03480cc83570abc0278f98834b2f045d482071671068e1fe85090926140c24c8427052640fa066ce0b02e20abc066405389920ff424684490926069424a8b0d09a61344237805308de124c0d2883b093206c41ab8d5505d9014e121849509262c342e685b1107a20e41fe859f0b5209440ed893513320adc2958e4f081207bc2a182f10e3e) (ReplayFast.packedGroup 6 0x1c7c371805501260e74251873a80ab378c38f8677011e07bc294827f041e069c3d8400d811e0e6c00682e90145003602a800d0016004419d42e984fe014c3c9826b03e60b0404782e90eee1d3c38980930afe1022174c2f704d607cc160827f08ae09143b742d98b7a1ec2047c08f04fe1dba0fbc1f70669023e13f808f00fa1f3413687fd0b72014c3c9824505ee2c0422b87c1058209ac0f9408f8a5609fc02987930f62151c0f785bd05ee0b6472f87c10ba6023c3fb42d384fe2002115c5bb04550b26297827684ff0b2413f80531c5e16ec2e582e904d207cc16082d30ec614ac727904b0bf21c742a287a10d1e1e3c2f2900309920d4c3ca42e985a6014c3c584ef0f0d0b4e2e580531c5e15b476e427f84de09fc0f982c11d8a1c5c6a085cb00a606cc16982e90f1d09fe13f80530f0e0b14169878f0ada0ba2169c053005e00d4758878d1cd61c74347900305a50ba60298d7d05a70c643ca42c980a61e8c13fcec50e2e35044834277806600d4810426d806600d429984b0839f350c305418d8a72158a0b7c2431b39014e029827704fe1c74347816f0319014e13b81cf00a609b42e5802f006a09fc54b8e8b0e3e1c5c3718d411ba60e8416484c90762210440e87ed1d621f5419b83c90056128c40880b50f710b26029826d0b9609fc38e868f0b62178a13fc26d0d82073a13bc1cf00a609b42d885cb1c9e1c7438b868f1a82374c6f58e67006600d41d88841105e08ce29784ae839f09b402981cf046613242678276839f014c13685b10b9600cc01a877d039e09fc3bb84af1e72132426f87670ef60b142f28f650e0d09fe3b7805304da172c4638e8b0ed217843b941cf8efa1dbc136852f0a621ddc3b581cf0992133413bc3b10ef509b6029880304da1f1c27780a30f7909b60298803005e00d40fe826d0f7a09ac77681f30eb60b04164827f04ee30a40b2816d19590b2602986030c3109de208827684ff01840188065011e112c63342778b9616d42f387070326164c410426d84f22f6a0c6c5b300a6172c2f28d6d09920632127c39f1a0908c61778c12844720d426a884c840b0e1473640df8582037a01cc0391c9906ee0fe824e8333151474241578b6207cc16085fd0e3a1c5c3478dc91b123d0c406414f88063d5a07fc51d06e502de626866518e9014e02980b70ebe018402f8065105a113c0cb89e8816f1864029c053016e0034005847902b902de7608053016e055c200806100ca113c2da8031006600d403183090332053c29880ff0f8e1e0442385f10922173410282691e7207cc41a84e7058213342938e7d0bce06ec632420580c2018c102414f80c20194227814e840b0b3c17487bd058a33e20ccc3090762138c0e181990ae208120a7c14f01470bb4051414f85d2231207fc5d900c60184184855b005e00cc01a85311d62066407f84af1e723f0c11182cf0b3a060c15c40ff805e00d40a78f470e2e1c846e48629090a0f641dd83b9070211746a3881d01fe206a111c531005e00d42b7857117be0eea0ccc01108fe3a5205bc05302ae16d4030805f005e00d4031806503321f1418485d9089e1004111884d04621f5c05b853309c63f0c6b7859d077630541934231801a002c00780111d3a39a440f847506bd088e2f885b5006200d4031806509d620cc1d8848f108217342668d7518ca34ac0ddcc891a4a1c2420882d30e0106660ab805102ae017c0178011006a018c03281990d961c7420d81bb09d213ac271827f1ade20841ff872708a61f641c086708377055c0cc871d08361b640308065089e06ec26a8c89005e30b403c803118ca038c0b18033198600d4695806100c6121c24281311fc218f43258109094e09e41678d06837700cc01a83b10376146429084af0eed06ee0318065108e20d42e6840d016e0f8c3ec419982ae1a3c0cc85cd099e35d20ccc5b5033206ec26483b1108d06ee1848ff90bd20b040dd847f102106ee27181c3056a10fc409419980c6019418485b50a3a3d1c50587210c5212141f181991ff217a416081bb0762138c0e1865b09d60ad47e1843f0a661f3a0ddc7ed08f620420ccc06300ca132426a83b1105e02dc3ea418d87621ffa0b7c2c1058a037c3d84157900616c423f848108f21fdc3f287f91efe14ac3b740df84d207ca029c0df00a5053e291852b0eed037e23c806300c2176413783031dda05ec15c82cf00fa0034008806508fe111c233840f17f20dd2029ceed029609bc4038053018a07cc3c2885105823b5c38e87170d1e37248018ebd102e02d441140c5900e0184018806300ca1efc16783e7058a023c2258c5a8183398c2f440b7806600d429984e9095d02d62ef807d04d2088a051c07d04d2234a03fc043007e145428582408097055c13b8ed2808f3bcc03e828a802f01444594009801201fc00b8b71017a0db459f4017809200245b3807f002e0ebc772401796ea002605a806900fe01240608049029e2dec073801700922dec03f802f016a124c24c80b7168202ec03d8b8b19be0d945c3804700120114196836f01be0312023c499016e12541178188801300ac0248b91063e2e64023804b005a2e2416481990012188c339866d0696028c0dd414f809201fc0b7814f172505be02480bd01922d045c5817d09a5053e2548b96802f012403f8017031a2e5a060cb93017a)) (q (ReplayFast.packedGroup 6 0x7a0dfc0b91f7d06a624b8270834f01f41ba419780fa0a620abc07d053d04ce03e829a8207038408440f9818e074a06fc39f00bd0316652831119f903062e18ee88167375c71881e907d214c41c58ff1076e0354197802b1b9e094a051c07d0539024e0af84a68123002c4fb40058c861a840538005069101961b3802d018e04d4317406382863d22030c0b10aba388202fc0bf09ed011e0a1804680a7173c7b5403598be05946104033806632ac1878c9e80670c5467f403187c60f744f34011883a160c20a400f89e617fa006c2b9045e0aea005c00d0146002a006c00d00221d7c007882d0642201a008c00f090211e404b80110eea1fa440c880f005f16c42958f7e802301840058065012e09ac23c8481005e07cc160800f00a6017c03180110a561b0438f87230c560c740c78f9d0e961d0c0f78090805f003c029848108f2025c008852b048a1e543c7814f0f310046005826b001e1db43b987710806055a007c00d00a600bc42887a7001e1f6401887810eb614b40f782450126263c5948b2d0cea1bb4008403180a6387a008c4810fe5003e0298e1f001601f4136882b002220d40198035001e1d6c7ca818f191e324c24e8c96801f002c03e826d001e2134018853100a61e9c01780351d621fcc41a856f07760e041c788210f0217bc0d486cd1aa6200a018c00d10a2002c03e826d001e0c34426401180a61e9c1228780801f014c3d3824b106a014c2af805f00c60194275825b0c3e037a005c00f001600c426480110fb209dc111401180a6003c00580c5002202cc3c687d70f96168c28e871f0d323fdc1f087d0816700c4264800f04ee02cc3be84d50eed02ce01884c904ee014c00780b30f4613543cf40b38062132413b8011016614f42de80c5052a19e43f583e1104902ce01884c904ee014c02f8063001e096c0088033106606fc17780f88063014c02f8063001e096c008806100621df40df80b2806300c4029805f00c6003c12d801100c2092c059c2cf058a187c66c403180a6003c06280110f4e1e8c3c785bd0a763dc43b1400b818a014c005878f001e1fbc29e87f30a5200442d1824b0e3e1a642b283e30fd1002e0058053001e1e8c29d80110f4e16f41ee82950ec5002e081800f00160f6c414400b801e040c4268529002216f42f5854900be0194062839b07e6030400580530166018c0188b4b1c7a1c7c38b82810266096c3e28c3905fe084c62140318206003c4268529002216f42f5805f00ca03141cd83f30062086410d81970dda1c5c2fd4197801e014c02f806304b62ef2018c00f109a14a402f8065018a0e6c1f980c100220184018802f1c8a1f141828757184631840b28197194d040e02f8065001e03141cd83f30182002c02980b300660f740818ba3174a30cc0d3830b197d069e28f82190436364437686f48207003c081805300be00c4031825b0496315a081c011001e014c02f806304f6040c12d824b19ad040e0308063059d031624080c1801a003c427885100a61eac00885a30e2e358c11a8102802300343df8481001e1eec02987870f7a14743d787b507c23fdc37b862708361ec2007c00f0f7a16c4008800d0f7e031438e868f0181031600785fd0f7903067fc847f0f65004600784c900221edc00687bf099a07d43dc400f801a014c030805f00c6019400787ab10a2030426480111c06378c38b8d63046a0312060c00d10a20b142de81a710760b2406041a7801a214416285bd00a61eac6f1871d0e2e1a3c6b185e5046a173c3e48097102d030600688511096173477c4011806600d4119400f80c6018416781a70b7a0b1400785231bc61c743478011099217942c485cf090211fc23c87e71eae2032008c2c5001e378c38e868f1ada0b14030806503ea209c23f844d1f2a082c3a9400f806600d4060823301820b140298061001e0044031806503ea0714417847f06b211346658d0681830b14060802f006a14c429785690ad61f4c680824f183903062de82c5099203043fe82c900a6003c019803500c601940e284e703ee12c2060c0c11d89069e0318061059e014c0078033006a069c41a852f059212c40e281f78b2a07da0d3c2c500a61e9c0318061059e069c3c041f58bae15340088065098611fc0fa41a780a600cc12281a71c3e32d20fbc59d204907d6240835483e301f47aa4103801a031606287c881bf135467b402584c231fa006c103004a00340f885cb0f7a037c38941f18206271c0124103801a1e02012c0530f4e0036029800d0a7207dc118820f0f2609fc3c380530ec6353c38f86990cee1b8c399805f0abe018c12b851d006200bc0128033049a3dc414a8267099207d40f882770f3e069c251871b182231441998fe1020618e213fc0530ec601f4136879f09aa3dc213bc033006a4042133c053006600d42b18e3b099240443cf42318b5e16ec2dc826d0ff907de0fb820f85ee16c4006851d180107de00680530f1a157c301806100be00bc031806504b61d8c7ce824d0126185c60c408f8b96397a02ac2f903ed0036169808f0a5209fc0298033006a003416c80550a5e12bc13b87b10f261dbc25884c90ffe353c2e5854704ce397a02ac00d011e014c02a87870ec61e7c0d380530ec600bc01982310e6d015613f876f001a09fc3fe81ef0a8e023c2f6806100be018c0328de3062e) (q (ReplayFast.packedGroup 6 0xf2c12483cd0cea293c0b78a7e879729d40dd8ae2877324b41e68922840b0f441808399040a1c5c27685470bfe264a180cad1123a0e0c4be41f58b9609ac358847703e90afe20184590d9e1cbc6be8deb1d2a29ea0face6f0e5a19dc02883ca809700441c282ef07720afc0ac804b0602118c7a7807f03e90afe1c2819b057e0bbc1f58ad11ba20e5a1f5c2bf0d821c5c6e48399137a2b244be85bd1b560a1c0b0840887730e140cd82ef11fd0e9e2348d1a8733174c6a086050a8e261c2018192872f0e5c38b86c11326373457343978ba635041248f0f0c090afe4968923123a0fac47d42478ba61814102872915ce189c36042399f120afa0b7c16f1fd1087e1cc839700fe008a008c3a70ba6087c1c28011160a2ac449584d707e22b92008c385043e174c13585390472119c13b8f0d125a2acc573852111a2064c6d88e6d149e19d435a86f5029613f47698993048e159479083d9011a058c00883b8847309ac35883e70a72147411c85bb1d09087e1d385d307e62c14558892b043e14ac26b8e8515ca11dc53e43f38ba60f9c29c821f0a3a3a121f8c26b0d620e0c4c843eb8b7a3e02102cdd504090f2e4b78a39131e244a1d3c05115290e161f3816b0b620e9c028838507960fac5578c6b0a7e3a121f6ca6b06de2b221f5c5b10bba407c18480b107d61c5c6a08a951afa29821f5cde30bf614ac0f643cb82d6014455883cb00a227ca1e5c3cb07cf014455943cb8a3a14e41d385b10795087e2dd821e87c709a415f43a78b960e9a1eec525172d0f5e62f8ca502be320a1e8cac90ba6291c4918987036624bc4c743cd8ba6375412484ed0e2e17fa1e4c0c51a210f1e7c286f085e300ac19782f08783080c045409b8b52109c0ab4019813600646a2434d869a339a102c205149d0e9e2e78ad281af035c31d8e8d074d0e4e20183871ef9086610c839281d301f479240858a2e021407443bd84322c1a1dbc3ed07d601ca1d9c06f07e109ee6df86cf04f50e16028816b18d627cc1c28ab2873b1414285857c872729641ed8a8e871f14c428a820303e60efc1f68d6a84cb187c132438580aa25ba1bec1491bcd0dd61bf837b0af50dce1bd843686c300ac1b4836117dd0a5e2ef85c6846b08d46fb8d52850317fc14085fc843f16f44db400f843e0bd400382970e52114c313800e86df36dc54385fc84cf099c17a836b8e52001a1a5c36d0311086610c834b07c228ca1a9c3531a510d9e23383bc86cb124c24a855f11ae35da10cc3e3069508566228215043230d21afc47308c9001637980050ca90d660738fa6850f0bdc14343238bb20c8a1a5ca8107ba2942019c033069633aa052c07b01490d5e62e8ca302be3202088c11105710ba61a08c98819302f40648c3a806b00d465240bb981e0ba405d8c4a86ab3b040e243539a160c44659434f8292111a1a5cc99062233621a4c5990b52169c105433b82c6308205dc1651815000605d800084130cec65140b7841202da1a1cda705d90d0662c815f18f9000609780008677307c0b08c80866b140c28783b6866709a409940fd8b52169c07e432d88f2119a193c55f0c3d08266048c4902c230120b8c1711646082458f815f16410b2639e82c886470bfc76d431fa04615920f9c507084103f607e81f28633010c039431783c2079c051430d849a092c47543098aae131a14ec55f12a20a744ab429b840e0a6a17dc24d04961d920e6c4990a0616a425e80a2807b00f40e640658c92019217cc13d08990bc6281850f0775085e1e382a10c8a074a061c0c30c4a18cc31f863d1fb60f6c04a4001842e0002174c16102be301a16dcc3b078e33ba16cc6c720710b5e29581ef0bd60e1c2a482d709fe1b3438f8d890b06393a16bc58d0b023dd216ac4031cb240e2169c24d11d9051603e84950bba3c92048c14501b602420d7cebd1b1a3b5a092c03f0249067e0cf81ae8593143c28483d6858b1574823429f8082010c15a429d93220f744b1429b893a07b2018c03113ba285a018c03113b60f844ea42998a0e14041b54011865e004214acd7f1faa0572133cd571b6a0534648845509fa099a140c4f30b06114a13fc2f51a7d07b64998865050224d413f891f03da11cc4924281925211fc23c8481123e249448790391b921b54421886484ff09fc39486271d8a245213fc5d30ef237ac6be81b31262243c05888f484c3098416a41ed83da1ca46da8d57012e240417a8243829a401464841ed800e0bd404b8900839f090c0e7406d83da01f403681e3051604ca0f5c67f1d99072e03783f8837307940f580a28163070c058412381863fba052c0e702a5001e13d86090c161b3c764400384d2065a000c1cb000e19040528001000606e2058c5550cd20d3c0588307048207fc0fd82310046048c806427b8e5e3b3a13bc51d1de23682138c2f51b3e1ca46ab86270bfa161438a426d826e028a133c59105b503ae073863f0c9e0c8c7df400b801603aa092c00b024905660058158849f002c1a1423380160e4a118c00b05ad08be0058fb08447002c5dd421b8016102a109c00b080d083e0058e428417002c7204089801602220fbc00b0dcd07d60058db283e7002c6d440238016008a039c00b00e5023e27a84f9011d07a6097811c81f300f407c41038256040a0e9c361068107260af83fc83770bec0dd401f8392) (ReplayFast.packedGroup 6 0x15f41bc858e8177019c00380bb01da0a1430c8b9b16c6057c0b28b8509662cf2076c067087202ee03386190175034e0698b8d025e2d9a069c12d026a2db205dc5090a0615e42be83790272163a05bc1390af9019e7038067012e0bb2033c067016e05b405d861f0bb60bb205dc067009e02dc12e8f3502f2001c05d82850c3a342205dc06702da068c05b80ed0906019c0bc861d000e013c0b980bb01a60922076c06702da001c027817302f202ec0698f3508ee0a4a05dc2691af6071415a40b780ce3cd40b68007016e0a1406980bb08f20a4a05dc61900ce02dc79b80db05ca05e40b68163068502de033817902e6001c13f8d7b056a168405b861900ce04fc6c180f702f205dc027800700fa0f1c6ec8f3e816f019c0bc8173000e35ec2ee85a1056a09fc134804f044a05b407680a3033a07640d685510a5e02dc0d085170466087c24140b78a5e001c0d6806702f205dc1128dfd03fe008c30c8dfd0a2a15441e385790c0e13c2033ce07013a02ec003807d00ce0bb413582271af210f477b861904ea369c30784710406083c233815500ba016c02b805904a202da033c09d0176001c1768ef70c32183c0d3826704b2369c1358619193a01f40878e8d00ce0a2c080410f80fa02dc142810f051504060808cae821f3f9c087409d813a104c05d409d80220acc12c809c8177001c0ed8229030e0db40b080bb050a0a0c6cc416184520db40ed825902c109fe2ec8d7a845308a40ed8a1d026e066a0aac44302aa0a2a114c1db03120bf41764227888210ec0d341db83b60604003828505660d4a0edc2b305da184c7eb809704fd043e1138c1b061e043a0e2c5dd033a028a0b0c1611961068628981db045206840a281c4848f10c412342bb81a635ea149c46718560c7c643427f9ace34d2133c45b08cd092679a824884c704dc0c442618afa14c478b424786ea0be211cc18f093d086611c82b8842f3e445cb42158c320f5a0cdc19b1961084e1d78f8c840b177c15d41e981963ffa0dbc29305bd001e003847308ce001c23f809705d60a3201ac4a90069059e0b38cf08337331c6454193842a33ac664821d1875059e6778c3b19da085c63e41638a0e38a20b0cc8b02c230ba0aac059042505362a5819c823317dc16e4099983e026464040ad80620bd4056410f990a32a40b08c248203318c0af8c868003000467040c196fa2e3a000ccf918de30f40008ccc8163053449383e1121902b610c83bc8157333c687821d187d001e1778011000e11e40c780ab000e11e479a84671a35023e06a808e8157119c651409982c63172047c3b50711012e0258c82811b0c3c686404b8676317a012c3b30159001e008818f000e00944e98e93137100960088007004a012c570402580220094025ceab06021c82012c0070022063c0608ac6800f0234012804b138226ec316836f1bd6001c4d789bf05ee06a449f408d80220094025818f011a0fd474989b4811b174c008802500960c6c4e2404b8336009402589c1134e26cc5418ec48097004401284770ba6063c0468e93134a012c4d6408d84fe26aa012c2ef004a040408c402585de00440c78101004a023c75587210c52198424483d91a96364c0a585070a2a059c0468366811f00441778101004a063c0478acf1242352c6a8814b13060bdc10282630d21023e008818f01820bbc08080251a9635440a58aa91b9a25da012c18f004a3aac2de87171a82358c6f5869b111a02644ff87c311fa0dbc143808f0162251204cceab0e3a1a3c2e985b6804b00945038267159d00960c780ab0ba6120c1c583e9004a0b1418381a9068a314c758808d01320bd45078903111a100c29f810f032639b40db867509fa218c2798d5c813314c45ea8ca117a621ec04c40ab831e186c6528483048e05e40bb817302da0f0c10881a91a2231046388c8319a60bd403d80e7141e240c5038a250156100c12686410326194c34881e90639040630c82ef02010466234828c804b174c18d8024811f29c44f28eab05ea1c5c0478d6304c10406008818f194a114408c8c5f0202347c65282b302e605e40bb8c8318e23444620817505ea01ec0aa8650844b015c112431f82c6318a18dc4030613064c50f43018c52210a15fc24d0a420afa106c2550419072e0e580ac857f0c7c24440178b560fec1a385d50d8a1ba400b4271832634f20f5c18f04fd03060f580c0849334d46338c2f08be058c645424784aa391c6734025931a00945074227992a31ec0b08c16841b0bdc198420585ee377a0facd530d9e1cbc1d041ef994a30840b08c828353177418480b082df0bd47ae416b874205666cb8ed880971514138401180a2004423c8a95156631ac55085b11efe120453040178852089a008c01702d607d4008816f0096172c1c2826b0bee07bc0ac81fd0352118c76984350702052c102820d15a20afc573420d8a560fb41e68a750a8a0432102c3b9123907be1028301048e2b9c4c9840303de0bdc12281b30e5a1ca439886771b6a18ac18d845309e608340b08396848f14ac2ff83990e2d0816496892311e6151c6ea41f5870a012c13586b10b96081430287290c4e091c0fa89931d8a25ba123c92d1d8a244a102c4770b0d07d61c183e682df0e1402581f50b9609ac1028ed3029605bc568891d1592372c360416f8772091c27c853f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x35c6c183330226023400e40d7827e0cca069d02d0001033e1a382d4819b092c1694035806a0f5a001c8c9037621d2000c0030001032e00181188187000c06b40c1800603a205ac0030169011e00180468177000c14840b780061afa051c003034d0276001822c8137000c065409380060a2a047c0031e89022e00181f0810b000c7a0408180063612034c0031af101260a58fc68073025c00840378e3a3b62016c105084900ae295852910b100366e08854801300dc061400380d200240158bff000621dc00184930932013c79681b1001900ae11080688007000c02c805d089e01a2006c00900560cbc20c80a2800700245cb804900d200ac19782591fa63a9420f8085005a01cc1bd8335092a124c0048ea502d22ffc0018bf500560204246833707b60e7c454800d167100b6015800902d22ffc1b4802d0252050c0a4813d16be2f345ba80e103ae00e2042c06900123a940b48bff0102124c24a88b4810300240058be080d32fe4004c0690012015c79b8e0a80d3002402c805d089e002402b80131ad601a4004805900ae016c02e85110b52002c06081b700c901a60768493092a1d44047875480cb117c14a4009810201a403280090b52109c0428065001201a40a08fad05e22f741af82588103002426c806517c901b606e808a80d30024032806d0136109c0348493092a02047de8439110a221c50e808f899a2fea040c37d17b901a62d484930932001c66f815680cb002403280d900d101960048065010211ac26c8bfc810300240328427001601b4288809d01021424281857706ca023a045c37b04450196004806508de01b4159802b065e14442d482ef06860c5c06781cc80cb01b4004808b00161424288850309660194040857680cb00ac22484b3084e237c35e8b6117322fdc5c18bab16a22f3c049803703a20192036c009092a124c7dd80cd17f90026004859f00da04fc05d80db02e63cdc05b40bb817604bc28485030af6187a05dcbfd1ed2096205bc179022102767c582f11fd501b604e806d1dee3ecc5c7409d8a12140c07980b680db01b42888ef705660d0a040cef7068501b60d5800b00d90026040810f0012142428180bb06ea3cc4069857b08fa05b4109809c81a7142428885a9092612541798fcd037207940ef8fbd000e3ed4239847d1112215c436887d05ae220a05dc08108ce11e430a8be48103002408785090a06002c0368375055501b6249849509c204ea004c12f001216a42498499017601b4099861f036a0202036c009025e034c03680818a06142404040d38c3e02ee2848503016f15e405b81348013043c097859f0b5204e4004817b03020ae2004c10f025e04e439e8361001600ac016859f0a12169c2d485a50a06166409d857b020211bc00480d3116e03f4105807506e602ec1cd862f1c2602545918b2b062a2cba09dc61f026904e600581350a12140c0a4861f06ea113a09ac5090a0615e47d5412f821e0dfc17981df092a124c27081011f9a163a040c57b08de02045dc410f97fa1a0c23340f3892a124c0d584e0819f079c2cf85a70b5216942cc82a5019e082a05dc1c7046e2eba04ec59f0b4a0272051c493034a07b204ec17702e60d22047c02b065e124c15b88d8811700ac197850f0a061a72042c197022e10e2040c02b09262cc45d0829b17c501b6015832f0a0612640f184bc801b3b7c164400180160034000817b08f204dc2338356801b000409b800102f6002c10a4001801a0004005806d08f2119c1b690331a3d01b6003807d001617cc040806d1ea23de430786110196069c1e98f4f05c611e47eb85070a2a015c011832520a901b62a685f300fa11e40f4860f09663d4413040018016022c6a5800b000218645f34001813a3da4005808b0002003404e808f0a9e0db40c480070aa2120c22d80d500fa09a41518f61032d000e02884da80030004006808b00160d2c1538ef707ad000604e800d00020ea40058007014614c413485df052e0814001806d029a0212051c2590016186468e4001813a022c006800b000e01f476f84650312116c23982590546062407482b100010276006836d0016022c04e8188813f005402c8112813b3bdc68f408f81aa023c04f408b8566019e005828c801b002c0068209065a002c006861903dd0036159800700160a347f18181166a09fa005c00b02e6002c0bc80670b3e001c15d8067000e002c0b6800d0b3e05e41428d7a801b167c2d385a90b4a01f411281770415002e03380b7001a019c28885a9000e0274213800b09660d0c152826c8017019c04e8427001a143c28880070146002c0bd81830115028e05d80410b5205c4097831701463fac09d83b6813b003403385090a22140c087809d01e60d0c2378ef70af9027600680670a1e02740b882ed0016060c1e0410f817603cc09b83dc820314242818246817704dc10b400d80ce003405bc61f173608e46bb400d800e003414280bb00ce144405b81e70202043c09784b301aa0bb41298303068504be015832f0a1e140c1dd8feb02e1043e03381010b3e136470e818108de05c2080c21709660f7205bc067001a02dc77b859f0a1214442d4849509320bb4173817f047a086205bc5090a0602dc2bc400d80ce167c003800d1dee35ea076c05d00b60bca006c0670b3e16a424a8499001a019c28485030af2) (q (ReplayFast.packedGroup 6 0x12ac45e407f9c1a01944678477115901ee0d4885480db374c3948627118214747a388ae80d7001c45c40658b6239a202ec94900ba01944a2894f128621540c78879090e14e429f86d912963354446405d88f201744a340678b9e028202ec85500ca25144a484030b9e063c42182710dae253c6da8d8900b90196032847f129d0196032847d12810196239894703ea250a02dc05b000d01862af824d00e50176240894080b7177c060405987b60b6202bc1272019012e0d48abc806f00dc549805b08fe2aaa022c163008a070201bc059083e2aa42d88a930b9e00dc551804b136a378c185808b0e3a0fec362868f0846179c08d82c104fd012e80c8d48806f00dc02e804b155216c42408a5f1cd228dc26f902719ba3adc02b403795262a942408a5f15520c2c01b85d90d1e005c6a4808b13690176553848114be22c4025818f00f6244202dc60300b322c4233806680af001c45840559a82374a009c01300d9011600980908087004c118404180263f0201fc013011100ee00981f68047004c011402580263de42f986110c1e028c298821b08fe01f42a6802507a600fc6d340258026028c135807d040207f401d8467064a103c040808f059a0b2c10c83b7004a01ac19c8fd1067d00fe065809b065500ee233838e804b3a3479d40158322121a009c225004a060400a803b0026016402e809f088e066a012c025002a004c02c805700b6017473b8065089a34d2012c05b004a015c0208257002a00fc00240418076001c13580130086015403086b10905005606a8015007500fe01280b6802b01fc0034013844a0054009803f0082034c06b8471008a05748194045808a035e06980d5804a1872069c03b0016089404b803b00b2015c02d805d013e0f5c2398294806b00d468f4025804a00ea067caef0c0902de17d877f048a1e9203fc0430082176418583e280ab0c0c02a40458bb20bfc022405580fe0a6405b404584de385201dc75d019e01143ac805510aa185c01d405580aa052c069873f02b61d3402287590a3a010c030874504561d1a069c0cf020e1d8202ac0cf0ec201143ac85390a3a010c01f804101a61cfc17a80550e720c1c7fd823b0582073a069c0cf0ec20bf47768e7710aa062c1438734808b01143a280d301a901160678761008a1d546f58729074611dc3a083c50e9903563a480cf0ec201143aa8deb0e561b142e883471aca1d1a069c0cf0ec211cc1b7874c808b0114021854b0cd1033e1c8875508fe1d242ea847909021d3406787448077157c02b805b0422092c01d40c984aa3c9c00240a7848a219a052c24b10a902862dd8ec50e3a19fc77386c51d263a8c0c7810480f70f8429d82be80e70954002406984f20b3a01dc25b000900ce01d8e56803f032431e400599e6001464c806918da04b400f8c3b02fe31f407380330ca20472019cbc70066196402340338c6e1924709806918da007c61d8005193200cc678817f18fa039c62c82e9021607242e18073183201e409180df1b02054a039c01f06da30ea019c005003e30ec0698125029200cc00f8187187501a600f81831875007e00f8c7d19e6001478d8c5900d201cc20f817b030231b426282791cc200ca039c25919e5007e00f80698016339a00fc005003e31b464c812d017208fc0028c99003e31b409680b9014a0654050807b00d233641428ce680d3028403e801f18da001403d8c9901722f1c16080731c7e1954141828f19720af41ef8cf119e601a425240a5803e31b400280a7193102860028c9901aa007c6368007014204b405c830b00e608fc32883c30c6e120c22880a48143052c050807b083e33cc0a180d7089d035603d814b01420014131407b80f631b400fc01f030a00146758033043a0aa466440a78cc6193c039407b98b2038c0028c990262052c174801f00f602e406a86410cbe029c0a8815301b21944324810b046a0f9206cc00500e6326206ac005193203263298072803f001464c81bf0c82194c00f807318d9007e00f800501920aa401940c9855e007e050801f060e08ea00fccc9000a32640df86410cde007c65c88550296001464c800706820a3c6734073825a3c1a031c00710a90016031800519e5018e679806b1c650016002841f1e610016679817318da05b463e80e702f233ac0bb8c3b0316034c5e3814701ae00141ec80db00e60c64664823b043a1e743cb80eb0242122c239842f08fa10ac323829f072a030432b86d90f361e44160825f000e1e2433586811ee603d400f827c800b051c0698005049e10b46b3400582ee33c4064817318da05b461d8cef02ce03541b1800500c6316206bc37b06ee0dc40b340d582ee0b6a069cea519e502c61568046815b075c01e408d8c06084430b820c80a303547b0404f80a2012e025803913e5012e55985b118d617ec38b8a6d156a11fc0084031912a012c520818f001600c4652404b8c3e225400ec00b003900c6018801d000e05e40b68ead0396187468c804b08fa3cd468e404b815a3442018c01d000e05e40b6817308f211fc240801108ca3b9413f803105120262018c04f04ba3b940e58ead1a2e32046718c1f197600c410380b0804b0894000401d803a034c1d3401d800200741728ee508da11dc000804b004a1a0c1ce80f0809700040b6809908d21a0c025401d8002034c0bc800719f2) (ReplayFast.packedGroup 6 0x21ac0d788bc804b0c9c0124035802e01a400680510ba60154745885c805f01a4006802f11d100466a88010805f0154434401d8bb21862007c01d001d00362af800c804f011400740258abe009a011c025001d0006000800e8043058c007401f8166003a00ec01d000d0046031801110aa007c00ec0250039007e03788548023025c006801f0022014a00fc8f7001e187c0304011801a003c13b861b00c223ba006c305003e004430f800b0019007e00f80211aa2004403140219e9e17642fb807d01460f4c756809b007e141c286808700460c94159803503e5007e00f8eeb08da0044007848107de0a7468b401f9daa007c0088d5110aa11b40b682e3007a3f8a00fc0111aa21bbc191885508da05b417181171fc5006e17f826f0151004630f82111d8e003c0088057000a137418680ff009900462ec8264801f005c00d80110902007c0078a9b14ca00bc48b401b8042007c00883f5003e0044039836f0c5a0bdc6f5801b0b9100860078ac4803f007c010800f016a01aa00fc01f0043003c01b401f801e007c23c8ac4803f003c54d800f0c3e007c0ad8eed04aa019a00fc00f002227e417a81590ba6003c6be81b31b8a29940258974801f003c1688068803726040d48a6e801f006c23c800e8037003c00885bb0036283424085fd13d6229c38b401b801e006c0a58070801f006c0a580110b76186c2fe80130e2e37246a0801f001e3bb430d800b004d003e00885bb141a289c1ff8d891f02003c4f58a051b8e00e200fc0110b7617f438b8d410c36004c00d814b0bea007c51380391bd6172400c82ea803f00442dd85fd0e2e3504776805a803700442dd801b003e00842fe87171a82016e23b847300a6241c4c08d7d12cd00e602e8907144d008623c801a803f006c00885bb08f217f438b8d410bc2289c6f585c90352007c4f58d7d1409006e00885bb181a004402783211195005e04b80688023004404b8a2500362c6c17a85cb0c121ca46ab8db5002e2bd412188e4803711fc0084017802210142fa805b11c9004600b801109022c6a008c8e50036289456e81eb0021006e00d802102b62bd2010cadd0806005c2408b1b11ca174c1848038802f006c0a58add151a008458d801707262bd200bc01702b6006a010c02108f22bd2010ca8d15ba2c14472818f03f240e200bca8d0036052c56e8a2500422bd41c3886f0d961b3c347872f02de2c6c00b8d4913a1005e1858add0116005c0728b148043289456e88e5002211e40f58b1a8037008458d85d915ba0c2c2408a8d0c3e1bfc041899f04b20d1c00d8d2e80e3187c2ed40218042289456e8b0503d62392010c2fd1dda267c046893880371a5400d835d06b6008403884c106aa064a033c04d0009003e033800f0e520f52039c06706d501be005803280db21841fa885e80d30bb401982ed08f2119c82140679b6a189c140404d819a013202fc2ef002500b601688e880af391c039400980ee0022029c61d0191014603688c2809b25d4122891680870bb4009401f803e015c27181fb03fe09cc117403d9ae6045407782e0806b030c1df40338c32004a014c029110600d443e8033111607d443f40358066222c01a8deb110e413c2a3807a806b00d4444402988ee222443e80330052222a01ac56d10fd00ce43f847f1102013c0338888805321fc2b683a0801b1764006402784aa001442a80a5014d007e1838042803309a40294009804e002200bc5a1002d004e68e8033002631c40238c5f003201bc038837106fe345468f81751a4234640098c71008e317c09580290ca21954324801f007a02b40ea8cfd19ce0b9401a82b307ad00d60348102803f031c05e808919490066155801919060604688844f0292031200ccd1f194a011c62f815f006634640098c7100323084027805f083e0d3c67e8311003e0cf46888123030e0f6c0404019994a011c62f815f006634640098c7101c204ac0148019083e047c262865504f210b468a80f905861ae200ccca5008e317c0af801318e22f9c1a781051c7e09e465e801900a100ce019849b194900ce01a80331906004c6388d1f08de308425f805e8067320c0238c5f0066347a01ac047009a126c01a404d8936096420f8ca50d0e013403c8c20809b0e6c0098c71008e317c070812b023e195435086511c262f9c05f804d012a310403a8d1f07560e941d68d13010a03440be809d069902161e183cf03a6345203cc4a91a3d017e1ac86511c2604b403c805f0d160e6c2288464808f347412c8be7085e011a019c46f0675004e0b98d1d030605ec6418ca501220214620809f1a2a028462f80290262038c04782a51a220c4c67380131a320d8c15086410c96042413c8fd9055234840198cd0813f04f404f8f5e81432f9c0c28d110162031204fc4311a39024605c81831881023e0c283c8810b04dc0bd83d68033078400c869f033e1544042408982ee3102040cfdb188101fe4308055119d010e2ab81c309c6015c1208351015e010a02ac0550abe180c30b8061099e132429085390762043447040558a4209340c680550de9014e0a283b109c6015c0d483291ce500b62d885cf1db21c7433f86c50d1e3fe42db84c9111601fc46e81dd00a6177447380fb068a3c2c46785f5028a22f41fd802d082d01fe2e78ed90e3a1a3c2db888b00fa19fc03f889f0a66))) (q (ReplayFast.packedGroup 4 0x240108d9300850026003813f00fa007430c85f3012500161938046800701a42fb8003002e23a4434801104d6013c00688cd08ee1ac44558f2310aa0bdc12289070e5a1cbc33e8629071a0bf42c985cb0c32141c2868713000a02ec0678015058e309c1ef8008801b000c00b88e90032215417b845108ce003404b88c10c3209ec241801f11390066001801711d2004413585f71da6052c04b801911821b7c4704017800611e4466801700d200a423f8481118222ac6a483870e1236d4439801a802f003423c847f00d2008c001889d11822334027848100b222aa001c025000600ac23b816b10b5000e29585b1004a01a4301861900be09ac2e580030d6221542a38e84800700940168603002e000c241402d804a180c30c805f002e01a42e5885f0b621b0429581990e2e228c6a08477036622fc42a80491d5d000e01285d300d20fd443084450a8e14fc001402b802e01b4012c04f002201a40068097005a11e40118481011600ac0128ed8805b01a404b804f005a230a012c3fb0e2e37240128031112e053c44840259b160194452401180d20bbc01284790bb20c142338f4f1a1e006c13780111aa205b40bf817b194602ac15c8219062606f477e825319c500961778032801b01a417e802f00d2003401281fd1b4e052c0ad807f006a) (q (ReplayFast.packedGroup 1 0xec0068d93001e1864013400d800e09a40028133059a055c0f18f2f0082010c341816d08ce0262002c00500130c9c0094005800204fc6c180f7000a) (ReplayFast.packedGroup 0 0x3001600240008009000e09a400281331e5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21533 : (runProg 6 (evenMask 217) (s21533,get4 s21533 0) p21533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h44 h46 h60 h64 h78 h79 h86 h91 h96 h106 h111 h112 h124 h126
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s21533 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4574 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z5552 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2093 57),(R (R Z6697 u46 46) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R u65 Z206 65),(R Z4790 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1316,(R Z5737 u112 112),Z1316,Z1316⟩,⟨(R u111 (R u79 Z2447 79) 111),(R (R Z7358 u30 30) u46 46),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3566⟩,⟨⟨Z446,(R Z5109 u86 86),Z446,Z446⟩,⟨(R u79 Z1593 79),(R (R Z5845 u112 112) u126 126),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u117 Z2737 117),(R Z7711 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5281,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1871,(R Z6278 u46 46),Z1871,Z1871⟩,(R u57 Z2916 57),(R (R Z4182 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4642 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1151,(R Z5579 u126 126),Z1151,Z1151⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z6847 u30 30) u64 64),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3317⟩,⟨⟨Z281,(R (R Z4849 u78 78) u106 106),Z281,Z281⟩,⟨Z1340,(R (R Z5761 u106 106) u112 112),Z1340,Z1340⟩,⟨Z2582,(R Z7444 u30 30),Z2582,Z2582⟩,Z3645⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5163 u86 86) u126 126),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u1 Z1666 1),Z5966,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2757 53),(R (R Z7768 u30 30) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3878⟩,⟨⟨(R u65 Z849 65),Z5309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),(R Z6362 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2937 121),Z4234⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4694,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,(R Z5673 u112 112),Z1181,Z1181⟩,⟨(R u111 Z2234 111),(R (R Z7000 u30 30) u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3385⟩,⟨⟨(R u4 Z346 4),(R (R Z4874 u78 78) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1394,(R Z5782 u106 106),Z1394,Z1394⟩,⟨Z2649,(R Z7535 u46 46),Z2649,Z2649⟩,Z3716⟩,⟨⟨(R u68 Z586 68),Z5224,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1763 u106 106),Z6042,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2818 53),(R Z4004 u78 78)⟩,⟨⟨(R u91 Z958 91),(R Z5388 u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1976,(R Z6478 u46 46),Z1976,Z1976⟩,(R u57 Z2955 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4760 u78 78) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1242 57),(R (R Z5710 u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z7139,Z2346,Z2346⟩,Z3456⟩,⟨⟨(R u1 Z389 1),(R (R Z4896 u78 78) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R Z5816 u126 126),Z1496,Z1496⟩,⟨(R Z2713 u124 124),(R (R Z7647 u30 30) u44 44),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3778⟩,⟨⟨Z654,Z5260,Z654,Z654⟩,⟨(R u4 Z1822 4),Z6162,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2880 u64 64),(R Z4048 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z5531,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R (R Z6554 u30 30) u46 46),Z2038,Z2038⟩,(R u60 Z3061 60),Z4511⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4587 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R Z5559 u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2125 121),(R Z6775 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R Z4797 u78 78) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1328,(R Z5745 u126 126),Z1328,Z1328⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7390 u44 44),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3593⟩,⟨⟨Z461,(R Z5137 u86 86),Z461,Z461⟩,⟨(R u91 Z1597 91),(R (R Z5852 u112 112) u126 126),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2742 117),(R (R Z7726 u44 44) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3859⟩,⟨⟨(R u79 Z752 79),Z5286,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u53 Z1888 53),Z6298,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2921 57),Z4192⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4658 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1156,(R Z5586 u126 126),Z1156,Z1156⟩,⟨(R Z2215 u47 47),(R Z6862 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3337⟩,⟨⟨Z304,(R Z4853 u78 78),Z304,Z304⟩,⟨(R u91 Z1375 91),(R (R Z5766 u106 106) u126 126),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2602,(R Z7457 u46 46),Z2602,Z2602⟩,Z3675⟩,⟨⟨Z546,(R (R Z5172 u86 86) u112 112),Z546,Z546⟩,⟨(R u65 Z1700 65),Z5981,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2761 53),(R (R Z7793 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3882⟩,⟨⟨Z885,(R Z5333 u112 112),Z885,Z885⟩,⟨Z1959,(R Z6386 u46 46),Z1959,Z1959⟩,(R u121 Z2943 121),(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4703 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1190 32),Z5682,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7064 u46 46),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3413⟩,⟨⟨(R u4 Z353 4),(R Z4878 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5789 u112 112),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2666,(R Z7577 u64 64),Z2666,Z2666⟩,Z3735⟩,⟨⟨(R u68 Z592 68),(R Z5228 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1787,Z6074,Z1787,Z1787⟩,(R u53 Z2822 53),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z973 4),(R (R Z5401 u112 112) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1998 u47 47),(R Z6494 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2999,Z4418⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4766 u78 78) u86 86) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5716 u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R Z7169 u46 46) u64 64),(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3495⟩,⟨⟨(R u1 Z404 1),(R (R Z4903 u78 78) u126 126),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5822 u112 112),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R Z2717 u124 124),(R Z7655 u44 44),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3787⟩,⟨⟨(R u79 Z732 79),(R Z5266 u126 126),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1834 4),Z6178,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2896,(R Z4134 u86 86)⟩,⟨⟨(R u68 Z1015 68),Z5537,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2059,(R Z6614 u46 46),Z2059,Z2059⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z4526 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z5565,Z1129,Z1129⟩,⟨Z2145,Z6794,Z2145,Z2145⟩,(R u111 Z3247 111)⟩,⟨⟨Z244,(R Z4838 u78 78),Z244,Z244⟩,⟨Z1332,(R Z5752 u126 126),Z1332,Z1332⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7424 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3614⟩,⟨⟨(R Z487 u78 78),(R (R Z5149 u86 86) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1612 32),Z5859,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2748 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3863⟩,⟨⟨(R u32 Z777 32),(R Z5294 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 Z1907 117),Z6322,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2928 57),Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4676,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1161,(R Z5661 u126 126),Z1161,Z1161⟩,⟨(R u111 Z2222 111),(R (R Z6880 u46 46) u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3352⟩,⟨⟨(R u79 Z327 79),(R (R Z4860 u78 78) u106 106),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u91 Z1385 91),(R (R Z5770 u106 106) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2611,(R (R Z7482 u44 44) u64 64),Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u4 Z557 4),(R Z5178 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1718,(R Z5990 u30 30),Z1718,Z1718⟩,⟨(R u117 Z2782 117),(R (R Z7829 u46 46) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3886⟩,⟨⟨(R Z913 u86 86),(R Z5366 u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1966,Z6422,Z1966,Z1966⟩,(R u60 (R u57 Z2947 57) 60),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4730 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1215,(R Z5692 u112 112),Z1215,Z1215⟩,⟨Z2295,Z7083,Z2295,Z2295⟩,Z3424⟩,⟨⟨(R u68 Z367 68),(R (R Z4884 u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R (R Z5800 u112 112) u126 126),Z1447,Z1447⟩,⟨(R u60 Z2674 60),(R (R Z7596 u30 30) u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3741⟩,⟨⟨(R Z620 u15 15),Z5247,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1805,Z6094,Z1805,Z1805⟩,(R u117 Z2836 117),(R Z4028 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z5413 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u111 Z2012 111),(R Z6530 u64 64),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z3010 57),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4774 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5723 u126 126),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u111 Z2439 111),(R (R Z7256 u30 30) u64 64),(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R Z5065 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5830 u126 126),Z1553,Z1553⟩,⟨(R u53 Z2723 53),(R Z7677 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3806⟩,⟨⟨(R u79 Z737 79),(R Z5271 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u68 Z1853 68),Z6210,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2903,(R Z4154 u86 86)⟩,⟨⟨(R u53 Z1030 53),(R Z5543 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2078 u112 112),(R Z6650 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 (R u53 Z3123 53) 57),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4622 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,(R (R Z5570 u112 112) u126 126),Z1137,Z1137⟩,⟨(R Z2160 u44 44),(R Z6828 u64 64),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4843 u78 78),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1336,(R Z5756 u106 106),Z1336,Z1336⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3633⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5155 u86 86) u106 106) u126 126),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5868 u126 126),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2753,(R (R Z7758 u30 30) u64 64),Z2753,Z2753⟩,Z3874⟩,⟨⟨(R u1 Z814 1),Z5302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1917 117),Z6342,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2932 121),Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4689,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1174,(R (R Z5665 u106 106) u112 112),Z1174,Z1174⟩,⟨(R u111 Z2226 111),Z6976,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3372⟩,⟨⟨(R u4 Z339 4),(R (R Z4864 u78 78) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u91 Z1390 91),(R (R Z5777 u106 106) u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2635,(R Z7511 u64 64),Z2635,Z2635⟩,Z3710⟩,⟨⟨(R u68 Z577 68),(R (R Z5188 u86 86) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,(R Z6014 u46 46),Z1735,Z1735⟩,⟨(R u53 Z2808 53),(R (R Z7851 u46 46) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z3984 u78 78)⟩,⟨⟨(R Z938 u27 27),(R Z5381 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1972,(R Z6454 u30 30),Z1972,Z1972⟩,(R u57 Z2951 57),Z4294⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4756 u78 78) u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5704,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2320 u46 46),(R Z7117 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3430⟩,⟨⟨(R u68 Z377 68),(R Z4890 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1471 u30 30),(R Z5809 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u60 Z2680 60),(R Z7642 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3760⟩,⟨⟨(R u79 Z639 79),(R Z5256 u126 126),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1815,Z6114,Z1815,Z1815⟩,(R u117 Z2846 117),(R Z4036 u78 78)⟩,⟨⟨(R u68 Z999 68),Z5524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R Z6546 u30 30),Z2030,Z2030⟩,(R u121 (R u91 Z3038 91) 121),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4782 u78 78) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,Z5731,Z1288,Z1288⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z7333 u30 30),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3534⟩,⟨⟨(R u65 Z430 65),(R Z5072 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1568,(R Z5837 u126 126),Z1568,Z1568⟩,⟨(R u53 Z2729 53),(R (R Z7692 u30 30) u44 44),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3828⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z5276 u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u68 Z1860 68),(R Z6230 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2907,(R Z4168 u86 86)⟩,⟨⟨(R u53 Z1041 53),(R Z5547 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2082 u112 112),(R (R Z6674 u44 44) u46 46),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R (R Z3179 u46 46) u64 64),(R Z4558 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4582 u106 106) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),Z5554,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),(R Z6710 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3211⟩,⟨⟨(R u65 Z207 65),(R Z4791 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1320,Z5738,Z1320,Z1320⟩,⟨(R (R u111 Z2448 111) u112 112),(R (R Z7361 u30 30) u64 64),(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,Z3570⟩,⟨⟨Z450,(R (R Z5113 u86 86) u126 126),Z450,Z450⟩,⟨Z1594,(R Z5846 u112 112),Z1594,Z1594⟩,⟨(R u117 Z2738 117),(R Z7713 u44 44),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5283 u126 126),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u53 Z1874 53),Z6286,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2917 57),(R (R Z4184 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4646,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1152,Z5580,Z1152,Z1152⟩,⟨(R (R Z2212 u44 44) u47 47),Z6850,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3319⟩,⟨⟨Z291,(R Z4850 u78 78),Z291,Z291⟩,⟨(R u91 Z1368 91),(R Z5762 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2585,(R (R Z7449 u30 30) u46 46),Z2585,Z2585⟩,Z3647⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5165 u86 86) u112 112),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2758 53),(R (R Z7787 u44 44) u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3879⟩,⟨⟨Z859,(R Z5312 u126 126),Z859,Z859⟩,⟨(R Z1949 u46 46),Z6377,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2938 121),Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4696,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z5678 u126 126),Z1182,Z1182⟩,⟨Z2239,Z7003,Z2239,Z2239⟩,Z3386⟩,⟨⟨(R u4 Z347 4),(R Z4875 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1405 32),(R (R Z5784 u106 106) u126 126),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2660,(R Z7559 u44 44),Z2660,Z2660⟩,Z3718⟩,⟨⟨(R u68 Z587 68),(R Z5225 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1764 u106 106),Z6046,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2819 53),(R Z4006 u78 78)⟩,⟨⟨(R u91 Z961 91),(R Z5390 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1977,Z6486,Z1977,Z1977⟩,(R u57 Z2956 57),Z4388⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4761 u78 78) u86 86) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1253 57),(R Z5711 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R Z7163 u44 44) u46 46),(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R Z4897 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z5818 u112 112),Z1497,Z1497⟩,⟨(R Z2714 u124 124),(R (R Z7648 u30 30) u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3780⟩,⟨⟨Z657,(R Z5261 u112 112),Z657,Z657⟩,⟨(R u4 Z1825 4),(R Z6166 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2881 u64 64),(R Z4122 u86 86)⟩,⟨⟨(R u68 Z1010 68),(R Z5532 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2044,(R Z6562 u30 30),Z2044,Z2044⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4588 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,Z5561,Z1099,Z1099⟩,⟨(R u121 Z2126 121),(R Z6778 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z225,(R Z4798 u78 78),Z225,Z225⟩,⟨Z1329,Z5746,Z1329,Z1329⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R Z7391 u44 44) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,Z3594⟩,⟨⟨Z462,(R (R Z5138 u86 86) u106 106),Z462,Z462⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5855 u126 126),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u117 Z2744 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3860⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨(R u117 Z1900 117),Z6302,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2922 57),Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4666 u112 112) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1157,(R Z5653 u106 106),Z1157,Z1157⟩,⟨(R u111 Z2216 111),(R (R Z6874 u44 44) u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3339⟩,⟨⟨(R Z307 u15 15),(R (R Z4857 u78 78) u126 126),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u91 Z1376 91),(R Z5767 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2607,(R Z7460 u64 64),Z2607,Z2607⟩,Z3677⟩,⟨⟨(R u4 Z548 4),(R (R Z5174 u86 86) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1703 65),Z5982,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2762 53),(R Z7810 u44 44),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3883⟩,⟨⟨Z888,(R Z5338 u126 126),Z888,Z888⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,(R u121 Z2944 121),Z4250⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4706,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1191 32),(R Z5685 u126 126),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7067 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3415⟩,⟨⟨(R u68 Z361 68),(R Z4879 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1422 91),Z5790,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2667,(R Z7583 u44 44),Z2667,Z2667⟩,Z3737⟩,⟨⟨Z599,Z5231,Z599,Z599⟩,⟨Z1788,Z6077,Z1788,Z1788⟩,(R u117 Z2833 117),(R Z4018 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z5402 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),(R Z6514 u44 44),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u60 (R u57 Z3000 57) 60),Z4470⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4767 u78 78) u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),(R Z5718 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z7228 u30 30),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5062 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),Z5823,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R Z2718 u124 124),(R Z7659 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3789⟩,⟨⟨(R u79 Z733 79),(R Z5268 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1837 4),Z6182,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2897,(R Z4142 u86 86)⟩,⟨⟨(R u68 Z1016 68),Z5538,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2068,(R Z6626 u64 64),Z2068,Z2068⟩,(R u57 (R u53 Z3110 53) 57),Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4614 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R Z5566 u112 112),Z1131,Z1131⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6796 u30 30),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3259⟩,⟨⟨Z248,(R (R Z4839 u78 78) u106 106),Z248,Z248⟩,⟨Z1333,(R Z5753 u106 106),Z1333,Z1333⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7426,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3615⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5150 u86 86) u106 106) u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u32 Z1614 32),(R Z5862 u126 126),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2750 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3866⟩,⟨⟨(R u32 Z778 32),(R (R Z5296 u112 112) u126 126),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1909 117),Z6326,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2929 57),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4678,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,Z5662,Z1163,Z1163⟩,⟨Z2223,Z6953,Z2223,Z2223⟩,Z3353⟩,⟨⟨Z330,(R (R (R Z4861 u78 78) u106 106) u112 112),Z330,Z330⟩,⟨(R u91 Z1387 91),(R (R (R Z5772 u106 106) u112 112) u126 126),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2613,(R (R Z7485 u46 46) u64 64),Z2613,Z2613⟩,Z3692⟩,⟨⟨(R u4 Z560 4),(R (R Z5181 u86 86) u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1720,Z6002,Z1720,Z1720⟩,⟨(R u117 Z2785 117),(R (R Z7839 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3907⟩,⟨⟨Z914,(R Z5373 u106 106),Z914,Z914⟩,⟨Z1968,(R Z6434 u46 46),Z1968,Z1968⟩,(R u60 (R u57 Z2948 57) 60),Z4278⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4732 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5700 u126 126),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7085 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3425⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1459,(R Z5801 u112 112),Z1459,Z1459⟩,⟨(R u60 Z2675 60),(R Z7604 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3756⟩,⟨⟨(R Z621 u15 15),(R Z5248 u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1808,(R Z6098 u64 64),Z1808,Z1808⟩,(R u117 Z2843 117),(R Z4030 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z5417 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u111 Z2014 111),(R Z6534 u30 30),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3011 57),Z4490⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4775 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5724,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R (R Z7289 u46 46) u64 64),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R Z5066 u86 86) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1555 32),Z5831,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2724 53),(R (R Z7681 u44 44) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3823⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5272 u106 106),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u68 Z1854 68),(R Z6214 u44 44),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2904,(R Z4158 u86 86)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5544 u106 106) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2079,(R Z6654 u44 44),Z2079,Z2079⟩,(R u121 (R u117 Z3142 117) 121),(R Z4546 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4626,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,(R Z5571 u112 112),Z1143,Z1143⟩,⟨(R Z2161 u46 46),(R Z6835 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R Z277 u86 86),(R Z4844 u78 78),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1337,(R Z5757 u106 106),Z1337,Z1337⟩,⟨Z2560,(R Z7439 u44 44),Z2560,Z2560⟩,Z3635⟩,⟨⟨Z493,(R (R Z5156 u86 86) u106 106),Z493,Z493⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5871 u126 126),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2754 53),(R (R (R Z7759 u30 30) u44 44) u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3875⟩,⟨⟨(R u1 Z825 1),(R Z5305 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1924,(R Z6346 u64 64),Z1924,Z1924⟩,(R u121 Z2933 121),Z4224⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4690,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R (R Z5670 u106 106) u126 126),Z1176,Z1176⟩,⟨(R u111 Z2228 111),(R Z6981 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3373⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4866 u78 78) u106 106) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1391 91),(R Z5778 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2639,(R (R Z7527 u30 30) u46 46),Z2639,Z2639⟩,Z3712⟩,⟨⟨(R u68 Z580 68),(R Z5189 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1760 u106 106),Z6022,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2809 53),(R Z3986 u78 78)⟩,⟨⟨Z940,Z5382,Z940,Z940⟩,⟨Z1973,(R Z6456 u30 30),Z1973,Z1973⟩,(R u57 Z2952 57),Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4757 u78 78) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1233 u96 96),(R Z5707 u126 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2322 111),(R Z7123 u44 44),(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3441⟩,⟨⟨(R u68 Z378 68),(R (R Z4892 u78 78) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1472 u30 30),Z5810,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u60 Z2681 60),(R Z7644 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3761⟩,⟨⟨(R u79 Z641 79),Z5257,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1816,(R Z6130 u30 30),Z1816,Z1816⟩,(R u117 Z2847 117),(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R u68 Z1002 68),(R Z5525 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z6549 u30 30) u44 44),Z2032,Z2032⟩,(R u121 Z3039 121),(R Z4508 u126 126)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4783 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1302,(R Z5733 u112 112),Z1302,Z1302⟩,⟨(R u111 Z2444 111),(R Z7339 u46 46),(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3536⟩,⟨⟨(R u65 Z431 65),(R (R Z5081 u86 86) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1590 91),(R Z5838 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2731 53),(R (R Z7693 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3829⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5277,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u68 Z1862 68),Z6234,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2908,(R Z4170 u86 86)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5549 u106 106) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,(R Z6682 u44 44),Z2083,Z2083⟩,(R (R Z3180 u30 30) u64 64),(R (R Z4562 u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4585 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u86 86),Z5555,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2121 121),(R Z6744 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z208 65),(R Z4793 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1326,(R Z5741 u126 126),Z1326,Z1326⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z7366 u46 46),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z453,(R (R Z5128 u86 86) u106 106),Z453,Z453⟩,⟨(R u79 Z1595 79),(R (R Z5848 u112 112) u126 126),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2740 117),(R Z7722 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3854⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5284,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u53 Z1879 53),(R Z6290 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2918 57),(R Z4186 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4650 u112 112),Z35,Z35⟩,⟨Z1153,(R Z5582 u126 126),Z1153,Z1153⟩,⟨(R Z2213 u44 44),(R Z6852 u46 46),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3327⟩,⟨⟨(R Z302 u15 15),(R Z4851 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1373 91),(R Z5763 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2600,(R (R Z7452 u30 30) u64 64),Z2600,Z2600⟩,Z3651⟩,⟨⟨(R u91 Z535 91),(R Z5166 u86 86),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2759 53),(R Z7789 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩,⟨⟨Z864,(R Z5330 u106 106),Z864,Z864⟩,⟨Z1952,Z6379,Z1952,Z1952⟩,(R u121 Z2939 121),Z4240⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4701 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1184 32),Z5679,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7008 u64 64),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3390⟩,⟨⟨(R u4 Z351 4),(R (R Z4876 u78 78) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5785 u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2661,(R (R Z7563 u46 46) u64 64),Z2661,Z2661⟩,Z3719⟩,⟨⟨(R u68 Z589 68),Z5226,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,(R u53 Z2820 53),(R Z4008 u78 78)⟩,⟨⟨Z966,(R Z5395 u126 126),Z966,Z966⟩,⟨Z1981,(R Z6490 u64 64),Z1981,Z1981⟩,(R u121 Z2981 121),Z4406⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4762 u78 78) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1254 57),(R Z5713 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z7165 u44 44),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3470⟩,⟨⟨(R u1 Z395 1),(R (R Z4899 u78 78) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1498,(R Z5819 u112 112),Z1498,Z1498⟩,⟨Z2715,(R Z7650 u30 30),Z2715,Z2715⟩,Z3782⟩,⟨⟨Z663,Z5263,Z663,Z663⟩,⟨(R u4 Z1828 4),Z6170,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2883 u64 64),(R Z4124 u86 86)⟩,⟨⟨(R u68 Z1012 68),Z5533,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2052,(R (R Z6566 u30 30) u64 64),Z2052,Z2052⟩,(R (R u60 Z3074 60) u64 64),(R Z4514 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4590,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),Z5562,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z6789 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3237 u47 47)⟩,⟨⟨Z228,(R Z4821 u78 78),Z228,Z228⟩,⟨Z1330,(R Z5748 u126 126),Z1330,Z1330⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7394 u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3596⟩,⟨⟨Z464,(R Z5140 u86 86),Z464,Z464⟩,⟨(R u79 Z1599 79),Z5856,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2745 117),(R (R Z7736 u30 30) u44 44),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3861⟩,⟨⟨(R u32 Z772 32),(R Z5290 u126 126),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u117 Z1903 117),Z6306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2926 57),Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4670 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1158,Z5654,Z1158,Z1158⟩,⟨(R u111 Z2220 111),(R Z6876 u44 44),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3341⟩,⟨⟨(R u79 Z316 79),(R Z4858 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u91 Z1377 91),(R (R Z5768 u106 106) u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2608,(R Z7467 u64 64),Z2608,Z2608⟩,Z3684⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5176 u86 86) u112 112) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1706,Z5983,Z1706,Z1706⟩,⟨(R u53 Z2763 53),(R (R Z7814 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3884⟩,⟨⟨Z899,(R Z5363 u106 106),Z899,Z899⟩,⟨Z1964,(R Z6398 u64 64),Z1964,Z1964⟩,(R u121 Z2945 121),Z4251⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4714 u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1197 32),Z5686,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7078 u46 46),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3417⟩,⟨⟨(R u68 Z365 68),(R (R Z4881 u78 78) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1423 91),Z5791,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u60 Z2668 60),(R (R Z7592 u30 30) u44 44),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3738⟩,⟨⟨Z609,(R Z5233 u126 126),Z609,Z609⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,(R u117 Z2834 117),(R Z4020 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5407,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u111 Z2008 111),(R Z6518 u46 46),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u60 (R u57 Z3001 57) 60),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4768 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),Z5719,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z7237 u64 64),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R (R Z5063 u86 86) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R Z5826 u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1550 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u53 Z2721 53),(R Z7666 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z5269 u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u68 Z1848 68),Z6190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2900,(R Z4146 u86 86)⟩,⟨⟨Z1023,(R Z5540 u126 126),Z1023,Z1023⟩,⟨Z2072,(R Z6634 u44 44),Z2072,Z2072⟩,(R u57 (R u53 Z3116 53) 57),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4615 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z5567 u112 112),Z1134,Z1134⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6819 u30 30),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨Z250,(R Z4840 u78 78),Z250,Z250⟩,⟨Z1334,(R (R Z5754 u106 106) u112 112),Z1334,Z1334⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7430 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩,⟨⟨(R Z490 u106 106),(R (R Z5151 u86 86) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1623 32),(R Z5864 u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2751 117),(R (R Z7753 u30 30) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3868⟩,⟨⟨(R Z780 u15 15),(R Z5297 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1913 117),(R Z6330 u44 44),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2930 121),Z4218⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4686 u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1165,(R Z5663 u106 106),Z1165,Z1165⟩,⟨Z2224,(R Z6970 u64 64),Z2224,Z2224⟩,Z3355⟩,⟨⟨Z334,(R (R Z4862 u78 78) u106 106),Z334,Z334⟩,⟨(R u91 Z1388 91),(R (R Z5773 u106 106) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2623,Z7501,Z2623,Z2623⟩,Z3707⟩,⟨⟨(R u4 Z563 4),(R Z5182 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1726,Z6006,Z1726,Z1726⟩,⟨Z2806,(R (R (R Z7845 u44 44) u46 46) u64 64),Z2806,Z2806⟩,(R (R Z3980 u78 78) u86 86)⟩,⟨⟨(R Z915 u86 86),(R Z5374 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1970,Z6442,Z1970,Z1970⟩,(R u60 (R u57 Z2949 57) 60),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4751 u78 78) u86 86),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5701,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7108 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3427⟩,⟨⟨(R u68 Z372 68),(R (R Z4888 u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1469 u30 30),(R Z5805 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u60 Z2677 60),(R Z7633 u30 30),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3758⟩,⟨⟨(R Z625 u15 15),Z5250,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1813,Z6106,Z1813,Z1813⟩,(R u117 Z2844 117),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z989 4),Z5521,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u111 Z2021 111),(R Z6536 u30 30),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z3013 57),Z4494⟩⟩,⟨⟨⟨Z175,(R Z4776 u78 78),Z175,Z175⟩,⟨(R u121 Z1279 121),(R Z5725 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2441 111),(R Z7303 u46 46),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3527⟩,⟨⟨(R u65 Z427 65),(R Z5067 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1557 32),(R Z5833 u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2725 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3826⟩,⟨⟨(R u79 Z739 79),(R Z5273 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u68 Z1857 68),(R Z6218 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2905,(R (R Z4162 u86 86) u112 112)⟩,⟨⟨(R u53 Z1033 53),(R Z5545 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2080 u112 112),(R Z6658 u46 46),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u121 (R u117 Z3148 117) 121),(R Z4547 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4630,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1146,(R Z5575 u126 126),Z1146,Z1146⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6838 u64 64),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4847 u78 78) u126 126),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1338,(R (R Z5759 u106 106) u126 126),Z1338,Z1338⟩,⟨Z2576,(R Z7440 u46 46),Z2576,Z2576⟩,Z3637⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5158 u86 86) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5954,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2755 53),(R (R (R Z7762 u30 30) u44 44) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),Z5306,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z6350,Z1931,Z1931⟩,(R u121 Z2934 121),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4691,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1179,(R Z5671 u106 106),Z1179,Z1179⟩,⟨(R u111 Z2232 111),(R (R Z6996 u30 30) u44 44),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3375⟩,⟨⟨(R u4 Z341 4),(R (R Z4867 u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1392 91),(R Z5779 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2647,(R (R Z7530 u30 30) u64 64),Z2647,Z2647⟩,Z3713⟩,⟨⟨(R u68 Z581 68),(R (R Z5192 u86 86) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1761,(R Z6026 u64 64),Z1761,Z1761⟩,(R u53 Z2810 53),(R Z3988 u78 78)⟩,⟨⟨(R u91 Z952 91),(R Z5383 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1974,Z6469,Z1974,Z1974⟩,(R u57 Z2953 57),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5708 u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u111 Z2323 111),(R (R Z7133 u30 30) u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3443⟩,⟨⟨(R u68 Z379 68),(R Z4893 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1481,(R Z5812 u126 126),Z1481,Z1481⟩,⟨(R u60 Z2683 60),(R Z7645 u30 30),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3762⟩,⟨⟨(R Z650 u78 78),(R Z5258 u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1817,(R Z6150 u44 44),Z1817,Z1817⟩,(R u117 Z2848 117),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R u68 Z1004 68),Z5528,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R (R Z6550 u30 30) u44 44),Z2033,Z2033⟩,(R u121 (R u91 Z3040 91) 121),Z4509⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4788 u78 78),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R Z1309 u30 30),(R Z5734 u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z7342 u64 64),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3540⟩,⟨⟨Z436,(R Z5106 u86 86),Z436,Z436⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5839 u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u53 Z2735 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩,⟨⟨(R u79 Z745 79),(R Z5278 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u68 Z1863 68),(R Z6254 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2909,(R Z4174 u86 86)⟩,⟨⟨(R u117 Z1064 117),(R Z5550 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),(R (R Z6686 u44 44) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z4566 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4586 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5557 u126 126),Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z6747 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z218 65),(R Z4794 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1327,Z5743,Z1327,Z1327⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R Z7388 u44 44) u46 46),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,Z3591⟩,⟨⟨Z459,(R (R Z5131 u86 86) u112 112),Z459,Z459⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5849 u112 112),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨(R u117 Z2741 117),(R Z7725 u44 44),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3858⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5285 u112 112),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u53 Z1885 53),Z6294,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2920 57),Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4654 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1155,Z5583,Z1155,Z1155⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6855 u64 64),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3331⟩,⟨⟨(R Z303 u15 15),(R (R Z4852 u78 78) u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 Z1374 91),(R Z5764 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2601,Z7455,Z2601,Z2601⟩,Z3671⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z5168 u86 86),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2760 53),(R (R Z7790 u44 44) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3881⟩,⟨⟨Z882,Z5331,Z882,Z882⟩,⟨Z1954,(R Z6382 u44 44),Z1954,Z1954⟩,(R u121 Z2942 121),(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4702 u126 126),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1186,(R Z5680 u112 112),Z1186,Z1186⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7033 u46 46) u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3412⟩,⟨⟨(R u4 Z352 4),(R Z4877 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5788 u106 106) u126 126),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2665,(R Z7568 u30 30),Z2665,Z2665⟩,Z3733⟩,⟨⟨(R u68 Z590 68),Z5227,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1782,Z6054,Z1782,Z1782⟩,(R u53 Z2821 53),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨Z970,(R Z5398 u112 112),Z970,Z970⟩,⟨Z1984,(R Z6492 u64 64),Z1984,Z1984⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4764 u78 78) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1256 u27 27),(R (R Z5715 u106 106) u126 126),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R Z7166 u44 44) u64 64),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126)⟩,Z3489⟩,⟨⟨(R u1 Z398 1),(R Z4900 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1499,(R (R Z5821 u112 112) u126 126),Z1499,Z1499⟩,⟨(R Z2716 u124 124),(R (R Z7651 u30 30) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3784⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5264,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u4 Z1831 4),Z6174,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2892,(R Z4126 u86 86)⟩,⟨⟨(R u68 Z1013 68),(R Z5535 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2053,(R (R Z6568 u30 30) u64 64),Z2053,Z2053⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4594 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5564 u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2131 u106 106),(R Z6792 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u111 Z3243 111)⟩,⟨⟨Z242,(R (R Z4824 u78 78) u126 126),Z242,Z242⟩,⟨Z1331,Z5749,Z1331,Z1331⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7399,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩,⟨⟨Z469,(R Z5142 u86 86),Z469,Z469⟩,⟨(R u32 Z1611 32),(R Z5858 u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2747 117),(R (R Z7737 u30 30) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3862⟩,⟨⟨(R u32 Z774 32),Z5291,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u117 Z1905 117),(R Z6310 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2927 57),Z4210⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4674,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1160,(R Z5656 u112 112),Z1160,Z1160⟩,⟨(R u111 Z2221 111),(R (R Z6877 u44 44) u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3351⟩,⟨⟨(R u79 Z321 79),(R (R Z4859 u78 78) u106 106),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u91 Z1384 91),(R (R Z5769 u106 106) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2609,(R (R Z7479 u44 44) u46 46),Z2609,Z2609⟩,Z3690⟩,⟨⟨(R u4 Z554 4),(R (R Z5177 u86 86) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u117 Z2780 117),(R (R Z7826 u44 44) u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3885⟩,⟨⟨(R Z911 u86 86),Z5364,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1965,Z6402,Z1965,Z1965⟩,Z2946,Z4270⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4718,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1202 32),(R (R Z5691 u112 112) u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z7081 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3422⟩,⟨⟨(R u68 Z366 68),(R Z4882 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5794 u126 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u60 Z2671 60),(R (R Z7593 u30 30) u46 46),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3739⟩,⟨⟨Z619,Z5234,Z619,Z619⟩,⟨Z1803,(R Z6082 u44 44),Z1803,Z1803⟩,(R u117 Z2835 117),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5411,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,Z6526,Z2010,Z2010⟩,(R u60 (R u57 Z3002 57) 60),Z4478⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4773 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5721,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u111 Z2438 111),(R (R Z7252 u30 30) u44 44),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z5064 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),Z5828,(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u53 Z2722 53),(R Z7672 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩,⟨⟨(R u79 Z736 79),(R (R Z5270 u106 106) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1851 68),Z6206,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2902,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u53 Z1027 53),(R Z5542 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2077 u112 112),Z6646,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 (R u53 Z3122 53) 57),Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R Z5568 u112 112),Z1135,Z1135⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6825 u46 46),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨Z251,(R Z4841 u78 78),Z251,Z251⟩,⟨Z1335,(R Z5755 u106 106),Z1335,Z1335⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7432,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5153 u86 86) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5865,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u117 Z2752 117),(R (R Z7755 u30 30) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3873⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5301 u126 126),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1914 117),(R Z6334 u46 46),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2931 121),Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4688 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,(R Z5664 u106 106),Z1172,Z1172⟩,⟨Z2225,(R Z6972 u30 30),Z2225,Z2225⟩,Z3357⟩,⟨⟨(R u4 Z335 4),(R (R Z4863 u78 78) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1389 91),(R Z5774 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2634,(R Z7502 u30 30),Z2634,Z2634⟩,Z3708⟩,⟨⟨(R u68 Z574 68),(R Z5186 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1729,(R Z6010 u44 44),Z1729,Z1729⟩,⟨(R u53 Z2807 53),(R (R Z7848 u44 44) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z917,(R (R Z5375 u106 106) u112 112),Z917,Z917⟩,⟨Z1971,(R Z6446 u64 64),Z1971,Z1971⟩,(R u60 (R u57 Z2950 57) 60),Z4290⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4752 u78 78) u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1231 u86 86),(R Z5703 u126 126),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7112,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3428⟩,⟨⟨(R u68 Z373 68),(R Z4889 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1470 u30 30),Z5807,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2678,Z7637,Z2678,Z2678⟩,Z3759⟩,⟨⟨(R u79 Z637 79),(R Z5251 u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1814,Z6110,Z1814,Z1814⟩,(R u117 Z2845 117),(R Z4034 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z5522 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2026,(R Z6538 u30 30),Z2026,Z2026⟩,(R u121 Z3036 121),Z4498⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4777 u78 78) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z5730 u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z7306 u64 64),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3531⟩,⟨⟨(R u65 Z428 65),(R (R Z5071 u86 86) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1562 32),Z5834,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2728 53),(R Z7687 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3827⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5275 u106 106) u126 126),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u68 Z1859 68),Z6226,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2906,(R Z4166 u86 86)⟩,⟨⟨(R u53 Z1038 53),(R Z5546 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2081 u112 112),Z6666,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4554 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4634,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1150,Z5577,Z1150,Z1150⟩,⟨Z2189,(R (R Z6844 u30 30) u46 46),Z2189,Z2189⟩,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4848 u78 78),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1339,(R Z5760 u106 106),Z1339,Z1339⟩,⟨Z2581,(R Z7443 u64 64),Z2581,Z2581⟩,Z3644⟩,⟨⟨(R Z515 u15 15),(R Z5159 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2756 53),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R Z5308 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,(R u121 Z2936 121),Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4692,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1180,Z5672,Z1180,Z1180⟩,⟨(R u111 Z2233 111),(R (R Z6997 u30 30) u46 46),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3382⟩,⟨⟨(R u4 Z345 4),(R Z4868 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u91 Z1393 91),(R (R Z5781 u106 106) u126 126),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2648,Z7533,Z2648,Z2648⟩,Z3715⟩,⟨⟨(R u68 Z583 68),Z5199,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1762 u106 106),Z6034,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2817 53),(R Z3996 u78 78)⟩,⟨⟨(R u91 Z954 91),Z5385,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1975,Z6470,Z1975,Z1975⟩,(R u57 Z2954 57),Z4310⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4759 u78 78) u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,(R Z5709 u106 106),Z1235,Z1235⟩,⟨(R u111 Z2325 111),(R (R Z7136 u30 30) u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3445⟩,⟨⟨Z387,(R Z4894 u78 78),Z387,Z387⟩,⟨Z1495,Z5813,Z1495,Z1495⟩,⟨Z2693,(R Z7646 u30 30),Z2693,Z2693⟩,Z3763⟩,⟨⟨Z653,Z5259,Z653,Z653⟩,⟨Z1818,(R Z6154 u46 46),Z1818,Z1818⟩,Z2859,(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5530 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2035,(R (R Z6553 u30 30) u46 46),Z2035,Z2035⟩,(R u121 (R u91 Z3041 91) 121),Z4510⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4789 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1311 u30 30),(R (R Z5736 u112 112) u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z7349 u46 46),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3559⟩,⟨⟨Z440,(R (R Z5108 u86 86) u112 112),Z440,Z440⟩,⟨(R u91 Z1592 91),(R Z5843 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u53 Z2736 53),(R Z7704 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5279,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u68 Z1864 68),(R Z6274 u44 44),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2914 57),(R Z4176 u86 86)⟩,⟨⟨(R u117 Z1065 117),Z5551,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2089 57),(R Z6694 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4570 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21533 ok21533)
