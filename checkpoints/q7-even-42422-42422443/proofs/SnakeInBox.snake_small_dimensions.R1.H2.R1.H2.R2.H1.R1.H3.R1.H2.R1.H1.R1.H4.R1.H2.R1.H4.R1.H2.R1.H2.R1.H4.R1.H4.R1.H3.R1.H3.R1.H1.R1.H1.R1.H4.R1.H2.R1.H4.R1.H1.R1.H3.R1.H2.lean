import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s15680 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135020364117229646) (lf 155659) (lf 155659)) (lf 97318323159184) (lf 8523735143) (lf 1035922479140667397)) (node (node (lf 81605370723245044590043142) (lf 103363489021964) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 4228341791) (lf 17181958382) (lf 1035953265466703877)) (node (node (lf 4228112407) (lf 8560117993903508357140) (lf 4228112407) (lf 4228112407)) (lf 15839297676) (lf 3473729) (lf 1144027563506122780)) (node (node (lf 11745452195) (lf 1044938479454978096) (lf 11745452195) (lf 11745452195)) (lf 57731139018789) (lf 3383707) (lf 8412553061706957799468))) (node (node (node (lf 1351813) (lf 1144040757645852758) (lf 1351813) (lf 1351813)) (lf 103366241058964) (lf 974965) (lf 1135002772535476270)) (node (node (lf 663569) (lf 675618015739559950) (lf 663569) (lf 663569)) (lf 516153) (lf 3178761) (lf 1144052852877934716)) (node (node (lf 93469629776035) (lf 140747421220884) (lf 93469629776035) (lf 93469629776035)) (lf 130855844044942) (lf 3424597) (lf 1144052852273938460)) (node (node (lf 103915728511117) (lf 7969849224932702535736) (lf 103915728511117) (lf 103915728511117)) (lf 131407277777095) (lf 98964972404764) (lf 837765195719196718))) (node (node (node (lf 1384583) (lf 103365904982064) (lf 1384583) (lf 1384583)) (lf 12416622761) (lf 7986798679) (lf 102263641767994)) (node (node (lf 98966248267908) (lf 855762000834707470) (lf 98966248267908) (lf 98966248267908)) (lf 126457260597382) (lf 3490077) (lf 94563771711516)) (node (node (lf 127005338427555) (lf 855766398747000854) (lf 127005338427555) (lf 127005338427555)) (lf 12544308436063486509076) (lf 3359079) (lf 810734801861902366)) (node (node (lf 91277957943850287122137102) (lf 108864268386374) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1049465172316979368) (lf 9060614172) (lf 927840484922605620))) (node (node (node (lf 5033271307) (lf 846758103201513484) (lf 5033271307) (lf 5033271307)) (lf 139100905971885) (lf 14020088513050675347548) (lf 125351037140997)) (node (node (lf 12416393367) (lf 7231862348601457147924) (lf 12416393367) (lf 12416393367)) (lf 14564270279) (lf 3440943) (lf 927840484519739420)) (node (node (lf 11879653543) (lf 8560081975002093977638) (lf 11879653543) (lf 11879653543)) (lf 191321265045532) (lf 3359091) (lf 86868935475230)) (node (node (lf 8781505959783715618958) (lf 1153030369411907652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8389533805) (lf 1026907583170199559) (lf 1026922976333447226)))) (node (node (node (node (lf 1138821) (lf 9372081009808703979598) (lf 1138821) (lf 1138821)) (lf 1482805) (lf 8523735087) (lf 1135001673023848492)) (node (node (lf 6420178585566483398790) (lf 1153030365653811212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8523341871) (lf 17114710206) (lf 1144039658604183652)) (node (node (lf 6375858207) (lf 103364025892884) (lf 6375858207) (lf 6375858207)) (lf 52232238784583) (lf 3195205) (lf 138546787287068)) (node (node (lf 1417261) (lf 1153029268558086192) (lf 1417261) (lf 1417261)) (lf 107598678076771388835266596) (lf 3506559) (lf 1026915279752052780))) (node (node (node (lf 319495) (lf 9372081021903331885156) (lf 319495) (lf 319495)) (lf 3825524759) (lf 974899) (lf 98961684070405)) (node (node (lf 14026940559) (lf 7010555459613533536270) (lf 14026940559) (lf 14026940559)) (lf 4765294659) (lf 3293449) (lf 837756396002066460)) (node (node (lf 88255274378863047984037892) (lf 846773497035620374) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1513254010252492816) (lf 3408215) (lf 774706004842872862)) (node (node (lf 8707655931444491223180) (lf 882806688208945208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 127558852591782) (lf 113254932381701) (lf 1144009971320127534))) (node (node (node (lf 1384581) (lf 107764756799556) (lf 1384581) (lf 1384581)) (lf 11585104751532957909034) (lf 17248886969) (lf 102263641997370)) (node (node (lf 10201784454) (lf 936826793993306126) (lf 10201784454) (lf 10201784454)) (lf 4899528773) (lf 3244321) (lf 1135001672419213340)) (node (node (lf 1035923583082487942) (lf 936831192039817238) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 48934106488855) (lf 3506535) (lf 837756397747126302)) (node (node (lf 97318524477583) (lf 118759873036376) (lf 97318524477583) (lf 97318524477583)) (lf 893003) (lf 139646903238684) (lf 9372080995515052818484))) (node (node (node (lf 1171595) (lf 7305649320498383061004) (lf 1171595) (lf 1171595)) (lf 1564735) (lf 14020088513050675347548) (lf 8926396500)) (node (node (lf 14564139161) (lf 6789194534027151147028) (lf 14564139161) (lf 14564139161)) (lf 15638012101) (lf 3522869) (lf 1135006070465789980)) (node (node (lf 12416524453) (lf 103365233836070) (lf 12416524453) (lf 12416524453)) (lf 69825364353055) (lf 3252619) (lf 1134993975838162974)) (node (node (lf 62125695688749) (lf 140750776664134) (lf 62125695688749) (lf 62125695688749)) (lf 8389500973) (lf 1134993975837704197) (lf 1144016568389910586)))) (node (node (node (node (lf 89069703970948) (lf 1144039658134208596) (lf 89069703970948) (lf 89069703970948)) (lf 93091568007182266614972436) (lf 16040911023) (lf 927837189676056622)) (node (node (lf 1187857) (lf 666610816484802574) (lf 1187857) (lf 1187857)) (lf 140200551866543) (lf 2105597) (lf 1135033558861054054)) (node (node (lf 12819095695) (lf 855765299235373076) (lf 12819095695) (lf 12819095695)) (lf 52232104501263) (lf 3162439) (lf 139646433148956)) (node (node (lf 90673421184014633310388236) (lf 936845485825196080) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1062977070777794724) (lf 138547391594503) (lf 8486529189186280128556))) (node (node (node (lf 1368199) (lf 1144052852273938544) (lf 1368199) (lf 1368199)) (lf 11437512784544570687526) (lf 8389566549) (lf 1035926877187244037)) (node (node (lf 1543675923) (lf 792711606051405838) (lf 1543675923) (lf 1543675923)) (lf 125357748953220) (lf 3162383) (lf 86868935032860)) (node (node (lf 125905692565667) (lf 846777895082197014) (lf 125905692565667) (lf 125905692565667)) (lf 14027448521) (lf 3178841) (lf 6862972508620426952734)) (node (node (lf 1433647) (lf 1044936275599786040) (lf 1433647) (lf 1433647)) (lf 62129454243913) (lf 5771591685) (lf 9298194936729743179822))) (node (node (node (lf 1646737) (lf 12617277532) (lf 1646737) (lf 1646737)) (lf 11585104751532957909034) (lf 17181769912) (lf 1144016568860000314)) (node (node (lf 204823) (lf 1044913185855602702) (lf 204823) (lf 204823)) (lf 5436416069) (lf 3309861) (lf 95663149137948)) (node (node (lf 7046766631) (lf 1044917583902130198) (lf 7046766631) (lf 7046766631)) (lf 12618104422856248573974) (lf 3391851) (lf 9371783745845017919518)) (node (node (lf 105015105904783) (lf 140753059151976) (lf 105015105904783) (lf 105015105904783)) (lf 811051) (lf 783713205506916382) (lf 9298086856935755857978))) (node (node (node (lf 9887652990688889487364) (lf 846773496364531724) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 8523341883) (lf 16980476092) (lf 139646433132549)) (node (node (lf 12483543178) (lf 7305703368091958116372) (lf 12483543178) (lf 12483543178)) (lf 15906513093) (lf 3359035) (lf 102260353220636)) (node (node (lf 3154485291) (lf 91265774092326) (lf 3154485291) (lf 3154485291)) (lf 2097368) (lf 3375485) (lf 1035914783230836766)) (node (node (lf 7583703085) (lf 17180639324) (lf 7583703085) (lf 7583703085)) (lf 2072813) (lf 1144001175831429150) (lf 9298194943326812946490)))) (node (node (node (node (lf 303109) (lf 1144052852273938516) (lf 303109) (lf 303109)) (lf 101716973625493) (lf 1144045712428351662) (lf 1035923578652311557)) (node (node (lf 139277) (lf 7010438366023221690382) (lf 139277) (lf 139277)) (lf 139650796044462) (lf 3482023) (lf 138547391594608)) (node (node (lf 1297053187236364304) (lf 7305793440084505690132) (lf 1297053187236364304) (lf 1297053187236364304)) (lf 114912858267791) (lf 3244369) (lf 126451354222620)) (node (node (lf 103915728511147) (lf 140749300269104) (lf 103915728511147) (lf 103915728511147)) (lf 57731273252903) (lf 94567060045852) (lf 9372080991117006307372))) (node (node (node (lf 598057) (lf 81370504986644) (lf 598057) (lf 598057)) (lf 466997) (lf 7852433461) (lf 1135006071070359604)) (node (node (lf 83418980732527781374738436) (lf 103363623223310) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 98531217785703672605851654) (lf 3326229) (lf 810742494416699420)) (node (node (lf 8412490009117514285188) (lf 972880883672088598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 51133264076869) (lf 3318163) (lf 9371729702649489375262)) (node (node (lf 34637770711055) (lf 972885284268736580) (lf 34637770711055) (lf 34637770711055)) (lf 13282128667113555558440) (lf 126450682527749) (lf 837768492509249588))) (node (node (node (lf 7379454317793767374980) (lf 17181409403) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 104466222637226) (lf 1024123) (lf 1026933973664432206)) (node (node (lf 5972893717) (lf 7969669061156398088212) (lf 5972893717) (lf 5972893717)) (lf 7047094345) (lf 3457325) (lf 95665028186140)) (node (node (lf 3825606697) (lf 891816091318796324) (lf 3825606697) (lf 3825606697)) (lf 1549287205720621080) (lf 3408241) (lf 9371873817837565493278)) (node (node (lf 7010555477762724118670) (lf 104459913625662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1958059) (lf 86870478979102) (lf 1035930175722389562))) (node (node (node (lf 1171471) (lf 792710506405560332) (lf 1171471) (lf 1171471)) (lf 4228243487) (lf 14093884496544902398014) (lf 8926396502)) (node (node (lf 51129237020685) (lf 7010591491709087449108) (lf 51129237020685) (lf 51129237020685)) (lf 15839396036) (lf 3522875) (lf 1144016568389681180)) (node (node (lf 11745468587) (lf 855787295105073200) (lf 11745468587) (lf 11745468587)) (lf 843875) (lf 3473789) (lf 1144001175227334686)) (node (lf 797232803100295312) (lf 7584211047) (lf 837764097616855084) (lf 9372080998813587701818))))) (node (node (node (node (node (lf 286731) (lf 1035941171509903438) (lf 286731) (lf 286731)) (lf 434227) (lf 7449927759) (lf 1035922481221517356)) (node (node (lf 96217938927759) (lf 140750105968652) (lf 96217938927759) (lf 96217938927759)) (lf 8523341883) (lf 140754603065534) (lf 125353251962980)) (node (node (lf 6375596055) (lf 882808890990297108) (lf 6375596055) (lf 6375596055)) (lf 1695823) (lf 3522881) (lf 5772050460)) (node (node (lf 12550791339) (lf 140750106263600) (lf 12550791339) (lf 12550791339)) (lf 59930162274341) (lf 3408255) (lf 9371783753541599313964))) (node (node (node (lf 1613957) (lf 138546787516502) (lf 1613957) (lf 1613957)) (lf 3825623063) (lf 958563) (lf 1144009971790233646)) (node (node (lf 5436219409) (lf 8559964868217642598414) (lf 5436219409) (lf 5436219409)) (lf 516145) (lf 3211529) (lf 774706000279355420)) (node (node (lf 1351717) (lf 1153049057888632852) (lf 1351717) (lf 1351717)) (lf 130855776862350) (lf 3473749) (lf 6420241643651337650206)) (node (node (lf 103915460010125) (lf 855785090444673080) (lf 103915460010125) (lf 103915460010125)) (lf 128108608413863) (lf 98965106622492) (lf 9297996778346138517550))) (node (node (node (lf 1646727) (lf 855780692867924016) (lf 1646727) (lf 1646727)) (lf 12416622745) (lf 974951) (lf 102263641784378)) (node (node (lf 5838725143) (lf 891790797719519246) (lf 5838725143) (lf 5838725143)) (lf 1035941177416278150) (lf 3522845) (lf 1026915279751708700)) (node (node (lf 783718705347707014) (lf 855766398881218582) (lf 783718705347707014) (lf 783718705347707014)) (lf 12544308438262509764628) (lf 3408231) (lf 9297969747952281223198)) (node (node (lf 105015240155307) (lf 140750777450566) (lf 105015240155307) (lf 105015240155307)) (lf 909421) (lf 138547391594524) (lf 927840486801653812))) (node (node (node (lf 9597722763) (lf 7010429357724455305228) (lf 9597722763) (lf 9597722763)) (lf 138551150198964) (lf 1711436586065756268) (lf 125353251864660)) (node (node (lf 14563877015) (lf 7305649324896429572116) (lf 14563877015) (lf 14563877015)) (lf 15638012103) (lf 3457327) (lf 98961684070428)) (node (node (lf 12416524455) (lf 1153018272770555942) (lf 12416524455) (lf 12416524455)) (lf 69825364418639) (lf 3391859) (lf 1134993975838146590)) (node (node (lf 8781505959233624260750) (lf 936857580318883910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7584194605) (lf 1035914782559158277) (lf 1035930175722405946)))) (node (node (node (node (lf 1335429) (lf 7516897364) (lf 1335429) (lf 1335429)) (lf 31339638464533) (lf 7449731119) (lf 1144008872278605868)) (node (node (lf 7600770206283894702214) (lf 972854491500707852) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8523341855) (lf 17249067261) (lf 1144039658738401380)) (node (node (lf 52228882882575) (lf 140750106034196) (lf 52228882882575) (lf 52228882882575)) (lf 44535523106831) (lf 3227973) (lf 139646433132572)) (node (node (lf 26941055082509) (lf 7674737344151785357360) (lf 26941055082509) (lf 26941055082509)) (lf 128108474179749) (lf 3539327) (lf 94565516886060))) (node (node (node (lf 581639) (lf 1135033558256975974) (lf 581639) (lf 581639)) (lf 4228276263) (lf 811059) (lf 98964972666932)) (node (node (lf 11879456909) (lf 7305703364793423233038) (lf 11879456909) (lf 11879456909)) (lf 1613893) (lf 3326217) (lf 86867055984668)) (node (node (lf 88255274414891845003001860) (lf 7010555464011580047382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1513271052884049936) (lf 3424599) (lf 9297933719155262193694)) (node (node (lf 8707709976289488486540) (lf 8560172056890246201400) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 130857387475110) (lf 113258623778844) (lf 95665028513838))) (node (node (node (lf 1646725) (lf 108864268427334) (lf 1646725) (lf 1646725)) (lf 1414197357364863026) (lf 17248755897) (lf 1135009369000722437)) (node (node (lf 10604437638) (lf 1153035863346249742) (lf 10604437638) (lf 10604437638)) (lf 5436416071) (lf 3277089) (lf 1144008871808172060)) (node (node (lf 1384489) (lf 972859989193064470) (lf 1384489) (lf 1384489)) (lf 52232641372183) (lf 3260777) (lf 8486340030305348829214)) (node (node (lf 105015240155279) (lf 140751985410136) (lf 105015240155279) (lf 105015240155279)) (lf 892971) (lf 139646432673799) (lf 927843783457488954))) (node (node (node (lf 11476787339) (lf 7969732107153134878732) (lf 11476787339) (lf 11476787339)) (lf 516155) (lf 1711436585663037532) (lf 9060614228)) (node (node (lf 1302667) (lf 846773496901402644) (lf 1302667) (lf 1302667)) (lf 14564335817) (lf 3408183) (lf 1144013269854748700)) (node (node (lf 12416589993) (lf 140750106181670) (lf 12416589993) (lf 12416589993)) (lf 17248755921) (lf 3449251) (lf 1144001175227121694)) (node (node (lf 3288719401) (lf 140750776680518) (lf 3288719401) (lf 3288719401)) (lf 16980484325) (lf 1134993975837704199) (lf 9298185936127558189114)))) (node (node (node (node (lf 1089541) (lf 126451354222676) (lf 1089541) (lf 1089541)) (lf 11363716796102272647188) (lf 17114718415) (lf 95663149137925)) (node (node (lf 1140973581) (lf 6493929531958414721038) (lf 1140973581) (lf 1140973581)) (lf 140200551866527) (lf 3195139) (lf 1144040757645852677)) (node (node (lf 104464276177038) (lf 855765299369590804) (lf 104464276177038) (lf 104464276177038)) (lf 100949364644900102929465358) (lf 3260743) (lf 1035953265466703900)) (node (node (lf 11068532859376786292748) (lf 1153035865627951152) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 127558718357668) (lf 86870344319004) (lf 1026915280557473836))) (node (node (node (lf 1630343) (lf 103363489062924) (lf 1630343) (lf 1630343)) (lf 11437512784544570589206) (lf 8389566517) (lf 1035926879268028468)) (node (node (lf 1220629) (lf 1153018271159943182) (lf 1220629) (lf 1220629)) (lf 1630279) (lf 3211535) (lf 1134993975837704220)) (node (node (lf 125906229436579) (lf 828744801116946454) (lf 125906229436579) (lf 125906229436579)) (lf 14027448465) (lf 3211609) (lf 783713202218582046)) (node (node (lf 34637904994343) (lf 104466221858878) (lf 34637904994343) (lf 34637904994343)) (lf 62129454243881) (lf 5771591687) (lf 1135002771931398190))) (node (node (node (lf 1384601) (lf 12617277534) (lf 1384601) (lf 1384601)) (lf 12819341499) (lf 17181638840) (lf 1144016568994218042)) (node (node (lf 5972893719) (lf 140747018567694) (lf 5972893719) (lf 5972893719)) (lf 5973286981) (lf 3326245) (lf 95663283355676)) (node (node (lf 3288670245) (lf 140747555454998) (lf 3288670245) (lf 3288670245)) (lf 1777753) (lf 3457387) (lf 927828390294700062)) (node (node (lf 105015105872015) (lf 891817185998585918) (lf 105015105872015) (lf 105015105872015)) (lf 109412288176133264657432618) (lf 783713205641134110) (lf 9371873833230728282170))) (node (node (node (lf 11610988683) (lf 7010555458514021908492) (lf 11610988683) (lf 11610988683)) (lf 516143) (lf 2089087) (lf 139646903238740)) (node (node (lf 1946329101) (lf 7969786154746709934100) (lf 1946329101) (lf 1946329101)) (lf 14027366541) (lf 3391803) (lf 1035930175722176540)) (node (node (lf 3020251171) (lf 846777896827027504) (lf 3020251171) (lf 3020251171)) (lf 2097360) (lf 3391869) (lf 9298194927933650157598)) (node (node (lf 7583703057) (lf 140753058463836) (lf 7583703057) (lf 7583703057)) (lf 16980484269) (lf 783720902088310828) (lf 9371981919621785370682)))) (node (node (node (node (lf 565253) (lf 125351842578518) (lf 565253) (lf 565253)) (lf 103366442524836) (lf 13577312605488510992464) (lf 1035923580733145134)) (node (node (lf 3288473613) (lf 7305586271203111387150) (lf 3288473613) (lf 3288473613)) (lf 139650796044446) (lf 3514795) (lf 139646903238768)) (node (node (lf 2617548835) (lf 1153029266679037972) (lf 2617548835) (lf 2617548835)) (lf 131405532684431) (lf 3260753) (lf 1135033558256893980)) (node (node (lf 103915728511141) (lf 140749300285488) (lf 103915728511141) (lf 103915728511141)) (lf 108203214782563847118798918) (lf 95660598853637) (lf 837765193840148526))) (node (node (node (lf 79791760605869320014184452) (lf 103364160151574) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 3825639465) (lf 8523800679) (lf 1144013270325116980)) (node (node (lf 98966248267908) (lf 103363623239694) (lf 98966248267908) (lf 98966248267908)) (lf 98531217821732469624815622) (lf 3162391) (lf 837764092583575580)) (node (node (lf 1368103) (lf 103364160094230) (lf 1368103) (lf 1368103)) (lf 51133264076821) (lf 3514795) (lf 7600869293167915466782)) (node (node (lf 91276186993368266130636814) (lf 107764756742212) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 15638257893) (lf 126452897726492) (lf 837768494254080052))) (node (node (node (lf 1138699) (lf 140750239850558) (lf 1138699) (lf 1138699)) (lf 103916399665325) (lf 1040507) (lf 1035941170838618117)) (node (node (lf 466969) (lf 675621314274443284) (lf 466969) (lf 466969)) (lf 7047159881) (lf 3522861) (lf 1135002771930857500)) (node (node (lf 7046832169) (lf 972880884611612708) (lf 7046832169) (lf 7046832169)) (lf 1777865) (lf 3441009) (lf 86867190644766)) (node (node (lf 8781505959783715651750) (lf 1044939574134669374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15973843114) (lf 86870478995486) (lf 102262098264122))) (node (node (node (lf 43433863667727) (lf 8560081960708442816524) (lf 43433863667727) (lf 43433863667727)) (lf 8523341871) (lf 14093884496544365527102) (lf 9060614230)) (node (node (lf 1279072873654419468) (lf 7231952420594004721684) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 13960249484) (lf 3350935) (lf 113255335444508)) (node (node (lf 11611234467) (lf 891816092124102704) (lf 11611234467) (lf 11611234467)) (lf 811075) (lf 3506557) (lf 9372080983420424912926)) (node (lf 97318457409704) (lf 8523751535) (lf 94563637493765) (lf 113257214541902))))) (node (node (node (node (node (lf 548875) (lf 9371981930616901648462) (lf 548875) (lf 548875)) (lf 3959857203) (lf 7449927727) (lf 94566926385196)) (node (node (lf 113810124972175) (lf 855760901188861964) (lf 113810124972175) (lf 113810124972175)) (lf 34638576082975) (lf 17181958334) (lf 1135032458745249797)) (node (node (lf 4228112399) (lf 972880883537870868) (lf 4228112399) (lf 4228112399)) (lf 52232238784587) (lf 3547567) (lf 125351037141020)) (node (node (lf 12550758563) (lf 855780692398161968) (lf 12550758563) (lf 12550758563)) (lf 107598678076773038304280644) (lf 3441023) (lf 8412643133699505373228))) (node (node (node (lf 122887) (lf 139646433362006) (lf 122887) (lf 122887)) (lf 4228325415) (lf 958515) (lf 837768495663366196)) (node (node (lf 9731956877) (lf 747675609643401230) (lf 9731956877) (lf 9731956877)) (lf 466993) (lf 3227913) (lf 783713199668314140)) (node (node (lf 55528894341157) (lf 846766899965755414) (lf 55528894341157) (lf 55528894341157)) (lf 1712209) (lf 3490133) (lf 774706002963824670)) (node (node (lf 6936768500368374268044) (lf 1153025970560024632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130857454854342) (lf 102258473926661) (lf 9371783754641110941742))) (node (node (node (lf 1187973) (lf 103366441852984) (lf 1187973) (lf 1187973)) (lf 101716906541208) (lf 974935) (lf 1026922978548154426)) (node (node (lf 84023517438318590189256710) (lf 891790797853736974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 126457663250566) (lf 3178785) (lf 1035922479140667420)) (node (node (lf 8486285992611741450374) (lf 1153025968278323222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 52232775721031) (lf 3424615) (lf 9371756724247253647390)) (node (node (lf 97318524510351) (lf 140751448539216) (lf 97318524510351) (lf 97318524510351)) (lf 893027) (lf 138547525812252) (lf 1144013269855010868))) (node (node (node (lf 1155211) (lf 1153002877862707212) (lf 1155211) (lf 1155211)) (lf 138551150198956) (lf 1711436586065756252) (lf 126450682986501)) (node (node (lf 12416393365) (lf 1153011674492731412) (lf 12416393365) (lf 12416393365)) (lf 14027399365) (lf 3375413) (lf 98961818288156)) (node (node (lf 15637749927) (lf 846777896155938854) (lf 15637749927) (lf 15637749927)) (lf 52232641437727) (lf 3424627) (lf 1144001175227105310)) (node (node (lf 1450033) (lf 1153035867104346182) (lf 1450033) (lf 1450033)) (lf 8389501029) (lf 86870344990750) (lf 102262098280506)))) (node (node (node (node (lf 1138823) (lf 139646433149012) (lf 1138823) (lf 1138823)) (lf 11363716797751741530148) (lf 17114718439) (lf 810743599364210734)) (node (node (lf 7600842263877932630150) (lf 140746884349964) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 69823216607263) (lf 17249067261) (lf 126451354222597)) (node (node (lf 10671546511) (lf 7305766418486741418004) (lf 10671546511) (lf 10671546511)) (lf 52232238784527) (lf 3293509) (lf 7516897308)) (node (node (lf 11068262641749675245580) (lf 891809489551409200) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 129757943210180) (lf 126452897726469) (lf 1135001672419557420))) (node (node (node (lf 1171591) (lf 1144040757645934694) (lf 1171591) (lf 1171591)) (lf 3422871575) (lf 13651140118578578866226) (lf 98964972683316)) (node (node (lf 14026940557) (lf 7674638246268285353998) (lf 14026940557) (lf 14026940557)) (lf 11953940559313576148996) (lf 3195149) (lf 1026907583170199580)) (node (node (lf 99517145063587) (lf 792716004097916950) (lf 99517145063587) (lf 99517145063587)) (lf 1712335) (lf 3473751) (lf 9371720695450234617886)) (node (node (lf 8707709974640019669132) (lf 972878680756518968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1908841) (lf 5637373957) (lf 1135002771931185198))) (node (node (node (lf 1253521) (lf 114361826566224) (lf 1253521) (lf 1253521)) (lf 1414197357364863018) (lf 15638143161) (lf 1135009369605242938)) (node (node (lf 1253401) (lf 972855591146553358) (lf 1253401) (lf 1253401)) (lf 5973286983) (lf 3326241) (lf 837765192095219740)) (node (node (lf 2751782949) (lf 82469681070102) (lf 2751782949) (lf 2751782949)) (lf 12618104422856315822150) (lf 3309929) (lf 837756399626174494)) (node (node (lf 131404458762415) (lf 17181409372) (lf 131404458762415) (lf 131404458762415)) (lf 909411) (lf 139647037456412) (lf 8486430117691059191866))) (node (node (node (lf 1155085) (lf 738667311011233804) (lf 1155085) (lf 1155085)) (lf 4228341807) (lf 17181941996) (lf 138546787287045)) (node (node (lf 1532063) (lf 7010555462912068419604) (lf 1532063) (lf 1532063)) (lf 15638077641) (lf 3424567) (lf 927843783054671900)) (node (node (lf 15637815465) (lf 855775194840023078) (lf 15637815465) (lf 15637815465)) (lf 17181638864) (lf 3187075) (lf 9298185920734395400222)) (node (node (lf 3288719377) (lf 114355518275664) (lf 3288719377) (lf 3288719377)) (lf 1941733) (lf 1134993976576671774) (lf 9371972912422530613306)))) (node (node (node (node (lf 106501) (lf 1144040757645852756) (lf 106501) (lf 106501)) (lf 103916265447589) (lf 17114718383) (lf 95666437783598)) (node (node (lf 139279) (lf 6789077437138304417806) (lf 139279) (lf 139279)) (lf 140200551768223) (lf 3416479) (lf 1144040758115811430)) (node (node (lf 253981) (lf 8560145015501272629268) (lf 253981) (lf 253981)) (lf 100949364644899552838074382) (lf 3457359) (lf 125351842578460)) (node (node (lf 11068532857727317475340) (lf 972874282710007856) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 129757741613220) (lf 86870478536732) (lf 9298185928430976794668))) (node (node (node (lf 335889) (lf 103363623280654) (lf 335889) (lf 335889)) (lf 11437512784544167936022) (lf 7852564565) (lf 98964972896308)) (node (node (lf 46732801187861) (lf 828740403070435342) (lf 46732801187861) (lf 46732801187861)) (lf 56630687948871) (lf 3260687) (lf 1144001175226662940)) (node (node (lf 99517413531813) (lf 855787293360242710) (lf 99517413531813) (lf 99517413531813)) (lf 1712329) (lf 3277145) (lf 783713204097630238)) (node (node (lf 26941189316623) (lf 104466221875262) (lf 26941189316623) (lf 26941189316623)) (lf 62129454227529) (lf 125351036682245) (lf 9372080992216517935150))) (node (node (node (lf 1646745) (lf 127555966140515) (lf 1646745) (lf 1646745)) (lf 12685107371) (lf 15571026104) (lf 113255335444485)) (node (node (lf 204821) (lf 1044913185855619086) (lf 204821) (lf 204821)) (lf 7047028805) (lf 3375405) (lf 1026916379263352860)) (node (node (lf 3825541157) (lf 846773497975144484) (lf 3825541157) (lf 3825541157)) (lf 12691760790363645214744) (lf 3285391) (lf 927828392173748254)) (node (node (lf 131404458746023) (lf 891817186132803646) (lf 131404458746023) (lf 131404458746023)) (lf 1958125) (lf 810734803271188510) (lf 102260353433658))) (node (node (node (lf 11611021453) (lf 7231916387398939181068) (lf 11611021453) (lf 11611021453)) (lf 516127) (lf 14093884496544902529118) (lf 139647037456468)) (node (node (lf 6241361941) (lf 792714904452071444) (lf 6241361941) (lf 6241361941)) (lf 15906513037) (lf 3440955) (lf 102262098051100)) (node (node (lf 3959791659) (lf 828759094633889840) (lf 3959791659) (lf 3959791659)) (lf 17181638864) (lf 3416479) (lf 9371981904228622581790)) (node (lf 97318524526761) (lf 1941677) (lf 783720902222528556) (lf 1135009369001164858)))) (node (node (node (node (lf 1155205) (lf 126451354222678) (lf 1155205) (lf 1155205)) (lf 103366442524820) (lf 13577312605488510992432) (lf 95666438012974)) (node (node (lf 5435957261) (lf 7969669057857863204878) (lf 5435957261) (lf 5435957261)) (lf 1144019321196232862) (lf 3547567) (lf 1144052852273938437)) (node (node (lf 11208532131) (lf 1153030366190682132) (lf 11208532131) (lf 11208532131)) (lf 130855844044998) (lf 3342673) (lf 138546787516444)) (node (node (lf 97318390243469) (lf 855787295641944120) (lf 97318390243469) (lf 97318390243469)) (lf 108203214782563847118798886) (lf 95666437472284) (lf 837765193974366254))) (node (node (node (lf 1187975) (lf 103365099675684) (lf 1187975) (lf 1187975)) (lf 466985) (lf 8523800663) (lf 927843786880041018)) (node (node (lf 10201768068) (lf 140750105985038) (lf 10201768068) (lf 10201768068)) (lf 127007486189767) (lf 3211543) (lf 927836086473162780)) (node (node (lf 6912598055) (lf 103364160110614) (lf 6912598055) (lf 6912598055)) (lf 48933972254741) (lf 3424613) (lf 810734799982854174)) (node (node (lf 91277957943850287122169894) (lf 140750643232836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15638257865) (lf 7516422149) (lf 9297996781644673400884))) (node (node (node (lf 1006739467) (lf 6493893502061884063756) (lf 1006739467) (lf 1006739467)) (lf 139100906021045) (lf 1007675) (lf 1135020364117164037)) (node (node (lf 729113) (lf 1153003977911222292) (lf 729113) (lf 729113)) (lf 13490512069) (lf 3359023) (lf 1144009971319816220)) (node (node (lf 7046897705) (lf 1153030367264423972) (lf 7046897705) (lf 7046897705)) (lf 1777817) (lf 3457393) (lf 1026907583170641950)) (node (node (lf 8781442908838841073806) (lf 140750239793214) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1941613) (lf 1026907583170199557) (lf 1135009369000935482))) (node (node (node (lf 81604190059559036492267526) (lf 1153018271025725452) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 8523341855) (lf 115457101795695841518534718) (lf 138546787303429)) (node (node (lf 1302559) (lf 7969822183543728963604) (lf 1302559) (lf 1302559)) (lf 129756332327052) (lf 3375425) (lf 113257214492700)) (node (node (lf 12550774955) (lf 103365904924720) (lf 12550774955) (lf 12550774955)) (lf 811043) (lf 3539325) (lf 8412499018511429255212)) (node (lf 97318457409680) (lf 7584211023) (lf 94566926155820) (lf 1144027563506171982))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135020364117442638) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 483379) (lf 8523735119) (lf 1135001672419213317)) (node (node (lf 113811198828687) (lf 1153025967607234572) (lf 113811198828687) (lf 113811198828687)) (lf 69823216705583) (lf 140754603065534) (lf 1135032459349426276)) (node (node (lf 6375596047) (lf 103364025876500) (lf 6375596047) (lf 6375596047)) (lf 44535523139599) (lf 3178821) (lf 7516880924)) (node (node (lf 12550758539) (lf 1153025970023153712) (lf 12550758539) (lf 12550758539)) (lf 107598678076773038304280612) (lf 3473791) (lf 1144008871808499756))) (node (node (node (lf 188423) (lf 1144052852273938518) (lf 188423) (lf 188423)) (lf 4228325399) (lf 974947) (lf 927840488210939956)) (node (node (lf 11879456911) (lf 846773496498749454) (lf 11879456911) (lf 11879456911)) (lf 175926021652528) (lf 3260681) (lf 810734797835190300)) (node (node (lf 88253503491431971867082756) (lf 846767999477399574) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 62127843434513) (lf 3359063) (lf 8412490003615593103390)) (node (node (lf 8707709976289488486564) (lf 7969876246530466807864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 130857454854310) (lf 102263641554972) (lf 95665028497454))) (node (node (node (lf 1253509) (lf 104466221916222) (lf 1253509) (lf 1253509)) (lf 1531963) (lf 17248887001) (lf 102263507779642)) (node (node (lf 86871620378758) (lf 1153030365788028942) (lf 86871620378758) (lf 86871620378758)) (lf 1646665) (lf 3211553) (lf 94565516541980)) (node (node (lf 1035920284480454790) (lf 891795195766030358) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 52232775720983) (lf 3457383) (lf 7600896314765679738910)) (node (node (lf 105015240155303) (lf 118759873019992) (lf 105015240155303) (lf 105015240155303)) (lf 1007725) (lf 139646432673797) (lf 98963563397172))) (node (node (node (lf 11476770955) (lf 6493992581253686394892) (lf 11476770955) (lf 11476770955)) (lf 138551150149804) (lf 1711436586065690716) (lf 7516880901)) (node (node (lf 14563877013) (lf 1153012774004375572) (lf 14563877013) (lf 14563877013)) (lf 14564270277) (lf 3424565) (lf 98963563118620)) (node (node (lf 11879653541) (lf 855787294433984550) (lf 11879653541) (lf 11879653541)) (lf 69825364418591) (lf 3539315) (lf 86868935491614)) (node (node (lf 3288719405) (lf 108857960136774) (lf 3288719405) (lf 3288719405)) (lf 7315693613) (lf 86870479208478) (lf 1135009369000951866)))) (node (node (node (node (lf 1335435) (lf 125351842578516) (lf 1335435) (lf 1335435)) (lf 11363716797751741530132) (lf 16040911055) (lf 837765197128482862)) (node (node (lf 7600842271574514024582) (lf 5534689832924518449166) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 105015911243935) (lf 2105599) (lf 1135033558256893957)) (node (node (lf 12819095703) (lf 7969849205141493235732) (lf 12819095703) (lf 12819095703)) (lf 52232104534031) (lf 3342661) (lf 138546787303452)) (node (node (lf 11068532859376786292772) (lf 1153030368069730352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 129757943210148) (lf 138547525812229) (lf 1144008871808516140))) (node (node (node (lf 1237127) (lf 9372081023002843512934) (lf 1237127) (lf 1237127)) (lf 4228177943) (lf 8389566565) (lf 1026919680013271092)) (node (node (lf 14027202705) (lf 792711605917188110) (lf 14027202705) (lf 14027202705)) (lf 97926681115941660810297348) (lf 3244301) (lf 1035914782559158300)) (node (node (lf 99517413499043) (lf 1153018271696814102) (lf 99517413499043) (lf 99517413499043)) (lf 14027448465) (lf 3490135) (lf 6641611579735509680158)) (node (node (lf 8707709976289488437388) (lf 101161378742328) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62129454243941) (lf 9060384796) (lf 1144009971320143918))) (node (node (node (lf 1384593) (lf 118759873077336) (lf 1384593) (lf 1384593)) (lf 1414197357163462698) (lf 17181769944) (lf 1135009369739460666)) (node (node (lf 1677910037) (lf 78071634558990) (lf 1677910037) (lf 1677910037)) (lf 7047028807) (lf 3195173) (lf 927837185984806940)) (node (node (lf 3825541159) (lf 140747555438614) (lf 3825541159) (lf 3825541159)) (lf 12618104422856315822102) (lf 3342697) (lf 9297996769550045495326)) (node (node (lf 131403519221903) (lf 17181409374) (lf 131403519221903) (lf 131403519221903)) (lf 909355) (lf 774706006252159006) (lf 927843785336537146))) (node (node (node (lf 9887580933094851559428) (lf 6789194529629104635916) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 4228341791) (lf 140754468831420) (lf 138547391594580)) (node (node (lf 1532043) (lf 7231916391796985692180) (lf 1532043) (lf 1532043)) (lf 15638143177) (lf 3473719) (lf 102260219002908)) (node (node (lf 15637881001) (lf 891803991993270310) (lf 15637881001) (lf 15637881001)) (lf 1769680) (lf 3219847) (lf 9371972897029367824414)) (node (node (lf 7583703087) (lf 140751447769168) (lf 7583703087) (lf 7583703087)) (lf 15906676909) (lf 1144001175697211422) (lf 1035930176393625658)))) (node (node (node (node (lf 172037) (lf 139646433362004) (lf 172037) (lf 172037)) (lf 103916265447573) (lf 16040714415) (lf 1026916381478387758)) (node (node (lf 5435957263) (lf 846759202847375374) (lf 5435957263) (lf 5435957263)) (lf 105015844126878) (lf 3449251) (lf 138546787516421)) (node (node (lf 237585) (lf 1153025968144105492) (lf 237585) (lf 237585)) (lf 131405666967751) (lf 3490127) (lf 1135032458745249820)) (node (node (lf 11068532859376786243596) (lf 1153040263674527792) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1892455) (lf 94566925828124) (lf 9371972904725949218860))) (node (node (node (lf 598033) (lf 103364025933844) (lf 598033) (lf 598033)) (lf 1515577) (lf 7852564533) (lf 1135006070465789957)) (node (node (lf 83417800140907063963435012) (lf 855787292823371790) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 98530627489893313900199942) (lf 3195157) (lf 783720896249823260)) (node (node (lf 125906229502117) (lf 891816090379272214) (lf 125906229502117) (lf 125906229502117)) (lf 1712273) (lf 3195229) (lf 9297942726354516951070)) (node (node (lf 34637904994319) (lf 140750240579646) (lf 34637904994319) (lf 34637904994319)) (lf 62129454227497) (lf 125353386082332) (lf 837768492375031860))) (node (node (node (lf 1646761) (lf 17181409379) (lf 1646761) (lf 1646761)) (lf 12819325099) (lf 140753059381432) (lf 113258758062158)) (node (node (lf 3825410069) (lf 140747018584078) (lf 3825410069) (lf 3825410069)) (lf 5973352521) (lf 3440941) (lf 1035923578652311580)) (node (node (lf 7046766629) (lf 1153018272636338212) (lf 7046766629) (lf 7046766629)) (lf 1549287205854838808) (lf 3375473) (lf 9298086841542593069086)) (node (node (lf 131404458745999) (lf 972881979291402302) (lf 131404458745999) (lf 131404458745999)) (lf 1941675) (lf 927828393717252126) (lf 1026922976333430842))) (node (node (node (lf 774698310208405636) (lf 7969786150348663422988) (lf 774698310208405636) (lf 774698310208405636)) (lf 1040447) (lf 14093884496544902529086) (lf 126450683002885)) (node (node (lf 6241361933) (lf 1153018271562596372) (lf 6241361933) (lf 6241361933)) (lf 15906414733) (lf 3473723) (lf 1135009369000722460)) (node (node (lf 3959808043) (lf 1153022671488221232) (lf 3959808043) (lf 3959808043)) (lf 827491) (lf 3441021) (lf 1134993975838375966)) (node (lf 97318524526737) (lf 1957999) (lf 810742499852582956) (lf 1144016568390123578)))) (node (node (node (node (lf 1220741) (lf 1135033558256894038) (lf 1220741) (lf 1220741)) (lf 101167217803412) (lf 13577312605488510795824) (lf 1135002771930857477)) (node (node (lf 401425) (lf 675618015605342222) (lf 401425) (lf 401425)) (lf 139650795946142) (lf 3383707) (lf 1144052852743716988)) (node (node (lf 11476983971) (lf 972858889547218964) (lf 11476983971) (lf 11476983971)) (lf 114363102445710) (lf 3375445) (lf 139646433361948)) (node (node (lf 130304007577765) (lf 140750106329144) (lf 130304007577765) (lf 130304007577765)) (lf 108203214782563297027211302) (lf 95666571690012) (lf 8486340039101441851438))) (node (node (node (lf 1253511) (lf 103365233893414) (lf 1253511) (lf 1253511)) (lf 466969) (lf 1040503) (lf 102260219002885)) (node (node (lf 12080816260) (lf 855762000700489742) (lf 12080816260) (lf 12080816260)) (lf 113263121064070) (lf 3277079) (lf 94563637493788)) (node (node (lf 127004935774371) (lf 140750106050582) (lf 127004935774371) (lf 127004935774371)) (lf 51132995510293) (lf 3457381) (lf 810734800117071902)) (node (node (lf 91277957943850287122169870) (lf 972886383780364358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15638257833) (lf 8926396444) (lf 9371783757939645825076))) (node (node (node (lf 2885787659) (lf 6493920523659648335884) (lf 2885787659) (lf 2885787659)) (lf 139100906021037) (lf 2072701) (lf 5772050437)) (node (node (lf 10268893333) (lf 846766899831537684) (lf 10268893333) (lf 10268893333)) (lf 14027399367) (lf 3408175) (lf 837768490630152220)) (node (node (lf 11342766245) (lf 792724800056721446) (lf 11342766245) (lf 11342766245)) (lf 68725718556701) (lf 3482023) (lf 1035914782559600670)) (node (node (lf 8781505959783715651726) (lf 140750239809598) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7584194661) (lf 1026907585385365534) (lf 1144016568389894202))) (node (node (node (lf 81605370651179753903570950) (lf 103363489005580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 4228341807) (lf 141304358887615) (lf 139647037456470)) (node (node (lf 2080563215) (lf 828743701471100948) (lf 2080563215) (lf 2080563215)) (lf 15839395980) (lf 3408193) (lf 1135020364117164060)) (node (node (lf 11611234443) (lf 103365904941104) (lf 11611234443) (lf 11611234443)) (lf 1876069) (lf 3359103) (lf 837764094328520748)) (node (lf 97318457376912) (lf 7584210991) (lf 1026915281966759980) (lf 113257214558286))))))
set_option maxRecDepth 524288 in
private def p15680 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a404549fd865a0c724fdc415090127e61f8846c8b0305dc234856f94ee0932047c069011d15b60b883d28ad7104c240407988b601e21e3c459142101ae016806a878b0f1c1e2456988b227ea2b3c45b13f1138e1bc84e28ac31104539455f8506281a24dc3790935157622e89fc8aab009c540439b86f20e6a2a7c0310ad9140e22e85028a9b116c532454b81ca288a2a0c0651439093622e824c870b0ddc1c240b7802e02da094c019025104ae00c812a855b006c15642af80360aba038c01500e101be00a806e818b009c062407d804a01f203fc02500fd020601280808173005c05c42b980560ae215dc02b05750ade01582b688f3116c23c439d86f20e72254c581095114ee2c085408a4f1604293451b8aaa152a25ac5550969144e2aa851a8a17155428945058ad2142a274c50509d1136e28284da89871414261452f8a7614ba292c53b0a49130629d84c087a7157c1e945218abe1572273c56b09cd143e2b5852089f713ec287453989f6153a28ec4fb0a3914de29c854c89a314e426840078ade001a284c56f0a6d12ae2b78508885b159c21644a98ac210b201dc4ab0075128e254803a8943128c01d4493894200ea003c493000d29561fc837914a9094622e825084971174125424f88ba093a234c45908d1119e22c846688fb116c23e438786ee0e1a1c4c3770711038e01780e29473057c51c4077815601da528c40714a104e60af81388177007c05d41438062050a0a2c0310289051e0188146858300cc16042c580660b1215fc033057d0b0e01982c2829300c40a440bf803e02fa05ec01f01790236016808c811f00b404740c9805e0322065c02f019502260168088811700b404540c7805e031a060c01f01810ac601182b093ff11644ff406b811201ac1ed4a8381b2006c5414517933e0a944c1449b88020e72189c45b080e0c4c23e849b0a2d2a8e1c7845102d22a72550c3e7024a063a54fc43b087a207a3d8c40908021ec2442c88501e624422bac35b0ae92a76227845101d2091254dc379080a110c09e839c947f116451f4a99885e0f94231c45908c52a5e08a85ee89b3157c26c4a95803e00841104a9382ee2902232c45908c927f60bb89fc947f118c23bca3f08ed14562af8514952315f424e82a695070cf4541453d824a14f2547c175148114f621b837707ce079c0b88387031e14f42b584d694fb079c53e4a8d840608e41184a8b947a13da506ca0d0859138e2028443027a138c0e044dd8b021372544ca0909f929f60b881bc8a7f157c29f439b88020e6a252c569094a00ea266c51d023213ec2664127807629f40934a878a7a15ac2bb456d838e0512298c531097715b425d457586ba01622b1c5750ac610b2541ca8301722a1629984b78ade12da541c2d306b12a0605880c481c7038c0634a7f850609fc3da44ed8ad613b22b2c56b0aca10b2258c56d096112b62b784ac94fb133c25144a786b200ec2538534865700ec19584a50ad21462345c6890d1601624fbc9f7054d29ee074805894bb105452e452b8ad614aa53cc0af00b113e628284f88aff13bc2a3c55f0a8d13c60f381be88ef15fc278824988b611dc214824894ef28242b84a4188ba09ac520491787c6245a159c379056529d621d840108e929ce15a839a94e30ebc20e4a6f85d201622a9c4a700750f4e2a983d294db030c4a9457388b210f423c4495892a15ca535c08706412986530852a94d3060c148825888f7116c23d4a678ae615d427f4a65887e11e20fec293091107ee0fe804f03f5298e204845b087e0a2423b4a618ad61612230c45b08c2151452fc45b0876100423b439f86f20e7a235c43108d52976148848294b705940af838e94b3071c0ff4a5783e2107252ac3af0739294e24c858494a310f41b1847488df0fc42374a4f8ae615d42ac4a4d847e03441194a4b8b12155a524c3f51461291e1fd8a4588b611da48bc1f1083d221e1f683da8aa3245c079888683bf060c0ef4545947e15fa271c39d093f138424cc56b0a89125e2a883d285670ad41cf407986f20fdc23b857f0b0a161c24f84970932155c2a284e3073e06f40e082b3079601e418f8325083d290e05581fe9483081c128447588b611d251fc5810ae128f62af84e29477138c2af8586947300c40a184111431129e2aa84a680ef00740d08076946f12dc2b784c6946b007c0728058945b0e8c1718a2c8273047409c4a3385ba0b7c17c4a3182fa0f6a517c40f07b528b601882c0945700c40b1805894530a5c20a829a8177039405d4a27943628960bc83f507b5288e10c80ba9443286c50fc3f5034d287612980f09437007403b44cf8ade133a50cc15f006204740a34a17838e00c40b081488a2315b42884a15866a0162509c45b087e0a2c23e42ed85da0162508c3c508d2283e2b8849f09e2158412483d108590f161e283cb085a0924506c5650ad613d2191c4170645282e0758010941316042784a0788b6081c21f8251140611da281c1750499127624e8502940b0fc423849ff88660fa423144f388b627fc24f857113f613cc24a858308f211ec21083c308c527ee125842513f5280e2c18a018aea13ca4ffc45b09e215fc125842908f127f6102824893f709341e584628aa315d42a849f983ce102413d82a708ee27de27e85898b0215fa24dc49b0b1127d602680530401) (q (ReplayFast.packedGroup 6 0x29ae20b8a6a973709dc36744ef82ee081c09e8231037a28f42774b9984d609dc3ef4b318822076c59883a6972f0eb420e4b95887e16245048a45079e2902214ca990ae228242c4842f07ca2a9c1268429079e2912213c3ff084d2e4e1fa830096ff04bc0904a15866e28525adc17d034d2cbe1fd81f116212a860f3817115412c160bb8a9914ee2902241c48f090529c62318571141209c421f8a41079e2d1a4ffc1ef14e1136e0b881e913fe2a8426d857c8abb2c1453b855c95570ebc54d4a3787c22aaa1aac3e106a9221e06a8a368913035424446d785ba221a0c3c1870dad293e1f08a4e884f0f845bf43cd879a109a589c207165d1b3e1fd86ce80e3026c0384afb85ba2d6a0cbc0d3032d158606a8b1285d30ba457d4317880615820cec0ab03390b8e17183169723039c05e414782ca051a352c4030d492ba61af8ae8893710ec24d4555819e15522a7c1610a9d152e00f854a8d9b11fc3664b85814a2e125aac06316a92e3e16e82b0954b02945524b8d85ba0afa51cc11d14712e2e16e82c28273008409c4b2f82ea2cba55bc1ef171522d607f810311692a460f78a91160d2aae55b86ce86ab2aac36740d981b20d525c5c26d15122d4a5c4c3c307962be253dc16b14f506760b3819d040113ae2b184eb04612e1e57e82b0970b018c045841701112e0e0558a1a946f0cfc51b43a183a20f6a176c16d05d90c5e1d0831705852e06263811895ff047457f4a4f83e22ab4527841e96ff07bc20e4ad795ae07861018ac683b307841ec81d8837f0ffc0df4b7d8b0628045624b7796ee0be25bdc13102412de617d82ff07da0ac258ec3df1639286e0328a1a96ef0fd450d82fa92ab04944aa4b01819e2c025bac31f16e72bcc20783208947128c1dc4b71857e2d641604b6f85c201625b6c2df06320afa5b5c5530a6b14d41ab41af8aa6132c08c41a5834a0f5c0d741478746051a5b4c09d00dd2d9e0b1824496cb0174049807e96c70b8415f4b6186960ada5afc5f10bde01625aec06514412d6e57982bf16b3103c1d34217842e02ea033c06707b52c0e1748b0296af04445394b55814a286a5a9c26d0ab90926138817504912c4621f8277047227dc522431b84c211c20e7c31b07b507160e281cf07b5065e1a480c480e3062c038418d831a0f2c0cb4a8580a20ac21aac0b9150a0d5251bc0f50913046451b80b885db02bc1764219817e02f410c80e708a906b6010801d0359049e14a84888237046c0934aa580c6023225fc4bf0189275650484e48b47021419044a38a6e128a2d0c5a10b4601622cfc59d0b3e01624a9ca010495231606f80c88dbb0e8c2274259830a096236dc3ab154a0e9236cc3f503591b5e0c280108d9f10fc522447f88fe1b62352c3790ac111fe36d86dd0dae0a4c35286d30186032c5a5841308fe1b3c1b289528daf1b4c36d86dd09122c4420986d7058a1b3c15a80ed011e1a941b289d5020a23125a8c41303f92d3e5568a4f14ad12a6101844509512d3624784849697123c2404b498af2148420d46db87f62ce436d83e1169210f43694b4996721b6c3688277168f2aac5224b45825e2c9a5a1caab08e92d0613b8a44967f0ebc1fc8a56967b07ec0f88982958729141e7825094af0f8c52b46d595ea080c56146d18da21b542178b3b8db62ce624889f88da32cdc36d84310da12cde1f58b35892211b2544ca89054d2cce0f882a696630eb40f2841c965f09c41284b2d865a0be2595c3e107f62cac233835f0f36118c2108271148a160c500856896570f84233835f022a03b43994b2982660042593c22104362c9607280bc96470f842334b21826e0fbc0d34b1f8b12291258ec3af07092c6e076829e9633292c23a4ad387de2b4a517c2c1145e0afa58bc063014a286c0458089162b105c51242fd87aa0bf2266c0a1099a0ca2443c88705612c4e07980b8962310342444ae580a62b92587c4af00dd2c3617182c2890f105414a848696170f5417f4b0980ae07fa583c3e1160b10cc231447187e611c2581c38b05612c0605880b895ff057c0a14afd87da0e3a57dcaf307760ac2215c0b715da0312045c063014a022a124c58914120922213c42708562be65228af79406094257ac20304720832537c02314dd238600b801b003223821cdc43b14be294c1cd4af385ba0b02578c17b07b52bbe2a2846495db12dc25e4aeb8872083e11c8203016a083a574c43109652b9e102824a95cb01340ff4ae3851a102423d4ae18862119256fc3cb08d12b760bc83da95b704dc1104ad988d2151423c44e380f6138a56bc43308d12b5606182b506a12b4e09b838e95a304f40de457f888604f454d857f04612b3e1bc84430ac915b614087f68817102c2b64acd875a0e9a565c43308c92b2603d840b037d2b1e2548570958b081c1254ac389d210b24a5c163029123364a580ff11992b0609b8abf87de0e5255ec25d08e12aee20b83da9573094c14d4ab78b0612542344ab587ca10bc2344ab382fa0962558c32d06e52abe2068480955b0fa42314a6194c20d3a554c3bb074a0ea41ea841114b62aa40a14aab8a8a118a292c4690a4a15ea554c11d071d2a9e2318a7704950ef61ad83bd089d2a960b28142950302d44844a7380d20222063c0e1018d29960b582449447060c12c4a11826e086a259c3e908d1001e00384b2940f) (ReplayFast.packedGroup 6 0x117a598c087064529de53b8a92885702c421542358052009c11a4b1f88ba10240bb83d296372be43d3406780ce289a3e1c4070f8517be1038283134115be2b7842c8b030d7c2c0455f882e17ba0c8c17103d206421aac3fb06a911a61f0846882d705ac51a44f582ea157a118c13d09ea13b4118452d973e14b2566c181159928de1af8a3681c30d7c1e340c981c2032251bc3fb146d27564ea821295f30a1c204817715f12b2e1af8aca873f10041cf4b0982f22aea56ec27109e52b4612484d4959f29dc2814ac382e2079c5684ab794062b121e6c45b079926865c48a70921f268405d890e944b10245224a0f89f215f421649d787f60f845a349b3963e15c2216c35f08c90f4627a83d0879b0f34216856509f20f462c28ac2879b0f441e64995881209ec5778a44911b0fa45a347bf80a22c223c1c41514491dd649080f311191dbe4e788bd021624fa39cc2a311e917c64eb82a3132917be1f98adc8a3307bc5d644e983de0ffc20f445f804600841ca4127882a049a0c7c4e90af9020e041848f08be1fdc0c78431104a0f1622c826b040e11141e28a0f08c50f1e1038431078d127e16d8b6a88bf020c247871f01da04543bc433388620cca041c083031e10c41f0833388c615c4174ca091589083e1038aa6816710c422c849e81070ba4247818f0862117c05982690ca2194c28c82730f4a1be41f0835f08d215dc273820f0f7e03ac04187d314d6021c20b83330662044c1918a27118a0b0443f801102822dfc132408388621be41f0835f08d215dc273820f0f7e0ff407583e108d215e4290854704d2194432982730f4a117c008808309920dbc19282a3083d020e0c083fd0fd211142f885ef0106044a2f8c13b02820acc3f945ef96fe04843c18265025a07c4100897c8a330ba4059848f04ea1d4218bc3ad08a90ba6059818f091e1ce40c1826907c210c407680ef13660d7c23485790aee14842738ab715660ba418b81150bde0ff43ac832d0a3117be2f885ef083a0eb4594876f00222cfc3ba8acd82822cc228cc41706420c745aa8518956f2b344d9c2750d691ce6076873888ab08dc22a49758f6a25d23f6c2d9035d13261ae80c8894b1b5c18e431784ea1cb2174c275175104be16c84a48167063c2478431099204bc059845f0f061e6411b81f104721efc132897d043a06664fa80bc8167123c097818f08620f8426484690aee139c2bc85210a8e1be43f4820f0f7e02cc3f683770332289458a84110fa61fcc1d7831683330fd43d2829903de0ffc4d98985083e06640d0832516160f6a097c12f031e10c4264848f05d22adc56789f5170602f4431825310fd2ade0768115175104be0c7843107c21324234857709ce123c1748b1b15662adc09781cd14492c6e0768acd822a2b32097c25b051e06940778b27022a04bc2f88010959f2614129897c959b083c3a2432985b20ca22e5c32d14d502ce1f7850f08622b4c09b8449016513260c7848f08620d7c174c4c90df21b340c1871101da032c35a80c305d2250c1b28701082e2eec1968acd162e146636b82fa85d303b435a871104a624f41b28701082e2eec1968acd03a62c5c17d82e915f513261f081b103de0ffc23185790afa148424e8427083e0a9c16c80a101b6057437c85c70b961c4425284c90a3203b4065811906520a7c061836512852ade58d8ab294cf29dc55643c7888a0f1a4d3c03100660eaa3e4c27915911ed615089848f332ab45338b328d430fb41c6439187da0e420c7c48f178a1244350879903e2269c5df817507c62a3c27b84f509b2151c0c78ba3024601b45e08acf086a20a2350c48f09222f1441389a7177e117435087c90872081455b87b5158a13d424f882f175710445124ab784722ada350c3f5177e124439088270d421a7c5e187b502f22b1422284f70a8e2eac3bd8a0b16fe0f6c58a813b02820fdc40482b3105d2f0e350869f04da05dc0f783ff022a1dec5058b7f027606f45458a92978312441f6838f07762ed41d68bc3105d2b3e0ba83e309b2063c091845d040e2b3c417888510520ddc5e08826893f0de424f4bc5892220c25e1c8090d4a209a5e0c45d040e2a3c2228a0c8f6b12443da4bbf89221fe2562c26b15892ef61bc840307a502ce1ca821f055602cc1a14acd865a105c18e449f888215921cec1bd093e0e72544ca3d0a4206f420e813b159924ce0bb81ef1512094247fc40d074d22d649988b511fd2dfe0bd8b7e834b008400e81a4976b0cb417f487f920e03cc43f49a7891e2ed2499c8ff06760cfc4d348fd8eee07bc39b48fb917624f444bc107112d22ee08180ff117522d647d833911f9225645a8933020e2252559c25b15652eee196832085ef0bdc1ed4bb986f2110c09e84ea976f0cfc4804bb589221c8408a80ed0ef52ece1ea82f897630b9c1584baf87e22cb25d6c3ff083924ee1dd83a6917322e407f893a96530fb4594838e975704543904ba98ef207c4396428f851e288a28ec03b0a3a0ca2442c3bb15f9218e44280f501ee218a251c2d909452e860568a1a827304e40ed81e3135b059c5d049a9864a0bea29dc53b0aad23fe4d688ff067a26a25d3c02f005a044a5d2c2e706dd296e07780108e7309d41398738828b296c0a24ba387c6064a0b1c05302c602f410f4ba1814e08025cfc547073d2e7613e83670ae5))) (q (q (ReplayFast.packedGroup 6 0x6a254ac9470d292a3634a802100460fac1c98699075a29d21cac02100462a341f68394951b1a54597868294eb0fec52b49ed8042008c55f45fd93da1a5401080230cc619a41c98395075a0fbc2fe8a6f87f6295c51aca4b173527b64f68b39153219ba4f7c1e5162127b62b885890d2a10fc5a0869507f619a24f3c3f1003a008c18049958c8e2654302483187ba0f941f0845f0d051a562e4820e8d1310c41e245c9882a2d2a107cb39041e1722339c3f50351083e10786730d3e0d7c31d8ae10aee139c575420f8ce6020c33989f90d3e10c434a868907ca279c30589710ca220c410749e78862299c4f3865093d7097454a49e781da279654b85c8938f0ad41a649af8c8a0fac326499584be06b24b8c25b15291a56010802307d6221434f869b0d2a117c1c983f907de0eb45a7860a8caf0fb422f41ad82f20fcc0d6436986d2176c1b185d686d30d9c1b48656929b29bc5608200929309f413787a4928f2c1c037c5710b122e6a01bc037006a14dc1dc4001895a12dc000806e82df05bc51a442b819e10aa46bc0f701a20462465c0a10231054601481510941219613a826b0ea120e6129826289df110c202827f09dd015602a8057048920c6135865083f3012402281f8900b020c40c456187f20ff44024001800215823ddc0f501ee219236bca7514a60e7a33dc27b03de261a31ec3ef07760e3a278c1e703e21872109cb39042513ae4f688cf0616279a109c6430c9e1904275867b005a00cc33c863d09e2084c1b1834b0ca6123c4f4467b805a00cc33c863d0c9e0dac36b864306c6194c252867b06620ad44f446d786d6193c4f8867b8b4e0d7c3204679865a0c7a324c8cb062227922f2c9ef13d60c2c46b44f1806200bc4f88971129a112c11489ae89d70d7c2d344a5881a269a109c033005a00bc4a389490616227a0c7c18f042511960b884f0863b10fc13b8a8c85830fa413d8a2503ce05c42c3858309b212540c980f708cd061e275831d030e0b0459c882306ce03b43bb42c190622f0440b41e184ee297a0c3c64909d60c7436b86790bca19ec07787bb03c2061c19684650582096c3ec446585f62c2c25242c1865a2c5c50d8bbb063e014420782c083c30d9c35887410ec202d405f835f086210f422c883903c211923ddc6490e1a04543b346798cf20d9c1b187548cf31d9c1b487fe8bcb17941b386788cf7179c1b3867a8daf1de408a871e8c9303b418e4007800e01fa18ec4eb0fee0c743e783630fc90c764e387f509d61fdc3ed87e506ce1d3437a835f063a1eec05f80b5179d0f5e1fa8b2c863b1fd4324864714160c740998b27166604cc3f2843d07ae2b7c1ca431d8fea19243238a0b01d61f9421e831d07ae2ba459643d78fb61bd41af843102f62aec4ca87a0863b0f5c1ea832d065e0c7436b8b76938f13ac3fb87e506c6271c3e74ae9971e0cb45da8b55063d2b7e1968bb516aa2dd24e3cb37175e0ac41968ba489d7123c5a684eb05260a543d08aaf066204f424687f5138e1f3c37a8adf0a8612545d687da95bf2a2c3f249c7969a13ac14989c689d713ac3a689c70f9e0d943f249c7938e1f6a275c96909d5271e379856a92d3123c2b544eb938e13ac4b48365091a208a4b4c48d0eed13ae5a68adf05221cd4134825309d61d9a3eccb45002113ae22286b108b2123c3b08aaf0fb20d7c1bc813d09d61d045938a1912d12b7e5a6829104a6023c065848f0edd271e37e81150ea926ee08a8706920f00cc5b743cf827a2a2c2a18a01152507064dd8907067a271a0ddc1c1079e06ea275c203087208e427541bd880a06f256dc409142111f621e836708f92a462128462951711041594a3f887a0f32118c4430461287e1388a11947e28442128af6942329142108a3e916f0f84231424f884a093a0dec27f152604f454581bc880722dc07f89348567100c15949b984e62a42391c25b15b62c9450845a38042007c10f432f865e168a0b1c1f10e45057e0af81628fb311cc3ec8770920b241419f89b88b0305f412d8a1e823700a408d43e786ee0f9a142c2850b012b3e4c4838112ad15362c48a6287cf0f9c205454584ee153223dc54508f514b62968350885309c42144a6d87f611ea3f9c1e9037d1fc61d786a4849b280424a8adf04991f8e5678ae88bdf10fc2f747d981062aba3e6c35f132911de2048177050e11dc5d6479f852612123a5c5790a42109a379c47301050cc61988b390fe10cc63ec843106621d2c3f187cd0f3e1bcc1af8aef17391f363f183310e961f343f983670fb227c41af86f28f9b1f8c198874b14da0d942b587cc94db1f8c198874b019629b23f7c2e105810cc659c83310fe11e7e04187d886631e7c3f9848f0f3e1fcc3f184850ad61f64379810f06be253c16289f1069627a2043c08714d60c8c19882c08f3f1f6421887e3087a1fbc1fd83e1168e2d0c13d83630f3d2f3e1318906979b080c21c8562979307bc0b88ba28f3f2f243cf4bcb887e2d025e4c5cb0f992f1e11c8a90829b09f437c411b829a046a5e2c05d00f92f0e0d08b82934b0a8c4d24bc1810627e25dfc1831575299e5338a8e9483280424a8a410796118a5d6c43108590e7e21d839e891b12345d64079887601e256bc43315ad08c6103823115252eb623683d509012ea619282fe973f1204514848496670fbc13243eb87d6) (ReplayFast.packedGroup 6 0x4c307800b0c2e0e4c560801d0be6187454783bb09ee186c29083f90701002e00481ad0026183c103801f00160f942178aa6803f00240d6801304d6183a009c01f00260024247842d155e17e400e854c803f09cc32b81e70016007c0228a990d0501160d2857d093a0114153401f8016069400f8799008b08dc2d1401f8cae002c218842f0cc5004e009820e801303b400989e5034a007c010822104b6002400ec1ad09e21404302400981da25a400481a5035a007c010822104b607e400e81150ba209cc022825310e50116079825311d9002602381a5008a007c0108221001206b4044825b03f20124025859f0b2616ac139807b04a622a20a1c48f0f3d002e4f386570d32279c0d6862103de06b4022804903fe279c009869f0d0e06b400580490096050c1e0840d0db6279c009869f03d207f4224856a83fb168c0d241e980960afa0a1c9e7009206b400581430c42004c34f88ff0d220ebc09e8960834b279c0d6800b0092165c1c183ad034a1a641c88687075e117c34841a587060eb40d68045009207fc2cb802100460e440d281e90c0a17cc2ff81ef03f907a61c183ad072206b4022804903fe165c010802303d2185c27881fd891e2b3a0f4c383075a0e442c8839503d20ffc0b884330b2e167400e8023160e293c2bc857109b60c9451e8a090cb20bf43e48b530bbe07f43224395834a0e0c1d68391035a011402481ff0b22279c010868309e2099c4aa43838b2210741c181a50c0a14f41ca4383883a16444f385fd034a182429e8382834b06b4022804903fe279c2e781a48bfb1d2c583441d835a16742c889e70c421874308843307fa2d3c20e85f28bab0c444c545c3891e2aba216c48107aa10b22cec9690b2f004c2c881ad0c46279c34f869b160e15c45048b530ca215e42908427075a136402380450092012c1c885cf0d162a843054591835a18342cb80130c761644024800b0286104c31a81ef13ce18e45a88625160a06f4317893b0c6516463138009008a06b404686350c1a07bc02481ff002618ec025859111662abc4cd83110586263a2cbc635035a18340f78045009207fc00480890baa165c313807b11620d943164597802618ec2b585918026020c31541a584c60692118c26b046115360d685f3037a180a280c1ad09e207bc2f9445f828623fa216c1ad008a0074010804907b2165a0dec1770379049609e8a8a8027279c00940d787be09ec20489ff1496297a009c013035a011400e8021009204940ff895701ae219a092c42d0d3207bc2ce4013885a1a642ce81ef002610b434c859d035a011400f8021004601240ff827b11ee117c31c81250416182415389ed0a021a1c29083df159e0fca22fc1ad008a01240ff801f0b3a10b434c867b08e6008414c82530441049621681250707195c343401381ae004a1c0c0210046117c1c983dd172d035e21686990b3a06b4022804903fe07bc1c0866f0046007c47780d711e60ce447a438181e610b42e140d7803a008c1b582fa802710b42e185fd085a1a642c8859d035a011400e8013004601240ff827b03de21d42a6860913da1a1c1c183810a3221ec2ab8449088e16244378877148e055406b82d3087a045c5b5454d885a1a642ce81ef02e22e8c2a684d48bfb10b434c859d035a011400f801d009207fc0f7885e8b3b06b421689e70c410e460108023072110b62fe864d085a06b432386150c1e0a0c51b859c8c8f191c21645fd885a17f4323c1ef0c8d1936218842f0cae198a323c42d07c20fec00e802314c6161c29089a9083d17f621685cf07f606b430a85f3086210fc13b888c8bef10c451b45cf835a011400e802100920fd40be859783fe06a2143c2870b2d16fe24a88b68b2f05dc56d442d8cd206b430e843114c6160c24a842d0b7d0fae21885ee872b195c34141ad8d2a0e541f58971035a09dc2cb86990c9a2df45cd4597872a0fac4b885fd0d2a10c4418859714e2191a2cbc6950bfa01bc236c431116d06b61f5839504c206b21f5c3eb072a17f434a846d086a10c42cb89af13d61a642d1823708f1165e34a827709ea2e541fd8557151a1a0a236c69507d60e542d1823708da11e44f3869888f309dc0f889f7173511b655685710b121a5421f827714ce0d540c3847887d71a544f386090bfa10c42f785f90b2e03b408a85ce872b0fac1ca8695083a17dc4a38604883b00740118b9287e70fec20e439587d6265436a83eb072a2eac30443958bfa007c01189ab072a0fcc2368447089208e445a439587d618142fe8395086a0ddc34a845b087e09dc1018a470aca16124d5c04909222a7236ac3eb072a0dfc024804b07821b5430189010d211b561f586d5132b17dc31c890187e62cd236ac6d50d2a10ec2fe8395086a24043268271040a0f32480c69508020fac1ca8047003a0084024824512020ebc302817913dd240600f8995047224024cac5fd004608e44d8833f13551b561f583950bfa011c00f80230092091c1228a950daa265254ac01f00461a6436ac3af047226c45db89aa87d70fac1ca81250bfa10d41bb869508b610fc36a43eb87d6279c31c43eb872a18d42fe8435155a15c42c48b9b0d290e562fe86950042008c1ca862f07d60e4c4f686390c6a0eb42fb843107f62d3a1cac695003a00841ca86570bfe1a0c0bc83fb152a1a1c4f7c3f313de)) (q (ReplayFast.packedGroup 6 0x17d2216c55515da2c02097c15d025d037e21e80de800b0c44002441d84ba28a205ac47f016a1cca209c5e5061a0c24463440d890e1b0420686c50d760f3c35b440d8ad61af2128c17507d22a4412843f982ea28420cdc167033608021cdc2cb16c10e3e208893a869f034406e834e8713111456a40a7814e01621c3c3fb0f850596018816500b10c4e03d8312870710d41c34357910203cc484428985120a2c39742b38b0612545d641bb886617ba0a1c79302861e5c13b843f148e160c500849516721e540dd872701da15a43c041bb822a1b0a0a1c48f155e1e444fd84850ad61e4c3be82690f0a07bc0de878102861c9c03d8443027a06ec270849905661e220dec1ef03790d0e55b8b9a8683122c237428f93662eb210cc04d048907e621c8205147d07860ba8a1e8323280c573417b82f62dea04dc0150136154a0c7c0d306ae14c4009413184a62772040c30d010103ee0ba83fb03e22b445d140b387c60642038c06501e1019e0b48244803301c403380fb02620c0c0c785ad0b62110415a801906c6294436b80b30b09006600a80190b8e020c4fd807f0b7a166c0f7895d111206744c7418f82620d7c033865f056a0c0c00c8017071219840f08671091e01fc4ae818f043224720f0c3890cc2019c32f822d14a20eb42c3858309b212540f085fb15a618a4583866683c3005400c818d03e2199a098c13106be19544b4832d0ce20e2433083ed05f22bcc0398b310cce03b430983e1050e18fa098c5a912d2171c19683890b6a0fb417c8af300e62cc42de80ed0b360f8414385a481f701c407d85ad0862006c00b85bd06860f8429240fb80e204c43338015002e0f84233857b098203ea0cac26d126504c600a801701f6130c2be8bac80e32ce40fc86970cda0d6c1ae835300ce006c00c8017051e181c03885870b0a14fc287821106821a1421c863715a604dc2238b9111c901c6033807103c21972038c0670cfa1104336835b06ba0d4c2c7801b06060ad416183f5032a01c4291851f0a7e151c29382110d4a0d3434283ad06ca0e3c2f4813105d90656336843508721a1431b8ad3017a0652147c66d0cfa019c2208017031207c4147865d05860ad41ca84d70a560d341c181fb017a23c21cac1f1002a00640c6428f83e2005400c839503c107e603381f9051e19b21cac58709b20632147c9690d3a100400d81e10b0e160c29f84d90a8e148434b82110d0a0a3c1d68a570c0e0fbc54d8b090c3d0a3e4b4869d0876116c1bc801500322f3431b8ad30c0e07c40c64211886a2c720f0c96903c21a720fcc0670cba0a3c0fc867d04221a141d78696842319b41088a510106113a108c2b50882161c2c285830a8e139c2958a01056604f430f82110c6e2b4c3038a8f0c960e0c1a880c301da17a21c1c36306ca1a7404184870bd1084600c80170472080c21c8210851f0eb40fcc1f90d2d08b63528a5314a107e632e806703f217a4116869d091e050c24384530c96187c11b820704fe15fa116c0670cba09dc11641f984ea07e430f85c90d3a08b61cd82b50cf907e613a81ef09c5037e1b380c314c2037a0cac0190036005c471838b1231063e00c801b13c20e2c4ae40b38a5602cc116835081bf0d9c50940718036005c1a9834080cf019c59c868e80cf019c30083e90b7200541c184630af6130400b819501f5019e033833107121a04391840d0c61019e1c183890d02019c30c80710c622b4c1d683950af21484213868c80e3006400b843316a608144ea40678032005c147833100ce18c42198205031e0fe2033c28f06620e24340807115822e2c06f813707de05e43468413035201d4038865b07fa019c20a86930cca09c4218867706c607e2209c13715a6163400a801902da06840fb886d10d20a1443583450ced037e09b8ad302f2163400c8017164205b40fb894d11be256414280df12b624941a4867687130f9454c8a8707110a3e206863104b60a3c2f181150b71103600c843307f215dc2738af487f310cc1cac8b70d190e461fa8af105d901c6038868c832b065433243898032006c2178388832b0d7c2dc407187220cc41f080710c022c5430c8665086229dc45b4071802a00640ba819509aa1364504857900e10e461c88579070622da1c8c38309b214fc1f0801b00320e2434083ed177e18640c886011462104c349828906a9064600a801903210e0e218866480af052402b82c2801300243ec43818012241a17ec00916510bb60048a0a85bf002450a42bf8012296a15bc00905d90a160048574849f002451540118012004202cc00900b1083e0a4894b02ca115a0fec377086e080c2b141f988f622da0f4c00905d629e20dbc4310add01c61f480708007054c0014001813200020d9c09911ad046e00c811a835b10c4142417f87be05fa0d2c27710c902de06780b6832f024c5e2418b88b22b5a0bfc3f913fd031615287b4816f02c405b40058216033c058834b000a12fa044c1050202228203fc2bf05be0b841b74073865a27f418f8b85161501c60ba824f08c5000e0c58071000604a2002c4b50a1601fc00282b6809702c40cb4049820e0462023c1b7036a25b2022c8af114a06cc45f4023921603cc4414021854a269200fc3f502fe01cc0d4401d821e031a009c0d30189002e004805914f605b42284009801206940d680210046) (ReplayFast.packedGroup 6 0x382075c07f01d60d7c041826d93d227c41a58311129e043446940eb81d60f8433a82ed07561ea41368b050aba204419c87c487431a243fe4205840a10f42b0864f0fa21fd4203836308ea161c29082ed00fe003c1d587a30c9e02fc19c83a0875710440a083aa87431fac1ef84e90a320c941d6836f07420e9205fc7dd04c61ef405f8a808ac3104c206c807156e29420dfc2710a4228f40bb81ef09d22c7c18381be840b081420684678f9e119c3ed440d84ee10f45238583092a10344eb84310ab619042b6440d960e1edc2188560840b0814138843d0bde0384217840d0cd6203c2b6c2ed02662212279c3e107f6291c5a38583084a254a1c3c1370c790816131843d070e09a4102836309e50e1e138843d136a0d8c102c56d134208141c3828f0f8115b621884330f81158e1f08a47050e160c24a8b2a8ac32c1c234835f0f6d156e218842f0fad15362ad85188a7b08e44dc44f184d613c2293c25d140914964e5893f068e273a281c5591402140a280c35104520a9a278c20707c210cc553424b8d9e160c50083fb087e2d1c212824a89c711642188ac71759138611c820304e62ee226dc445040e1592240c277051d11ae1f0846a88e3097c238447f86ee10d4506446785662942228c24f16e110de22b88908777230407f894286730eec17e41c1867207021e9c2fd07da0adc17f4339920a0ce419d890280c301842b6877880c30a0c21b405f80c2017c1e9443785161d3220ec14103b9104e21e8271081b0fec1ffcab714890fce5008ac483c30f841fd81e084a3280424a825087ab090c1ea410595ca2992062c0c509c625d2080c105020203fc45f41059282041444f43d984e209ec39843d5848201621e0c00f01e10e865d88bb2857703b413141c3838607341ed42a985520b2415d438d8a220aea024c095009105860b08a588103025c04040dd81aa03721aec3ff15110bde25d855484f30cc41d787ea84df09e44a4414d84de0532010c0210a7a261a02bc3a300ad029607a80a4859f28bc08f8b70800b0b3c00241d785b20ee20e8c1d703a20bda1adca4714960fca1abc3d716a9088606a80b883eb07dc0fa8058842701c426b41b99706135a0b1c3fb087e038e58c841e80cb02a4539406386b6278a005cb910016123c07184848017058c031822105d6123c1ae89fb0015018e0b1848f0372286c1b9856b05e60d7424083d5155e130c03189fb090a0194038854116b6084c226851684270dcc1d08451078205a423f82df03de0e6a0d1c4130c921792032c48f090e058c03287bf15ca002a08dc3c1139901960b18221015a2ce4032848f089a058c2428a1b0a2e068c10f883880cb058c11082f3091e12041ea838d155e15ac1758b3906ba02b42438aa500ca0f6426184850526286c228823712960d5c1048b7f04820bb4109840d02360f041d0440d8b3e16dc58285c487430e8449043c181ea242a08dc1890346046c1d080f50b3e08c42dd43a193e62664469894f13e227a42a6809f0009046e47b891b11ca248c4738561013e0b5408d435788a2158c54e8169144108862478372837302b41b941ab8f761dd2035c3a100d5059e129851682c7123c2b589fb09020f640b384c9035606e45cf8221011e149c1ab8bb103f6058c09980ef002210dc1cdc4b50b2906e60b3848f090206ac1ec89fb090a2abc149852703720d5e36c8137176106e626b8524835706e424781ab090212140b3841d0a0106e624781ab090a0a4c4fc82648357123c240848502ce149c17383d907aa2abc4fd825b0356285c14b81b916fe00f4176434186120e6a0d5c1a9042a04d409b83c108a1059e0d5848f0902149c1ec83d513f607ec2b786d902ce07fc2ba8a848357123c1a08b9f091e06ac0888484868306ac247856b13f61214149808e8357123c24083d907aa15bc0d583410992119c26b8357173e123c24083d5155e15ac261840d0a2e07c422688eb125225ec4c088a712fe2a8c270800486af123c242826909b5058e278835702c5119e04f84668aeb0e2c551456f891e12142b4c2530ac727e413143579176225c1ab44db8526136a2b0c0d501a223722a6c2d5059e27821adc311119106e61ae835b037114f615089768a630fd40d5452787aa0c02292cb3d0819002e0558a430082002a0dcc00b008207fa023c99911ee0cfc4c44045808e01140dc89848a4701a4078451f92fa03dc43844f18a3e23aa22fc45f09e2228a28fc0f310e1038e08780e28a17142c07b80f510bd136e1338a6908fe038c26d81ef12fe040c494400180022e02287c5d51159142e43c80f311e914061298264837306e44af4025804e0092278c10311a9138e15189a282db05b405344e1876a0ec438944db8d662f1c3534047808e011226bc87f01ea03dc43044d58526044a261c2e1058512fe1fd856088c724c44ce822f12c9029625f8462811b0f845a48b06804b00ac0124063814a018c046808a82c707bc0b144bf854a0a8c47c44b5897e12d4083892c8367040c0d944c1899e04aa0f1c1830522078a237c46f097f12d444940a7805a029a096c12d043d12d607f81031161122e14a811288f700b4052805888df041407f892a88cf026404a885c88c723a415088ec804b009444d408d824e023222fc10701fe254222bc10701fe236a06ec0d101ba236221bc1f103de)))) (q (q (ReplayFast.packedGroup 6 0x74023404b81aa0dc41758021009609b40b380c9125e10ac05b834b096e263c2638033023202441ea4053964a23da025c2090042014c02380c9125d011e4c38021017623dc13681670162011c117804f00aa258c12780e9132e012c541898f13121b74579404791ee0354136899902ce12f425d84b7098a2c0446580471326266c0d982f310f9014e104899b003b008400e892f017623dc0b3804f00aa014c2aa83470696265c4c780e9089a1142029c021003a24bc47b80d504da266425e84bb096e131458080490366011c459887d03a22d5a010c053004208242b4851680a7008428b80531572094c5148b4a80a7008428b825312ee036c13681670222043c459892f1336025402484c5098e12dc05b88f700b62abc243810f125e08a44b1805302be052202dc4b1133608a414c8963036207540cb808100fa21f44c9805b015a289a136c99904da03dc4c1887d042e0e242a08020871309b44c182170042094c007416782ce24bc081899a82cf03f44cd8107021222cc4c380c700d2059c078435d84a622e2147c27d051d0cfe202813d073902e6058833f01710d5e20a829109050d362478b9e86731b4c59d86cd0da20f12199c30708150cbe190831f081e1fba193c3671285081613586f883e71c8c3e3418b83e6062c1024313851a0c4a184c0a9140d0a0614080e085fb146c29a428b85161b3a17dc8cd020e040c44e42c38862275a160c3fb080e1bf215ec0830e150ace041876484470cb4111417b881205ea0c0c41103010a96220852c84ff0fa41fc427986ca0e22139c38d0925092e01f80bc844b092c4c240c1844a118c49a822912cd014e0a48053018109b647b80f5133108962318227044a249a125c0f710e508ae152897884470bec5d9835717750316058818e80c7088c03140a5814a0312111c309061a230a10cc30d061222aa0efcaff1472077a107c15b093d08164e483491279013e027821883f311044e341a1923e03cc445418b868a0d2c49c417b84f6289451d8a7c827f09cc2028ac281af03b400740d3813a1472007cb39001d02fe13881f880f3107c0368ba8801f003c4b4800f0b9602fc09f87f90f461fd409f800f017e05ec198827b0c9e07bc06b87eb07da0cb417682f903162bcc4fe867900f2034c5aa417b865a193c207832f13fa0af40bd413f827e25a4007413f801e172c09f4181830210720c5cb0b05f62bcc4fe417b8722286c5bc413f801e02fc09f8ab114fe20143d88a9f07fd04fe196840f064202144d382ed024e0a141b74127877e04fc5ac40bf801e25a405f8127104a0ce43fb4127817e116400781270fbe10c41af8ae1010615dc2be849d0b961fa422287a5053209cc0f7885b136e261c153856504ca06842a88223118a2512093c0bf001e0f840938333101905d61ea8452824f05d42e5812682eb0f840bb827f1526038427b81bd03de2054207835c824f0c443d440bf801e049c05f87e504ee061c3ed82b30ae502fe2e580bf04e210f410380e11635049e00783fb024e05d43ea843f090105d621e85cb04ee291c2c385830a42125445b84310866156c3db879b084e0b041d68ad30efd049e2e5843f04e2158a05fc7ab08ee202a007c00f017e049c03f87f4824f123c0938aaf02ea208c40f81bd0f5905d62478aaf024e01fc403882b079e1eca05fc00f017e05d403f87e482eb123c09380190f56202c5498431141d02fe00780bf091e049c5578331088201fc3e781870f420ad409e8a8b0a9214bc1a68353058a083c4b7416394660b0a05fc0bf001d034e09d817a817f123c2428269155e121c03f80bf01c21e9c1e78812817f0c443fd407f891e00660058370801f01fc00c800f10420de441388250fd22034221820702c5003e00c800f10460d0c3f3400f803201fc22d80bf0fca190c19883e106f210ec3ea843106be11a423085790aee151c176800f0aca08ac0c5849b14aa1ee41d682fd0fc102fe05f8401087605d4069880a82eb10ec10240d384e20a3a05fc0eb1039006600c80bf00fe2064404882f056a020c0ba82c501a505d640c80830741034e07a83711722247205fc07f003202fc416844106f21fdc40b820709c502fe05f87d301a61f7a0b1c45908620d7c563846a817f02fc25f816301a60ad422083e108b22e6427887c5049620441f984ff0a52150c3528a8b075a2b4c3c381f10a0205d428181f1151e107c27b83051779092e21787f11482150a0f9c9c1137e0d1c49b4163902a034e1af808304d902fe18887fc8033006405f840d0fe902fe00c807f08261f4419883630c9e08b41d6827905da003c17e80be8033092c233807f04960cc4200801907560d8c15a822d0dae0ecc1d88a510b0a14ac014836307c210f45a18431069a0d4406984a7064e07cc0b143ab84ee17dc3e5424b80fe092c21e827107560d8c56e43ab8ff6200c200828e849710f4102c27109e501fe03f8205104e1fa433f8825101a0d7c235857114122a4c3d78411151e0e443c74205840a20043f38407040e10fc57c84f50f5a2eac3c64205840a1f941f5880a840b03ac3ea806f175903ae1f08271049501fe10280eb0ff2117440c807f155220a45628445040e11fa1d0c80904db01fc13640eb81d6194c3ef835f01060e84176807f07550e8614c87a504e62772075c3a101d60ce640b831184d6) (q (ReplayFast.packedGroup 6 0xae40a580a3060611ec4208aa501d2072c0e480c080932dcc5c640458002012441d400786fa0dec003403586a60dba00dc37b06ee006c01a884f05a60ab2021c84502ba20f201dc001006e20ea01ac37706f6006c01a885505aa0ab201bc10310a500d622388568037000441d850709f612c425c801b058e0b4c16882d50592213c4268855109600d44208037106e00ec05480ad106a20cc07f819716ca06c40da830300ae20fa01dc0011076039c0208165008900de000883b03a202dc11c844d108900d600d82d510aa0b4442682d3109e13ec25c80011076034401880e7017220da00dc50d09a2006c04880348037006c27d8097109e000441d802701a200ec01b80a3108100de000883b004e034427d801b0076052c04b884f01aa20dc07384ab0086213401b8835014e0bbc42a815102ae20fc41e81c915fd00de04b884f01aa20dc0738505095e141c288801b021a212c01b80ab106601745b480f710a104361bd837906160ae206ac4fb0972000441d80d10173074405c8850814705640ad8845089a215204bc4fb0972000441d8097106e02c419e81d10441025e1bc80011076141c28880971096006c27d850d0a6e134401380d1017a01340728845026a215401a803b02aa053c0ac883d107e210408e83a30a9e089c423409786920aa201ac37d06ee00d404f8099108220cc50d819d031204a441e4049868e214a01bc4fb0a1a000441d802701a20de41bb82e10702052c01d8097014620d4420816d006e2152022c83f04522112000c0450196214c086883500022124264884f05a6034406a84ab098e0744024414786f60de41668272802b00540f1411f85c60bc40a3811f07b5000600084c9109d00060d388c5106e0744068885106760bcc4198099000203f406541e385e620ca0eac2db05fa04d20e8c0f510a1069e264836e8007133c256837705e6000c419415d86fa0ddc105812a826b0de41bb815d05b60ee206ac37b06ee0cf415740d181a220ec06a8045918a20da016c04502f20fd429881a700ea04d4016419181860d9415a82a482eb27ec19c416f82ea07445378191087a0fec13b8bcb06aa11e42c38585084a057411f84d90a4213b411a839502de245a0e8c19114de0fec2d985b1146a245c23c815d047e05ba0bac1d1032205d20e8cb9b0b06280454781c796721bda0c8c27d032213f42c486ce832309f459c81910e1e10fc1618702832309f453783ad03e2064422a82a683470fb45df419187f60d4c06f417581da016a0b7c0a10fd903e619d80f9160105ae386816f0de21c3c174816a82df05bc246871082df1c341a186f082d715c42368702801303bc004412382461602071c1c7074d012e0f8804a801f003c0b587a50e621e7407187a3173a160c24a816b0f4a1e84595833881c71cc40b587a50f3a0d9c14e80e30922277a0b5c00f01f70a5c5a640e384de0f62035c0a900d5016e358805b0d6603ec2b8858901c62e6c35a405b92021a8c02d86a701c61ad459786b080b7016c18d86a280b70fc435880e30d6a2af402d86a881f71aac23686b081c71ac43558473010612343598aaf0d5e2e7c52e83390a7a07bc07d86a7003a1ab439181fa801b00340ba4063801a0f4a02cc00d02d5011600681f4808700340f44041801a05ba004c00d001100fe00682ec807b003416f4033801a0afa018c00d056d00be006828480230034008402d80b200360168033001a0c7c0e8802f03aa175a017c00d006600b40d18491005e06440e8802d0066003418f80d70bad00be0e8800d006600b40ea85ed007a018a006cb3903aa074400681e70ba500360ea81d10bda00f40f1800d006200b402281e5005d00f60e8819106be1762017c1d1007e010401e804303aa2d7c2ed843d005e17b41f0832501c60cb41b441e783a200fc020803d008607540f18b5f0bb610f401785ed07c200341928033006200b40ec832303ca0da407141e3891e0034242402f83a207542f3400d801a075407882530322092c08d836b005d075606b8190805f0744019802f0316176a0e8c1150321038e1fd80e2836725ac114899e830b06144c64191832206cc50285c4832307540f185a703a209a40d985c5007e00f4020804303fe166413085a1047208c40c881e68463074425282950b7608c419c41ff83aa078c2d381d1151e13dc27c8a3d0b16079c25282950b7604fc19c41e78b9a2e6c2e041e383a206cc2e2803f007a0104021829304be09742e685990b422cbc2e041d583a2003450e41d183a200345d380f083a30744076859483a300fc01e802d005e010402181d10b42091411c889483a306cc29385c4836717040d985cd1736160c24a846d0b5d06ce2e084a50b7606cc19c81ef03a206f42d341d1807a01040d981ff005a00bc0e8829307350746016802f08de13542ca41b3806200b420a81e3001a03c4016802f091506561f482870671018e03184ea830b22c4185899082ff079c363416783de0ce2007c00f0671057e0ca82a7084a16fc27f410f83de043c18b84ee82930fd4578410f888607bc54d833f09320f2c2a640fb955614ec0bf4081830a048203ec40908f901e62618b0d089d016e1fd83e303e2092407d855700f1014e13a826b0e99012e0fd801c808f0b2c0d74021865e2d8a00ec02100a60dc41b9899b00960074264892e803b) (ReplayFast.packedGroup 6 0x161403b84ed008a04ec07a831d0466243c02b8912800b2ce402d836f042e03741338253046e019401c83f5066a0b3c1d48025155204140ef82b111c2001413b811701ea243c48988ed122a24341a2820e800b01044c288bf1222274c4ed894113b2027c002404184f61ce405a828880730dbc1968419029100562478015017600e402080d7042501062258449057a01545c381c10dde0d0c3834039891e005422580bb01920dbc01c804101e201c40d2806910c6100c02d404181ae044c0b58b6d031500e614d811101020a6406b803f0302021c0b582c503150056077803901da031c00a80550896152c0778449002204745b88081008203b4247829e80830a441b780411742135c0c5805e80830dbc0208b1705e623ec0c581c10eb502060278169020a08040cf81c2802b013c00a809102c2020200ac0bb01da013c063801503062d7426b805b144602040e988fa802b03b40638a730122095c5ae8041002902460778038810303bc040801080e706845e185f080db0d74080404996720122015c40f0749009e015802706a1016602c82a1045501ae37783310872138202fc70d00e61c42009c4350025008e21d80228053017c21f827b07f629140bd858700521364059806b04f607c41f183fb148a0d6c2b38587076e0ed406d84d90a422f24069891680d705c413d837707c60fec22d806b09d215642ab84970b121374536830f0fe501ae0b8827b06ee0f8c1fd845b00d6161c5368305061a125c26f846480d705c451e83e7060e1fca02fc3fb02de017c51a8a75122e0b640f883e3165e2e6c23c8587047e08f426c8547072a064c0c68173022e04ac26984cf0a72054425081d700560e7a02fc06d00be05bc0f881890a3e06640dc405f9672017c0b7811500d61db202fc09103e20f8c1fd845b14de11e45cd843f04ee08fc2c385850b062d1c26c852109da12542118425072a2e8c48b8b23046a027402f80f7025e2c3a048cb3903120994048809301da1db2049cb39031209941338209012205bc0b980ed0bc217740f883fb14de11e45cd823d047e161c2c184d90a42125448b8b2305b2045c07b84a109820632048c11502dd01ce0b786c080d7035c0b7405d830a08642874021865a148c039802106d901664ce82a312e5005626b801500b5015e1a3873e802b07ec00a84b480971b1c58a86fc80930994000404784ee0812022c1d9170a076a021c457111e040c21b404182fa14c201cc2590021008e1d7835a802f00e401186eb002e1ba43738b9b02de160c35c8a0108e2157c36f801b95260ce200bc0230dd61b9421e8041002e006c3714041807200ee196822300e60b745ba8b1716f100e601c86e900461bac373816f0d7211c41a186de8073008c37586e70dc21b941b1843d07c2101c371803788622d0a01ac2ab05f100c6131800080471b8c37980190dcd005e0768016803710c44eb86e6802f0a0c36f40158672059c0bf401388ba136a003c1ef02bd000600080150a4a001c00b80011396005449f8031121602c40c7801501fa004c3b740178002272c01882d705a627144de82f30045001e00089cb0062001c00b890b0676273200bc0011396005449f8031121602c406c842d05ae0b4c16d82cd01fa27144de89d113860bc4171811f12d608bc4db806b0edd001e00080150a49000600a893f0062242c05880cf10b200040038035002e00dc2448119098a131c25d84b70aaa02dc21c8203047612a44cf84e5089a08340ab89d0802f00c408d8035000e005449f8031121602c40678017004e04640d784c5003612ec4e28555139e27341a58887138626f41968b8c80370b2c16c89c30036274201bc0310235004e0188012806b005449f8103139d00c65c883708037005449f844d145a06ca00ac4c906e1001e05080071389004e58b8022800f0cb404f8099012a260c44188bd154a0bd40e240038312012a000c03b000220ec00188370162001c4278045002612f4000883b000620dc25b8007109e006c424803505e620cc07c8850800f000c41b81d1006e20cc04c803b000e212c000883b01a2046442984c506960bda003c0371066214c5b180011076000c41b80b1002a00d40138303063220d4049805d0216001a001cb91109e00dc4198851000620f42a58003107a006c424884500622c0c42a4031808a03440ea40038036212401a82e50006054c0aa8841108a02bc02c4003808a0344001885505b607544228535002a006c424803505ca000441d802701a2154c04d809100b22102001c003108a011400a803500362124000883b004e034404c8147109608a408f883e8007006c424803505ca0344072804100620244420803b01ee046400184c6806f006c42482f30069005600d8849002a00d601a884f006e005c5c88836806f21340508035109e006c4248001107603441bd8037106600ec4298057106e03cc08c84c5098e132c28884cf0a260d0401c4037800220ec01b884d003621240248851006a213c5c8883701ea028406888cb098e132c2678513008e00e64258b8d06061334194803910aa2c0c22680428093015c41b885101ea000441d883501fe213400d884901a2232c2628511012e012442540978596043202bc0351722213a023c84d01a2232c26285110142006c4248035109e0b9c000883b004e0dec1bc82cb008e))) (q (q (ReplayFast.packedGroup 6 0x4400781b101f5003e00580070b921e9a005c011000e1d84003880b00220a6c03080c30196001c1938816800f003c0058247030e011c01f80070e1a2eb40208570800f0054007800701fa011c01f8431173a16142c1852b092a2ab45d680171756012c13c8718802b003c003800b048e061c00a8047007e10c43d58339087a0d7c13e80208017001c07e800f00c2002c01f835f001e011c21f80070862007c0c3802195b20f0c147401f801e011c1f5803e802b00540bb8247000e003c023828d007e06dc0054015801e011c0038187003e1f945718583092a1c3401f835f086212cc3c58015159607ca00fc01f000e03f401d401f801e011c003828d00fa160c24a8187003e01ec0078047000e0a3403e8583092a00fc21e8431003e1f3421e828d00fa161429580270b0e145451e8409007e16f41a78b4307960f24564802f0625007e01f8bad0df9005e00b803e801f123c00380fd007e003c386835f003e091c1ab856b030e1eac3ff807b011e233a00fc00f091e2abc40e803f0e1a0d7c5a68269000e03f421887e50fc609343c584df13f61eac0bb81ad07ba0f9440d8021011e058c1e087ff028a03c4038807b1592229418088c303ca0e6400f838b11a1003e2e480310016123c003803f0502003c2b58aaf0f9e00941984031891e001c07e83570ad600c455780a2808f1c7c018c115000f001c02d8031008e123c3b3803f062215ac001843100a6170c3b840538e9a0d5c39a848f0ad61d9c01f8459072e049415a84e10a861d0424a84b300f2061c00b825b1381011e02d803f00621de45d685710082061c1238052808316242a24007807e035c0768006806300fc1af803100b500fe01f805701ae01da01fc11500ed00f600c806c806f00040028058806b1a940014019891e0062015caeb00b5000e04b80030e8e00ac3ac85ef08621d4a015c34d00071d4c04b8755086222dc2bb857109ce16245cd875901060d5c000800300b600ac575825b0e75006600c80568057005c01580d70d9500c6076800a802f005c01681150d7d005e00b8bad086222dc3634017805a09d401880830002026c00b86cb06be04c2018c5710b1200b45ce878b0ae21624145802c805f07ac0f6831505960caa016c05b00561cb413b87290bee1c92015c013002f005c00dc0fb091e2d341298000802f123c1ab8048802703b4008c0d7001500361bb8012801705ac0038077002e019c5cd85831402004400d80070022002c00b803100ee019c0248b9b0b0e1614295854704e200ac0178041162a02043f88087077a114c1218179001a07dc03a802d042a19ca017cad3070e0eb4043822d162a0202015c207087a01dc1fd83530122037c1e6805b086a172c0208081070e0d8c0fc8086802f001c005801102d625a404089fb155e0ce41e780868017001c247806700ee05bc04980110016024401583ad15a6005c05f816a8057001c247806700ee05bc049801104e22e6c2c18a01001600bc0158338805f2d4c00b838715a6021c223810e8057001c247806700ee05bc04983f502f22eac55d816b010e08b4040400b800e123c033807702de024c1fa8b9b0b0e148429f83fb002201041bb83df012210d40158081037e0ce4005841b070a0c9401a400b875e002a015c041012210d41ef83d705562e3c1088385010e0eb4015400b9756021a003c02f006e001c017803d0021001e5a68269002200fc0058453046e001c0ba403f82d600443448706806f123c15e402f802200bc0dd8016805f00dc0178011007e10a438a838715a61c641d6822d02d500fe0758010806f0044017803f008e081c2f7843f085210c457c833902f200dc382404784e21bf41aa84310df500fe008803f12d200f601e816a807f1bf403f8700806f0fbc55d402f805e123c024402f808e012401b802f00220af413f81950b960b0201bc02f0092026c36586c71736251c2c18017007e001424a821b153204cc0a1402f80b600bc365816b173a160c24a86c708da1afa017c01100b60534128858300920af45ce816a802300bc37c848f038e004437686f507fa002c2278375066e0cd41d68325001a023400b402f8dea0044376816b038e0d8c21e840707c200dc377401180220cb41b74011865a071c22c832f172201a4078801106e629ac0428005067200bc096812700d6005a029c0570ec21d9c02983c68147016c37e87190e1a009419c403d80ce1a243854025827a10140c84015956a11a440d4005800a0904121803d08960dba002c015004a0012018cb390061028659c88fc813f2ce42f5409d967217a204dcb3904c9026659c8768812f2ce43ab409596721cda049cb390d91024659c8708810f2ce438d408196721bfa03bcb390e3901ce59c876280db2ce43bd406796721c82032cb390e9d017e59c877280af2ce43bb405596721d0a027cb390e55010e59c876c80832ce438b402596720aea002cb39002a099c027800514e62c545034005802a010412a8033004a031c10b844b000a112417d845f00da010c19d80cd05b60d64299850901ea0d82020cb3904c6005201ccb3904c5001659c8015000a098a012c06716ce0482002c0c7167200542258449046e085c129825501de099c02d8033091e0acc002802500e609dc48889db1282276416d83470189009602d8a4907ee10fc13b8bcb10c6) (ReplayFast.packedGroup 5 0x3400181a506aa10c43a44001800200240074001800e0004002805b031207c4005821d017a01344fa8a1b0a3d002e0038001000a004410f81f10312016c077825304aa002c0ce80a48017142c0fd89f50016018c58581388023001c0f881890002004402d80bd009a27d41298a1b04ee0892000c05b0002096c00781f1003a27d45c180bd0355003602d826b000600542f7800d0eca03843b5400d801a003c3c1801a802b000c21884330e7a000c006800f003200542128421048e06945c483d109320a1c0018431085e1d7439983ef15a60e1c3ad817915760eb401a875e8033000c2188433085e0034007875d0e7a001c1c3875f037a1e0c3994015800610c43b2400d8006001c0f080110312091c0244003800e000c021803d04ee10fc22d8a470b0600340fe8054801b00f421f8277148e161c290853f0006010c1ef800d00e60054010805f00320eb453a801e80430f7c59f83af003f003c09183828033006400f800c8033000c0068019007a0a7c04a8ab30052013a00fc411074e05040194015801a006401e843f04ee291c2c385210006010c1ef83fb03ca00541ad805f075a007c55981fb159a00ca00fc29f039a038a001c007003e013c01e843f04ee07c41f1835b075a00840018a1915f9000e01e843f04ee001c5238587003e013c1fd8521122e0c940f883e306b60eb4011802507da2bf4001819d05fd000e001832503e2017404582fe804b00f421f8277000e291c2c38a3d003e013c010805f027e02540d1800c804700f421f8277000e291c2c38a3d003e013c010805f027e025429081f107c60d6c1d68023082e00340c183fb122e0c940128afb072626b41904025882e07741f681ce80472e2c3504021800e006400f804f007a0fec21f8277148e161c290891703e20f8c1ad83ad147a116c010838f16b20a7c04a81fb00061194421833280430e5c01e843f04ee001c523858509da007c1bf813b149a013c01e83fb087e09dc52385870a42245c0f883e306b6027c04e816f08f208f408b84a2803f0034391805500b6007c2738aeb00e5007e01e82770b0a1b3c003400d803200f413b843f00ca0a6c0038a470b0e160c2a38a011626003c00f81e5014205e4010800d00860fbc01c8ad3070e04dc1d6805f0352126c09d8044801b001c032803d087e09dc523800d0b09008600c801f03ca0a6c01b401f800e019401e843f04ee291c2c18a011626003c2c283fb040e2e24588835b00aa0eb45698043001b02640068072802f01fc003401587be008a008c48f0565002612d8008801f00b4027400b815e066a003c00b000e26ea005c00b01da001c3b0400b8016)) (q (ReplayFast.packedGroup 2 0x2de2000c00700fe004c0008009000603f455c88fa8013004c0654005802600ea001c0030212040c0838898800702241dd4001800e000c0008017000a1d14583857709ce00ac3b2400580060004002806f116d0016001843308621cf2000c00d000200143a8848f001a00040028b9f0ea1001623980070002) (ReplayFast.packedGroup 0 0x80050026022c503830900a2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15680 : (runProg 6 (evenMask 217) (s15680,get4 s15680 0) p15680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h102 h109 h111 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u102 Z2376 102) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R (R (R (R u109 (R Z2342 u101 101) 109) u110 110) u111 111) u125 125)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u73 := (R u105 (R u77 (R u65 Z431 65) 77) 105)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u109 (R u105 Z2115 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2121 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2126 105) 109) 121)
  have good : Claims4 f s15680 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5723 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1234 u96 96) u120 120),(R u53 Z2817 53),Z4169⟩,⟨⟨Z306,(R (R Z6845 u30 30) u111 111),Z306,Z306⟩,(R u27 Z1565 27),(R (R (R Z3258 u111 111) u123 123) u125 125),Z4673⟩,⟨⟨(R u16 Z711 16),Z7126,(R u16 Z711 16),(R u16 Z711 16)⟩,(R (R u102 (R Z1975 u101 101) 102) u110 110),Z3617,(R Z4858 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z7650 u30 30),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2576,Z3881,Z5109⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5810 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1339 u89 89) u122 122),(R u57 Z2914 57),Z4246⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z6914 u111 111),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,(R u32 (R u16 Z1612 16) 32),Z3351,Z4732⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7169 u64 64) u110 110),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z2027 u101 101) u111 111),Z3710,(R Z4903 u78 78)⟩,⟨⟨Z1116,Z7700,Z1116,Z1116⟩,Z2645,(R Z3986 u78 78),(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z6453 u30 30),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u124 Z1435 124),(R u57 Z3013 57),(R Z4384 u106 106)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z7006 u111 111),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R (R Z1815 u97 97) u107 107),Z3456,(R (R Z4759 u78 78) u107 107)⟩,⟨⟨Z956,(R Z7261 u110 110),Z956,Z956⟩,(R Z2160 u41 41),Z3784,(R Z4948 u120 120)⟩,⟨⟨Z1154,(R (R Z7751 u30 30) u111 111),Z1154,Z1154⟩,(R Z2715 u120 120),(R (R Z4036 u78 78) u120 120),(R Z5363 u106 106)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z6738 u30 30),(R u1 Z182 1),(R u1 Z182 1)⟩,Z1544,(R Z3179 u64 64),(R Z4565 u106 106)⟩,⟨⟨(R u68 Z580 68),Z7087,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1853 68),Z3539,(R Z4788 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z7576,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R (R Z2370 u38 38) u45 45) u48 48),Z3833,(R (R Z5017 u106 106) u120 120)⟩,⟨⟨Z1180,(R Z7802 u64 64),Z1180,Z1180⟩,(R u53 Z2755 53),Z4099,(R Z5553 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5752,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1288,(R u53 Z2821 53),Z4182⟩,⟨⟨Z328,(R Z6868 u64 64),Z328,Z328⟩,(R u27 Z1571 27),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4690⟩,⟨⟨(R u16 Z715 16),(R (R Z7134 u30 30) u111 111),(R u16 Z715 16),(R u16 Z715 16)⟩,Z1982,Z3633,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨Z1076,(R Z7666 u64 64),Z1076,Z1076⟩,Z2585,Z3885,(R Z5159 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u27 Z1349 27),(R u57 Z2922 57),(R Z4273 u106 106)⟩,⟨⟨(R u68 Z367 68),Z6973,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u1 Z1663 1),Z3357,(R Z4737 u78 78)⟩,⟨⟨Z887,(R Z7228 u30 30),Z887,Z887⟩,(R (R Z2052 u38 38) u48 48),Z3718,(R Z4917 u120 120)⟩,⟨⟨Z1125,(R Z7708 u110 110),Z1125,Z1125⟩,(R (R Z2663 u113 113) u123 123),(R Z4005 u78 78),(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z6537 u30 30),(R u68 Z166 68),(R u68 Z166 68)⟩,(R Z1469 u30 30),(R u124 Z3096 124),(R Z4408 u120 120)⟩,⟨⟨(R (R (R Z543 u73 73) u91 91) u107 107),(R Z7023 u110 110),(R (R (R Z543 u73 73) u91 91) u107 107),(R (R (R Z543 u73 73) u91 91) u107 107)⟩,(R u4 Z1822 4),Z3471,(R Z4766 u78 78)⟩,⟨⟨(R Z968 u91 91),(R Z7279 u110 110),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2198,Z3791,(R Z4969 u106 106)⟩,⟨⟨Z1161,(R (R Z7760 u30 30) u111 111),Z1161,Z1161⟩,(R u53 Z2724 53),(R Z4046 u78 78),Z5417⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z6799,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,Z1553,(R Z3183 u30 30),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R u68 Z592 68),Z7107,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1860 68),Z3570,(R Z4797 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7593 u30 30) u110 110),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2421,Z3854,(R Z5027 u107 107)⟩,⟨⟨Z1186,(R (R Z7829 u64 64) u110 110),Z1186,Z1186⟩,(R u53 Z2762 53),Z4113,(R Z5558 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R Z5778 u106 106),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,Z1312,(R u117 Z2845 117),Z4210⟩,⟨⟨Z334,(R Z6898 u111 111),Z334,Z334⟩,Z1594,(R u124 (R u112 Z3302 112) 124),Z4702⟩,⟨⟨(R u77 Z745 77),(R Z7141 u110 110),(R u77 Z745 77),(R u77 Z745 77)⟩,Z1995,Z3642,(R (R Z4875 u78 78) u107 107)⟩,⟨⟨Z1099,(R Z7675 u111 111),Z1099,Z1099⟩,(R Z2609 u113 113),Z3967,Z5178⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5871 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u27 Z1363 27),(R u57 Z2952 57),Z4293⟩,⟨⟨(R u1 Z389 1),(R Z6979 u111 111),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1762 u97 97) u106 106),Z3382,(R (R Z4747 u78 78) u120 120)⟩,⟨⟨Z897,(R Z7238 u30 30),Z897,Z897⟩,(R u112 Z2061 112),Z3725,Z4923⟩,⟨⟨Z1129,(R Z7728 u110 110),Z1129,Z1129⟩,Z2672,(R (R Z4013 u78 78) u107 107),Z5305⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6553 u30 30) u110 110),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1473 u13 13),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4418⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z7032 u110 110),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u4 Z1831 4),Z3495,(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u4 Z980 4),(R Z7290 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2215 u41 41),Z3803,Z4978⟩,⟨⟨Z1169,(R (R Z7768 u30 30) u64 64),Z1169,Z1169⟩,(R u53 Z2732 53),Z4054,Z5540⟩⟩,⟨⟨⟨(R Z251 u38 38),(R Z6819 u30 30),(R Z251 u38 38),(R Z251 u38 38)⟩,(R u32 Z1557 32),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4585 u106 106)⟩,⟨⟨(R (R u77 (R Z646 u73 73) 77) u78 78),Z7111,(R (R u77 (R Z646 u73 73) 77) u78 78),(R (R u77 (R Z646 u73 73) 77) u78 78)⟩,(R u102 Z1962 102),Z3589,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7627 u110 110) u111 111),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),Z3873,(R Z5047 u120 120)⟩,⟨⟨(R u32 Z1197 32),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u117 (R u102 Z2787 102) 117),Z4120,Z5579⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5788 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1328,(R Z2857 u120 120),Z4233⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z6908,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,(R (R Z1601 u91 91) u96 96),Z3335,(R Z4714 u120 120)⟩,⟨⟨(R (R u16 Z780 16) u48 48),Z7145,(R (R u16 Z780 16) u48 48),(R (R u16 Z780 16) u48 48)⟩,Z2010,Z3691,(R (R Z4894 u78 78) u120 120)⟩,⟨⟨Z1104,(R (R Z7684 u64 64) u110 110),Z1104,Z1104⟩,Z2623,(R Z3980 u78 78),Z5192⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z6153 u110 110),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u32 (R u27 Z1395 27) 32),(R u57 Z2956 57),Z4306⟩,⟨⟨Z462,(R (R Z6997 u30 30) u110 110),Z462,Z462⟩,Z1788,Z3420,(R Z4752 u78 78)⟩,⟨⟨Z913,(R Z7252 u30 30),Z913,Z913⟩,Z2147,Z3756,Z4936⟩,⟨⟨Z1146,(R Z7743 u30 30),Z1146,Z1146⟩,(R Z2690 u60 60),(R Z4029 u78 78),(R Z5331 u107 107)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z6567 u30 30) u64 64),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R Z1495 u89 89) u125 125),(R u57 (R u53 Z3110 53) 57),Z4530⟩,⟨⟨(R u4 Z561 4),Z7048,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1837 4),Z3531,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u4 Z987 4),(R Z7524 u30 30),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R Z2268 u48 48) u60 60),Z3827,Z5011⟩,⟨⟨Z1176,(R (R Z7791 u110 110) u111 111),Z1176,Z1176⟩,(R u117 Z2745 117),(R Z4084 u106 106),(R Z5546 u106 106)⟩⟩,⟨⟨⟨Z281,(R Z6825 u110 110),Z281,Z281⟩,(R u32 Z1561 32),(R Z3234 u64 64),(R (R Z4606 u107 107) u120 120)⟩,⟨⟨Z670,Z7119,Z670,Z670⟩,(R (R u102 (R Z1971 u101 101) 102) u110 110),Z3596,(R Z4825 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z7643 u30 30),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u57 (R u53 Z2518 53) 57),Z3877,(R Z5053 u120 120)⟩,⟨(R Z1229 u96 96),(R u53 Z2807 53),Z4134,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5743 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u57 (R u27 Z1239 27) 57),(R u53 Z2818 53),Z4170⟩,⟨⟨Z315,(R (R Z6847 u30 30) u64 64),Z315,Z315⟩,(R u27 Z1566 27),(R (R Z3259 u123 123) u125 125),(R Z4678 u120 120)⟩,⟨⟨(R u16 Z712 16),(R Z7129 u30 30),(R u16 Z712 16),(R u16 Z712 16)⟩,Z1977,Z3619,(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7651 u30 30) u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2579,Z3882,Z5114⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5812 u107 107) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u27 Z1344 27),(R u57 Z2916 57),Z4250⟩,⟨⟨(R u4 Z353 4),Z6915,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 (R u16 Z1614 16) 32),Z3352,(R Z4733 u78 78)⟩,⟨⟨Z864,(R Z7172 u64 64),Z864,Z864⟩,(R (R Z2029 u101 101) u111 111),Z3712,Z4904⟩,⟨⟨Z1119,(R Z7701 u110 110),Z1119,Z1119⟩,Z2649,(R Z3988 u78 78),Z5233⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6457,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u124 Z1436 124),(R u57 (R u27 Z3014 27) 57),(R Z4388 u107 107)⟩,⟨⟨(R u27 Z512 27),(R Z7018 u110 110),(R u27 Z512 27),(R u27 Z512 27)⟩,(R Z1816 u107 107),Z3458,(R Z4762 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z7262 u111 111),(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z2161 u41 41),Z3786,Z4950⟩,⟨⟨Z1157,(R (R Z7753 u30 30) u64 64),Z1157,Z1157⟩,(R u53 Z2721 53),(R Z4042 u78 78),(R Z5369 u120 120)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6739,(R u65 Z202 65),(R u65 Z202 65)⟩,(R (R Z1549 u78 78) u96 96),(R (R Z3180 u30 30) u64 64),(R Z4566 u106 106)⟩,⟨⟨(R u68 Z581 68),Z7088,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1854 68),Z3540,(R (R Z4789 u78 78) u106 106)⟩,⟨⟨(R u68 Z1004 68),(R Z7577 u64 64),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2418,Z3835,(R Z5019 u106 106)⟩,⟨⟨Z1181,(R Z7819 u110 110),Z1181,Z1181⟩,(R u53 Z2757 53),Z4101,(R Z5554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5757 u106 106) u107 107) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1302,(R u53 Z2822 53),Z4186⟩,⟨⟨Z329,(R Z6874 u110 110),Z329,Z329⟩,(R u27 Z1572 27),(R u124 Z3291 124),Z4692⟩,⟨⟨Z723,(R (R Z7136 u30 30) u64 64),Z723,Z723⟩,Z1984,Z3635,(R (R Z4867 u78 78) u106 106)⟩,⟨⟨Z1088,Z7667,Z1088,Z1088⟩,Z2602,Z3886,(R (R Z5161 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5864 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u27 Z1352 27),(R u57 Z2927 57),(R Z4274 u106 106)⟩,⟨⟨(R u68 Z372 68),Z6975,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1712,Z3359,(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z888,Z7229,Z888,Z888⟩,(R (R Z2056 u38 38) u48 48),Z3719,Z4919⟩,⟨⟨Z1126,Z7710,Z1126,Z1126⟩,(R (R Z2665 u113 113) u123 123),(R Z4006 u78 78),(R (R Z5281 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z6541 u30 30),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1470 u13 13) u30 30),(R u124 Z3097 124),Z4413⟩,⟨⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R Z7026 u64 64),(R (R (R Z545 u73 73) u91 91) u107 107),(R (R (R Z545 u73 73) u91 91) u107 107)⟩,(R u4 Z1825 4),Z3472,(R Z4767 u78 78)⟩,⟨⟨Z970,(R Z7284 u111 111),Z970,Z970⟩,Z2207,Z3797,Z4974⟩,⟨⟨Z1163,(R (R Z7762 u30 30) u64 64),Z1163,Z1163⟩,(R u53 Z2725 53),(R Z4047 u78 78),(R Z5532 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6801,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 (R u27 Z1554 27) 32),(R (R Z3184 u30 30) u64 64),(R (R Z4576 u106 106) u120 120)⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z7108 u30 30),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,(R u68 Z1862 68),Z3574,(R Z4798 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7596 u30 30) u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u112 Z2497 112),Z3861,(R Z5028 u107 107)⟩,⟨⟨(R u32 Z1187 32),(R (R Z7831 u64 64) u111 111),(R u32 Z1187 32),(R u32 Z1187 32)⟩,(R u117 Z2784 117),Z4115,Z5575⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5779 u106 106) u120 120),Z35,Z35⟩,(R Z1313 u30 30),(R u117 Z2846 117),(R Z4213 u106 106)⟩,⟨⟨(R u4 Z335 4),Z6905,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1595,Z3319,Z4705⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z7142 u111 111),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,Z2001,Z3647,(R Z4889 u78 78)⟩,⟨⟨(R Z1100 u30 30),(R Z7677 u64 64),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R (R Z2610 u113 113) u122 122),(R Z3974 u78 78),(R Z5179 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5989 u30 30),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u27 Z1366 27),(R u57 Z2953 57),Z4294⟩,⟨⟨Z440,(R Z6981 u64 64),Z440,Z440⟩,Z1765,Z3384,(R Z4749 u78 78)⟩,⟨⟨Z899,(R Z7245 u111 111),Z899,Z899⟩,(R u112 Z2065 112),Z3726,(R Z4927 u106 106)⟩,⟨⟨Z1134,(R (R Z7737 u30 30) u110 110),Z1134,Z1134⟩,Z2673,(R (R Z4015 u78 78) u107 107),(R Z5308 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6557 u30 30) u111 111),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u77 Z1476 77),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4420⟩,⟨⟨(R u4 Z555 4),(R (R Z7033 u64 64) u110 110),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1833 4),Z3496,(R (R Z4775 u78 78) u107 107)⟩,⟨⟨(R u4 Z982 4),(R (R Z7291 u64 64) u111 111),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2242,Z3806,(R Z5002 u106 106)⟩,⟨⟨Z1172,(R Z7778 u110 110),Z1172,Z1172⟩,(R u53 Z2736 53),Z4056,Z5541⟩⟩,⟨⟨⟨(R u102 Z264 102),Z6820,(R u102 Z264 102),(R u102 Z264 102)⟩,(R u32 (R u27 Z1558 27) 32),Z3211,(R Z4586 u106 106)⟩,⟨⟨(R u16 Z663 16),Z7113,(R u16 Z663 16),(R u16 Z663 16)⟩,(R u102 Z1963 102),Z3591,(R Z4821 u78 78)⟩,⟨⟨(R u53 Z1030 53),(R Z7633 u30 30),(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),Z3874,Z5049⟩,⟨⟨(R u32 Z1202 32),(R (R Z7851 u64 64) u110 110),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u117 Z2788 117),Z4122,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5803 u107 107) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1336 u89 89) u122 122),(R Z2880 u64 64),Z4234⟩,⟨⟨(R u4 Z346 4),Z6910,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R Z1602 u91 91) u96 96),Z3337,(R Z4718 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7151 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2022,Z3692,(R Z4896 u78 78)⟩,⟨⟨Z1113,(R (R Z7686 u64 64) u111 111),Z1113,Z1113⟩,Z2634,(R Z3981 u78 78),(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6193 u30 30),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u27 Z1396 27),(R u57 Z3010 57),Z4310⟩,⟨⟨(R (R Z487 u73 73) u78 78),(R (R Z6998 u30 30) u111 111),(R (R Z487 u73 73) u78 78),(R (R Z487 u73 73) u78 78)⟩,Z1789,Z3422,(R Z4754 u78 78)⟩,⟨⟨Z917,(R (R Z7253 u30 30) u110 110),Z917,Z917⟩,Z2149,Z3763,Z4941⟩,⟨⟨Z1150,(R (R Z7744 u30 30) u110 110),Z1150,Z1150⟩,(R u124 Z2694 124),(R Z4032 u78 78),(R Z5336 u120 120)⟩⟩,⟨⟨⟨Z175,(R Z6597 u64 64),Z175,Z175⟩,Z1531,(R u57 (R u53 Z3116 53) 57),Z4533⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z7050 u111 111),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,(R u4 Z1838 4),Z3534,(R Z4782 u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z7526 u30 30),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u124 (R u112 Z2285 112) 124),Z3828,(R (R Z5012 u106 106) u107 107)⟩,⟨⟨Z1177,(R Z7792 u110 110),Z1177,Z1177⟩,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R Z4088 u107 107),(R (R Z5547 u106 106) u120 120)⟩⟩,⟨⟨⟨Z301,Z6827,Z301,Z301⟩,(R u32 Z1562 32),(R Z3235 u64 64),(R (R Z4608 u107 107) u120 120)⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z7120,(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,(R (R u102 (R Z1972 u101 101) 102) u110 110),Z3613,(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u117 Z1056 117),(R Z7645 u30 30),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u57 (R u53 Z2524 53) 57),Z3878,Z5056⟩,⟨(R (R Z1230 u96 96) u120 120),(R u53 Z2808 53),(R Z4149 u106 106),(R (R Z5713 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5746,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u57 Z1242 57),(R u53 Z2819 53),(R Z4174 u120 120)⟩,⟨⟨Z316,(R Z6852 u110 110),Z316,Z316⟩,Z1567,(R (R (R Z3260 u111 111) u123 123) u125 125),Z4685⟩,⟨⟨(R u16 Z713 16),(R Z7132 u30 30),(R u16 Z713 16),(R u16 Z713 16)⟩,Z1979,Z3620,(R (R Z4862 u78 78) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R Z7656 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2581,Z3883,Z5142⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5813 u107 107) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u27 Z1346 27),(R u57 Z2918 57),Z4258⟩,⟨⟨(R u68 Z361 68),(R Z6967 u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 (R u16 Z1623 16) 32),Z3353,(R Z4734 u78 78)⟩,⟨⟨Z882,(R Z7205 u30 30),Z882,Z882⟩,Z2030,Z3713,(R Z4911 u106 106)⟩,⟨⟨Z1123,(R Z7704 u64 64),Z1123,Z1123⟩,(R (R Z2660 u113 113) u123 123),(R Z3993 u78 78),Z5234⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z6493 u30 30),(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1441 u91 91) u96 96),(R u57 (R u27 Z3015 27) 57),Z4398⟩,⟨⟨Z515,(R Z7019 u111 111),Z515,Z515⟩,(R (R Z1817 u97 97) u107 107),Z3469,(R Z4763 u78 78)⟩,⟨⟨Z966,(R Z7264 u64 64),Z966,Z966⟩,Z2194,Z3787,Z4951⟩,⟨⟨Z1158,(R (R Z7758 u30 30) u64 64),Z1158,Z1158⟩,(R u53 Z2722 53),(R Z4044 u78 78),(R Z5381 u106 106)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R Z6747 u64 64),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,(R (R Z1550 u78 78) u96 96),(R (R Z3181 u30 30) u64 64),(R Z4569 u106 106)⟩,⟨⟨(R u68 Z586 68),(R Z7094 u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1857 68),Z3563,(R (R Z4790 u78 78) u107 107)⟩,⟨⟨(R u68 Z1006 68),(R Z7578 u30 30),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2419,Z3837,(R Z5020 u106 106)⟩,⟨⟨Z1182,(R Z7822 u64 64),Z1182,Z1182⟩,(R u53 Z2758 53),(R Z4106 u120 120),(R (R Z5555 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5760 u106 106) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1310 u30 30),(R u117 Z2843 117),Z4190⟩,⟨⟨Z330,(R (R Z6880 u64 64) u110 110),Z330,Z330⟩,Z1573,(R u112 Z3293 112),(R Z4693 u120 120)⟩,⟨⟨(R u77 Z742 77),Z7138,(R u77 Z742 77),(R u77 Z742 77)⟩,Z1986,Z3639,(R (R (R Z4872 u78 78) u107 107) u120 120)⟩,⟨⟨(R Z1097 u30 30),(R Z7670 u111 111),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R (R Z2607 u113 113) u122 122),Z3954,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5865 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u27 Z1355 27),(R u57 (R Z2929 u41 41) 57),(R Z4278 u107 107)⟩,⟨⟨(R u68 Z373 68),Z6976,(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1735 u38 38),Z3373,(R Z4745 u78 78)⟩,⟨⟨Z892,(R Z7235 u111 111),Z892,Z892⟩,(R u112 (R u102 Z2058 102) 112),Z3721,Z4920⟩,⟨⟨Z1127,(R Z7723 u110 110),Z1127,Z1127⟩,Z2666,(R (R Z4009 u78 78) u106 106),(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z6545 u30 30),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1471 u13 13) u30 30),(R u124 Z3098 124),Z4414⟩,⟨⟨Z546,(R Z7028 u111 111),Z546,Z546⟩,(R u4 Z1827 4),Z3475,(R Z4770 u78 78)⟩,⟨⟨(R u4 Z973 4),(R (R Z7287 u110 110) u111 111),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2210 u41 41),Z3799,(R Z4975 u120 120)⟩,⟨⟨Z1164,(R (R (R Z7765 u30 30) u64 64) u110 110),Z1164,Z1164⟩,(R u53 Z2726 53),(R Z4048 u78 78),Z5537⟩⟩,⟨⟨⟨Z228,(R Z6803 u111 111),Z228,Z228⟩,(R u32 Z1555 32),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4581 u106 106)⟩,⟨⟨(R u109 (R u77 Z641 77) 109),Z7109,(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,(R u68 Z1863 68),Z3575,(R Z4815 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z7601 u110 110),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u112 (R (R Z2501 u110 110) u111 111) 112),Z3866,Z5045⟩,⟨⟨(R u32 Z1190 32),(R (R Z7837 u110 110) u111 111),(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u117 (R u102 Z2785 102) 117),Z4116,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5782 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1325,(R u117 Z2847 117),(R Z4214 u106 106)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z6906,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,Z1599,Z3331,Z4706⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z7143,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,Z2003,Z3684,(R (R Z4890 u78 78) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R Z7678 u110 110),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R (R Z2611 u113 113) u122 122),(R Z3976 u78 78),Z5181⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z6061 u30 30),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u27 Z1367 27),(R u57 Z2954 57),(R Z4298 u120 120)⟩,⟨⟨Z459,(R Z6989 u111 111),Z459,Z459⟩,Z1782,Z3386,(R Z4750 u78 78)⟩,⟨⟨Z901,(R Z7248 u30 30),Z901,Z901⟩,(R u112 (R u102 Z2067 102) 112),Z3729,(R Z4933 u120 120)⟩,⟨⟨Z1135,(R (R Z7738 u30 30) u111 111),Z1135,Z1135⟩,Z2678,(R Z4025 u78 78),Z5312⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6561 u30 30),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u77 Z1481 77),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z4513 u106 106)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z7034 u111 111),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,(R u4 Z1834 4),Z3527,(R Z4778 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z7502 u30 30),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2264 u48 48),Z3823,(R Z5008 u120 120)⟩,⟨⟨Z1173,(R Z7779 u111 111),Z1173,Z1173⟩,(R u117 Z2737 117),Z4058,(R (R Z5542 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u102 Z270 102),Z6821,(R u102 Z270 102),(R u102 Z270 102)⟩,(R u32 (R u27 Z1559 27) 32),(R Z3232 u64 64),(R Z4588 u106 106)⟩,⟨⟨(R u16 Z665 16),(R Z7114 u110 110),(R u16 Z665 16),(R u16 Z665 16)⟩,(R u102 Z1966 102),Z3593,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7639 u110 110),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 (R (R Z2506 u80 80) u110 110) 112),Z3875,Z5050⟩,⟨Z1209,(R u117 (R u102 Z2789 102) 117),Z4124,(R Z5582 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5807 u107 107) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R Z1337 u89 89) u122 122),(R Z2881 u64 64),(R Z4238 u120 120)⟩,⟨⟨(R u4 Z347 4),Z6912,(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1603 u96 96),Z3339,Z4729⟩,⟨⟨(R u65 Z840 65),(R Z7157 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2024 u101 101) u111 111),Z3696,(R (R Z4899 u78 78) u120 120)⟩,⟨⟨Z1114,(R Z7688 u30 30),Z1114,Z1114⟩,Z2635,(R Z3982 u78 78),(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z6361 u30 30),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u32 (R u27 Z1399 27) 32),(R u57 Z3011 57),Z4380⟩,⟨⟨(R (R (R Z488 u73 73) u78 78) u106 106),(R (R Z7000 u30 30) u64 64),(R (R (R Z488 u73 73) u78 78) u106 106),(R (R (R Z488 u73 73) u78 78) u106 106)⟩,Z1797,Z3424,(R Z4757 u78 78)⟩,⟨⟨(R u27 Z935 27),(R (R Z7254 u30 30) u111 111),(R u27 Z935 27),(R u27 Z935 27)⟩,Z2151,Z3778,(R Z4942 u106 106)⟩,⟨⟨Z1151,(R (R Z7747 u30 30) u64 64),Z1151,Z1151⟩,(R u124 Z2700 124),(R (R Z4033 u78 78) u120 120),Z5338⟩⟩,⟨⟨⟨(R u1 Z176 1),Z6719,(R u1 Z176 1),(R u1 Z176 1)⟩,Z1533,(R u57 (R u53 Z3123 53) 57),Z4545⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z7052 u64 64),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R u68 Z1848 68),Z3536,(R Z4783 u78 78)⟩,⟨⟨(R u4 Z990 4),(R Z7551 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u124 (R u112 Z2287 112) 124),Z3829,(R Z5015 u106 106)⟩,⟨⟨Z1178,(R (R Z7793 u64 64) u110 110),Z1178,Z1178⟩,Z2753,Z4097,(R Z5549 u106 106)⟩⟩,⟨⟨⟨Z302,(R Z6828 u64 64),Z302,Z302⟩,(R u32 Z1563 32),Z3237,(R Z4613 u107 107)⟩,⟨⟨Z705,Z7123,Z705,Z705⟩,(R u102 (R Z1973 u101 101) 102),Z3614,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7648 u30 30) u110 110),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u57 (R u53 Z2525 53) 57),Z3879,Z5067⟩,⟨(R (R Z1232 u96 96) u120 120),(R u53 Z2809 53),(R Z4150 u106 106),(R Z5716 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5748 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 (R u27 Z1248 27) 57),(R u53 Z2820 53),Z4181⟩,⟨⟨Z327,(R Z6855 u64 64),Z327,Z327⟩,Z1568,(R (R Z3261 u111 111) u125 125),Z4686⟩,⟨⟨(R u16 Z714 16),(R (R Z7133 u30 30) u110 110),(R u16 Z714 16),(R u16 Z714 16)⟩,Z1981,Z3632,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩,⟨⟨(R u117 Z1069 117),(R Z7659 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2582,Z3884,(R Z5156 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5816 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u27 Z1347 27),(R u57 Z2920 57),Z4270⟩,⟨⟨(R u68 Z366 68),(R Z6972 u30 30),(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3355,(R Z4735 u78 78)⟩,⟨⟨Z885,(R Z7217 u30 30),Z885,Z885⟩,Z2040,Z3716,Z4915⟩,⟨⟨Z1124,Z7707,Z1124,Z1124⟩,(R (R Z2661 u113 113) u123 123),(R Z3996 u78 78),(R (R Z5273 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z6533 u30 30),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1447,(R u124 Z3095 124),(R Z4406 u120 120)⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z7021 u64 64),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,Z1818,Z3470,(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R Z967 u91 91),(R Z7274 u110 110),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2196,Z3789,Z4968⟩,⟨⟨Z1160,(R (R Z7759 u30 30) u110 110),Z1160,Z1160⟩,(R u53 Z2723 53),(R Z4045 u78 78),(R (R Z5386 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6794,(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1552 u78 78) u96 96),(R (R Z3182 u30 30) u64 64),(R (R Z4573 u106 106) u120 120)⟩,⟨⟨(R u68 Z587 68),(R Z7106 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1859 68),Z3566,(R (R Z4795 u78 78) u120 120)⟩,⟨⟨(R u68 Z1008 68),(R Z7588 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2420,Z3841,(R (R Z5025 u107 107) u120 120)⟩,⟨⟨(R u32 Z1184 32),(R (R Z7827 u110 110) u111 111),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u53 Z2760 53),(R Z4108 u120 120),(R Z5557 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5775 u106 106) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1311 u30 30),(R u117 Z2844 117),Z4198⟩,⟨⟨Z333,Z6884,Z333,Z333⟩,Z1593,(R u124 (R u112 Z3296 112) 124),Z4701⟩,⟨⟨(R u77 Z743 77),Z7140,(R u77 Z743 77),(R u77 Z743 77)⟩,Z1992,Z3641,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨(R Z1098 u30 30),(R Z7672 u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2608 u113 113) u122 122),Z3966,(R Z5164 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u27 Z1358 27),(R u57 Z2951 57),Z4290⟩,⟨⟨(R u68 Z379 68),(R Z6978 u110 110),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1736,Z3375,(R Z4746 u78 78)⟩,⟨⟨Z895,(R Z7237 u64 64),Z895,Z895⟩,(R u102 Z2060 102),Z3722,Z4921⟩,⟨⟨Z1128,(R (R Z7727 u110 110) u111 111),Z1128,Z1128⟩,Z2667,(R (R Z4012 u78 78) u106 106),(R Z5284 u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6549 u30 30),(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1472 u13 13) u30 30),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4416⟩,⟨⟨(R u4 Z548 4),(R (R Z7031 u110 110) u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1828 4),Z3489,(R Z4773 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z7289 u64 64) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2212 u41 41),Z3800,Z4977⟩,⟨⟨Z1165,(R (R (R Z7767 u30 30) u64 64) u111 111),Z1165,Z1165⟩,(R u53 Z2729 53),Z4050,(R Z5538 u120 120)⟩⟩,⟨⟨⟨(R Z250 u38 38),Z6818,(R Z250 u38 38),(R Z250 u38 38)⟩,(R u32 Z1556 32),(R (R Z3208 u110 110) u125 125),(R Z4582 u106 106)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z7110,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,(R u68 Z1864 68),Z3577,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R Z7615 u111 111),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),Z3868,Z5046⟩,⟨⟨(R u32 Z1191 32),(R (R Z7841 u64 64) u111 111),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u117 Z2786 117),Z4118,(R Z5577 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5785 u106 106) u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1326,(R u117 Z2848 117),Z4230⟩,⟨⟨(R u4 Z341 4),(R Z6907 u30 30),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1600 u91 91) u96 96),Z3333,(R Z4713 u120 120)⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z7144 u64 64),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,Z2009,Z3686,(R Z4892 u78 78)⟩,⟨⟨(R Z1102 u30 30),(R Z7681 u64 64),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2613,(R Z3978 u78 78),Z5182⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z6129 u30 30),(R u4 Z154 4),(R u4 Z154 4)⟩,Z1394,(R u57 Z2955 57),Z4305⟩,⟨⟨Z461,(R Z6992 u30 30),Z461,Z461⟩,Z1787,Z3413,(R Z4751 u78 78)⟩,⟨⟨Z908,(R Z7250 u30 30),Z908,Z908⟩,(R u112 (R u102 Z2071 102) 112),Z3743,Z4935⟩,⟨⟨Z1137,(R (R Z7740 u30 30) u64 64),Z1137,Z1137⟩,Z2679,(R Z4028 u78 78),(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6565 u30 30) u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u77 Z1487 77),(R u124 (R Z3103 u123 123) 124),(R Z4520 u107 107)⟩,⟨⟨(R u4 Z560 4),(R (R Z7035 u64 64) u111 111),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1836 4),Z3530,(R Z4779 u78 78)⟩,⟨⟨(R u4 Z986 4),(R Z7511 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z2267 u48 48) u60 60),Z3826,Z5010⟩,⟨⟨Z1175,(R Z7787 u110 110),Z1175,Z1175⟩,(R u117 Z2741 117),Z4080,(R Z5545 u106 106)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z6824,(R Z275 u78 78),(R Z275 u78 78)⟩,(R u32 (R u27 Z1560 27) 32),(R Z3233 u64 64),(R Z4601 u107 107)⟩,⟨⟨(R u16 Z667 16),(R Z7117 u64 64),(R u16 Z667 16),(R u16 Z667 16)⟩,(R u102 Z1969 102),Z3594,(R Z4824 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z7642 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u57 (R u53 Z2512 53) 57),Z3876,(R Z5052 u120 120)⟩,⟨Z1211,Z2806,Z4126,(R Z5583 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5809 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1338 u89 89) u122 122),(R Z2883 u64 64),Z4245⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z6913 u110 110),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,(R (R Z1604 u91 91) u96 96),Z3341,Z4730⟩,⟨⟨(R u65 Z849 65),(R Z7163 u110 110),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2025 u101 101) u111 111),Z3707,(R (R Z4900 u78 78) u120 120)⟩,⟨⟨Z1115,(R (R Z7696 u30 30) u64 64),Z1115,Z1115⟩,Z2639,(R Z3984 u78 78),Z5230⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z6409 u30 30),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u32 (R u27 Z1400 27) 32),(R u57 (R u27 Z3012 27) 57),(R Z4381 u106 106)⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u106 106),(R Z7005 u110 110),(R (R (R Z491 u73 73) u78 78) u106 106),(R (R (R Z491 u73 73) u78 78) u106 106)⟩,(R (R Z1813 u97 97) u107 107),Z3427,(R (R Z4758 u78 78) u106 106)⟩,⟨⟨Z947,(R (R Z7256 u30 30) u64 64),Z947,Z947⟩,Z2154,Z3780,(R Z4943 u107 107)⟩,⟨⟨Z1153,(R Z7749 u30 30),Z1153,Z1153⟩,(R u124 Z2701 124),(R (R Z4034 u78 78) u120 120),Z5339⟩⟩,⟨⟨⟨(R u1 Z181 1),Z6736,(R u1 Z181 1),(R u1 Z181 1)⟩,Z1535,Z3158,(R (R Z4553 u106 106) u107 107)⟩,⟨⟨(R u68 Z574 68),(R Z7085 u30 30),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1851 68),Z3538,(R Z4785 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z7574 u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2367,Z3830,(R Z5016 u106 106)⟩,⟨⟨Z1179,(R (R Z7795 u64 64) u111 111),Z1179,Z1179⟩,(R u53 Z2754 53),Z4098,(R Z5550 u106 106)⟩⟩,⟨⟨⟨Z303,(R (R Z6844 u30 30) u110 110),Z303,Z303⟩,(R u27 Z1564 27),Z3246,(R Z4620 u107 107)⟩,⟨⟨(R u16 Z710 16),(R Z7124 u110 110),(R u16 Z710 16),(R u16 Z710 16)⟩,(R (R u102 (R Z1974 u101 101) 102) u110 110),Z3615,(R Z4857 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7649 u30 30) u111 111),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2560,Z3880,(R Z5105 u106 106)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u53 Z2810 53),Z4166,(R (R Z5721 u107 107) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15680 ok15680)
