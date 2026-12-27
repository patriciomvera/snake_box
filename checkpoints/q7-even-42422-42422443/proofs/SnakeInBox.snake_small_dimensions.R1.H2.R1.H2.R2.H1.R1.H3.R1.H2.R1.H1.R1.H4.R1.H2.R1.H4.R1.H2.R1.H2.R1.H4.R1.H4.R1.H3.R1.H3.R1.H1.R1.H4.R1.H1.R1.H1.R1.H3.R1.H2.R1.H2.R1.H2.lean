import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35569 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 7674674287159932289060) (lf 90117)) (node (lf 7046766631) (lf 1135033558861054054) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 8855401037858544992332) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 7674728317161321299980) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 95666571690012) (lf 999903583497863228) (lf 1812045835)) (node (lf 62125695688745) (lf 1035941170838618140) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 1022431474018287628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 118756785979406) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3422740499) (lf 837765197262700590) (lf 15571075176) (lf 3422740499)) (node (lf 16711622825) (lf 1080981565829988396) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571270) (lf 1022435873407041568) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 107762072190996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 33537319477261) (lf 1035940071326973957) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 963882476215304244) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 15571116136) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375405) (lf 103364428267546) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3359083) (lf 990899681167441956) (lf 1597575)) (node (lf 15637881001) (lf 117653515894812) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 1008919572940324942) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986468854513834) (lf 990873291411587086) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 42333143965709) (lf 8926298140) (lf 990899682912272446) (lf 42333143965709)) (node (lf 1532083) (lf 131948912345116) (lf 1532083) (lf 1532083)) (node (lf 132505178579089) (lf 15234875406) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 6789122476433113088020) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 1116988374160179246) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 855787295844221082) (lf 927837185984856110) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136904298930391) (lf 1022425978204897318) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104597409980) (lf 7010483406417541988374) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 4228046863) (lf 1035941172919189582) (lf 4228046863) (lf 4228046863)) (node (lf 98530627489893313900199942) (lf 1035951066443415604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678058756990325784612) (lf 999880490532110348) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211577) (lf 127553684439066) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1613957) (lf 3506547) (lf 990893084902883376) (lf 1613957)) (node (lf 33538393350181) (lf 1116988373152940060) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523106831) (lf 8855473100950141190230) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 999883789201260558) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 138546786828295) (lf 990900782826569796) (lf 113811198697611)) (node (lf 93091568007182266614972436) (lf 102258474123308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728707) (lf 1022401787874983958) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 999889287162134548) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 9060515892) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 8265060175009817395246) (lf 16980091067) (lf 16980091067)) (node (lf 14832722075) (lf 1022424880169648188) (lf 14832722075) (lf 14832722075)) (node (lf 3211529) (lf 104463671476246) (lf 3211529) (lf 3211529))) (node (node (lf 11476967587) (lf 1135024762768031830) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 8855355991966666555450) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 990879888347234316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 7969849211738563002400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253511) (lf 3539325) (lf 14765391920) (lf 1253511)) (node (lf 97318524510351) (lf 102261292744732) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 1135043453861691492) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040714415) (lf 990895281644470286) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 117656804573228) (lf 118760544075846) (lf 5436219409)) (node (lf 1107989974287270054) (lf 1080966172666970156) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 12618104419557713690646) (lf 1022420479841370138) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781975) (lf 7010609506107596963860) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 102261292744709) (lf 14563942553) (lf 14563942553)) (node (lf 12819243169) (lf 9298167915131978907694) (lf 12819243169) (lf 12819243169)) (node (lf 14967038159) (lf 1044959921408114758) (lf 14967038159) (lf 14967038159)) (node (lf 3375389) (lf 999887088541499418) (lf 3375389) (lf 3375389))) (node (node (lf 56628003266595) (lf 126452897726564) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638077641) (lf 1035930175722520634) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 96766418878476) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342673) (lf 122060555943968) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3391845) (lf 7231970443788607258660) (lf 90119)) (node (lf 3825606697) (lf 1135039055815114757) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 8486511192379956658252) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 990900779068473356) (lf 614443) (lf 614443))) (node (node (lf 10403029131) (lf 9060122652) (lf 999906882032795708) (lf 10403029131)) (node (lf 11216124826914660876304) (lf 1008923970718318620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 124809469067276) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085497268139327664) (lf 127552879132686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 963865986695086126) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 1117015860944044076) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002144061472918) (lf 1022408385884373028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 118757188632596) (lf 2072701) (lf 2072701))) (node (node (lf 10478020867438799962124) (lf 1080976069681348684) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1613893) (lf 1080976068271767604) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 990869992742436876) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522861) (lf 107762474844186) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335443) (lf 3506539) (lf 1044956070835716132) (lf 1335443)) (node (lf 3154468899) (lf 131948911886364) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 1035941170838798414) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 5903633721598635327502) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017446539126980612) (lf 126450682527751) (lf 108864402407486) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 1117019159478976540) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 1022418280415428628) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 990879888884105236) (lf 2023603) (lf 2023603))) (node (node (lf 10201768068) (lf 102258474123269) (lf 10201768068) (lf 10201768068)) (node (lf 1548349) (lf 1135002771930906670) (lf 1548349) (lf 1548349)) (node (lf 136904298930377) (lf 15235072038) (lf 136904298930377) (lf 136904298930377)) (node (lf 25636552814) (lf 999887088273063958) (lf 25636552814) (lf 25636552814))) (node (node (lf 1318945) (lf 1135020364721520718) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 126450683117620) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 999881590043754508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359035) (lf 7305658338692754096160) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3408249) (lf 8560136023695180660784) (lf 581639)) (node (lf 33538124849165) (lf 113254932578332) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 9298276023513268551766) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 7674566188674247294990) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190414786694) (lf 3490021381) (lf 8560226106682844512324) (lf 927837190414786694)) (node (lf 12819308711) (lf 123151745187884) (lf 12819308711) (lf 12819308711)) (node (lf 5973254165) (lf 1022420479572934678) (lf 5973254165) (lf 5973254165)) (node (lf 16980582645) (lf 6789194534027151147028) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 131950455947316) (lf 5972893717) (lf 5972893717)) (node (lf 4228341807) (lf 8265069182209072152622) (lf 4228341807) (lf 4228341807)) (node (lf 122060556353690) (lf 1044959920737026108) (lf 122060556353690) (lf 122060556353690)) (node (lf 3326217) (lf 990906277297782806) (lf 3326217) (lf 3326217))) (node (node (lf 55528894275619) (lf 1035951066443415557) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028805) (lf 8486430117691059191866) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 7010501415318493364236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391821) (lf 990899680899006496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1253509) (lf 3441023) (lf 7674692312553558081592) (lf 1253509)) (node (lf 105015240155279) (lf 1135009369000722460) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125265038) (lf 9298276037806919712880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 990896381156114446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940559) (lf 8926298156) (lf 999917878491414608) (lf 14026940559)) (node (lf 1107989973884518550) (lf 1008918473160097836) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748119) (lf 124809334964250) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 990895282047123476) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 1080966174076698682) (lf 3959660571) (lf 3959660571)) (node (lf 12416589985) (lf 9298194936729743179822) (lf 12416589985) (lf 12416589985)) (node (lf 193520556769360) (lf 124809335406672) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490077) (lf 7969786158045244817434) (lf 3490077) (lf 3490077))) (node (node (lf 11745435815) (lf 136347495727109) (lf 11745435815) (lf 11745435815)) (node (lf 5167996995) (lf 9150620990736868098106) (lf 5167996995) (lf 5167996995)) (node (lf 136905372803273) (lf 7010609501709550452748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473749) (lf 127554087092256) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 103365099356196) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1135043454465704056) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1080976068271964236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 118756651761676) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 112159112134684) (lf 114361826410556) (lf 11476787339)) (node (lf 16174686377) (lf 1117010363385823260) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595529) (lf 1022399588314824718) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 82473304375316) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1035923578652311557) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 136347495727148) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8120901719) (lf 1022421580024102948) (lf 8120901719) (lf 8120901719)) (node (lf 208915598770236) (lf 127553281785876) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 2214813711) (lf 1135019264605519877) (lf 2214813711) (lf 2214813711)) (node (lf 97926681079912863791333380) (lf 1080977167783411764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843875) (lf 5903624713299868942348) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 7969930273233320935450) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3441009) (lf 127554355527716) (lf 1089541)) (node (lf 12550791339) (lf 837765192095219740) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132676) (lf 9298276019115222040654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 999881590177972238) (lf 7315693613) (lf 7315693613))) (node (node (lf 112159850864772) (lf 131948911755271) (lf 990910678028714046) (lf 112159850864772)) (node (lf 33538661834773) (lf 1135043453861691420) (lf 33538661834773) (lf 33538661834773)) (node (lf 8855446076609772716176) (lf 1022431474555158548) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1108019663920054450) (lf 6493992585651732906004) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10268893331) (lf 112159246352436) (lf 10268893331) (lf 10268893331)) (node (lf 33539064438813) (lf 8264979110216524578862) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117015867454570648) (lf 15235153968) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 210014640652350) (lf 96767089967126) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15100813465) (lf 117656670470230) (lf 15100813465) (lf 15100813465)) (node (lf 7896134315035445444742) (lf 1117019159478976564) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 6936669403027247153164) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 96767761055776) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3187075) (lf 990899681972748336) (lf 1630343)) (node (lf 1433647) (lf 126450682724380) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8855473106447699329120) (lf 131405666967751) (lf 131405666967751)) (node (lf 909391) (lf 87970459942926) (lf 909391) (lf 909391))) (node (node (lf 2214731791) (lf 102263507337260) (lf 118760409858116) (lf 2214731791)) (node (lf 16577405079) (lf 136347495333932) (lf 16577405079) (lf 16577405079)) (node (lf 12544308436063285182484) (lf 124809469149206) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 8121147495) (lf 999895884231999508) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 136348502523956) (lf 10268893333) (lf 10268893333)) (node (lf 12819325103) (lf 8265105211006091182126) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 1022431477373730878) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 122060555862038) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 1080987063388209159) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 8486466146488078221370) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 999889286625263628) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359055) (lf 999907979665391648) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384593) (lf 8925839367) (lf 104465953177656) (lf 1384593)) (node (lf 7010555477762724118670) (lf 112156897542172) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1022401787203895308) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 107761669537806) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879587985) (lf 126450682658823) (lf 14899871824) (lf 11879587985)) (node (lf 1405154423310975000) (lf 1117004865827602476) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415303) (lf 1022407286104293408) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 7231979442191768993812) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18143888236565) (lf 1116994971229945914) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222547104) (lf 918836583665713204) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025212113) (lf 15235416144) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 990893083426488346) (lf 3277089) (lf 3277089))) (node (node (lf 127005338427555) (lf 138547525812324) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 9298276008120105762874) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110232232) (lf 8560136003903971360780) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3424599) (lf 7010555471708161441828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 999903581887250468) (lf 1597573)) (node (lf 12416524453) (lf 3490021404) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958059) (lf 127552744914956) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 123151744991237) (lf 122060556173372) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 1080987063388209180) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1022425976594284558) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 7969687075554907602964) (lf 679987) (lf 679987))) (node (node (lf 1946329107) (lf 1080959575597105159) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 1117024657037197356) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288921) (lf 15235055652) (lf 6510288921) (lf 6510288921)) (node (lf 139104664527037) (lf 990876590483390486) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4228128783) (lf 113256409186309) (lf 4228128783) (lf 4228128783)) (node (lf 112163609419908) (lf 117654455762996) (lf 112163609419908) (lf 112163609419908)) (node (lf 57731139018789) (lf 6936642381429482881036) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 118757591285786) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3359091) (lf 103365233573926) (lf 565253)) (node (lf 837765199679471754) (lf 1008901980485435420) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854107422429315212) (lf 9150593984532266614870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 6936669404126758780942) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 136347495137287) (lf 14765506622) (lf 5301985295)) (node (lf 31339638464533) (lf 927837185984806956) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 124809469132820) (lf 679955) (lf 679955)) (node (lf 991349) (lf 7305649324896429572116) (lf 991349) (lf 991349))) (node (node (lf 963853893275631750) (lf 123154362794036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 9150422825756193669166) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967087315) (lf 1022435875017654328) (lf 14967087315) (lf 14967087315)) (node (lf 3449251) (lf 103364159832086) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 1080981567373705302) (lf 2885984291) (lf 2885984291)) (node (lf 8486466157489704943750) (lf 7896125300132025040954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 84671790792716) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 101165807632416) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598021) (lf 3416479) (lf 999913478297354288) (lf 598021)) (node (lf 34637770711055) (lf 918836583665713180) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 9298276029010826690656) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 91268994875406) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 112159246352428) (lf 14899773508) (lf 3288473613)) (node (lf 12819161239) (lf 963872580610506796) (lf 12819161239) (lf 12819161239)) (node (lf 48934106587207) (lf 1022407285701640218) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 7674674278363839266836) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 918836583665713157) (lf 10805780629) (lf 10805780629)) (node (lf 12819341489) (lf 1008901980754280494) (lf 12819341489) (lf 12819341489)) (node (lf 138553499295948) (lf 15235317828) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293461) (lf 6936696432321592819738) (lf 3293461) (lf 3293461))) (node (node (lf 92370051022980) (lf 1135030260326170720) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399365) (lf 8486511182484352008250) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 114359947362336) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646761) (lf 9060057116) (lf 14765457464) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1135019264605519900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 1022418279878557708) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 990906276760911886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 136348502523948) (lf 14765719640) (lf 1204243)) (node (lf 1515689) (lf 1135020364117164076) (lf 1515689) (lf 1515689)) (node (lf 118211661586583) (lf 1022424878290599968) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 104463537258516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 963882479503720524) (lf 33537051025429) (lf 33537051025429)) (node (lf 4765294659) (lf 1080966172666970164) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 15235530972) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7969840201240773361690) (lf 3162407) (lf 3162407))) (node (node (lf 1384489) (lf 1117019159478976517) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 9150512914241415659596) (lf 1695947) (lf 1695947)) (node (lf 909421) (lf 7969849200743446724620) (lf 909421) (lf 909421)) (node (lf 3318163) (lf 8560081973902582349860) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 990893084097576996) (lf 155653)) (node (lf 3288670245) (lf 1135033558995271782) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 9150548943038434689100) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 990899679556829196) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3489890309) (lf 8560145037491505184828) (lf 2885787659)) (node (lf 62125695672361) (lf 1080977167783411740) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298454544) (lf 1022435872064864268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 122060555796494) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 918829990421299246) (lf 10134659219) (lf 10134659219)) (node (lf 16711622809) (lf 1117010363385823276) (lf 16711622809) (lf 16711622809)) (node (lf 8191327264458147414166) (lf 124809335013408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 990900779605344276) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537050976269) (lf 1035940073407561804) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 1008918473160097844) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 6124958620587021942796) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440941) (lf 7969849208440028119066) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1204363) (lf 3391851) (lf 107763145932836) (lf 1204363)) (node (lf 1400875) (lf 123151745122332) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8486511193479468286030) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 999880490666328078) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 9060515868) (lf 999906882167013438) (lf 42334217707533)) (node (lf 1466531) (lf 136347495727132) (lf 1466531) (lf 1466531)) (node (lf 132506252353737) (lf 1022401787740766228) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 6936696429023057936404) (lf 2007219) (lf 2007219))) (node (node (lf 83572884127876) (lf 1135002771930857477) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844155546) (lf 1008901980485484590) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123709622509721) (lf 1022431475763118118) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104597278908) (lf 7305631311597431685142) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1288063580436119574) (lf 1035941173053407310) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 98531217821732469624815622) (lf 1080987063388209204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 8559955859918876213260) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 7969732118148251156512) (lf 3227961) (lf 3227961)))) (node (node (node (lf 122887) (lf 3539315) (lf 101166881374256) (lf 122887)) (node (lf 26941055082509) (lf 1135002771930857500) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758551622) (lf 9150621006130030886998) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211047) (lf 84671925010446) (lf 7584211047) (lf 7584211047))) (node (node (lf 783705509597364358) (lf 138547525812252) (lf 108864805060676) (lf 783705509597364358)) (node (lf 93091568025196665124454420) (lf 112155286732844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 1022405086409916438) (lf 1728659) (lf 1728659)) (node (lf 958565) (lf 8560027921910960783380) (lf 958565) (lf 958565))) (node (node (lf 5972893719) (lf 126452763508788) (lf 5972893719) (lf 5972893719)) (node (lf 16912982202) (lf 918829988206706734) (lf 16912982202) (lf 16912982202)) (node (lf 14967005339) (lf 1022431477239513148) (lf 14967005339) (lf 14967005339)) (node (lf 3227913) (lf 107762206408726) (lf 3227913) (lf 3227913))) (node (node (lf 12013838499) (lf 1135024762902249558) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 9150503897146556252218) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 999887087601975308) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 990896382364074016) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384583) (lf 3359103) (lf 14899609648) (lf 1384583)) (node (lf 105015240155303) (lf 1035930175722176540) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 9150666050922397696102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317645164718) (lf 999902480899211278) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731956877) (lf 123154228576300) (lf 14765572166) (lf 9731956877)) (node (lf 1107989974287270038) (lf 1116994970222805036) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12618104419007622332438) (lf 1022425977399590938) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 7231970434992514236436) (lf 2023655) (lf 2023655))) (node (node (lf 14564139161) (lf 102263507681338) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 1080959575597547566) (lf 12685090993) (lf 12685090993)) (node (lf 123160269340878) (lf 15235334214) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391773) (lf 87971265249306) (lf 3391773) (lf 3391773))) (node (node (lf 10846892702916925472774) (lf 131950321729636) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638143177) (lf 1080966172667314234) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 6936804511016068513804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 1044956070567280672) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 7305757420083579682852) (lf 155659)) (node (lf 7046832169) (lf 1135039056419192944) (lf 7046832169) (lf 7046832169)) (node (lf 12248998395249496195084) (lf 8855446073854818779212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13355938164704931299370) (lf 990906276626694156) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 11476770955) (lf 102258473926661) (lf 107764756545596) (lf 11476770955)) (node (lf 11879702697) (lf 117654455762972) (lf 11879702697) (lf 11879702697)) (node (lf 132505178595533) (lf 1044959917515800588) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 5903633724897170210836) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 963865986829303854) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 1135030259721961516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076798001593970114710) (lf 1022413883442593828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598835820) (lf 122060555845652) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10478020865789331144716) (lf 1080976069815566412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6778560579) (lf 1117004865827602484) (lf 6778560579) (lf 6778560579)) (node (lf 1013431976446263456) (lf 999877191997177868) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457327) (lf 7969885237237047148570) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3285391) (lf 14765293604) (lf 1597587)) (node (lf 3959808043) (lf 136347495268380) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 8855473096552094679118) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194605) (lf 7010438366023221690382) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174300680324) (lf 126452897726492) (lf 990906279982137406) (lf 79174300680324)) (node (lf 33538930286643) (lf 1135033558256893980) (lf 33538930286643) (lf 33538930286643)) (node (lf 8855378520966094717072) (lf 1022420479438716948) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 999887088138846228) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 102263507337268) (lf 1237015) (lf 1237015)) (node (lf 33539064504365) (lf 7527109347266800336942) (lf 33539064504365) (lf 33539064504365)) (node (lf 136904298930329) (lf 1022418282294476848) (lf 136904298930329) (lf 136904298930329)) (node (lf 210014640652350) (lf 87970996813846) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6509830173) (lf 1135020364855738446) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173379) (lf 131948912345140) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 82472767504396) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391803) (lf 8560036935707285307424) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1171591) (lf 3424633) (lf 103365904662576) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 117653515960348) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945547) (lf 1035951066443448416) (lf 122609573945547) (lf 122609573945547)) (node (lf 909415) (lf 7969714093854136991758) (lf 909415) (lf 909415))) (node (node (lf 927837190347636870) (lf 8925904940) (lf 114362363281476) (lf 927837190347636870)) (node (lf 12819308695) (lf 6711312428) (lf 12819308695) (lf 12819308695)) (node (lf 1531287650886631492) (lf 1022425977131155478) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16913465589) (lf 6936768486617095995412) (lf 16913465589) (lf 16913465589))) (node (node (lf 3825475609) (lf 136347495333893) (lf 3825475609) (lf 3825475609)) (node (lf 516155) (lf 927837187461464110) (lf 516155) (lf 516155)) (node (lf 122060556288154) (lf 12617277500) (lf 122060556288154) (lf 122060556288154)) (node (lf 3178765) (lf 999913476552523798) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 1035951068523839584) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352521) (lf 8855364999165921312826) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 7231862344203410636812) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440973) (lf 999906880153747488) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384581) (lf 3473791) (lf 103366441533496) (lf 1384581)) (node (lf 131403519221903) (lf 927853678659469340) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 1022395190134030348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 999903580410855438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805715085) (lf 9060515884) (lf 8560262142076933308496) (lf 10805715085)) (node (lf 1515577) (lf 112156897542188) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 124809469181978) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 999902481301864468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 1080966174210916410) (lf 12550627475) (lf 12550627475)) (node (lf 855787295642878112) (lf 9150666020136072118318) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 193520556769312) (lf 124809469624400) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408159) (lf 96767358402586) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 136348368306276) (lf 127005338443943) (lf 127005338443943)) (node (lf 5167996939) (lf 9298194943326812946490) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803241) (lf 7969840193544191967244) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490133) (lf 6936723459416915230756) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 7231979450987862016036) (lf 1138821)) (node (lf 12416524455) (lf 1135043453861691399) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531337228) (lf 1117004865827799116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 122060555780108) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 112159246352412) (lf 990910677894496316) (lf 13624270987)) (node (lf 16174686353) (lf 1135024762163740700) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353743) (lf 1022401787338113038) (lf 132506252353743) (lf 132506252353743)) (node (lf 974931) (lf 5903651739295679725588) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1035923580867362862) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 138546787418156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526963769431) (lf 1022431475628900388) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436585663037500) (lf 5903651740395191353366) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 4228128795) (lf 1135019265209892940) (lf 4228128795) (lf 4228128795)) (node (lf 918844288368394372) (lf 1117005965339246644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892579) (lf 6051198665889813790732) (lf 1892579) (lf 1892579)) (node (lf 3309875) (lf 999913476820959258) (lf 3309875) (lf 3309875)))) (node (node (node (lf 106501) (lf 3457393) (lf 96768163708966) (lf 106501)) (node (lf 11745452171) (lf 918829986595848220) (lf 11745452171) (lf 11745452171)) (node (lf 8117504253868195217548) (lf 1008923970986836054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 82472901722126) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 131950455947292) (lf 999917877283455038) (lf 1171471)) (node (lf 29140480991253) (lf 95661001654316) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 972858890016981012) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6936714443421567451156) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 117656670355508) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570860077) (lf 837765194913890350) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117012018962432152) (lf 1022421581366280248) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162371) (lf 101165136543766) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 117656804687958) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 1117024657037197364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 7969687071156861091852) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 7969822190140798730272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 139269) (lf 3219847) (lf 107763951239216) (lf 139269)) (node (lf 34637904994343) (lf 131948911951900) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 9150621011627589025888) (lf 114912858267791) (lf 114912858267791)) (node (lf 909359) (lf 6936714440123032567822) (lf 909359) (lf 909359))) (node (node (lf 3288473615) (lf 102263641554988) (lf 122060556238916) (lf 3288473615)) (node (lf 12819259559) (lf 138546787024940) (lf 12819259559) (lf 12819259559)) (node (lf 1531287650483863572) (lf 1044959918186889238) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8121147479) (lf 96766955749396) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 138546787024901) (lf 10805780631) (lf 10805780631)) (node (lf 1564847) (lf 8855401021365870575662) (lf 1564847) (lf 1564847)) (node (lf 16980386013) (lf 972881979761164350) (lf 16980386013) (lf 16980386013)) (node (lf 3244303) (lf 14765178902) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 1080987064931844192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 8855401027962940342330) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 90169349013516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408207) (lf 108862389141536) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1646737) (lf 131950321729543) (lf 107764488110136) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1035940071326973980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 1022405085738827788) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074417) (lf 990900779202691086) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14027071633) (lf 131950321729580) (lf 127557308317776) (lf 14027071633)) (node (lf 11511308765289616048152) (lf 1008919572671741996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 1022408385615937568) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 7969849205141493235732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 1135009369605242938) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954111648) (lf 1008908577555300404) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025212065) (lf 124809469689944) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522851) (lf 101165404979226) (lf 3522851) (lf 3522851))) (node (node (lf 15503515811) (lf 1080990361923141637) (lf 15503515811) (lf 15503515811)) (node (lf 1679563) (lf 7896134317226884448332) (lf 1679563) (lf 1679563)) (node (lf 1117020816129196200) (lf 103363488743436) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3473751) (lf 7231916400593078714404) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 8560145024297365651492) (lf 1138823)) (node (lf 15637749925) (lf 102258474057756) (lf 15637749925) (lf 15637749925)) (node (lf 121509793849541) (lf 9298239989218691383372) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859787) (lf 6124985643284297842702) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 123151744991239) (lf 14765490236) (lf 1155085)) (node (lf 3557187619) (lf 1117015860944044060) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579145) (lf 1022431474152505358) (lf 132505178579145) (lf 132505178579145)) (node (lf 13651122103079349665842) (lf 990876590349172756) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 29139004497941) (lf 1080959577141149742) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 1135039055815114796) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 1022413883576811558) (lf 8120901657) (lf 8120901657)) (node (lf 139104664395965) (lf 999883789738131478) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1812127759) (lf 113258623959118) (lf 1812127759) (lf 1812127759)) (node (lf 1630279) (lf 1080981565829988404) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 7010429357724455305228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 122060555894810) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155205) (lf 3391859) (lf 104464745218086) (lf 1155205)) (node (lf 26941055131685) (lf 95664222879772) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 9298167937122211463254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 7010456380421731205134) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723237347941498886) (lf 136348502523932) (lf 14899724350) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 1008901980485435436) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1044959918052671508) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 7674584206371291693076) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 6711312389) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 9297996778346138517550) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967087307) (lf 124809469427768) (lf 14967087307) (lf 14967087307)) (node (lf 3514795) (lf 7969849206241004863510) (lf 3514795) (lf 3514795))) (node (node (lf 3422904355) (lf 1117010364258517078) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 6493974566855176880140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 990895282852429856) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 114361021104176) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 927843783054671900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439694991) (lf 1117019159478976612) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 7674638246268285353998) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 113258623778860) (lf 114362497499206) (lf 5435957261)) (node (lf 16577454231) (lf 1008908577555300396) (lf 16577454231) (lf 16577454231)) (node (lf 48934106488855) (lf 1022408385213284378) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 7969822183543728963604) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 12416393365) (lf 12416393365)) (node (lf 12819341473) (lf 8486511175887282241582) (lf 12819341473) (lf 12819341473)) (node (lf 15101321431) (lf 1022431477910601798) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 7010483408616565243930) (lf 3162391) (lf 3162391))) (node (node (lf 11074289796) (lf 1135030260460388448) (lf 11074289796) (lf 11074289796)) (node (lf 14564270277) (lf 8855446063959214129210) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 7969786150348663422988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211601) (lf 990910676015448096) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7379454317793767374980) (lf 95660598853637) (lf 14899675192) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 963883575726948380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1022420478901846028) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 999913476015652878) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 138547391594540) (lf 14899937368) (lf 1543675923)) (node (lf 1515673) (lf 1008923970718318636) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 1022425977802244128) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904835801273) (lf 7674728321559367811092) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025421) (lf 1008918475777507404) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033730115) (lf 1116994970222805044) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 1859804) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309863) (lf 990895282449776666) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 1117019160351539302) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 8265105227498765598796) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 990896381021896716) (lf 893027) (lf 893027)) (node (lf 3375457) (lf 96768029491236) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 101166076067876) (lf 286725)) (node (lf 3825541157) (lf 1117024657909678192) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 9298122895628379537484) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 999906878811570188) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 8925904924) (lf 104466221613116) (lf 5033271307)) (node (lf 11215841098488869093392) (lf 1117005965339246620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 120955675107340) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 14765113358) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 927837189676056622) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 123152013983788) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 124809469231136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 990906277163565076) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10477894764999764770828) (lf 1035940073541779532) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 112156897542196) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 7010402336126691033100) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 999903581216161818) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3441003) (lf 114360215797796) (lf 1335435)) (node (lf 3154485291) (lf 6711246876) (lf 3154485291) (lf 3154485291)) (node (lf 130306960662733) (lf 9150593980134220103758) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 81373390077966) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217805837) (lf 126450682527749) (lf 990900782423916606) (lf 42334217805837)) (node (lf 1466515) (lf 138546787418140) (lf 1466515) (lf 1466515)) (node (lf 132506252353681) (lf 1022405086275698708) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 7231844334202947633172) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 1135002772535476270) (lf 83572884127876) (lf 83572884127876)) (node (lf 846779546229620890) (lf 1080959575597154350) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 136903762043081) (lf 1022435873809694758) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104060407996) (lf 7969714098252183502870) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1288063580436119566) (lf 1117005966346223694) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 118211393167559) (lf 1117015860944044084) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 90170691190816) (lf 3277113) (lf 3277113)))) (node (node (node (lf 188423) (lf 3252619) (lf 7231970450385677025328) (lf 188423)) (node (lf 33538393350157) (lf 102258474123292) (lf 33538393350157) (lf 33538393350157)) (node (lf 12322920481182758551566) (lf 9150666042126304673878) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 925807) (lf 6493974567954688507918) (lf 925807) (lf 925807))) (node (node (lf 927820697673220230) (lf 95666437472300) (lf 7969930296323065118788) (lf 927820697673220230)) (node (lf 12819308723) (lf 113254932578348) (lf 12819308723) (lf 12819308723)) (node (lf 5973368901) (lf 1022407285433204758) (lf 5973368901) (lf 5973368901)) (node (lf 7852564533) (lf 90169885884436) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 131948911951877) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 8855355985369596788782) (lf 1564735) (lf 1564735)) (node (lf 14966939803) (lf 1022435875286089788) (lf 14966939803) (lf 14966939803)) (node (lf 3260681) (lf 999907978994302998) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 123154228609120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 8265069188806141919290) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 87970325725196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 999903581618815008) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 3383707) (lf 127555160834096) (lf 1646727)) (node (lf 97318524477583) (lf 1080966172666970140) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 9298240003512342544486) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 103363622961166) (lf 1974385) (lf 1974385))) (node (node (lf 10805715087) (lf 123154362794028) (lf 14899789894) (lf 10805715087)) (node (lf 1107986675349635222) (lf 1135009369000722476) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110882003) (lf 1022431474957811738) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 7674692292762348781588) (lf 2023639) (lf 2023639))) (node (node (lf 7969822190145161576596) (lf 1035930177802911802) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090977) (lf 8855473078959908634670) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 972891875365814352) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 6936714446720102334490) (lf 3440925) (lf 3440925))) (node (node (lf 10847144904496058220550) (lf 131948912345095) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 1116994970223149114) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 990893082486964236) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 14765260832) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7674692301558441803812) (lf 548875)) (node (lf 7046897705) (lf 1135039056553410672) (lf 7046897705) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 9150593979034708475980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958125) (lf 114358605185036) (lf 1958125) (lf 1958125))) (node (node (lf 13624254603) (lf 102263507337244) (lf 990900782289698876) (lf 13624254603)) (node (lf 11879702673) (lf 1035945568885194780) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 15234859020) (lf 114912858316945) (lf 114912858316945)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 1008901983103090734) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 126450683117612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 14765162516) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10478020867438799912972) (lf 1117004865827602437) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6778593349) (lf 1008919572671742004) (lf 6778593349) (lf 6778593349)) (node (lf 1013430876934635680) (lf 78074720927756) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178801) (lf 999907979262738458) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3375473) (lf 1044957170347343908) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 138546786959388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 9150666037728258162766) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 7305586271203111387150) (lf 8389501029) (lf 8389501029))) (node (node (lf 918813498284261508) (lf 131948911755269) (lf 999913479236878398) (lf 918813498284261508)) (node (lf 31339638579237) (lf 1117024657037197340) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906966672) (lf 1022421578950361108) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859763) (lf 87970862596116) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 112155286732805) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 7600896323561772761134) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117015867454570696) (lf 846773493613166640) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 25636552766) (lf 6789149499130388987926) (lf 25636552766) (lf 25636552766))) (node (node (lf 6509830169) (lf 1008923973335646294) (lf 6509830169) (lf 6509830169)) (node (lf 127008023044291) (lf 136347495727156) (lf 127008023044291) (lf 127008023044291)) (node (lf 108202919607636519910162470) (lf 5903651734897633214476) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3440955) (lf 91270202834976) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3449251) (lf 990896383437815856) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 123151745187868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858300559) (lf 1080987063388242016) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 990879888481452046) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 9060122668) (lf 999917877686108228) (lf 1187857)) (node (lf 16577454265) (lf 126450682724396) (lf 16577454265) (lf 16577454265)) (node (lf 1531272257321074708) (lf 1022431474689376278) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 2023543) (lf 7969786154746709934100) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 136348368306228) (lf 5972959257) (lf 5972959257)) (node (lf 516143) (lf 8855364992568851546158) (lf 516143) (lf 516143)) (node (lf 120960373571738) (lf 15235252284) (lf 120960373571738) (lf 120960373571738)) (node (lf 3195149) (lf 114359276273686) (lf 3195149) (lf 3195149))) (node (node (lf 55528357437477) (lf 1035951068658057312) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047094345) (lf 8265105217603160948794) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 7969732107153134878732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 107762877497376) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646725) (lf 3506559) (lf 7674701319752812838968) (lf 1646725)) (node (lf 105015105904783) (lf 963882476215304220) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 104463134605326) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456909) (lf 126450682658821) (lf 1044956073788506192) (lf 11879456909)) (node (lf 66524279119913) (lf 1035940071326973996) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653084887) (lf 1044959918455324698) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 8560136008302017871892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 1116994970222804997) (lf 12550627467) (lf 12550627467)) (node (lf 104466222612656) (lf 9298239972726016966702) (lf 104466222612656) (lf 104466222612656)) (node (lf 193520556703776) (lf 1044959922079203408) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490079) (lf 6936804518712649908250) (lf 3490079) (lf 3490079))) (node (node (lf 15503532199) (lf 138546787418117) (lf 15503532199) (lf 15503532199)) (node (lf 5302214667) (lf 9150666026733141884986) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621465800) (lf 990895281510252556) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359063) (lf 6789194542823244169252) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 7674701308757696561188) (lf 1204357)) (node (lf 15637749927) (lf 1135043454599921784) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082885) (lf 8855473095452583051340) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958115) (lf 14765096972) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 113258757996572) (lf 999917877149237308) (lf 11476885643)) (node (lf 1080961229026295952) (lf 123152013983772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 1022405085873045518) (lf 123709085573265) (lf 123709085573265)) (node (lf 974899) (lf 6789095454835348815892) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1080959575597105157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 1080990361923141676) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 1022435873675477028) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 7010456384819777716246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214780943) (lf 963883579015348302) (lf 2214780943) (lf 2214780943)) (node (lf 109964384813188) (lf 1135020364117164084) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859779) (lf 6493920523659648335884) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 114359544709146) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3482023) (lf 7969822193439333613606) (lf 172037)) (node (lf 12550758563) (lf 927837185984806940) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 8486511197877514797142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 5903651735997144842254) (lf 8389500973) (lf 8389500973))) (node (node (lf 5301739535) (lf 136347495137285) (lf 118760007204926) (lf 5301739535)) (node (lf 33538930286629) (lf 837765192095219756) (lf 33538930286629) (lf 33538930286629)) (node (lf 712787) (lf 1022435872601735188) (lf 712787) (lf 712787)) (node (lf 8389599349) (lf 7010501419716539875348) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 123151745187845) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860061) (lf 8486340039101441851438) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150593986187843141784) (lf 1022425979412856888) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3293443) (lf 990895282181341206) (lf 3293443) (lf 3293443))) (node (node (lf 123156108083344) (lf 1035945568885194757) (lf 123156108083344) (lf 123156108083344)) (node (lf 8486466154191170060422) (lf 1135039055815114804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288199) (lf 990876589812301836) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309885) (lf 990893083829141536) (lf 3309885) (lf 3309885)))) (node (node (node (lf 204805) (lf 3375485) (lf 108863462883376) (lf 204805)) (node (lf 26941189316623) (lf 136347495333916) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606508239) (lf 9150666047623862812768) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449731119) (lf 90169483231246) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 112159112134700) (lf 1044956072983199812) (lf 5435957263)) (node (lf 12819259543) (lf 918836583665713196) (lf 12819259543) (lf 12819259543)) (node (lf 1531287650886516756) (lf 15234940950) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 974951) (lf 6936804515414115024916) (lf 974951) (lf 974951))) (node (node (lf 12416393367) (lf 138547391594548) (lf 12416393367) (lf 12416393367)) (node (lf 12819325103) (lf 9150548926545760272430) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 124809469476926) (lf 16980353229) (lf 16980353229)) (node (lf 3195157) (lf 14899396630) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414891845003001860) (lf 1117015861816655968) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 9150548933142830039098) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 7010510422517748121612) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440975) (lf 990906277968871456) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384601) (lf 138547525812229) (lf 118759604551736) (lf 1384601)) (node (lf 8781442908838841073806) (lf 1080976068271767580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1022407284762116108) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507191877809) (lf 999907978457432078) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027202705) (lf 136347495268357) (lf 122060556402776) (lf 14027202705)) (node (lf 1405189058262794264) (lf 113256409186348) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804250415255) (lf 1022413883174158368) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238745) (lf 990896381558767636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477275) (lf 1135009369739460666) (lf 33537319477275) (lf 33537319477275)) (node (lf 103366442483872) (lf 102261292744756) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179345) (lf 1044959922616074328) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 7010609509406131847194) (lf 3195173) (lf 3195173))) (node (node (lf 15503581351) (lf 1080990363332509798) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 927853680135880780) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 7231979437793722482700) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227993) (lf 7969786163542802956324) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 104464611000356) (lf 1204359)) (node (lf 12416589993) (lf 112155286667292) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 9298276018015710412876) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859755) (lf 7010429358823966933006) (lf 1859755) (lf 1859755))) (node (node (lf 42333143932939) (lf 123154362794012) (lf 14899707964) (lf 42333143932939)) (node (lf 3557187603) (lf 1135030259721961500) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353741) (lf 1022435872199081998) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023669) (lf 8559982885914686996500) (lf 2023669) (lf 2023669))) (node (node (lf 3556974613) (lf 1116988374025961518) (lf 3556974613) (lf 3556974613)) (node (lf 105015911211163) (lf 837765192095268910) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297584074776) (lf 1022421580158320678) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139104127525053) (lf 84672461881366) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228079639) (lf 113258758176846) (lf 4228079639) (lf 4228079639)) (node (lf 47834058006599) (lf 1117010363385823284) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 7231790286609372577804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 14765211674) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3424627) (lf 14765309990) (lf 1220741)) (node (lf 26941055131661) (lf 1035923578652311580) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1035945568885309526) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 7969687072256372719630) (lf 16980484301) (lf 16980484301))) (node (node (lf 96216999387275) (lf 138546786828293) (lf 127556100358206) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 95664222879788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 9932922900) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7969732111551181389844) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 8926298164) (lf 1677910037) (lf 1677910037)) (node (lf 68723570745373) (lf 7600977388355065577518) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967087259) (lf 1044959920468590648) (lf 14967087259) (lf 14967087259)) (node (lf 3383707) (lf 990896381692985366) (lf 3383707) (lf 3383707))) (node (node (lf 87650737709102135901454371) (lf 1117010364392734806) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 918836585276473402) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 6936696424625011425292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293509) (lf 999902482107170848) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1106053) (lf 3473789) (lf 990910677089189936) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 963872580610506780) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 1135033558256894052) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 96766553096206) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 113254932512775) (lf 990910678565584966) (lf 3288604689)) (node (lf 16577257623) (lf 102261292744748) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419557713788998) (lf 1022413882771505178) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16712130775) (lf 990893083023835156) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877013) (lf 918836587625283642) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 8855446057362144362542) (lf 12819308721) (lf 12819308721)) (node (lf 15101321423) (lf 1022435875957178438) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7969714100451206758426) (lf 3277079) (lf 3277079))) (node (node (lf 11275640964) (lf 126450683117573) (lf 11275640964) (lf 11275640964)) (node (lf 15638012101) (lf 9150593969139103825978) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487591464) (lf 990888684440387596) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244369) (lf 999917875270189088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 95666437472284) (lf 7231979464182001549372) (lf 1138699)) (node (lf 1450033) (lf 1008919572671741980) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1022421578413490188) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 114358739402766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 138547525812268) (lf 1818844) (lf 1812111379)) (node (lf 2039993) (lf 117654455762988) (lf 2039993) (lf 2039993)) (node (lf 135804653068439) (lf 1022431475360464928) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933528) (lf 990899680093700116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18143888187405) (lf 112156897542149) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 1135009369000722484) (lf 5570617411) (lf 5570617411)) (node (lf 123709890961569) (lf 127558584352872) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326247) (lf 999902481704517658) (lf 3326247) (lf 3326247))) (node (node (lf 3288670247) (lf 1117019160485757030) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 963882477154910284) (lf 1663171) (lf 1663171)) (node (lf 893003) (lf 999903580276637708) (lf 893003) (lf 893003)) (node (lf 3408225) (lf 7010591500505180471332) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 7010609514903689986084) (lf 548869)) (node (lf 7046766629) (lf 1117024658043895920) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 1008918473428697164) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 107761535320076) (lf 811051) (lf 811051))) (node (node (lf 9597722763) (lf 3489890311) (lf 990899682778054716) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 1135020364117164060) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858317001) (lf 124809334849548) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367650955440) (lf 14899331086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 927837189810274350) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1080987063388209196) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076770979996205891734) (lf 15235022880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121530463204868280) (lf 114359142055956) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478020867438799962132) (lf 1080976068271767557) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8338874188302428700867) (lf 1035940071326974004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 7969633027961332547596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506477) (lf 104463939911706) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597579) (lf 3457387) (lf 118758262374436) (lf 1597579)) (node (lf 3959791659) (lf 126450682658844) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 9298167932724164952142) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 5682272792713718054926) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000833945388945089052676) (lf 126452763508764) (lf 999907981678657598) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 1080990361923141660) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 1022413882368851988) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 7969714097152671875092) (lf 2023635) (lf 2023635))) (node (node (lf 10000416900) (lf 1135002772669693998) (lf 10000416900) (lf 10000416900)) (node (lf 855786745484361882) (lf 1116988373152989230) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136903762043033) (lf 1044959919260631078) (lf 136903762043033) (lf 136903762043033)) (node (lf 1139544861982818492) (lf 990879889018322966) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1288063580033433614) (lf 1135020364117164037) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 127008023060679) (lf 1135030259721961524) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 990874390789013516) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 6789149504627947126816) (lf 3309881) (lf 3309881)))) (node (node (node (lf 319495) (lf 3375481) (lf 7969840213335401267248) (lf 319495)) (node (lf 59926672416781) (lf 112155286732828) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920480632667160590) (lf 9298239994716249522262) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211023) (lf 7010483402019495477262) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 95666571690028) (lf 990906280384790596) (lf 7600842263877932630150)) (node (lf 12416606359) (lf 117653515960364) (lf 12416606359) (lf 12416606359)) (node (lf 5570600981) (lf 1022408384944848918) (lf 5570600981) (lf 5570600981)) (node (lf 958517) (lf 7010510426915794632724) (lf 958517) (lf 958517))) (node (node (lf 3825410069) (lf 131950321729588) (lf 3825410069) (lf 3825410069)) (node (lf 4228341807) (lf 9150503890549486485550) (lf 4228341807) (lf 4228341807)) (node (lf 122060556353738) (lf 124809335242812) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293449) (lf 108861718052886) (lf 3293449) (lf 3293449))) (node (node (lf 29140078338083) (lf 123154362826848) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973286981) (lf 927843784531230778) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 6936714439023520940044) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 104464342564896) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1187973) (lf 3408255) (lf 7010609525898806263864) (lf 1187973)) (node (lf 131403519221927) (lf 1116994970222805020) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 9298276032309361573990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 7969849201842958352398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 6711246853) (lf 127556637229126) (lf 11879456911)) (node (lf 1107989974287171734) (lf 963882476215304236) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441748167) (lf 1022435873004388378) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 7969840197942238478356) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 9150620984139798331438) (lf 12685025441) (lf 12685025441)) (node (lf 53332287299617) (lf 1022435876628267088) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473693) (lf 7010510430214329516058) (lf 3473693) (lf 3473693))) (node (node (lf 10847144907794660253702) (lf 131950455947364) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302231115) (lf 8855473085556978401338) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 101164465455116) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424597) (lf 14899478560) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 7969840206738331500580) (lf 548883)) (node (lf 11342766245) (lf 1135043453861691397) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 1035940071327170636) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 990910674673270796) (lf 1941731) (lf 1941731))) (node (node (lf 10403045515) (lf 102263641554972) (lf 108864268189756) (lf 10403045515)) (node (lf 16174686383) (lf 1080981565829988380) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 1022398488803180558) (lf 123709085573321) (lf 123709085573321)) (node (lf 958515) (lf 999881590580625428) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 95666437914670) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 131948912345132) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510288983) (lf 1022420480512458788) (lf 6510288983) (lf 6510288983)) (node (lf 208915598835772) (lf 14899380244) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 2214813719) (lf 1117004866700378188) (lf 2214813719) (lf 2214813719)) (node (lf 6778626117) (lf 113256409186356) (lf 6778626117) (lf 6778626117)) (node (lf 827491) (lf 5682263784414951669772) (lf 827491) (lf 827491)) (node (lf 3244337) (lf 108861986488346) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 14899511332) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 95661001654300) (lf 11745452195) (lf 11745452195)) (node (lf 130306960629901) (lf 9298239990318203011150) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 990874390923231246) (lf 7315693645) (lf 7315693645))) (node (node (lf 112159649513604) (lf 131950321729564) (lf 114361960628286) (lf 112159649513604)) (node (lf 31339638579221) (lf 1135039055815114780) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 1022425976996937748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 6125057704176870785044) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 112159112134708) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570860085) (lf 7896044228741662457902) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008925627905540248) (lf 1044959919931719728) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 25636487230) (lf 7305658333195195957270) (lf 25636487230) (lf 25636487230))) (node (node (lf 10625756950164750401552) (lf 117654455762949) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 127008023109831) (lf 1080990361923141684) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 6789095450437302304780) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473723) (lf 7674638256163890004000) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3473785) (lf 104465416306736) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 6711312412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609573945543) (lf 1117015860944076896) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927727) (lf 999887087736193038) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 102258474057733) (lf 8560262135479863541828) (lf 1140973581)) (node (lf 12416508055) (lf 131948911951916) (lf 12416508055) (lf 12416508055)) (node (lf 1531287650886631444) (lf 1022435872735952918) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 991351) (lf 990888684977258516) (lf 991351) (lf 991351))) (node (node (lf 5973155865) (lf 136347495333895) (lf 5973155865) (lf 5973155865)) (node (lf 1564859) (lf 9150512897748741242926) (lf 1564859) (lf 1564859)) (node (lf 122059885199514) (lf 1022425979815510078) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244301) (lf 118757322850326) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 1080987063388209157) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 963872581550260282) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 990882087370522636) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490125) (lf 990900780410650656) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253521) (lf 3539327) (lf 999903583229427768) (lf 1253521)) (node (lf 105015105872015) (lf 1008918473160097820) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 1022399588180606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488242360368) (lf 990899679691046926) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940557) (lf 126452763508780) (lf 14765654096) (lf 14026940557)) (node (lf 66524279119897) (lf 1080976068271767596) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881943) (lf 15234973722) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 103364025614356) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102264984453258) (lf 1116994971095728186) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222612640) (lf 9298276001523035996206) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025212121) (lf 13959454800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 7969822186842263846938) (lf 3244321) (lf 3244321))) (node (node (lf 11745419427) (lf 138547391594596) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 9298239979323086733370) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621465768) (lf 999902480764993548) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3408215) (lf 6936768495413189017636) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 990896382632509476) (lf 1335429)) (node (lf 11879653541) (lf 95660598984732) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301387) (lf 9150621000632472748108) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958091) (lf 14899314700) (lf 1958091) (lf 1958091))) (node (node (lf 13624369291) (lf 117656804573212) (lf 118759872987196) (lf 13624369291)) (node (lf 1466419) (lf 1035951066443415580) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 1022408384407977998) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 6936669407425293664276) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1080959577006932014) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1117019159478976556) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120967257) (lf 1044959919126413348) (lf 8120967257) (lf 8120967257)) (node (lf 139104664527069) (lf 7969687076654419230742) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4228128791) (lf 1008919575289135182) (lf 4228128791) (lf 4228128791)) (node (lf 112163408068740) (lf 1008923970718318644) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859747) (lf 6789068428839538032652) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 990910675612794906) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3506545) (lf 101166210285606) (lf 303109)) (node (lf 12550758539) (lf 963865983540641820) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132620) (lf 8855446079352376918102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 6125012664882062114830) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863553039) (lf 136348368306204) (lf 122060556189758) (lf 43433863553039)) (node (lf 33538930286613) (lf 918829986595848236) (lf 33538930286613) (lf 33538930286613)) (node (lf 680003) (lf 124809334915092) (lf 680003) (lf 680003)) (node (lf 8121131109) (lf 7231862348601457147924) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 123154228576308) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 8855274920576303972398) (lf 33538661785629) (lf 33538661785629)) (node (lf 1117015867454455960) (lf 1022431476971077688) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3416479) (lf 999902481436082198) (lf 3416479) (lf 3416479))) (node (node (lf 2617548835) (lf 1035945571099918422) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489772093574) (lf 1135043453861691444) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 8559982881516640485388) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8560118000500578123808) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335877) (lf 3391869) (lf 990906279042613296) (lf 335877)) (node (lf 34637904994319) (lf 138546787024924) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945487) (lf 9298240000213807661152) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 7305658328797149446158) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 112155286667271) (lf 14765555780) (lf 2214731789)) (node (lf 12013854871) (lf 927843783054671916) (lf 12013854871) (lf 12013854871)) (node (lf 1761367) (lf 1022405086678351898) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 7010591491709087449108) (lf 974935) (lf 974935))) (node (node (lf 14563877015) (lf 138547525812276) (lf 14563877015) (lf 14563877015)) (node (lf 12819341497) (lf 9298122879135705120814) (lf 12819341497) (lf 12819341497)) (node (lf 139103322218701) (lf 1044959920871243838) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277077) (lf 127553416003606) (lf 3277077) (lf 3277077))) (node (node (lf 92370051022980) (lf 1117015861950873696) (lf 92370051022980) (lf 92370051022980)) (node (lf 15638012103) (lf 1008908577824047162) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 7231916387398939181068) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 999913477223612448) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646745) (lf 8925839388) (lf 1044956072177893432) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1117004865827602460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 1022408384273760268) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856721) (lf 108861181181966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638256168252850316) (lf 136348368306220) (lf 1044956074325377112) (lf 7674638256168252850316)) (node (lf 11511308765289616048152) (lf 1080977167783411756) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 1022420480244023328) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641238713) (lf 999903580813508628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 927853682484691020) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 1035930175722176564) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 15235481688) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 7305757414586021543962) (lf 3309861) (lf 3309861))) (node (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 8855365009061525962828) (lf 13893198019) (lf 13893198019)) (node (lf 1117024664621220008) (lf 7674701295563557027852) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3277145) (lf 990888686051000356) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 7674728330355460833316) (lf 1335431)) (node (lf 15637815465) (lf 113254932512796) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 8855401038958056620110) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 7969660050658608447502) (lf 1663147) (lf 1663147))) (node (node (lf 24740957921293) (lf 6711115781) (lf 127555966140476) (lf 24740957921293)) (node (lf 11289668610479358230546) (lf 126450683117596) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556881) (lf 1044959917650018318) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007267) (lf 84672327663636) (lf 2007267) (lf 2007267))) (node (node (lf 3557007381) (lf 1116988373152940039) (lf 3557007381) (lf 3557007381)) (node (lf 855787295844221098) (lf 918829986595897390) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622509769) (lf 1022424878693253158) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104597410012) (lf 6789122477532624715798) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 4228079631) (lf 1035941170838618117) (lf 4228079631) (lf 4228079631)) (node (lf 56630687948871) (lf 123152013983796) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598382910851810972958756) (lf 990873291277369356) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178809) (lf 14899429402) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1351813) (lf 3473779) (lf 6936804530807277813808) (lf 1351813)) (node (lf 24741897609229) (lf 1080959575597105180) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 1080981565830103126) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168844) (lf 990876589946519566) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 113811198713999) (lf 138547391594524) (lf 7969885260326791331908) (lf 113811198713999)) (node (lf 93091568025198314593337364) (lf 1080959575597105196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 15234924564) (lf 14430134419) (lf 14430134419)) (node (lf 1024117) (lf 990882087907393556) (lf 1024117) (lf 1024117))) (node (node (lf 2214797335) (lf 6711312391) (lf 2214797335) (lf 2214797335)) (node (lf 11658617006051033448476) (lf 7896125293534955274286) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 14832787611) (lf 15235219512) (lf 14832787611) (lf 14832787611)) (node (lf 3178761) (lf 999903580947726358) (lf 3178761) (lf 3178761))) (node (node (lf 11208532131) (lf 1135024762163740677) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 8486421110491804434490) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 103364830920736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1187975) (lf 3506557) (lf 118759067680816) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1008908577555300380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131406606491791) (lf 1135039055815114852) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040911023) (lf 101164599672846) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 117656670355500) (lf 999917877820325958) (lf 5436088337)) (node (lf 855785096216887446) (lf 1035930175722176556) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 12618104419557713788950) (lf 1022418280818081818) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2040055) (lf 101165002326036) (lf 2040055) (lf 2040055))) (node (node (lf 12416458905) (lf 927843786880041018) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 9150593962542034059310) (lf 12819308705) (lf 12819308705)) (node (lf 123710025162959) (lf 124809469542470) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 990879889286758426) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 126452763508836) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 9298167921729048674362) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 8560081960708442816524) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260753) (lf 118757993938976) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1006739467) (lf 95660598853639) (lf 990896384243122236) (lf 1006739467)) (node (lf 62125695688749) (lf 113256409186332) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 1022425976460066828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 999917874062229518) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570207763) (lf 95666437521454) (lf 15571058792) (lf 5570207763)) (node (lf 16711622825) (lf 1035945568885194796) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 972865487086747680) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 999906879348441108) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537319477269) (lf 112159112331340) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 927853678659469364) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 1859806) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 8560136011600552755226) (lf 3162411) (lf 3162411))) (node (node (lf 3825541159) (lf 1135033558256893957) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 8486466156383682871372) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 104463000387596) (lf 892971) (lf 892971)) (node (lf 3440993) (lf 7231952429390097743908) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p35569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c568816d14aa15445c580af014a385a90fc5530e46485e35085468e27253c90b8bb7243e08dc1ff915b0a96153c19485510d5e12ec5c58327173a1afc31983450e25487e90b8bb724420fcc5c58633129a25448f6921f064a0ca4911873d10aa1c42911d22107f22e4c4a6895123da487c193834510c6468a910c94d12a247b490f832506520c9c1a29217176e253c2a5854f0aa212ec5c58b9d0d7e18cc389c71310aa1cf443186d70e59487e30f8235220547b635782a7055247b42a7521d898200ba90dc5490d5e0c9a90cc73710ad485e4a7894d0aa6152c1ff83f31716295456880af014a384a90ac4710cd9484e1188351064547061188620929f253c8e0920a929f0d044a7515b82da0ffc8ad9211846e05b4192520f80e601dc0da520d8dae2ec45938b9d235b0ebc2f751a38ca21cba4a7d1ad176e2e944a7894b241647047f391cd06ce0d9442b906320f61cdc3fe91a2a4170d3c85d51ada35a2e928e0c3452381200e05c8e6a8e771cec40151c1a26247028d1c2090ada15ac07083cb029e016c8d182f6a4131afc38551cd865247f2298c50f09bd14b631a91cc8a1314b403b85308a0714243538502a40f1964310520587f60fdc01752038e1646f4900c6d50c961caa2d7c5910b5d47fe2c9865d075e1b842e051fd8d7e1c3a8fdc6330e2b1afc38a51f98b26165c0fb51f783620bec1b751f58e7a208430551f3814a37f28f8c3ff23d947be04b816b23db0ff401751eb8542442a8f4c5c50b55479e8dc8868a3cb16542cb802ea3c70d3c8f0c2a1064d477e36b8728a3bb21743e6c8350f99476e2ab863d0e494766315847107ce029420751d78dae2e728eac66b10ae216441751d3a21a20b28e8c6450e55473e1a88b26a39b1c448e5c85523931cf44318728a38f3f1c8e2cef902fa37fa8e1c23104ed47061a68b26a37f18d456851bda356218a8ddc2a1068246da8dcc84d102d1fce40c88350fe5469e39891a704b546de30c910aa36b12d426e51b38c4e1c2a8d8c55d174946be431873d10aa1c2a8d6c1ab14a946ae43288548f1720d43c551a984560d2412f8731234f1e2c41a886aa34b0bd402d91a38f4a1d164158744a3430a94358810f05c5467e1bf83b283af00fc10781d6a33b12ec2a441098212041c358519b8dca04e2055c65b016202ac31d808d04661882094c03d025117be37185eea333139427686b083af06fc0eb438380a20e0c1f783b0a32f18ec2f84123820a048a8cac20905e1464e0b7831d23231514310518f820a056c091518d87e618828c5c3d3089e12ba8c4c05107ae01ea8c3cfe90cce3f628c2c35d1f61460e18a816e8eeb00ec055400990a61dd2000c00d0012000402d83a10e7e1efe42887be834f0c4c0d387ab8f5621643b551818e7a2154389517f868e45f605c81a4a2f7074419b8738a2f30c04181807aa2ef0bf41a9836ea2eb0f8403d5173907a21343d651718206049a8a0c55d228145be1a5914722db44ec3984739871e1b0c052858f0b46202c39c916b8f061f2c8928609082145a6037852ea2cf1f3c305873b1051459625a850f09b9458e25d91150a9e45861fe83b2a2bf21943d444ada23a15a2253c4a700e612b28aec46f07ce103a8adc6af0a9d440e881854ea2b311bc2b651258c6e44928abc3490ca608ac397913b061d44b62c786c50c6244b28aac613063d454e2c7862f071e135415c85a2a2a3143c2b4514f8dca1ac28a6c3f30a99452e31e83f30e4e4526350854ca28f0d2c0b48331044e0c3a8a2c33703a2047c759513f87b61bf288cc2a10d61068e55391190345447688687faa2332c5419b8baea2170d3c18f41a3954e06ac88c8c630346442c63286c90e422a9c4fa863d182a2c547df80a51be603ac058510ba2162f9c1a5911d227d450e25d856122830fe42a3513389761584895c3f90a9d442e89991412216215439e88630e5e194c895510ba2162c5288fc6c10c6a447a8a0cc2b04622d9458a86530e5e218c39e88552215447e19c870c98570a8418f41a38652068c1a2834d06962d945f382a104620d041938c65154e2ebc0b381ab223e217c39d87692245068e0d18be718561cf442a834118ca447e194911f0e2130ae43181a317ce1cb439786d70ca2194c6208c2b16ca0d542b090baa27f2a9c89bc169226e1cf442a870f0d161a3c396913d861a44ee433913990b21eaa89bc7a910c644d618691298d2a1cb20d1d1290f521eac39e87370ff61dac43381a2a24b029412741a38e5a1cbc36686d70ca231046158aa702d206ac0d1812b09761584282850d0ad5448614c830aa23344945f39121223244ce1a2834d16ca44c6150912f84620c7a88cc6cf223144b60e885a2a24344841a08c64a2570d545b25129a2520ca41878227162944a60b48aa6a24f11bc2b451258d9e0d2c88cc72d10c61cf43fd9118a2431b3c890885510be1cf439d88630ed21ca43968653068a0d2c5b28be704620a8418f83270652059c5d78aa70356448e08f8186a2431ad4385911f8c6a2c5288ec335154d446e38585f90e5144665538517035615aa88bc2a1064144561fc84bb0a9d444e305911190ce2164411510f86fe0f441ca510d90ca218a885c6350e220cf455351098e7621b2883c54d0d5e0c92882c54d22071304261802e8bdf164c32f81f50b8117b62f680790bdd) (ReplayFast.packedGroup 6 0x36f62cc907c924b20346de81771eb120360b8817d1b611f4e8c087a88f331f4c2ef8a010b8627bc492865b11f60a3c94789550c961b54318858f0d8a1674403880b101a219442688350f52204c3c1879906a616ac0ef8273044608c44b9829906563faa492d27d12aa0bf436f892500d601743e985df002e07dc40b85c313de163c3628e5305c20a5c1508973045623ec318832b0b3a201c405880d10ca213441a87a90f061e647f5c311049e0b0c0bb88be9ca72494033801300ba00fc1b0834f06b625cc06188fb06563fac7f782551ca54a664379200a4fb49f494bc28f06a64a5617e8372a5270af4948c80d106a1e62947c1d112a949f6492881712aa27bc36287d30b86163c17e928f06ea0dcc47d8329068a0d3c318822512e6167414c927d10214a3e362858f04fa23ec31882250b3a202c426878304960ca4195836f069e25ca946c24b2517202c4268782a51318643425173a2e61a6a943c55f0b151f4e3e9803f102e3462942c1fb1a4d4996932805aa5031964249867ea4ff196c118835504f5433617e834f05c1205e4aa927f13dd1f4e86687d31402255402089ef007a017400c803f00da22fc08f92811d6e205c1c783b313261964941c48b0cfd4a064aa927f83a223ea866c7d300ba005c035882703ed1f4e411869d008227bc034806d0cae16ec33f87d3089e122c24983af132627644e0852f071e143c86647d390461a7475c81f50cae19fc2dd86a30026017400b801900da0ec417e87d30e0a18842798239069e0b8a93ed12906153ae632b85bc9d5f1b7429086fc904f196c147868090470bf436f86fe902f00f401f8ec31d72169c75747d3935211b4033801300ba0f9430f861713de163c41385df0cfa23ec31887d3018a0d4c13b47d38ca22494112860b104621643e9886724fa110a3eac817109a1f52413c61b13de163c30b83e50ca21a0414788fb124a18c4112860b104e20a441a880510d61f64221839b24fa1b6c2dd527d924a194402e801700d628040fb86d5073e1cc44e0834506921b744b982fd24f70a841705279906a203293bc64b0b511d0e422874300b549d62419247a48e016a939c205234949c6386926f9016213442d526d82aa01ea131c26303ed494e92a92530e011d6e428875aa4d714ac03d525382be494a41dc85910761a6a934c4db13291d564298754a4cf0cbc56d52658e9a1d02931c76f035d49860a591a4a4bf14ac92ec4a500f5496e026804f05d14966362883d909a20f434d475190a21d4292bc2fd0e011fce36c84dd0fe616a23edc7db0e9b214c3a6525582c2494e078807aa4a3013402782e4a49f0ccc19788caa49b03cc03d524b83520dd2924c7e3099d491e92387428feb1fd4923c8450fb94916074807aa487058c03d5241861e1814398523f85260a4403d520d844e0ccc18751118282053c26f486385d20b840858155027120860d5856c8fe321343f8440d881a0c6c5bd440d90c62edc31e8b8b15a2103430183e7172648fc5ce86d722de2952206c863176e2b441138bad0b1e18f45c586391766188c8888b930c8e11c4305882110ca201c3e3882d0cda1b0c1c785a304861032888c863176e2b441138bad0b1e18e45d986230c8a182c888920ca47f218c5db8ad10c7a2e2c31c8bb3175a18444a684bb0ac2151c38e8553071e29545d2833108f2424484583d90731489e07a807aa2531ee43d9486390c62b4240cc8351031218e431886510aa489a431c22706661ea4431834b22520c2a906c31b16f61ca439791cd0692483291ec58f100e1f1c2d18249082548ee1d785baa473218c3d492378e5648d634a830aa467457c42a52318cd609f413952278c461c441998ad0a3af1c848e7c6a3063d45f68f28620964f0d048aa47d190b21ff239ec8650fa11c4e35e870a863745f45db8a5506360cf4568431b86362c9c1a8917d176e1c4c311860d04621c4442a873d10c60a8418f91cd176207d4371922704e5473636a864b0e5146de07380c48e271c4c8db51bf8c361aac2a651b786362c9c8d8c23123c5464e1cf85a88e27464c194917d176e0c6c59382310e2625444a6854502da05ac8f286210c82197c5d886d50a5a2b428c9c31b164e08c4615831b239d45f618d8b2722bb08c41a8834118551f2631c87208ed718dc052915c8e6f02941c784108637194c1a692310e6e2edc42b91cd06351cde1a0831b8ed61cdc18d476ba37e29540b3834d0ca61dac433917d23ae1cc218dc7c910ae0c6c8c98bb724661af45d651938c462954389863d0c722e2c5d98ad1175a0e3c8ec80a508262e4c23c91b0863746fc0b5816d0e2614f41a6831b23261c945db431ba37e1864615831b236d464e4a6895123ca2954389919315a20cf483f52338c461c2a8bec7130ab615845d28b93035645f2918c73710ce1cba8f8c3ef086146fe1a6865323e22edc39788630e7a21548df9208a3e325344a891070aa615545d28a55171606ac1a686530e261cbc431873d0ff615b42b5846f0a1e2e4c2b08b9ca20f44141929107054e0aa48f851558e461c9435191548e8b1d1402d51058c3e08d411b9104a45f1dbc3d1c8450f4548b61a087248f4f1fe43d3522b8b6e17ca914c73d0f01489e1b182e0a44b191439452238cb61a12910c8270c15481e1fc92068e271c4c87e494f8cb609ca389c94d129e)) (q (ReplayFast.packedGroup 6 0x4cfe36492e707c61c0299ed21910914cee3c88740a673056c092533783a2216299ac08f01954cce7f48fdf0dd23ee2998c7410f220a1a997c5c7247b18bc91e5153a2a64402996c6350e194cae10681ff0fb14ca61c790d68eb704bc3ad8734a64f18f438f5325811e46da991c08f01894c86308871ea63f15f4382531d89120fbc23053198db221ac98c8868a6370a34145807aa63320643f8882909ba170c2868704a62f0a6418953158b364c4e26593118fd6203a987c6330e154c3631e85550e3d4ab611592aca617144487d530987f2154c2a352ad866a4ab2983c0e901914c1631e8720a607144c87d53018a2e15a297fc0f303694bf639d8568a5f715442a352f99ca2065c71952f78412469297ac21703b94b9e36486fea5cb087c2f852e38c621672955c6b9254b145c37552778e821e44144525f8ab612ec2a3523d871e166a910c5130dd546a61158312a32706547f351858fe213728c1c0e70191458e112881e88c7185c2315153a0f61ba487d513786fe0ed2866c5c70dd52196399873490c7144437548598d8a4aaa429c04925cd214602492e4909b18c491e484b8d8a454a422c04b25c51fce2c887f29087128c92f4841a4b6218a055c03b015520fe36c91929073194c8d4483580a2458a39cc6370e7120ce19a91368fb316443ec482b8d4e4a92406c17f101920a62c8927684c7013c131482585424332409c35f2309202604491828b5b16442d6459b8b1e166a090c035024116a62c885a883ab00dc0ea41d3806e074a1c8c039072102a601980a8814f00cc053412f808a04ba05dc0430175079602381e483c7011c0f141e7808e079a1d1c04907450e8602483a08b5716442d5476390b21d8a3f2c8590fc9201642c88088e9321943a447ed90ca204a3efc8650fd91f0e41587de8f8320ac3e147b9908a1f020dec7b903791e763dc879c8f131ee43c447eb900a1faa3e7c8050f9d1db6402876c8ed320143b4481f906a488240ec8351065202e426884a8f2f21343cb47e7909a1f9a3fcc84d10151ede3db881e8fc31edc3f047c58f6e1f1214fc7f9053d1eee3fc881c8f6b1fe43da47918ff21e423bdc7f90ef51dde3fc87768f27214c3dd422d90a208b2399c8510e651de642887788d37210c34d477f90821a6a3b9c83f0d351d2641c869a8c1720a43054747904a182a14fc793053d08b63bf822c837b1dcc0de405b8e92016a3a0c74700b51cfe3a0805a8e6b1cfc02d40118e6a0042979c86f0e5547a6321859123d116762c7859c8b43163c2d0459f8b1e167a2d1c58f0b4545ee31b917a8893014422452d780964b5a962c595258946de02591b69d73164c75c52bf89164afa950c63b2541466e026919aa5e303b43ba519f80a2467a977c65123bd463e01e918e824700f409152ed81121dd20fbc04f03ed0ed602883b4877301441dc43b380a20eca1d8c05107610ede02883b6a29715548a540af807602ba0e2c59703890e1e2ca8386824f00f409340c78096031a065c04b019517062c985c0a2e300f48b84139809a04e2064c04b0191030e02580c2818b012c06240ad807602b2058c03b0161049601e81248b7f164c2df45bd8b2616f22ddc5930b75077601f81dc83b300fc0ec41db807e076a1c9c04107250e5e0208396872b01041ca439980820e628b0c04b22c147e602791f8a21f010488752eb848a09046e952e9869a193a399c73300214b9e07092e5877e49d2971c0c30122024c31052e19d1206447d052df876a16541c286b0a2131ac408a9108a5bb187411b82350d624b6e25e84bf005d4b667df90910ace425a884c61d0c3602648f247d98c9616aa398c651088a1cc488487d8a2c303a422692d6889311248b052d78126031296ac23106aa09da969c04b009e09d2947c59303ea4a3a968c63103a2092a91dc6dd0cb2164c2ef923aa59f0144281464f8c9e1b5439852cd87ce11bc222503b9cda095481d52bd826a4af2965cedf02e23dca383c6dd0a0a1a8438047058e0a1a7438352c9a4d61632963cdfb1dea05f47e152c587aa0f6c1c3526b8a5249aa961c17102fa36d2960c15702aa1c0295fc65907de119a95ec5270a054aee36f85eb05fe1bfa95cc5290b1a4ade29e858aa56b39ac8568441214d4ace7208e2302ee362a957cf5f1e4e066c72652a18cb2122c34252998cb2125c34247b38cb217a4248867e8f331ecc3dc929880bb4434403401980ba004c033806900320a3c32d86850f320bf442bc35325411e66147865b04620d4413b82fd06e606d424980c480331e6400c92b110ae23fc49e892b0c5a1af41158349255d215e3cc80192562215a950c34306d9215e17e834325411f463e88856a563493c495833911a14abe3298f58a453051c8d247a9a4521ea2956c7d3061d4a9635084e90e01006602e806b002e01b400c806925494aae2c788070f2a167415e85c305d61bfa954c6bd0c5a1c32953c593251d4a9636f82fd05420d3c86682e323f207dc2ef86570cfe1c142dd84f30a5e124c1d84785906a1e12951c6a30dfd4a8601e803f253f404477782b920d54a760bb8cd6a53719642498468a24308ac890528f8bbe1b6c75c527da106077c13e825aa4733ab48d5cdc502ee3d8a8c0c65909261a12841c5df20fb195c3404feb83a23fea7acc70d1ca746ac91c4dbd9b7a420a3ebc8350fad) (q (ReplayFast.packedGroup 6 0x109c258547b87ae0edaa3cc60d0c2e10daa3bc5170a1e2c0aa3ac1610a6951ce3339100a8e301e403884aea8df17141c851d58c4e4752a36c3c30e850b9e371865f03ea16f216fc2e70d520b7aa35c1110d6151a632e86e30b79519e26b852ea8cb0b4416386b0a8c70b5c35854618dca1412a2fc44f09f60ec2a2ec0890159516e3bb8758854b0a94017545980fe02eaa2bc08701c6031291bd10d22be48daa2ac6ad0d4a0b92a29d44f28a3207c3d7886b246d513e3488697289b1caca25d13b0615512610b81d8a3ab475438554478dbe0b82007c74500b61d743e2812f001e0e82a22c4bb0a09510e40586eca88317e43955173a2e64482a1fc6ef0e92211aa1ed26f0b3550ee06980d11f5d391606f80d51c8950e637185c0a86f0f2c6b64d259aba34942d38d74a86b4b6c28253658d824d92a19c6d52402479c414513787a244daa18c80b10d1506e1ca8430a8331af490153c98c5a18d457e52e3a23a15b2723c5c30e09145629e94110a2930de150914e983f05740944b45987e45ec580476582c214bc03981b48a2b14f428a856f0ae615442ae855b168a2abc60d8c2f188e12d432886d7281a0ca45da8b1b023e1b1c0528765031a062c0c9872b10d6307c43447658d8e12d43b38765183f49e43f384cf0a224b8c6344b45a81a0ca435f93ab0e1a215442f910d0ed230dc72391b1221a478c1118c1f16a62d145a68b25157e1b5c328811f014a1cac9dcc1930315307e886865327ca1a4436b91f5183e0f9c6004e47a3620d3c8f182370196391c5a28b25157e047c9bbc0a50319391e1a693e51c8e1b5c9e44c37951e1b5c9f291b1147d14b614d81c70585145629e85150a5a2abc62b8c47176a1b5c0d582a1069e478c1188b6d27ca21b439d8c3705fa1b7c171812b277130de9bb8c688a5b145429e852d186e1b5c5d18b07223e215488693e523622d72296d40d065247f442a910d27c2478c2968231035628fa296d1e3046214b435f93e1237a1c3a296d37d16a5145629e8561285e0ca4a0c851503562abc5418a531452194488f852d10aa1b3436a86cf221a068c556941b2861506662b8ba3160e447c42a910d23c608c49f08b5c8a2b0ca428a91b1185e2db41a680b9069e478c11b80cb1cd9145635f870f10aa217c886873b0ad6478c118943128324f8448c8915169a145c3288514a8332e44a0c8b24a8632a0ca0c8a3ea85f14f4a06542d8a1e047ca15c4b5099d50a607580b0a84f039406454258cba07cc2e054238cba1882a10c0e30161507e37181f510815076329872aa83707d441254198ca20d3439754178336391aa0ad219223d504e39e87c6a773143c25a85310d8e047c9dc541186825032a07c6b50e1d5036150834f0641502e19e94098d7e4cb2a03c50f0ad5501631793caa8072e8c62681d1160d5006367872ca7ff07d417453fd8fb602a29fdc10b02714fe611293a0a6eb14349ba53f78d9e4f029fac11f03154fce0378124a7cf1b1c9f351a78ca6469a9f8c34127df184c8f553ed8cba1b841d785baa7d71b3c9f253e983a21b142ce53e78d862eaa9f2c34d0e594f861a693e0a7c70cbc89053e18ca61cba971c6df05fa1c0438286b30b86317c0e892e2a7bf0bf41b753dd85d60b8a9edc2fd0d921c029ecc6d110794f5e07881b4a7ab0a8c0fb53d3866a0cbc52953d18bfe1c329e7c46d08694f360e882bca75718cc9d553cb871e168a9e4c0b9183d4f1e5c4846f17214f1618b86b0a787481431053c18e164efe8de872ca77b1f9443353bb8dc21ac29bfc65d26fd4ee626793b78fca1fba9dac087005d4ece31a870a96cb194c5b2534d8d824d329d8c6e10b814ebe28884dea75b144426553ab8c6a2bba9d4c6e10b79458e32a9162a74f170c2de53a5885618829d1c33b0d821c3a9d0c0b90caa097279dc18f03263cea9cfc74910a94e7605c8655259913861cd84e0a49709f4175924a8a6312d4298539b8d6a4c3a9ccd399176a0cb45f7539986760cd45bc539780e201d40da517da2fa0cec19b8b1aa2fb2ed419e8ace863b05b40b5831d22f94e5603784b0a72705a418652738ca2468c237927325994e463aa873ea71f1984310538d896a132a9c5c6d70a1e1cb488e856aa7130d2c4195273833215b228ac1ab0d7e0cec08f870f10b6215442f8797221a1da439d8729031a15ac410869501b6145428c82bf24e60b0a9c3c7d10ad54e163f3880b107a133c15786eea48f0f34106924709011c4e3168712a7070244065538181161dd297dc3f325f5062642f876903114dfe1d78460a6fb1afc36b850f26f71ff42b5512f86a244ba9bcd13b0e594dde289856aa30b216c1cd91848ffb1ff43fd9219221a446a9bac5c30df94dce1c7862f0d8612d426587e90fc649e43ef859b09ba4dc62e1839b0b754dbe05c8e6ca6db1bbc175836ea6d746f438653698cbe16ea9b3c1c303b14d9608f833b09a61c349b1c7eb10bd4d8631f8620a6bf0dfc1d852fda61e11bc97e885ea6bb063c26f535b8e1a48cc18652ad82d24ab29acc557264d4d5e1f185baa6ab063c7a040bd846602f413b43a580ee12ec88a83a50a3e140428193538216466a9a8c4c91e1d4d3e1cd8460a69b0cec386534b8d7e4c3a9a4c6b70b354d1e3f68846a68b143c35f84b509ba1c2c90c87eea6870d2c14c872b1076219a9a0c08f0185) (ReplayFast.packedGroup 6 0x44342ce91cd0b8628f432b923b0b7628d427586510e0a442c1758695057953dea7d8a432a6a53ec52186cf09c228dca6691cd0e5228f42fc8651146a4fb42e18a3b0e16217493c94f70b3953ee2708a3708fa28fc31c83410e4a28ec42591cd29fe28f2425c7191472145c367886b10d249e43f3880b29f6212c2aa8a32aa6b219c90c9533a23e285aa98c5e9247d475e51c84d708fa28fc31c83410f92475c3648235145e28ec520850903b6285c0e88513204d54aea9587050a5254be295952da47e1a26344860d0d0d54ae2528575094645e4382550b8e32542c52155298c76127433f44e189c2157451a948fa5de219c90c87192a52290a41fc591107d138623e8a3f09ae158c32c86d71472523c521952910aa4434394872d239a17e41a28a3d0dc6138452085df0b764d161cd9344a91f135c23e8a3f147218e428783410f921c943648a2f0a7a28ec28494f7291e076c8135529a99a4ecc50b55278eea10da270c5130dae533439491cd0bf228f415086e32412216c3f8880b29f61bac17585c305c616ec09584e0aa4b054c09c55238d5e14e42a19105064d5486385933d0dd5547e2d486eb07361434280551da3ca4462a78d4f10cd1538e1cd846d08c14a963f68854a3db153c1ff91eca3bf12ec280510ba3961c322e8c55d10fa220425d911502d6479461b447d88fa28e438c8a430c4e53343858855221a538c322847d14721c645218855221a477c51b85d10d4e220443e84bf221621742af881d0c4e0ebc9f685c30cd211b49bf9425240917463228855221a477c51b85d12a0e4a9451e5507aa0e2152908c3af0dc21402885c47d14721c645218627146a547435787191486533443e8881097613042618a3725de219c90c870d0652484401782352215547623e8a390e32290c31385d1146a53348d7951ba39a4bbc51e92a5146d498e3a19262aa2f1b7c88c52a58b2630da43fc5cd0dd5174623e8a390e32290c2e886450e52533443dc627235d174623e8a390daa1b3c36b8a3d1482526451b447da99a21fc43d92a50d2a1b3436786d7148228dca8b8a430c4e52d442e885b10be49e43cb873b142e28ec51781d1067216742d182c3057a173c2e8811d0992469423e8568aa3312ec61b5517854221f444086c925ba544a952c6450e5221ac433886d103a486439d94b514864a9452086c906821c84311863d147628cc23c85690cd214342e185c50dfa1b6c51e52a58c8a1ca44339219296a290c36786450e5221a440592a50b9a28ea952c6cf0e3228e4a6692a4a9ff12ec2c994ff186d54560448322a9ff1b2452086cf0e3228e43648a410a2e28ec51786a30dc2533443e8881068250448dd9513242205ac11a8a17005e18c40e883ad0b76170ca7f86eaaa270d048f5551183e600baa4cc6a10db614842ad85050a0204dca4c950fa21e4d4686c935121f5391e15094cd05fa209417181ed03e6285c51781d914760744817859d09de391aa86c5df1045542e31a8a16aa1321a440586eaaa0f44348e655058ab64672a81c1f705c154061fc8460a9ff52ec2ce54fd8ab64beaa7dd4cd0ddd53e638c8a42a9ab52ec37553478dd64d1c2d447198e325354518855327dd53de0e88a16a7df4fbc39254d5945e154ca6a94e98656285aa6ad4d5145e0a6451d871923b628cc1c786c914821b3c2c786a1299a1c9431c8a17147e089c0e885cd29ee201c2d04719a9aa28ec2c786c9148228bc35094cd06521c6c38c86cf068253a450b8a310c62089c0e894f7100e1e042ce824b0b8617342e3827d147e41f451e54f7a99a457c3a48311096a059c51b855b0a9153d63958605061553ce37694f1901620c2a77c6e10b755356a6a8a3f29db18e4a7354d5a9aa53ae2a98722a9ab4d64519862929aa290436794cd0652539c308871d142e28ec2e683411462089c517829903a253ac2ce84b3100e457c18881670a9953ae2c7829903a21dcc93c859ca9d30d0451782991461539e2a9871ea9cb50c439554d58aa65352a71d1cd147953861b48700a9bf166c20494dd8f9e203a89fc39907ba44faa6ad3590e3e188c5198a3b071e285ca668a2f03a2168c40787eb0dbe53542868521271a28daa6dc2af0e91536610d81dca9ab1bf4a6a94d787ba0e62a6ac6fd0e0208840ee9020a9a70e7c977886b0fae110aa68c2eb0a1a1c02a67c7cf106d53363638a2ea997191431484790cd15326113830aa98f089c50b54c58b8609f433554a98c8a1b3c2e694a90e55530e1c48438a96f52dc43554c18ab61402417c805105d510ea218868a97f52ec37654bd8b9a166aa5dc805109152e62e2859aa96f207433554b58c4e4822a59c12b05c552c6360832f0e1952be88e8728a95b474c39454ab8b4e43faa54d1d30cd1529e0d18c50a94b527c0ab813909d20b54a1a54a38bd6006403d54a1894e12c4074846aa93f043408794358dea1bcc35841338052008c099943483a70ae40e9549d821e0434358549b810e038c3ba549982a20492a4bc22f03e2525632f8272a927055c2798138a923183430b8434887710ec3088432883b10bc20e8620a91f0a9c11a8324a91b048417887a70eb1522e0ac8124a763142429b8075276217d2a44c6130c3e10daa43c029004a05baa42c6fb0be511a62bd868488c7118c23454838ace43eaa40c0f5096151fe0378534a8fb)))) (q (q (ReplayFast.packedGroup 6 0x117499140078f821d1400383a0ab2f18ec21c40c781220984063517587a211749af4d8f81ea45d2406c80d1b1e05d46cc5583ab0606040ba8c70ab2b136c6695593900a2052ac8c08f23c9563e673856719c956362b38d38ab17034464d4d01994a05246805589856e051c0904c178b8a305aabcc59317522eb42e48baaa50b55e49428d16ab0f05340a28cb4ab0b038c04380c2ab0733840b98c7aab03008c092557b8e8a1ba4abd557f8b2e5122abec15d0a6d555e1ed83949763555c5d8557b8f4a0bcaabcc20704023422abbd57702fe05d46515577995605c4670557581ae037c6405573885a0e5aaa0d54118f605f4655554182fe5502ab8c01b00be02b2ab7cd6d0ace35d2ab6c087018d55060c08c6c9a37346c69781fd1a4d346e10582011a3535ce1ea95409ad735ac2b38d72aad732d42b38cb0aad333f40b88ce4aacf207c3d78310aacb54e46c054a98c4a52a2a9cc5932a71558e2bf871eaac30564094555f861a55760c3955b8ed21ec2aa5c105024d54e6a9c954b2ab317242e68a9eaaaf17145d955558b2e0862aa9c5c70b923132aa8d15f0f29336666f8cd90572328a93bc0dd24ed332e02480451995553e6c08d770dd234faaa6c3e30be5552e2c99549954e171c55053158c5e0e3c98a55479ab213246bb4cf999f21324680554588ae515aaa1c595072955062c9859509d60ed2a9fc885111201eaa9ecd771ae2159c683553b883e0f641c952518d4a1ab49285511807a5442a9cc5932a6f2a8c55685c5155154c60ad8128a8fb164c03280630be1321e643817d196d4cee54b85c51531357e077947c99a34cec142429b81de12a210cc21903b108a63628599057907866af8d7309b633420dec22903c2072414d81bc90a711044295511820a02248f254bd8b2652be03b80750be1518e07a84aea5bf1914367872a8b730f5c2dc42dd808a0b74719522b8c1a184c13b493f85720494712491f82ae13cc1c2c3d50a650b760238e59059e397c16e80491cee45c4712891f1d02055c27983d50a66443c37a8e7103ae0e14744491fa2e238940248e77099239c41e8804909fe39da2dcc215245513fe1bf8394870b395415c8599127d0b760238e59009239dc1c2815709e60f54299804d05ba0b5c16786ff0b6e4b7a27cc3f908cd0e160238e59009239dc650838509f213fca3143859d02011c72c80491cee0e142db85b91d120b6416781f51cda397c374834d123d0e160238e59009239dc650838505b20b7416791a102710e1603b83b5070a0b74a3145b98b6e16e437e536da336518a9a2c2a10dc60b8a18fc2a7046a0c7a952c47908ee2cf27b2cf651b8e05dc759521d82ba048a8ebc6b7297928f607980f506e1212e07680f508691ed631d84a101d610da2e8c5170d9e52bc2b544e19c9e3ca40d08fc488fb03949a0433f8ba228dc36b884b14861384a66887d110212d419f8329142e18d4a04910b10b6215430086410c96194441e910d147a28d414b872d0b260fe41a286e30f6a54c4425847d147e0c6429f8621223218ec36592a50ab11ed637185470a961304261816d2a22210219fc4e110fa22048ad833f220e05ac8f585fb8c3e08d490e8546867f174451b86d71096290c27094cd067e154451992a50c6629049e0870b0a220d1442d90fb101615f49b6433f8ba228dc36b884b148653343fe84e1060a28e42ac937d22a2143c20083f308da0cfc2fd92ef0e5228d42fc8641268a11822fdc5d1146e1b5c43487f1032e14c219fc4b50dae1cb49e0886910ce17ec31686350fce1fc490c883b0996133c26e870f078a0de41c882b1067e1ed43de484b8ba228dc23e8a3f0e3218e41a087c90d921c948eb86d714762904517834510961cb2a99c3f30aa2152aa98d50b064d47b635791ecaa17187c11a823722054a962e88a3709c211f451f887d11024a94294852b247e542c34485eb0df601ec0d994f6aa1711f451f84e10ba228dc9528529110221f4295923f094a16048bc94f7869e0dca952d50b0e32290ca66887d1102526425284a3092645e47238a350e0a06c42e185df0cfa0dd451e83290c9a20fc952870ca933162c0d881b31c8e17a488ac68906d21c12723d17900f617ac3824687871e537a224c5210dba1a1c25284a322f21c0438286a10bbe112428046878c2e18442c586850cfe06c4a9845d19c8e28e423e8a3f293228d4249865909c244541fc816d26fe119c1d280c301ce01c407286870ba2162c37a85f2a93353dc5219499147a12ec7238a3909c2533497d8a330c66546ea83870aa93312eca7b8a43293228bca998855221a546aa4cc6511c8e28e4a7b8a43145e54cc42a910d0e521b3ca4c8a40aa6b0fbc245937ea393472442354ff87e6151a723ca2f29ee290ca9994cd10b62154405910d239a28f47238a410d9e145c39486eb0ca2170c9f68a349c8f215488691cd147a1b8442e927929ee290c23e8a3f247628d48d18345147618b472354f788fa28fc31c94f729fe2902a7dc21903b953de1a086cf0dce1c6423e8a3f09c253dc8e68729147a194451a93ed0bc21f241d786e10d42484428581570a6d53de517847d147e18e451d884b0e49472e32891ca89c328bc2708a3708fa28fca7b8a411476285ca7d8a430c7253fe36483410e4153ee31881d10dba533488f833910ba216c42a92790f2e) (ReplayFast.packedGroup 6 0x5b56013802b02dd4ebe36993aeada712641ca56d187de10da8c6c63b23195b3e3708eb8ad9b1da40c556cb814a18dc12656c987ce1042b63cee91bda05f47dd56c58c6e207ab61c1831f75398e79b81951cc548563239214ad83172433556bf8912119a8f6d50b23da0c92b5ecc6918be171c63256bb8b9a319ab5cc81d0cd95adeae180acad6b1d2440356b381da02c2b58c60d0c2e10c21c0c381072d5abe324866aad5b39847dd81951e6944c61aa9130ad57570c97856a980b61f8423f56a78da614443774f719dba3dc40bb8de4ad4b01441d6802e8427084c0fb53578a660e149ab56a381de4bb2b50c27304e21984991569f82ae04e2a4ac1f529294ffe37193fea437486c30f854aad3b1abc18b854cad3709cc8db827aad3314cc0ab816305bd5a5e0fb82dead2b542c8f68326a0bb0a848d884bb02da130442081ef005d3b3e82e8ecf09924142b49cdf31f025a4604480aead1f08841eb85f6ad1b40741248dfea98b07d437182e705c2170c17586ec8b7b197c13994c50b795a2e1f9863b06395a2613e8688ad0f18b435e859cad0b0fe418e568387fe00bab40c4c107fa151ab3fc6590aba119ab3ec5cd2cf7510c96f54b78c8a189496f85cd296d59e611292d0a463197c17381f50b8648c2b3bd36b2cc321543029660a4fb49f495356758bde0b9c1eb83b0ace7447c8de93e0834b194c05c81a50e5553f625d94fca43f1c94308921ea9e753cc33554d38656534aa8ac0af01165452b38c339044a09fc88f92d110c31e24430566f8e0a1604344536ba6d61caa92ec4a324b959b6a58923327c54e4e14c832d2725532614c832b2991534e14c822706161ebc3d687850f2e1b140e892d1057a09f4175836ca7630f8c9d854a38bd2528a001c3c1000517ee11b85fa800f0124003548d828e52329c6c6bf2719437e36790de826701a4099544f8ca2534a300c601289d4936026924cab63051cad85619884e5862b08c3fd2c210a6e20c829a837b163c0de41d3840a074aa42c3e329090e962ae83a4acd7115c98355cf84360762166c1612b9d05460a882ccab7f15d4adf566987ba0e4a8ebc62523ad20fe326883ea8bf0f4ca2f54258dc65092a2cc0cf28b150ee06a943a9c8b0384722532b8daa4caa9d5c62727554c262ae93088fb31b543ec48298daa20a2131c21104c5209636f882494630cfc518565381c6594ab33c1590245031e07380c685bb010c16e556d81c655b2b32c3db2a854d7e1e8935ea33f0f448cf51138b22444c9005663a25221843875661a2be0c2ab2fc5f90bfe5132223c0b90caa0d34395886b0f161f5c12f8609088d59761f18536acb71a9c2a65243843a490ab2cc3e10cfa595e10f85f6acab03bc0585653810e515c3dcc66101851d76991800f8cc24d02001c04909b6003c00380030eb91d2e02281430e85003622080d50e9e1d2c3dc87510742003405d565181d2115c991564f8c22119ab26c66108c9592e0a78742ac9357b4092564781da4bb2b22c0e72681590e30c861f08d559063a695feac7f03bc213945cac7b1b742854d8f843e363ab1dc097012a1882b1cc0f5043e19f414a563781e612c2b1ac45701d212a2b19c65907de58c631d8620ac5f440c0b5802ea49b054c926562d8c760fbc95f962b84c258a6073884488130f9c20456278d924d62b12c6a10d4e1c02b11c5030dba20ac280547f87a60eca13cc07328fd09c613c861904e10976324825cac431c8c39286c90819587e437872eac3b1b04885561b8a96153425d8562ac3310a404491bf2b85585e2ef870489ff1b94283443389fe10cab04c85d24f2168a3b6c2a1069e58220d2c76d034952e631294b8ac2b0394991476d8eda21b2b09c6a705c55846013802b098205bc2a6560f8d460b8ab06c0eb25d9582e35386a124ad582617e82e2a1d3189ca5850df8d6a442a73fce7f21d2110486f56078eea10eab02c6570b75580e88692ee8fe70e7c2e387f2ac03466c08786b0a26f1d143fb851c8707118c89b95df07061974233546b822651aaaffc07f019e029a3aec75d025d57f601c83c50e8957ee1ea807aaaa7554ca5355f98092498aafbc45d28ad57d63e2805aabe70f540b084eb0aee14baaedc74f014e10041c9526582ee020406d92652bb519de33b85f6abe30ae417b55ef8afa058429b55ed80461dd2af5c1772bb157a61eb83b4abcf10b405655e582c61bec1f18532abc703ac05655e181d61dd2aefc37f07a20e4aaeec3db0a5d576e06d8407014d576604080a6abaf0efc1d055d5844201eaae9d49d0271574616a82db0d610b360818138858b0b3416286b0ab9f0f7c2c08534a8db0124a3655cd8026006c03d55cb82120492225c06f00e614da14dc57908960a6aae4c3810725571e11085f2ab8b19742de55c38116023431055c189de56e2adfc3df02ae13bc29755bd87ba0e52addca61149e0cbc55255b982ae4fea9fec3c501aa101c03f93fd090156de22684590c410986130826b0c4156d607784192b67023405655b181fa0ae409055af80ea01dc2db85f4ab5b15cc0da55ab82ae13bc09c55a98e82569e3d382f0ab4b01d403c839500560492ad1c02d00520e54ad0c077024913de01681d8821f13dc0878138ab3f116c96b559d82ba0492acdc45d076145a60399168ab3307dc01280c283ab07ec0db81d48f83)) (q (ReplayFast.packedGroup 6 0x1b3c920544182e23c22920c3490ca608aca264de986964de48a34c4d926e51049208555189a2a545eb8c070c7246ec1a782a1225e5d7c5828b9f16b2029419b834d1bd1510649b92410aaa2a546038b9f023e0a64196816906960c343d887690316029458253bfac7605ba89ec169069644f439552498d7212d42888749249117562e686250c8a21ac156881d15922c8c13f866a855b173431286cf0d7221ac43485d524f2202c2ce82ad0dd949066a98c4c857b0cac15e45d58b9a163c36786b910d621a493c880b2e1220f215ec299044e1b3c2c7863103a21dcc34d92790f0a1e7489493e925a2093c15e830b0baa174c06c82ef06924cc26a9c6390e4930ee1888c27a2be201a611c8672272532232ac65507ce47d24ecc333241a502249bc9370d9e2e9c4ec8345069e308c5ef49db851e09c24eccc27126e2e9c373834b069a2f7c5b091b12a962a7408f89d90a1230ec2888f0893b3276c8d8816b13b205b48f286e72881309e49b924117be2e9c36786b90dce1cb44348a9d023e309c2848c3b096a14446a99384984f54d49df8b6123c644cc613938326dd54d68d893bfaa963be2920c937174e1b3c611ca9d0e5a44ec9c94b5b8b8e218a49bc937069e24dc367834506a6490442a8c2316b6297a611c6b918454906886915f0e5618143298a392f022cc261ac65321bd2d4608f8b5096b7502c56d4b5190b61f9c2674937926e1ae45ad9241069a59dc42d88550fce202c8868c35067e2d44bba8b22986b0a8436786b9298a473461a52418d9e1ae49df967696b724dc36786b92a6a0d2c1a68bcd166212d42888b5b248154d636786b9277e4906385863515b6308e38586350e1e0cd45114b5b90b621543f8910d2e95146e35c851b05de1bba4e5d6812d06151a49bc6e50d724904150925b16b60d3461185612266552cb3b885d24f224dc19f8b23138b047c7874937a26605ac0b686e7235a51048f288e3126e27144e586352ef1510637284bb0d964462611c34d05421b3c35c967710b62154405910d2efa2d24a6291cd18452d6e36792410dca0a8492d86b92cee2154a20910d07f215848a191330e564b7c900855902da05ac329973f16ba54d45ad573fa35a272ca5391e52ea159de385870f0c6a2b2419d8a22a8831b3c42d885510164434bbe872b24025cfaa0ad41510cd490636786b92482297c5b993a310aa4434bbe8bc528820d3459891cd235a2f62a20d4412781490636786b9069659dc526833502d21c3c42a910d22be4902bc0c3352eff05a4187577d8ca21ca2bbdc5c70fb15cfe367973f298a308ab76c5912dd95de62e393e88b5f192c2d7567786960cbc14c965f2cee52c261acc35152d5dde898831f03ed5c3e03a82f92e1d30d635c8ba1186a5dd608f96d6aee717346255771866a1c3abb7c6d30a2212d43f8880b09ba4dc44315663865e598abb6c625103d5dae1a3966caed30394062576781e25d8e1088294854b5d8c5c142a385460a92bb2d097213e1ba48355763974611c45c65761815e5a44046854caebf5954b598684aebb29bc1c78a94a46718e438f520da4664832badc07307255d662ac9142aeaf059c89956e78d320c2a02ed2df00ba5b9abaad4d707320f6433f57539e1a43e426490d6aea318ec8e0574f9f3a05c4786574d8ca245baba5d1cd09ba2f641cd85ee8d2f44e434b574990ce1caab7cd1bf2df21532ba3d10d25bd5c6e3718eb8ada3122cb8d96d09e9f3f7c7a7818f1f315cfe329973eae8b1914313936a8c0f1eb430357438c021a6c41e91290c0f21a4a7a46018c0e1802ba0c11f1e195cfe3288b48acc7598c89051c18cb64702b9ed09721161324777573b80fe033c054562dac5a4a82b9cc16d02d64792b9bd63b2de95cd67f28f0d02fa3852b99c49b07295cc618c86208d2f1a5c41d5723896a14443699722adf3130426196f90c415b4631d848b2da13f0e7348f3d032a3f0ab97c48b07de10d2b96c3d9073136b60c18daca987026ca6156dfacba0f8cb6f572b87b60e628b3d16708115ca640e8800ae4f145c35c96e70b9a5c9c93c8693109e1baab93c6b9071e4c4cb73572581ca2112a67d4cf0cd95b5e25a96d6ae470e7c26e53af896a4ebab90d69b03de47bab8fc1ef04e55c761f98436a7b316449ec56338d5658ca96ec6e525b95c6ea4d8464ae3314342655717ab8602bab69c4372da610e2b8ac61b0d615c4e32e85ba8d2f181c34b830aae230fe42a545bd8a421b74a2241f183e216f21c8c59907215c3e09c82e2aa3b05ac2a1951cae1b1984233570b8db616eab84c6eb098a475ab83c04f00a21702b60c6432d815c1653a94fd151d5c0e0b391b08fb71f6c23f41bf837e07dab80c6430b921b442d556ff806a00e426951378796053c89b41098212049ab7ec1672df70fe42ae854aadf308cc117802eadef11c420456f5a8d605ba988d3110b45166e318859aade71fac3bf56f189761ac2b77c55b23bd5bb632691f4add7059c18848638d72218ab53c6b92d4d4eb625a93acadb7191cb6d56e98cc20fe431056e7871e475ab72c1f505c15a3e173968f0bdd5b8e330846090c71b4c43156e180ee5b7e03a85f6adbb18942e68668adb711c433456d98c8e1734312838f08e2475c9d3c82f0cd11dde3c5881d04b619ac0ef93a680231ddc00856d78a22133ab5fc3ef2d7d) (q (ReplayFast.packedGroup 6 0x32cc413846d0813170c20494dd24795f1e31797ba874f1b8432b93ed0d0219fc2dd8293074e12a2a63c22b298d54a624e8437087651e41f895bd2a51485e1f9863d0aaa485abe2c49d0d095ee603b97b8af770e3cbdd57c390ba1f34bdd47a98f524492be0c06f095152ee2e38bc529764aaabdfc3f9228648442bd937eaf7b0e641c3516787ce459abddc46f08115ed640e97b4af7301bc25554f18c861724a7857b78b865e4abdac64708ee19a2bd9c6430cd153c6a7892aaa42b18a490a56dd8c8e11dcb6e57978dc25e5abd8c4790c5219b2bd7c6450cd13ace3288eb2af5b11dc60d57ab8ffa15a29e1c6592785004601b801103a95ea61fc855d0a9d5e9e329822b103d21fe35b887eaf4b192ca534bf588ee11e45fa4b7f88f22dfabd1c331149d5e8632885d0a90b0884a42579faf3e2b3c1968a28af3f0cac1988a52a43f154c90f5789893a5e22bcec5c9107d5e6e31c9180af3311e4a545797875e142a941c6590c764a0abcac4770ad15e4e31c8826a64315242a586a126415e46328872aaf1f3bbc756817503023a7ca2e8da4af1b184430b8680af170cb459457898c7632cabc3c17b1b895e1624e8688a7f309fc9fc5783866e5e06112827f2d955dd631e85550e495d762ac8546aea3597c9b553bb8b264eeaa77c65f29dd2bce52f8af317ad485e90b871eae9b46f4389574b823e0cb415f57498cb258b2b84c01d2e111f4e3e9830aa3771ae41c791baae7f195cbb75713ad4a1702b6bc6b92dad5c260308124ada301bc14a56c580e25a829cfc58f273e1c4ab41c3a9070d57d60af81b49847308c96f53bb89764eeaaf1c11f0d3555461f98555242e4c12a6ad5f52bad4f761e984a8a6e30f9c334937108854f46052811f1b354f2e987932fa37a4bba924c4bb0a9e49248ce41f1845e07c2945d13924324f44185524987e615628ebc3e1095119561158654a3771734a6a91d6a2db552c09382a906413bc61138eb387ce5b125e6c58f2d6a48f25e2c6b9265d2bee2e485a8939f1b3c9124937851e4a822eac159036902ae49b80ab139e17547788afb0c8a1b3c2e691c910c52bee5448bcd172e544ca088341023e08d4aa58eb315f5175605589cf126e1b3c778916d0baa0ab496f83452efa0d3408f8bc52822552c1a09131063e3acc55d4bc595e62f14591c5552285175649b80ab139e3bc45b9951304622c8c2ea834d25bd45b649b80ab139e3bc452f8a4d2a260ab411892df20270d345184ef181563bc432286cf22da2b241a5914722764b7a778c9cf015629341568df586964b7a5ddc5930bda36025acc62504fe4fa494592d095d31b8cb8949d18112578a4e7c937139e2a545828bd7069e50441508341225e552c5ac8b9f023e0cdc1a68ee0939f02ac54a8b05173e0cc414c86cf0c8a44f234dc1d127d20af694882c281571a6c15e89370156273c54c8b07181645ec5d149cf939e0d0452f8af316e5273e31c87c90d46273c4e8811f15e6544c8dd834f282244bc11a97552a96076c6268ae915760e3c1a68ef095e72b6c8bd8bba93a3273c3e486a30c722dcc5648b8323760d3c897838f014a5d54baf8b23069a37d24e7c7c90d4618e452f8a23149a5d74a8991bb069e44bc0e882352eaa28c40ed834d202502ae15e893701562f6c54c8b072a260d3c1a08231046a2e8ca018b5d03b60cdc3f7c34d200d02ae49b855507e618f46a9930d06822dcc34f86a114be047c2a6954b07e61fbc5e2961101562cc499a80b91c4102ae147865b104e1a14ade84a1015610e23f7c65909160f96b68910f08610af649b86b907ca27444e78a99160e0cc45d1811f057a45ec44d84b31816059c1f985550a990f96367858f126e18e4b418d530e3e0ca435083e50fde5c2408f82992e92492457d914315e62266328913c8fdf24dc31c871f0d461a8434e8d5306521b3c2c786b907e615340b38899023e0a6444d93cb15f612d4288883b107a1d243f787ad0f2a137c18682bf02560d149ee53cba2862bcc328916d869645b49c9489b8532089c0e883112aa20b0a44cc9370c721c7c35083f30a8e1b3c564889922de158c32992a1051e2c8a44cd1432e9a2e321f2c6cf0b1e1ae444c889b1446293415e82270c62074414c84b51512450c53e86512e7e0f941f991f514de201c9e5573fa28629f4328854d02ce0d2c8b68310ad075a0cb9f832d06622b22b9fc9370aaa1ae4b9f811f05325d24574838f06964e4c3d787ad24f21f9c3cb923d09aa1ba415f5749823e0a6435c81d105861e548af9146ae7f24dc2aa97098d722b245c182272a6a5a263d79146aa6b02941c786312a695a0e49b85550d7229bc5118a4d0c5e07449e59677900e457caadc34b299154d693c87cd0f0a48f420996cb0b8611b4b4452238cae1b8cbb74eb383b631360e883371d651a6e49b8c4d06821a6c5ed8a99160e1b3c6f4469b926e0d0434d8bd699670a3c911469b926e0ca434d8555152a2c145cf8c07014a047c642c169228e556c0c547478c9645ba34bc6972e911a6e49b86390d9e1ae438f8a95160a2e7c3508227023e0a6434d83e50c2e0fe41f983812ebe30846038651014a18dc6cf8e03190a1d1c60f883d098a383a34dcb9f05322a5408f82270d9e1ae4373854d02ce552c18891292a6a142461984b50a2232cc34d5535a2865d34610544d8532) (ReplayFast.packedGroup 6 0x8c44ea8c250ca2275c147949518a61b5488549d78d820ce431a8c55223e442c42e86d5103a48c462949d5869a2d7c8d88231309e31645848635068a275c4ea866130a205b40b591e5181a3154322911f10ba215440e910d2462602a606ca9b16120d14147918d04e63034b488c4f03ae02940e88dd0b0a346c4c2885611871614633082310d822c2419c863513ae275436b816d02d614f48f2985118aa1914885585195362c24147918d04e63034b488c4f03ae02940e88dceb09f45741a68b5eb09b1b1c08f82c2b09718cc9a65849900e44348e85847811200baa0cc62d283161161a98273263604d417d82deacc30d2c395565facbe5d44b30870c861f059c18754078356501a3f9c64d0fe54d6e2c7935ab087171c41f53478da60e7c3269346a4431b4c910583987ae0eca045c08b08695eee31797bb2479127e2a883f3307210e424f92ecb083156c86c583fa47a49e4427851725561a4c98a583d82d20c42a8fc6d12a3d60ee31d849d30730fcc2a884308117022c978582fb05e48f2956c347255960de30f8430b06b570c3ba58338a221b4c9b9583185ce13729c6c34d06962cea9b1c38f26964d8c9c653478b8e4d1ac17d26f269560b632c8460b0570d24a5b55a7849e0364125424d81c2036c126475fab4e1d7ac14d0f10b023f9ac13c51701556096ba691ccb0470ea423056cf8cae5b3c223c5bb03be111ac10cbc129fa2f4ac0fc6510ca62cb2a60c6a10d3a5302c0ec10502dd48be0a581af245e0bc2c0dc3f92cfd606636789cf286221fac0bd0b703323a0a223c39b088d6056954981390aa60468af910d069648d2c07c6d7152160368de872eaf775374bdd542b8a1e50aac02d40b300a2172c05d1cd18a560261a4872eb00f153c2b9854c92cb18244b25805867a54d2a12c3af2f2e4dfca1281372409600e0528e02a46b1cbc396860524694d6e1c7862f26b560062f98688a8a312d4a2857ff90d64f826decdbd200d514628784caa6d719441f39450a6b711bc8b34695866a05a49b5869526b55ff60528e06a3bb18941c791dd26955fee1c790d2aff31914397425d84fe0972bfbc5c5107d47768ee96f6afeb171491e5271a4e248f2906d40b02d24832bf2c347061d5f7632d918caedf5dbc43457db87e6153abecc4350ab15b96351869d2dc95dc69ff891f0bdd394e329822b06920cd472997708b5f012402385aea88700d401c84d4a67b4cd49b75329a67a4d2a630c55122992fae31d8aea97d3189c3858855221a48925f0c4ef0a112f6636886270b9254825e4c55d25f52efe3679443139d2dde2e485c518c12cd603b80750be21c1256fc5730afe15f4a4c4a63a21a4f924b2c23f082113765f084dd17d625945ec8a6316ee2cd42ab8bbf22f62b7a59ac4dd17d62f245bb896517b218e45318be10e4a0ca456f917b03a218c45df97892a522cd404d93e1044a21ac3c2824e97cf0ab44e74bd18a424f6a5e4cbe717922efc4b28bd909ba2fac2a9961117c20e5c9944bc992ca2f6426e8beb2c4e2fa436789cf10d253f45e885112fb9259626e8beb17921b24986896497932fa45e48be70c8a5fd42e84bc992ca298c0d585d12f42194c5e4893716692596bfa8964af6f273cbacc479095925965df84dd17d6259426e8beb0ad620043ff87fb24f2202c88693e1166a5d645f486b90d9e273c37597b717cd5d6626e8beb0d92208c2e1923d17c12596286851727b62fa226ec96509ba2f649a78be905fa5f9442e885f24f21cec2b5850d0e0a2ddc2e18be127d22b7a9a7c6bf0a2e1b3c9bd496589ba5fd45ec44dd94c625945e884dd0aba2f2497788672432502c56f44dd89ba2efc4b3c55121f92596bed84ddaeb213749a58855221a25945e483a50802450c89996d507265f642ad84bb26a245c4a3049658ab612ec200977d0d9a1b3c5f485210b7a14048b895df26a113769a58855221a2f4426e92ef179113765e8975926962154886855d09ba1b5c9128be7092643c226ed7590aba2f449a58855221a25944b3846d09ba14342888be929325fb45f344dd88da5d642ae83f917a212d49a58855221a216c3f886d70e521374320934e876b0f541da5759a696216c3f386bf17b25d645e884b50a1e132c1c78be0aeb32f649a5885f0e761c24bac97f58356298a117c1ef045e09cabaccbd92eb245645e4575988025d62bf9c08f02dd5fc6998820904161bb2bf7c55f02a157561f095d4afdb1b5c91257eb88ee189c2b487d10e155fa617e86df0e015f9e3678728afcb1afc9d98adeafc7124ca4c57e1870e0f64a5057dfa37a4d2abeec80b10fe2f82bedd4fd177d5f662908be90af615f428f85230a1a53f45df85530d9e1ae44b2896717d64d2c42d88551016443437786eb05d6170ca968be725be0d141a6837326362cd2bebc4bb26115f56364871eafa71be427486b0afa3417c76984c920a55f3e7e68fdf09923ab28b5c0a50c6e45aabe6c0af2d2208dc19253f380464fca9c7c231271d5a1eb43926f0e255f1631d97c4aef318c4bbc57718d7e5dc21c8c3c907215b0e0be96c2acff124cb3f400d877e0032099c06102655e4636b9790a80b1b0ca0245af8daa16ba2dec55b0b795cbe31d972ea47b1b0c91e53e98c624fa29edc6df27b5070e0e18218a70b1aec9c257cb80e217da949c63127d2074494957c9871e))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c35286150c3a1ab4307869f05fa32cc1a982e304ee0dcc96080e92946558c0da587f8d4a1a7cc3f86fe9987171c2e281889923330c0c78191192162be352869f0dfe1c040ae985ab1031a942c9869f31021bfa661ccc303363252c56c03d0b2e16540478105005d1f4e11387d2b15762ac6ad5437a86e0f3c1e68d66a86f50dc6ba553b8b2a54eac55cd6d0b4e348a694cd291b01582631686bd2c121c4a694cd290b4e358a67cccf9194962a66c08d590b323462938c6c324e1629e0a69262b14b1e241274c27a7d2309ca6458a381da6286ae68774b13f0f8cc4b589d8d8660fa94ed29d313705f40b98ca2b1330884c3a5897843e37426a1c6150c1e0d8c3404d418c2a183c3424c7b98f635042038d42a4e318b49385547aa8e32fa660ccc11926065466b5895842a07da94ed29d1949528e92886a50d5a0b8c17081530c2a183c2c986850d020f840798215294617ca685c2050412342a699c5930b2e34cac38c28f30e134ce148828f03ed32b66888d33057232b268fc353051e0dca684cd090b32347a131c6a50d5a164c2cb82e304c65152c49c2b92919345615c8d14b1231a7c411522f81ba48bac47c6a50d5a0b8ca2a83533115623668c8d3104863232c45c21523f162262c9988780e601c42f858398b261654c1c58858cce34c2c41c6a50d5a09a413282e0b1031c041f192e4ab23042cac8587f8d4a164c34f85ed042a1c04c3ec3e30be161ee1a98372b0f3112cc3bc3df095d2d661128b58b0eb0f846e858738c26186434058718cb64b52c37cef91da6095c712524587be4912c36cfa51b8a090c7d8586b81562752c34c11f1651619e7f290f90ace43bac32c11f03a23b12c31c02d03e60eca8ccc6f92331593e306964eb0c300f401d803f1d8a374c0be8fa4b0bf0ce419e953eb0bb609c377514f8546453ac2dc5e90bd601eac2ccfe502fa05cc78681231f39615e2448462b0070134bf3ce851ea606547f24bd98d6a2f62bf2d0f121ca110474354ff897653fabdad1cd09b95c2e03280610a5d513e1f3944eabf738347ca81771e0d52ee364930ca19b1b4486653658ca25f9a993c62d239a1714bda886aa5c31b2499351f380c2019429951e1a5c23fa28e7c1951f9e11047ea4c6987aa0f7c2304c638bbe5c2a616c341243d306636894ba97db0d048974bdd825616f40c44865814a20a608f8da483930134028850a814320a426e409d823e612c42f876903160274050818710b61f9c42e92790d7e18cc1c79271280a4d9426a8207079e072425b84b9029a21925d9c38f30052dae1c78efc963309844224aad86964f9489d91a8834b0d340d24a9b89b63d524e2c0512bf506265568bdd035606248f989c4940b0d3485d49c595362fb45028a072d2a2ab45d9954b1389062654d8bed0a2a47cc0c4834d16d644c41188b1906822ecc634911f1fca21541b3910d292a47346314189a3e62a6c5f68aad031230646168b6b04622ecc6228c6906765f92622c341239e4c12616d1f315362fb428a91e104a231146169335017239a2622d1f315362fb428a8561188a2f742b285090a1e42c28f9ca9b069e2fb28f0ca05140e2a6c5f6818918324534883952306520d041a297e518d1062654d8bed069e2c642008a9b17da2f745038a0523c25a540b39691155a02940d591f318d20cf40c48bb2a3e72a6c5f68aad068237bc19b8bb2a3c3478454d8bed140e2814a918b19155a02945ee8a9b17da14540d591f307f215341a6816716d608c48988bb32a260ca40c48c68a3e72c6455680a517ba10042b28c2d094e11bc70594291fa947865568a9b17da10048f99691015e08dc8f051f39632029454d8bed23e614546fd51f39632100454d8bed140e2814b4a969123e62ab2c2ad07f1bf6060c77a5853823e3682c28c34b26d52a6e1a58a9b10ce44e455691471631613e28490f8b01705549fd5087a10e3ba42649092afcb2a6c8de91fc97bb2f744ea56cd8666089c1a493d18ca63152889c64b044e18dc88951358c6a0cf43864bdd97ba154c6348551183218cc35f8aad27a22fb419a870d10aa44348af833502d20d2c89a53d197ba154428a96cd18322ab45038a05069e5a545d9954b16325a449e856cd97ba14542a88c190aa631a45568a07140a0d14b4a8167069a2dac8988bb306522c64c25811f014a5b3442f4bdda1fa2f74634855b188a1b5c2ae8c2d0ca22ab4bf28bed27df0d049f757e5a2de2c625eed0fd0aba30b4328855b188a1b5c5568b190d7e18d419e910a974b06447354a9b8e5e1cb490091a30ca61b5c6318c2d16d646b462249d7a2760c424eac9d517ba0d2c5d28a9b13aa2f749c9913b13ad5db614c86c10fa55c56b8a854eae8712d436b9742a9eb0ca41959620a89707cca1c521584fe48527acc58f2ed9104e11597e48817104c2fe840a9ba3164c2f949d793aa2f741a589d698b34d2c937940498ab3d6462a868f28953156395868b1eb1314e98683f30aaa4522627c6270e1930e614c94f4984b18d4199870c981b1b5c39549d5981a2754a064b09854e08d419349d5974a0d0462c8b09223e215488689d513ad30361a78a9b174a2754aa5811f1dea14f477b41898312447a5afcf39032a39924ebd1a30e5e1cb48e68c250ca61b5c6298b5f235a30e24eacba51612613c62c8635068a0ce4360834d16be) (ReplayFast.packedGroup 6 0x296c52c9755016248f432883e7071e201c6e58ff3047a47d263eca610e2e286c3188a4503a218e439283290d3e09f4b55828f2a521c6452c8225251a501238bc55314be1c5c3648a6714c21acc34e855514b260fc2e185c70b9a13745328657306616ec340867f14ba0ebc07a93dc8d0f18bc3434c77a2e24d4263ad7db0ab131be2278c8098d700ec2cb859527691d3630a860f30b61a02137c1592b59021e06b80d1010e55d4635826f18de1d340c78c708e9b5944644426f81ae021c13795750ede322c0688c6b23f231dc6418c7f0b4e31d402595910e9931d60008593007e277c2cc8c748e9b035c043826f01a231acaba8c71032631f4134966b1911021e13780df019a1d34ac580872c8e339463c81931aa11d36068874d1941320e2298c808e9b1d34b1f96511af11d36043826f0e9a46da640c5930b2a51fa3a6c08708ae1d3263cc26901851d3613780cd0e9a33aa3b7c3e1319d1d360c980c304d23552137c0dd1a61048e1df874480033564b328d590b2a56f4000400b8b2e346ca249284800300040918201001662fc13780010246081c00581f9059e0b24c5f874d1a22065c662474d8b2e0762137c26f1a36331c0c78cdb032a065c64b815b1a3909be0fc8597059e07649424123800207e4005859703b2048a0adc0e71a65048ec5f928505920b3c6ab819719a5000600598bf000209bc0ad812319ce063c8b88cce84df0004ac78d5d04de62fc6ac8d7b2a76359c06f8d750b2a561c65a803528da1dbc1cb842d1936320a137cd591af654ecc5f81a92a7900066ac8d7b2a7662fc63c80011ab209bc2ca874d072e35646bd953b317e159c6b5814d085a320429e958c8e9b62fc0008567001635646bd953b286e563c64e814d05d61654ab5957302b60e5c6748c9f1902100439f874d195100066ac859531ae35646bd953b317e31e46bd8d592a7650dc005826f2b1e000464e98bf029a0bac6658ccd193e323439f805b0e9a1f846548ca3195e463c6714ca3aa76328c0ad812319dd328e21e8cb1194612142208667191e4c946534ccdb1963562665cd7b1ab254eca1b800b2b1e3274c5f814d0b2a00d43a1876f193655cc6464c9bb17e05f40d74001993a62fc0a682eb1ab254ec02085952a860e5c0328077085a55d464f873f00b61d343f0847f1ab632046548ce919ca05f405395ff0002326c26d9591199932a60b995d8993f00dc01998da993b34841678cca98f30334ac59575010e579a137cd59221e62fc6ac8d7b2a7635b406f956f029a50dc2ca8d61009209bc6458033193a1cfc02d874d0fc2550c1cb80730802029caff847f00fa327c21e80c484df3564c658d7a801735646bd859504de002c63c9573191531e66ac8d7b04de002c352869f0e0662fca9d8595072e10b46418c8118f21ba42b3855113a909be2cb81f904de083410381d91a1909be69e8209040a34bcabf8d16801709bcc5f95951ab235eca9d943700163274c5f80d70066356488795f91ac13276c5f8d5902fa05cc65d95a119d9002ec5f8d59001632740be81731952568466f4c9d9ab235eca9d800b04de62fc06b80332b2a50dc88795f91a69002e13798bf01ae00cc352869f0e0656546ac8d7b0b2a002c68a8cb52a860e5c887807708023574091946d19ce1d3c0b98c9c9a2b356437489d50b2a15441cb4ce99962048c672400b84de62fc06b80330d4a1a7c38195951ab235eca9d943702fa443c00586e91172498a005c00b1ab909bec5f95951ab235eca9d94372ade33a4ab5826f1a72002c8878d5c80170834c5f817d01ae00cc6ac804928da1d3c019873f0eaa165c2ca9543072e01e420080a7001604840ec8d1484df62fc6ac8d7b2a7655bc674956b02fa035c01986a50d3e1c0caca80410d56164c2b38d370dd20834ac6958f1ab651b43a7850f1ad2550c64d806500f2564413785073156310aac7d10f1ab15636c5f817d1ab235eca9d80d72b1e56348878d5aab1b0204019859528da1d3cc6b80a699d362fc06b80332b2a35646bd953b0b2a550c1cb910f00ee1004091958f010205cc053874f19d251b46ae85671ab533a6674820d2b1962b62509888993b029caff8081193a62b467358db98ea555463c4ce9841a081c69b95551a2532de6748171196d351e67481751a8d479602691e4b1b31b1434d4d218092011c6905595829a052c69c558b81be562a137c6a50d5a164c2cb81f704de0b8aabccd752b2a35825d8c5932af22ec466185cd175d635e2008396b1ab0d6ca234bb18b262ec4abc58d38cfe5592c68cd29136d35a62ca83971ad2100421695ff1901633e2c998ceac970f04b2558cf8cfa4b92c66c4b509a5632e2ca9572b193553c0c498859b0262146b858978c2a183c2c985ed312e1a12c5fd8bf1afd631e0a993fab08f01340859846b18b15d4c61c0f3318305840da58bf9ab2341caa1807300ee56b46bd58bd81d606d2ad0c1052b42550ac5dc6a50d5662e602680510a0d4ed602593b485e707fc17958b7884e1562abec3df2af9479608191e4b16b040cad558b3884e5952c58c0eb0eea008ca4558ad809662b2c45c0e5036961d6c13851cb08f165c2ca803b308d47e6108826523f1558e42486eaa94718bca6f4d3384d24d02413c6150c1e34cc413988b0d012c56322864b1629209ea51860f104e32cc10a9874a947)) (q (ReplayFast.packedGroup 6 0xe3c8968942898b263c4a686cf13822154886872d068a216c405885d24f2266c35a98250b1e264c384859b0dd6131441e8297298a334a4cdc9c110aa44348e6894d1382215488689a90b864d9442d880b13be266c43191ad136127064c789930c6a253435a870d065244c467249a985ce277a4c9c98f129a1ad4367899306a2232c43b93a310b62154405910d05424734a6288ee9327263c4c9924f11a1264e468898f129a1ad4367899313521914313910a9353263c4a686cf0d6a00ec02088d511e60fcc31d9789086a02acc13846d2f55264e4c7894d0d6a1b3c319834b2781253647b898f0c6a1afc4c9870d10ba215493c910d239a27ec17385c3129a4fa44f54993867225324c7c993131e270468a88d4932723ec4c7c98f142227044c98a0110d226a2500c98f142227044c98cdf12e60d444aa86cf0d721fe44058d17052e5314500977913dd345e4c78a1112aa345c45f811f06521e5c35c82c303a227ba68bc98f142227044c98cdf226225ca66fc9551352219c89c955a935300ec02089cf26ca282cb9789a8931f270401d8041131e25fc31e83f30aaa10e24c7c98f00d2019c01f806b00da337c68b88912a7e2f9c45797890a6e609c8134cdf931e01ac03681d1125e34c42ab97890bee337c87f4d3183a201a401d806d0a6e609cc0c8947051e3844121905e9a2f345c697c92f1a2b18f42aa8d149a3b00f401f8ec49a2f00f401f98649a2b00ec02083f30871263e01e803f131e25340e888b7023e155475f49c193822ecc034806d0aa614dc68a89eb116e25348bd88f69a2b00f4c138d171e12010408f8d151279345e02088a11a2b0e3c8684d11848621da5d9c06900ce00ec020806b00da33b4465893d176654fa676c03d007e0104676838f20423bf40e8811f10ed33b601e803b11d22284675c0a5023e367a674c38f03a24082673c4c921a527064e08ce711f52706034806d1422100401d89c10a6e609c2ac8e0e9383284401e803b008233a428889c10ab636842648e0499d333a403480670076004c0368e131c1e14cc2bb85750abe13ac27789a9018a369c8e78d8899d300ec708803b0ade385a673c0a5117d339688f870d066624aa66fc93d0b9a251a66dc0450eb5334e50088ef12860744b434ccfa24e333688e9364999746c415091ad283d08a6114912c998f0ce486f4cc58b1e496265ac5130da61bba654c19b1e51328e7ad94171e4132866cc8ea302e63a5a64fc14b1db532761cf91b4993709244654c978da2172495547d38c6a1f4a645d22b1965320e2c791f50f024b42640c6c3262931fe17381f50df60b7a63ec1d120453186994886297930d540b74adf871e44b23f7c79929911f6e1a58299065e5d4238bc04f0096187c30b827a8e2757fc22087da87430de402d87c528ce0e82223c0e72ec5102610a83d70b6e17c20e9c1d328b656c21dbc667079a4cc2158c21106c20b7a155c209245d022e1558a5d0116296c1588a690e2e450a158ca45076e219c90c82b0876f0edc53386cf055629740458a5b0e52473432984dd235a28c21dbc6c914d229843898855221a0aac52e808b14b6102426e91ad27c228c2155c2ab14be143c1db8a652fda219c90c844714ce606453044478d9229a43898a60876f1b5c0458a5b0cb20edc53386c9081229a453084dd096a1c4c8c28c62876f1b5c35983b709ba1fbc8e643b785561b9c26b8a61076e1c4c5348717309d0ede36b86b30d46216c42a880b221a1ca43968653068a3202045c2ab14be022c52e83b714ce144c5e48adf14ca111c26e4bc98556297c1db8a6726ca21b439d808b14ba11dc8a844478d660edc533808b14ba1b5c1558a5f0a264d94434880b0dd6170c1738a310d3a195c2238eb8876f022c52e86c914d22984997871281170aac52f86b30d3e0edc56f84dd1792299c3648a6914c24bf4bf5871314b2299442f83f30cae177c631863b0e761884887856908da022c3414bc9876e2b7c26e82ab14be1acc34e86cf26ca21a4436880b0e761bac2e182e714625b3cbca8a6495bf1acc36a840914ce4d943f7c86910161bac2e38a60876f0aac1db84dd0812609c53344098d9229a4c128a60876f0edc53386c914d229843898855221a468c1a293e114620bf4b7243b78556609a158d11f14350aae52286b30d4231f453386c914d22984316858f076e2994322840914b6477452c94fd18c22974aa586d7096a4bbc8858869107a0aac15882fd1dbd102663e8a670d9229a41db8a6514c2291435986a1179229641c78c59305e4c3c2e185c510b613743f393ed14ba1b5c25a98cd05664e7a1dbca1b18fa299c56f8a5b0d6629143648a6914c231fc52e81d106720d0c20487ef0bbe17a4a6c84dd076e0e7c80547ef8fde1a22204c4090aea15ec84c47ef911e22341488293051e07749358a310e0a0d743f74adf911e223435084930aba4504bd4949915be4ae437a952e98ff223c446852118fe296c2af97e298ff1484447888d0812156ca4c44098c5a223c446846d093a128c2528a5922f21c141c7840898fb29846418a5d0dce2914365871718fe299463e861724bd320e2888a610dce1accc0c86cb14ca31f432c865714b64d1c26e4c81a98a28c263fc5cd14364fa4403910d139d31f65308a1b0c6229140e886390b1e31f4342868123025f1425285c329b2) (q (ReplayFast.packedGroup 6 0x1ebc36786d50f1623dc93e88ee845b020c11640178106005c116c8c511fe243c01e803f03a23b14041811f10f9005e00b86bf10f64f820e6d10d2ff106e608f96d680630d2401840ff90ce4864a5a409d8cae318a018c22b27a100661998c54802f1c2401e803f002e00c400c863b01fe25fc04e892f30ca224207fc031008200f417e80ff119623a462c838f1e020ae483940ff80620bf407f8865127903fe9a5885b0fce21743e687090032188c35f803d008231641c7982f037207344b28f0120e6170cc02948d0e0a03fcb8c4031847608b436786d70daa26ec4fd85930106247438486cb2a3200c211dc86724324d2c11d892f223e235211dc86d0e76219c90c86bf0076010431d91fd06524ac48f5861f086a11b424e93b330d64c0447b422d845a4f94041803b00822474481972f26ca2412116d3e52696216c3f384010106247447f887d023e5b5c48480830e12019c009977d018624148a183f92cfe1562018c96f1ca622da00bc22d10aa457c886885b0f2e21743c292790106245c32988730d7e00c400b806b128e08ec4b488f30c6a089419c89e30b1e07449f4912d25a2207c12795a704160e341c58085047e1b9c41281f70b4a177440d87b700b60474161852d053a1cca11fc083122e4fac0c4423b86924f8a116c8f3223e251a04ec63b11a9020e041823f023e131411684690d7e02748d98855221a199404186df06a60bf48e6893304761484b728700847f027432284690c4e1afc8d9885d103a08b411f8855221a49e4041889106f6170c17391cd04750dee91e88a0850b0bf4382423f80d200f401d803f0082154421d902b2ea63854236858130b23444336422d845a11a435f809d23660fcc42a910d10ba2074234809d0c4e1914041803b00820d4c8e6823b05ce48c42e18613279e19a211dc8a7023e250a116c4690e1215640418bb31122047c497409d810611a438484c5045a26a400c863b0ab202745d98890845b020c234806900ce01ac03689a92f12027444888a110ee54fc0dcc38f131d0276147804108d21afc0348067007601ac036811f119624f4497985f071e1ce4c0280a50476375a041c4691a3a020c182809d066606e411f809c837311a4384803d00760d0c3dd8d990d36090c0e88ecb051e251a04ec083060a11a435f8877066a0274c0991b2813b11a438484c5007a010447488f3003218ec46a838f06863b8a041c4690d7e1c24262803d007600c4020837b10ee21c4465833b010623a4479862d00324d34308863b10b623543f3838f19da02742698d9d0ab2059c0b984b3300e3a92041c37b1a3a234411884690d7e019c01d804100da19943228627010646cc47488d510ba0fcc40e81b9087210d42a8846d095e19a4b748599000106e623486bf06f646cc42d87e71a3a020c46a88e9007a01040dc85c30b32171477e98cd11de154421288df27da238c77d847711b506e630684690d7e0dec8d9885b0fce217440e88191a3a020c46a83f311d2189c322866511a20d44118870913424754bd78551084a09f44718273285611dc0ef88df11b61f642b0937f19a5020e23486450d7e094401e803b008218cc8d9885d103a36947808cbd080a101c40f866d010606e4116820301b21e34142437b9a3a11a4034806700d601b411f837b03a21a6cc2f940910be1da43dd839103524ddc45047bb807a00ec6cc8243014a3b2c14788ae8d37278c2348709098a006431d897e872311a4384834306a20e4423483292812217c3b48709047e0d0c1a8803d007622bc0528d9b277236421c8c4c5051e4a521bdc4690e1213140348067007a00ec020806b00da251c49e953f003218ec497838f014a367211fcd1d08d2191431a86bf098a1b9c01e803b006201046d28f01197a0924121823f1dde313c769885d06c60d9c40c881d103e3b7c756866b06f61014102814b01ae16641e483910f7a1e4c3dd873f0b5e176a234c46911f625544f7803d007e619445f446988d2131436483410e4218f434d893d11d221944bf469b88d2131436483410e4218f41a891550f921a6c1c7897311e6154c4e049738682131436487210c7a1a6c1c7806900ce00ec020806b00da25ccbfe953e92e70e3c01f804118f91a6e01e803f125e23548a2889088d311a44b18973098a4f6c49588d100d201b4446869b22f627d44ad96270a5d11a62348955117e047c47d88bf12aa00f401f8343189a27ba234c4690cca1a6e26286c9002a01ac03693db06a6208c2f885ef292631fa234c4c50d922624194899b08d2251c4f193e7115e0a643188823023e170c34d4469898a01a4036865b051e18e4bea93db13ea11a429749f5851e1314034806706a60bf45e889f494031b1c31895e293371314034806711e64f6c1a982fd0cb60a3c4cd863908d227d60da83729313131436489f50f9223cc262803f00821b2439087c90c7a251c4c4832b03a20e3c80449f5898a27bc36487c913c5270646a866500ce010403688e3096226c623c90ca9353251c08f88ae934300ec02088d511e610ec23697ae8cd71914335499b898a23ec4c9c6392fa92196450803d007621924c7d11f24de44b239bc6370e6d260e1a092129267251cbf68932929b077c95344c59336264c4c7894d007601044e0982510ba215493c910d139e4d9426285c305ce27d44d0972f1306) (ReplayFast.packedGroup 6 0x23ec47fc8e3004201944ce88ff135624141c98908921f012c0268f491cf206542b6490992ee018402f81b5112a55c40d58dc11faa101c7e44905804201941f989038c7a506a47fd74d00a24f848e689a30bde241a47dc04b08de39e447bc05121de110487148f380a2013425d88f291c7238c4cb48f38dba141a239c14d02961bba05ac3e708e602d422248e98d9e5424bbe48e380420194471839511d123be02f801b0ee923a602f801b2c0d238e010806512f60e4c471838f138d238e028804b218e39bc22090c091bf0d2c4ec48db80a2013425d963c91ab3d142208f4a91a3012c0268199032e38c2465c05100963f5c72784411fa12316025804d117f3a1c8c98f54916f122498e84632ca651e2457d1bd2fd9229e941848b07de19642ca8593000257a41c4846529365cba450c01325064a8410f848b0cb20fbc95f84612c5a039c1eb91890d3e1aac3528dd10a4e4b0428242d585aa1ac20e9c1b703a5224622f845b0c4122360bc9588910b0554087946490fb460c22f962890ef178c83e4873a2c2032406284af0952024432d963090e3004caea4865a41e14d2414cde71c321ba4708481b8066036c3a04817878a00e406f814b0e7d202601980cf0e691f5622980c485ff0bfca2347bd8092146428794d48f77042c40447a980e601c42fa44438da6191c1cf85c90b521f54221478d85be4f541714739a5c65fe234dd0a51cd21104855468d80265ce4b7845dd8c8e20743eb847126e1169636488228a5b3bbc0be8df289ab034c06c8d88899b53f4a2e40c18466030404c44c78db61372262c4d50d1a1332234c23104e50e2e009807b2486087c37f437b802603d46c792430dfd0ace009804d24d90a760bb95b0848f42ac6fd8407214108ee2f0867e845b187c21a408384fe59e2036c6272ed501aea6481d122be2162033d04b1bc209247fd40418d8a4f3201fc6390d0900f632c84930aba540201dc33103a21ea4a64401786520e42009c06d002e004c1168247007600f401f88f311ee019c020834111a20d2423440418d920104390908b0c7a0e3c46a406780ce01b401f88f7045a004c01d803d056a08ea033c03f045a004c01d803d098a21da01fc22d002600ec01e8017048e089431881d106f60e2a01ec94704fe232a01dc013002e019c041806b052a00ec01f803d11963fec6f0824920960d0414e8d2e807b019c009808300d60a54036803d007e0acc47b8ffb1da60ae417e9042856708b4009824700ce020c0358295007e3faa123c067010601ac14a803d007600fc4f188e9127a09fc7fd8ed31bc2177415c904b20860d94450817d1f6101b62638017048e0d04035801300da1b9c2fb86cf045a194c0418067007e0a5429685a511d224f41598fef066e2282159c247002e08b432986cf00d6004c03686e70bee0d04263806701060a5429685a5127a1aec474803d008217747658d2d056641122eec03d0076092415d8d948b4b00ec01f86b70c4a17347fc94f31bbe412415a8c9a8a5b019c009808300d60a54116803f13c6251c479834f03a20d347f844c7802e091c1a0806b002601b437385f7045a00ec01f8041098e278c4a388f3069e07441a68dbd048a3722263c017048e0d04035801300da1b9c2fb822d04fe23a4465834f069a173435b86cf007e0104b3e8dbd056a406a123c06b002601b437385f70d9e08b401e803f098e091c13f88e911a2232c35b85cd06920e44b3d82b5056e3b0a263c6cf002608b44b4894707220cb44574247802608b4041806700d60a5412388e930562342123c06b002601b437385f7045a091c4b1893d0692308a123c03f0b9a52dc7fc834903a224aa00bc017048e004c0418067007e01ac14a8ffa88d34484894886f2ff108ee17e8468802f005c0098a0b047608b2123c017102d08ee13f88fa80d305dc7b5401585760ae46f14013802e00f401d823b00d2004c4aa88bf002a090c41440158026005c4aa84c5117d004e034823b045a00f401d837b048e090c6f98da50682004c0e882b912c6379c1a483571bfd004e01d801500262214495816f02d236e2123c23b00d20dec1168225007600fc6e99011048e0d041c58885125661841a4835b20390e2e01f9011068208b432984c5114222341c58349053248dc1c886c90d9a2162262c03f007a047c762438b845a2234a2688b686f700ec01f92ea80d308ec1bd806906560cdc446823b07160dea234c03d007e401415d8ede80d30dec11d806912560e2e116803b007e0d3c1a6968c80d30dec11d806900ce01ac03683312a7d0dee00b837b071627ba1c8c29924810e2e00b837b12aa08b411d803f03a20e2c7fd8359069a40721c5c03f20210dee11d8069007a00fc020806d06f608fc3e48d4b20223bbc84586b3056607441c784c9125e425c8ed8536856724f44f582b905661b3c26484c7287d0dee1168653047608941a0837b127a258c1a494c905321ebc920878b0d9e1b5412d89eb129a277a1bdc22d0ca608ec1128341007600fc02086311a2a0dec14e81d11906374c2029022853b08b41128653110a24ac14e96ca86f708b41128653125e256c968829d869248dc3c0423b802e08ec47d88cb1aa601a4033803d1a2a154c43b81b5023e5e3a11fc6390d921c8211dc01711f618e4194822d0ca6232c1a088d1069208ac14c91212482)))) (q (q (ReplayFast.packedGroup 6 0x104469c94430c06143428e87050fee170c00385a8800b1b5401b9405100e204488687ed0f3a0af4325800525d2248a002c2fd057a09441a9800523d216ac50485c3051e59bc94b41e3830a0af42d1876113221684128978914121b54312859f100e20443f6879d23d20d4c002c1df000a015402b8037006a0bf40f1944712a61de414b86c50f3e0bd416045a18b42248a383c7072c4645c48878efe8b4353f44df887525d221ac40c85a10aba269cbfb883f1412170c17e8a068b4321a43f3886b24f200dc01c803525f61a8425986a70d8613449ba85a0914b1bec1ba4767868a0bf41b64761806e00e4b0445a3830a0af4507862d1a6e1fe442d88f5057a283c88f894a857b00cc01b8039057a27a42d1898d23b6252c194834111ea44b44b686311022089cc5245a3857a27a44a588f522f622d215ed6270d9200d42a989932faa1c8c311832906820af43b08959125a25f43b38986857b00dc01a88c911ce233c3628299057a168a3b0c761006a22b44458883113e1d9e2e2829912fd1d863258591006e1d8411391250f061e043fc915f23ea0f9c3b385a30b3e25123b3c93b13320a64b7596fa8b3f00dc01c85c50b3d1d86494917b12c106166a589ff030a27242a98037007200d486b8f0d20565694ad181d887cb05a444d41859a9627fc3b389810c7a15541f2899f030a1d8488693652faa27e20c2c18511da26d20c2cd4b13fe1d9c4c08555114a00cc01a84bb030a4532476c3e5133e00e401a850f098a580c3f143e59a9627fc3b389810aaa00e401a9143136a1b5c28784c50fc6443491283e513e51d9e3b389f90aca00dc6a889830fd106160b381ab03091d9e6a589ff006600e44ee876711da0ca411f89f308f2102c3e587f9006e24424eec037130749e4488d40513b923b64528033006e00e401a818d0316059c476916b0fce244489287870f9e102c2b384c49223352c4ff8227044a13744c189109aa300e401a98270989168e01b80390d8a168a6a5c8ed0c6a229419e8033006e1afc386885d0f0a093c1128911044e137442f8769006a5c0c0c54d3d8fce1e5cb7f8699058534e601980392d9134de01b80390d7a168a3a6c5551aa5004e009874c9a6b004cc574d3380264792698c013248934be00995909a5b004cc2d49c58026271268ec013229d345e00996949a2b004cc224d1180265092676c0132a59339600993c299bf004cb894cd3802647b2151c0130545272e00989ca9997004cb7c4c9b80264b72642c0132a39320e00996a498fb004c82e4c7980265a2a631c0132d093166009925c98ab004c9264c4f802658ba5d9c013248517ee00985fa96b7004ca854a118026363a506c0131c8d112600984489417004ca914a07802654aa4fdc01325b527d6009931a863b004c18e49ef802644224f5c0132591278e009926a93bf004c92949cd80264952421c0131085271e00991049383004c91f49bb8026441a4d5c013240926a600991ee9347004c88149a180264622017c013005d01ee009807a933b004c8bc499b9bba415c20390508fbb0d3c0b743a1877a0e823a9cdf304864042240d80d189d02ee00983df244d02a697c81a103323caa03fc07f019e1d3c3a987dd015202ec13f8480931f1b74be941238092048a432c16110c900ee113803a93170124b254989865e5db2008c0470021261635f92ac92ff18c4c6c497b899200024b9c153036925be0a995ac92d71944b3049698d724eb2497c6c7125d226e195889a82871adc0a14121827a0482446c0fd11191f5607487d481830fec060496581ce31e2223c265088d258e1aa8cca92b712f4b41495586a60a2c0f48270929b1b0cbe441b78d8654d2008c1b70021251e36894f0928718eca94493d8662321249cc6d726b924ce362929290070d34401492f85325d2a44dc6c5113524ae3609662923b1b5c6f4491b8d9e59ea0a1c6cf2cf9000e0a18002921f18a4b7b490d80260f8c10f9254824303ec090412381be048a484cb75066e2982482cfe72176066474348efa2325bd21f2c659091618ec1f9855507c9239690c9139053252c42ff830a91c71b1ca164727802605b430b83f92e41193e0099739237d104e025805111c6241448483f908ca593432c865d11ca274c48d89b9294e0d34327886910ce1f9c4059139243223bc5068727065222cc209834112d5104e0b484128e4f1c9c5038b5b13cd23be35f930f131610c41c4945091cb238c028804b07f2119432e964d120a2394477890d139a4ba44359279138e1714a5c8389086248f44bd48ef91de242448e91cd10da1cec4878979280e224a48ec8e300a2012c48483f908ca19744db891d2fd92396471805100960fe4232865d0d1623944e69225123b21b439d88ef121e2612472c8e300a2012c1fc964d120a247448692e910d61e1402f801b11ca549c4bd48e5913a24e4bc188e4923b1a2c484922510da1cec48e88ef121e25e248ec68b244a21b439d806100be23bc0da8051009a243c48e8892921f11e4487491d83563f3c79384db0ad51c9e3648726922f06447174909a286238a477c8e300a2012c1f7890511de10da482c60d0c22119247fc65b19660a3c30992d291ef012c47b8e8491f70e3c86348e3920a23ec47188ff00c2017c02581b5112606ac47b8e4c920b017c00d802100ca0e54b0348fb91c6) (ReplayFast.packedGroup 6 0x303c3d787ad0f6202943e687e70ed21dac471818b18525d5c61e4009847e0ca44c380850ada1b2431c87ef261a5a242b68b850c6e02944a0864b0b22089c373878510323bc440f91252d962e3c1f483eb04fa080c32c87b325321a04baf899d1a5a170c09d87d903aa004400480f902321e8409382f71b2d021611f8341010a2dd4530811f0ada19dc26e898713260ca436482af0aa62f5a157c1ab2402219c3b19377261a2ef2042c5a50b8608fc1a0867709ba261c4c98085240221ac93c923d0aaa2dc2042c5a529b2170c11f83410cee1374373800506521b249ed88e50a1a02140deca1b023e4c3456a923d071e203c3f584c4810b192c36a86c30b86164437393e90c620744403880f10221fb43f587890b5e1f640ef82af0d3212dc25c893312fe23ac9958147044a06f417a91f5049e1e7c0428732855f143417e86df0e92133c14b82af05c20b9468694a491cb17ac31c88e527b5267e13691610c4123961a988e4930f08fc1a083290c7219dc364834527b61b7c17e882325760f8c2e188e50f1a01349608d2d13820dcc079803f0c2a46841a58139105650d414b8999130e0d3455a4999869a2c724c3c34d11d728c45008b3291cb0f8c17e8cb3252e03cc62a816105be013c69648a7868a0dc2450c8a1114e5d22369c65909f115b62b68add069e1b4a2b6c8eb0da60d144728b05130e2c3cbfc886d0e7628940d5856c930f1b4c4c38b110d9e0d4c55e89991595261e4cf8867243221ac3c586d306a62af411589a7161a1b544c38b13047e005c56549a78da60d4c55e8653068a19dca86927d16261acc9878bea933f1b4c1a2920127c22c349478abc930f4e2451248e58da60d1456589871626239443393e106a62af24c3cacb0da6261c3648b110d9e0d4c55e8999944a26461968390930f53b45128b0f130e219c89c86d3068a4e4c56549878da60d14bfc48eb91d628924bec2df18fe08542f8496da00e419c15c8ee091d74e2458946d38da62b745128acb023e05a41a58ef92a963e1a369c96d162223ac36986df05fa25f2369c98710aa44343694987944a261c589497d86821e524b6ca2512fa2c144b68b132a2608c455e8653131b06ac2e84987a7462b2a4beca2512fa0d045898acb0da6219c90c93a292fb30ac309896d1626154c392456da71615b44be8afc930706cc0d889831a5a14a42c08cec930706cc0d88a0d1a5a128c88a4981894a128c4ce87050cfa0dca3e8c20924c51c462b687d10e2125f623c847715d62c8c57a496d8da6219c90c86b50e1e289419d8aca8da74f848e68abd04f62c321dcc5950772353a2d4c5c527d1136636991b910164f642d484d90dd5258e35c985c8f2b1e541b64961871e4c4ca024959a41e0e624a9c3410d92252e9f88720928b0d04bba493bad7221aa49ac63d1be65954848427b8cbe08c41aa81f52362258cb4d808f04f524b603b9394925318a423c97b290f721ecbf6492385323312488c5c303be1f6247ac6c30d8e2eb2476c64b0c8a2d9207ec0fd31251f0607287c091cb0cbc47248e7897615842cf472781be1bbc3758473248d1c5e11891b106aa1c5c39343b784160eda467c6db05ce0bf41a991770bce1794b7289df06d923262e1883e913f2e6c592888b8dae507241fcb7915c24fa45f147958d924b9c380890d06dd1e1e6fe8249203119de11f86390ced1de61a08b788ec3180c59b47078ca6607c5978b3924762cda33bc6db0bbe420c1b192e68c072f2c8d68bd28b571f8c3ca86c7023e24bca6884ce8b47443c45b45a18682476a107c14f2b5106fe10781be88d7195c31c862083db07b42f1971a87f71b8c32e970723fe0ebc9f681f3042a167c4fd83fb26fe11ac1f080e900f6211495e86768b3f4fb48ff821503e60ebc371865d2e0e34442809797026e055c4d58d3108d5120e2b497290cd1104613f96ae858702bc9f980b0857b00cc01b8039006a3afc6c9842d1d6d001600282bd058600e40198037006a0bf436f82a1104a0d3c0eb82e322e23afc6c98eb7085a1562161c343057b0ca41a094bb006e00e41618959111624a446786c7057a45aa161c037007200d420886c705320b0c3cd87eb098a14349ed4411806600dc01c8035125a220c464893522d6089c3f39125098a1e1c3b487cf031a159c20542c1811205ba15ec037006a34f20f1c2a91355016636194b8800f20fc8f392ee800b061415e800513da0614002800700b2192c36a8591133200e401a82fd0dbe1afc0f1850d0a4226bc25a84d10fc644343ef87490e56137c14b83452965078e35f855d0dbe0bf438086a3127600dc01a81e3135e12d49a18961104a0d3c0eb82e302a23b020f1c039006a1c1a02cc007000a061402c839b073e26bc029c52100a5016617e86bf0c961b5402c87050b8616a440a921911ce502c44f4059807200d42868521135e12d48da93b709a1015e2e1882280ab21ec8e6400793d200160c282bd03c618bc0028a0f0d7a34dc40787eb058218bc15e8a0f1a6e203c3f587cf100e1fb435e8565006600e4208840b1a72180c003400583c600140c240538dba5bba003c05300aa016402b8039006a510c269851d0d261fdc3e18007090617142d442c1807200d4c664005800a1af43178d37101e1f3c3f588070fda00e401a98cd0daa0bf42b2805300aa016402b80330072)) (q (ReplayFast.packedGroup 6 0x16408f86c90ada2f449ed850d03864c3408c41c3871e131208cc1190109016602c8bd1159101662b680050d9201649868ac280b31b74200913f159e11e41c784010aca432c25388e7159a171402c882f125100ee00286c90e461c84982860f0aa600ec2b6873303862b2450c8acf071e11e411486dd227e042478090cb211659540c18e06845300ec0e188cd047d070e01d856d0d921c8c2a987330e42183c982822910f20e3c11f86dd2de244fc0848f0121160adc15d90730386408a0e6d7af039a20b211fc6c90e46154c00293db05fa208c11f835322d21d941ba821f052908a601d856d0d8a1b2439185530e660e3c08f82290d32134c3c387e88453188c08f86c90e46154c01d87330ada0e3c36282290e42183c98280050806163c36686db0ed62bfc580984900b1188e08f86c90e46154c01d87330ada0e3c390860f260a1b74201d13f031b0424780403b8d921c8c2a982290e42188c9828005031a254c20180850ece2bcc01d8c2700d61b6c99d4767831a100c11486c90e46154c982808512a600140e8876722f62994a028807101e44343e797ed24025f1c52e84dd11ce296a201c9530d9208a43908623260a00142018a4716e22e2411383310c8a48dc842882d10460d4c2e18411163d100e4a9818d0b1e1b24391855304521c8431193050f32100c5228a4d0d860e3c11384790f3e213488684790c8a5fb48b39201149629244738a508f3f422cb96909088071e644a9818d0d921c8c3909305014a154c311879f16e611e41c7840b126a100c3e582410ff250123cfc331014a1e7a3d0c6d722dd1e7e0b496928f33254c0c686c90e46154c11487210c4600145bc979f0f3225243cf9201119e529a3cfc2270b1e4dac5c887992402227c47394a68f3321ac3c3d27900ae48f2202c6db25cd100e3228479299e102a0c6c9530d9208a49828005080a2eac5f1840318222a8411394c9014a047c3d787ad0f621e143cb87692d9624bc925818c880b1b24391855304524c1439086450f321e7c042840514c224243c344058c460cac1139453212224d4202972d21151e7e5c28b75149e0e343c347998d921c8c2a993050f322e1423c8b9e8f331b24391855304524c14042847917ae2a543cac11f0f13029449e4787814a24d23b5c4b52de663323b3d4c90f5e49e456f475b821254c409486db16691cde36384b503a22582035c299065601aa399c2290d924c140428ac28e63060c0c08eaa87d33bdc8408dfd03060fa2379c495091e01ea1f4cef7210240643c383e88cef02e439840098656002232ad48321e119365ae8471169117fe23c846f150516be54c8a6f08e229f22d6c6c30b3916966f78eeb02fa3ef2263d0891dd6132484a44b980824a4489644b7808a03ec3ad44038ada2eac19b8aa087d30aec50c42298d9208a4411438d8ada0cacbd142af849216642b642298ece1b24390860d068a001410f82af0be21b6cb838228855f1d9c1a28005055e0c2e039807905290bde7b58f950cce3e8217ac2431bd50abe00286c927b61b7c17e8823267e1e54026897c847f1b7c114c2fd0f29073e31581d110b216a426341198696073a042c08510ce44e408c94c92726287208cc119039f254c56a4187835215aa08cc08510d649e4364882312a6170c9f48bbc810b021400281cf05320caca64915f0452302c31581190d921b6c0c34229a992457c1958299000a1b24bfc920103461b6c60881d58c624cda0e7c00512a65fe45e041b78682252a0c3d337180d04669008c08810b0014bfc8aee800b00149ed40098532309ca6485c30f5e1eb438292790f2e0bac11440058b4a170c2f585e90de6001406683e90b4a170c004808505ee0752042c2af0b4a170c33b89870012046404240058b4a00242e18677130e0abc04280050233061c0db8187010a089c08c89870cee2e1c3cc8119047e291c042898706525dfa0dbc2270a1a08fc19481cf149206dc64087af2dcd073e1f381cf14a248f4a6e8736839f0f9c31882272dda201c91e41878b4a170c31c800902320abc2c7808515862b14317923d129a201c32a8ab2800b16942e18009130e0214613811903aa1ebc17a8a1d03aa1ec43b487ad0f2e1f9c33b823f130e02140048119055e16942e184030532143437380050652047c262984d125e0e340e7926102d2061a0eac5a50b8600244c38085184e0a641578119047e0ca431c830b272617fca6381d5129a287a201cc270092011c46e88f111ae19342d68815100a48f21f5c20524510abe17e86c9104618e43d9850d001202144c3823f0652170c2f586f3055e11b424b83e90c5e1b0c91e838f1902201ca6f869922be182418543e9823200242c78085130e19dc36481d507d20a6461386c511b22bb403d852715ce12d436c87490b550fa608c80850cee2b0c5c3893100f6149c5c086d90e8d0bde3d782f5a4f248f2157c0090bd618e411f81190cb25d7c3d98c1f010a261c33b8cb30d0a0a4c1b383591f8e1bcca6c85c3055e3be417a901520da37dc15c817d2a7e055c3c642f5a9b240748388dff057205f42018a1922262942157d1c503ab291c6138a1c823315544c940f99ec23c6c0ca8e40802301e403a852e801315b404289870cee002454f87ef149d0026042856d130e264c11f83290cee1b242a980091752312c98694c9023e) (q (ReplayFast.packedGroup 6 0x4240e786c706521b24315859b07221dac51d41cf8d92297452f877f08f24c3452c4109837a134c020803b06820ca400286c90d2e286c52e810909ba16440e7829727b6208c29485c30be20dec0f4835305fd073e36b84b50d921b1c3a48807039e2982084c03b06821a5c0208a5d0dae12d4364935914b2286c0de86c709a60bf42c986db0e02042425c8a612e56163c0e88405071e3adc7ff94db100d1a5e3649359037a1b1c26982fd00820a6434b8a21143a12d436b8787144e1b6c973856d0b862f323c3c6d7096a16443a488072fea15b234bc5530d2d1dce28685c319011a5e0de86c926b2010434b8a8b14da1c660e8967728091a5e26986450c5606f414c86c926b21b1c01d8329096a1b5c9ed86df1046166c53888a30ee6164454f85e713c61a5c0d982fd068a0d241b9828d0e311dce113883d0ee61eb475983112dfa29fa2cdc2990b351dfe28784ad2fd91de628797592fd906f63bc81bd00821dfc2a98b968eff1de42698645037a154c01d8341149a2b243d08b728ef31b2438f863d09a61914020803b06821dfc364804127b61c7c31e972b0c22208c2e1850d0ef21e1c5cc8ac719020e3c05284b31c065a442a64787807601049ed850d0d92208c2e1834109a619143bc84b519022dd43d0856c8ef3292c3bc8a4e8eff2dc45618a470f422e020dec03b27b6010436488230b8614342698341261a06f45b88ac3148e24745c04779896a32023b5d3db05fa1b7c99f80410a5e055c3648823000a0d4c4be475ba72644ec60645a9983e1d6a202d3e90b52170c20284dc89a7010400286c909a62e6c9ed8823096a14342e1876b19024c345c4476b800a2eaa269c4d30ada1dac11386c9000a134c3bc8299008200ec19486df187e12d42d5915f30791cce08f86c7053212d436b87330b551de626980051541134e363876b0532010401d8329000a1b242c7877914522a3c36f8631266e12d426947798ed60a64020803b0652001436488230b86047c2c786c712fe2c0425a86d70ee61dfc93c87eb247a238c5779627160d1dae020803b068200143648a650ef22f4c57088230b862f8c41f917b101e2f043f5962711c62f6a3b3c5532641166e2c7859a8e6732f43a4462396e22ef456a860b823e074475f459b8e924cda269c6d70e91120e0528dce88175a4407b440382564abc0c781951c7d0dee5188a6514362d6453042bf81ce01ea11fcead1d3e063c74841d59c263e6c0bb8f0a837b18a432284790905021607280e706e5016632e846480af013402782de8083021401d94bb0082015c523834116e20ca49ed850d035660443fd856a80af010404294bb00b21b7401d80050d9244fc0de838f03aa015c52980a522665a44703405780b2021436481bd071e1b0c23c823f014a102c3e587f900ae166a11fc08508f2001402c94bb00821b74364913f097206f41c785651112408c865892d2caa4f6c703852506f6090c82941d5871e159425389b10aca129c1c7800114a61de45c880a5044e11bc9ad8e0111f61904057871d2b8506f604280412976016401d8341000a2dd452780a5037a44cc2b096911c2d06f61138bab08f218dc2b284a7171e476432383e70f8e35bc8fa4041810a1594a5d80590dba00ec19480050d92010489f823f0972075423c8403094e06f40e8838f203d06f600280850aca52ec364803b06520164020823f0dba06f40ea8403094e11e415f862b227e089c53f83e70c8e35bc865860b09921cecbca44038532089c899816706221ebc40e8057299507560de86dd097208fc020829900b2089c04294bb00760ca400286c914e207440ea915f0622059c8998565094e29ac23b9024857f06f411f804105320214a5d805900760ca415f847908ee29c4535897f0b8617149f68a72857f06f436e84b9047e010414c80850aca52ec02c803b0652001415f8a7103a225fc2e185c525ce29cca9893ed094e3aea15fc2bf0e7602149ed850d0ad10afe11f804105321b1c04286dd00760ca43cd883708060afa25cc1dd29b20c0497341bd8076021408f8329037a010211fc6c900760ca402080852976001402c823f0532089c36e8a75154207440ea940522be203c18887cf02ce5f1c8998a82847f0a64113811f0319010604294bb00b200ec1a08329000a08fc52c8a6514c21b7436481d1071e501400088110ff25bc43ce8831052e0104201c2eb25ce170ca65423f823e0214a5d805900760d0400286c927b6208c60f94d9047e45ec0528be308f23694b2a8f06847f61945de4085a97600ec1a0808517a22bcc5b9408597a200ec04294bb1706016411f862b044e1b7419480050d922e7c2c786c3071e0004b7882970806239c8998ba102ce30eca5c440397062e34152864722cd021602c94bb00760ca4002808514de0a6411386dd0d922a5489f81d103aa0e3c8af84b906220bac0b392e72266536425385af203d062e02b897e810b047c14c8059044e52ec01d832902d260f43d88769031602941a58084847f52ec02c800517462a643ca8c0a8453013c10a807a83873c3c0b88fe6837b0a6402c8227031b06ac0b4955d307904662b686c9227e04641c78001031901662b68059000a1b244118bd10b8606f45148a23261a046491e882f299506f602c86c900760d042b693db0a1a208c2e181bd0652070cc0887e28387) (ReplayFast.packedGroup 6 0x2c466f08e190cce3832587cb0f1f0e065c78e4b0f83264d5229ac06500c214d2586c7b321e52bfe57f8ed2960b116c58c4aff9e22199c7834afd832239b257ad0ef20c2199c87f4aeb91ba2b7656e8aea95e75d3c7f246239262063c3118e911b561fe47a14aed800a1562575ce43032a3c7256ec191031e38ca56cced30cce3c42492c9251ed5245eab48cb08f2b3f6478381711f29100e3ca8403122e4aba3bfc77f1fc92b3617b8ac702e23c1a2f3c5e700f52b2e76981711ed52b1e8c38fb0957b1abc1724ab39e4e0684726422d8c2608b253ed665274929be21d8027072927264e48ded02e63dea4e4c1751391289617387b2941b3dfc77681771be1264e4c98e209413183c30d84309403075c9b382e093ff05e47af49fb93020aec15b8fec93f305f42d74831808a20c24f4c07913d127ce02480451e4527b6039806f0a6527a603a85328f2b100c78c477fa5863a6c0b98d9e83a705dc0e9476b8f2a1dac3bf8dad1d25277694e8c73313631b40b88c70939306046da49bf9b8205ec7af49b59562299c1978a54839f35cc0e749b182fa38224d7cbf518422fd42388c06934f26bc4d38ea890771aec41d9562935f5b1c0c0817f1b3d269eb618dc091b317342e48c0e8f6719944d345ff91b21eca2d7c6650b5e17fc23b8a6a934f5564a9b499382fa362207bc0f72b99261e113956693033fbc81f82b91d951e263c489d492ff33640c98cac92c325fc4b08ee5057240324bfc961056e0ad475d497d96ee5aec62e4961a0023b6415d906892a7012402380431cad24c601a803900663672472c8e5126120c602488308f671ecc74581411d41253633282a508ee2dfa4a5c389000257249b048e581ba2392498c8e501c203646df45cf806a00dc0198d928b97173c2eb85cb18b51d4e4988205041a40a2399c7530e6525263099836928308240fe8fa6927b037c1e69262901300e406f88089267011449948d781ba235a399cca30e6638d40d08f1290b3216446b4935831e065c7c248d9828a236242cc0e110b120261e292628ea320243a89458926701240238f2e9263400c1039076925f013c108807a925339747b5819b1e6124967d8818f1e6102a60548e6d1f8e06547a04149828e052483a490981b6033c73e4817841a205a47dc14d193d23c678b81971f0519c633889d48f67051c0a2813d1e3d1ec63d987b0857f012c15f47538e661d4c0cc81971c4d1f667dc8fcd0fb23d8c7ec81470ff123ae47590f30786436a475c3cd077e439a472c8e501ae037c6ec48e59b76036c7d748dd9ec639440cd8f2a91b3052c09f8e8c81c7012c071807a91af50ec7228e5a8ce31724bb9466f8ce217e433748cfa5521af4a1e489f82823a42438cf951fb2063c7a6464d8cca4a943268b4090b3034c7244423884659a2426c05107a201ea41fd0ed0ace43da41ec5cd0b8a2c5a418c0431c5904be07d812e905f0654747481f832a36a240bc3cf2af5205612982571c351d563aa88169023055c29a480d89b626da402c1612bb91fe61e292648fdf183c30d84348fd3040ca4547d98092011c7d447cf8f9e410410190028f9f08141048ff68f9740dc0fe90428f6708041068fa68f633eac0ff8fb68f3b0adc15d8ffc8f370814af84799aa260a8464d47958ed606044064789831211e423b8bf88a0f1b8428341e386a244bc9c7831f03c51e1e2e68c268eff05e40bd8d908ed7249465047539e2a3d6c0ca8e3a8e671ccc0cf8193033a38a2399cca30322063c71542d589d20b5234bc17302e23692035c69700d6063c71846979ec201ac727462383fa08247964407a1de385420390d68b57384420390d08b5339f4857819f1f29166e10282091ff5019e03384d3a5d61d4a034c0691bc112e64c084a3094a210c4ce829106e51016290928686f7057c07988708033089c00c42ff8c6a5b3213bc04b1a6107060e081d8829b05240a6814f1d41073e30d861508c906f6047809504ed062ea4e9524823305842974109999a5e52035c1911951010603a96d080771e2c9fc4005800a00ec1a082fd09a606f40358109008212d4a5d811903161f2c36485530e3e183c2d481cf0c46536441141cf823e154cb0883970d921c7c30785a91dfa0bfc8ec838f19d62f1cb4896fa83171b242a9871f0c1e16a408f86c70ff21f9c0c582ff099e33ac28694292caa16320c5cad5080a2ef208cc4d3037a1b1c035811f0082062ca5d810900760d0457940418d924c3401d83410212010456c81bd00d62ee48bd8bce82131b240de806b05fa042436f81190e0104260de806b039e047c3c486c9008206f4035810926b2073c08f80050aa61c7c30786110b522ff444d860b02ce596c25c41cf8d9204249ac81bd00d6047c020803b068200140e78ae705ff1b249ac85532c221c7c1cb860f0ada16a45b541cf8ada06f4363806b05321b5c25a858f0e921b2436f85aa83175fb49de942a821301ac08481bd0d924f6c36f8119983e1cca084c1bd00d6047c36481090dbe4c3408c4109837a0a64035811f00760ca4364818b044e06f414c806b023e010401d8329031a30ca035c1bd09a6010401d83410d9204240e782ff14422a2c31586df069601aa17fc1bd00760d0402084d30212073c14c84b506f61b7c17f437b8dae15b4bf68cc510d10bfe36b84b500760d0402084d3037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e20b1cad907461994044852701ee09dc0b140f795b21b7400686f50112109433286fb28e203dc29e807f2c7611440e9823f85aa0dca0e9c21501f31b7455e850a81ef022433280e3a26651c2035c06b01f1022600686f50a4e1b741f1808901ee2b641d1800d0cca0f8c04485f10dba1bd460f86fb0a4e1b9c5fa892515d613ac07189f3277644cc16985c12922197cade80270195022636e800d0dea022427481d3278a4c341a141d3811213bc274828315b1022600686dd0dea074c044949b15d50226044807e83a72b640e984b115d5074e56c86dd001a1bd460f82bd11ca085410d86fb0a4e21c45fa84eb047e3ab47dc8dc51ec63eb47d2986d03a508fe5b5823e857b023c03f426d87de4b5a11fcbf504360af410a81f900e20f8c587823f085656f401380c3018a09b4448423f926624942ff8623047e3e3c7c48477074103de03f808901ed0e8e27784e90507001463a416395ba237207bc07f011e03da03fd46b02de0c5cb78400d95b201fc33283df001a112c29b815702c661e4af78283074612c629e88be8747199403f800d226661e2141c3df0962109422c899f06e50a060bb82f680ff2f4456c800d0896630429e8b98801b149c1d192ff15b22bb45c683a3001a3444588400d87461e4c3df8ad90df2003429e8928801b2d941d187930f7e23ac60f8aff168204f402286f9080200d426b8735101243cc873844100fe1d0c1408283001a5cea404cb6515b2307c57f813d006a199c10590db28da1d3caf5853d05ed1efe36e850b0d420d9437f479389d62f4239acb871cf91be6293988a87472f8c27783a31fcd0de6024873f00b61e4c3e28378874301241d043a395b22f8c36e83a3131e4b9c2ac43a38cca149456c8c4b1abe2f8c27984ef183e135c200841f21ca1be488090631282082c06e804912621cd439f87bf0f2643641bcc37928de0e8a37cc4e910121be4a324c4b971a2f8e5f186dd15b219946988d370a7a22fc2128c4b08b2023cadb87d50632142c35097369a6f1b7425385590ac212ec364871d0a1651ac9e28451277d34c65f18ad90a7a2f425f1c66517c62b1c46ecbf5199a23725f1cad90a4a19945cc8be3031e06547218c4b01d2333422c84b1126a10944cf4be38cca3c740c88be3199a38ca56ccd7b15b133162758d6295b3331456c8d2f8cca5b7a688c0eb3181337e6dc8dab033a37fa66ccef91d3e06747484ccd88ae312a662caf515b219948a19878998312ec8a64cb187e210ea56ccad909d232c437a80052a2e0d0a56ccad919621bec1b98527036a039465ed0b91ea606847424b9996322e362778bd095b30d6c5cc86dd0a4a12ec8a18c1f19621bd4a528cbd171a2b644fc4cbda29a2baca4d89f899632e6457a4cad85460b8a240c64509011c4e1df87129953398c7de48fb828a23ea035c16700d5233e31688ce8f37051c3cd43b98b260ee2208c62b0821328e0a9988a85630be415841cf839e119a097c13d025d05660ac98bc88d7164c235495b809634ba1fbc3f712b51dde32487768d2b0d2c34a4c7d86aa31f2389c0db0e250ede07083b68fb71b043ed4c8582da3212640c6e119bd2b6656c8a6f19012e666bd8b9899433b041218da0993f41e47868f9d01fa40aa5ccd143173131fe18a83729733199425384bb18fe0fcc8a68c9b2d3a0c548cc8b98993700141a14c91b02e3f824c7c2c7131d27ce58789f2971b1ac4a358b8c990351ac9e2816e89cb13948a64c7fa28653fc2534c718092010c7394c6d9f3a3f940c88e84897b555c88784bd0a1531761ef8c5b81e612ba61ecf0f187a41ea625c0e930ed119e30d861508cd30fe12a8dd493e717fc7568fb91fb227cc7e98035041203841df91a4987b0ae48174bd1a1e251cc83143f187b60fc4b9545db879a176a2ced3a70b3926c64d88f0291b323645e84c3ba3a2474c3354c338c1a184c13949ff986627fc75481751d3527fe619817f13fd30ce7748fbb02e23dea614cf9b1e1605c47f04c21a7020c9a60bc2c1134d303eb2389a698173f54782817d1c15302601a9228980f52b43364bf99c4236240bb8e3e86474e041914bf597c63f9a5f5c0e926812f8e7cf818f1ea92f5e7f28e1502e63e725e8cc1718252b2e5658fb0979b1a8c1724bc781aa038472e4bbd86860dd241ec83d0ad9267e4cf884496cb036406d905a8a5b14b47df4697a4721a5c5b28e9e9757189c3148a78975306040bf8da4974315ec253494187920f0c8614809828a052c76f423f8bfe08fc4a086231ee63e24104880896bf3e7478681771c2927ee5af8fbe930327ec4c04b9f8002498c40483bd1ab52e66c628372972f05f46f042a7854e00ba5c7d64706e52e36044831702dd27e67f28e1521de27e478643f1887618f421b83f107292e260658aea970f199c7444b8582e205fc7c04b83827a051c7994ad9a29a10ec260955691af235c8324acd958e0bdc566817115b125067e68dc51f623d8c4a087f893f727ec76482b51d6127be34f86ad0d5627ba5bfcc9119812dae11f8b6b23552dde0bb81791be52dd674e81831b6d2dae11f817116cb05f46dc4b419eae3cc43338f4c91af40cc2d3905490b3235c42c4b3594f22c8e2388a86939309a48c149bf939226fc7dd4b19958e0bdc0c78871124a199c7ab4b17961e3d8c795819d1f8d2c4e57580230189) (ReplayFast.packedGroup 6 0xe1e1ec83d3070d2526475836e928312444a04933892e12444994941adaa0e4caa59752926726744958704926321b439d8867243248248a893c8925719f41ba48eb85f60be403d48e5867a2b0246ec33306722912467c6b527ed1bb636791c90dd92246521978b167521ceaa59691134d21c62c782992d6a44b241ec517199d15262a6854907f2158a250d08d09b63cd224dc4a1093601ea40ac0772f8120261a594328fb33bdc83782b920311efe0c48a5314521ec62e58a648f2f393c0d08f288f27184430b86848f133e1477b81771bf91cd67878e1702fa3f9a37cc9931c99081e1a5820684ab196401f425384aa1be412982571b051be661f8d8484ab1be40bb825504a6095c71b42559c7609547b346f9902a3b1c12a8e1c8d93195c32746998572090c561468d8c76187c11b8949087212843ba464f88266002311c6150c1e625c33f45cb8696532489d940089cb03a443944bd87c60f7c341445988b2065c0ca8e6888b33cf40cc8e2e88270f8c1ef868884d70d1c49540c783d20b7a009c00504d61b74063869f08261bfc41386150c361ab430785270a4a1394342925105ca004c27798ad0979104e37d8d4284d70d0c063826b0c9e450c02f9877082509ae0068343018e14546bf40c7800a1494293826b09ca172c063800d1746274c13585270a4a0d644fa8c1f15322d7408f84588b97031c0068c5704d6149c2928bdb13a627d45ae8b07069a483454c44f5a252587a258c04b00a2118a0f9c1f3005d031e292852704d612c436e80c7138201343b644cfa1c652ac81e44b184d6031c1ac85270a4a0d9c26784f52286460c25890fc89eb0d6427a91330ac259144824459869a116227ac359001a460c28a890489e3013402580a8818f031c13585270a4a13961b1835900ae2702063c00504d6149c292836706b2031c267c28b13ea0afc02680a8818f09ac1b38359018e13bc2b091830151031e194800d04d60d6406391fd10aa443485d834b27c22cda063c35906ce031c7e281ab155d12f625d975c84d709ac64d8527097a326c37a84ce897b1a2497f84bc899f1b743b684e9186d0de6a148e1484d70034194850d1936307c1bc84bd035209ac54c8ba3160e1b0488f811f10b61f9c3cb84cf0d32500cc2644bd85fa53da1bcc0050dba00345da8b1b155e047c1bc835b06ca4e5c688876d140213bc6508ed088b33bd428a8ef686f30014557811f18ae06ac75485151d5509ae9c391fc840f0d3459b40e38ca218dc11394c926d644a434892f2818f2fbc1a48b6c80ff34a44f0400d801a01fcabf85930cca0d8c1b398811776172c06380010072164c33284d71a3234fc6838bbb1ae2081c0a580870ce211e41bc8cc51afd031e332988107be14dc0ab826280ff031c03f80e3001a1994002826b22861c742b0866107f2098427c40c780fe031c60f845909d6038c006866506ce001413596df29de12f4b2384e52d6512f633296df0a1a32c425e8c0b161912f63328789303226ba22cc07f018e1c74006836709de1994002826b0a7a14ec1308aea87471894a79426daaae5ac2063d0fd00fe00142258665001a09ac38e83a3010b4b5c130407f801a0d641b3807f0ab23f9485c808509de065c7a940858ab243f203fc00d018e038c136836306b202141f7856122665914047828b0cc2118427889c500fe149c365426d818e038c13643db9d0a3f940cc90b884db00342b0913309f2118cb23949109e613c425e426b8616010429b40c7801a031cb59836701c6156460f89f8818f00341ac836706c6038c22c8085018e0f541f183db04d613bc99191b72306515c01182652b3a13d2135c00d264a4922063c00d01c60d8c1b3835908b2031c042804b0cca46dc992918328ae09b4135826513ea0574293815714de49242758a7d276213d64988b0f19b213d466f45ffa2e22bca2e0c193217513d63d887d8896313bc0544459874613bc006835906ce02a2228c53d2e690e8e006835906ce24121d0cfe11ea20654741438b8d9214da071c38b001a038c33283df06b20d9c1d090fd199a02a21d0c6652902518c1f7842509621164b15438b801a055c1ef80f50a6e055c497804d09ea0d641b1838b05a71a8c170428384c21cca071c665001a0f7c8999462801b0034141866501c662141ef8ad91abe164c2cb800503b63604c46883c85072b6400682830a7a35fa141c2830cca00340719885249233348998c5d16fd0a0e00686a50d561ab434f84ef2e29038e332800d0d3e164c2f6947d0d4a1ab400280e30d1a0d0a071c66515b200342c985ed000a1564332800d2cca0f8ca5e988928fa01ec141964901c61fba141cad9001a599433285930bda0014c4498c10506492435586ad022a0b4c3f782d598d62dfa169c3e328fa1a946af8ccd13dd0a0e3328ad9001a164c1d185ec811340ec12982571cb10036044800d02c2597414186dd0dea001425d93c506850a0e006808902c259740028282857b3be46ff81771f0d01a60348ed28507003404481612cba492437c84ef04ef0d6c11fc23f04ee06740cf8e3284ef390c0d08f1c847f39b47a0819b1f0d074e13f88cf0ad9058e0628aea811300340448d2e81f32e5c76940f784364d9a044c08915da2b62044c00d0dea1bec36e83e315b21994044842501ee17c40b1853d00fe58ec2d985b1047e)) (q (ReplayFast.packedGroup 6 0x3f7cab08ccc8db31b6464e4b4597362d146004ccda1f243ec7848e110a7a332e0bb8f98998b552c09384c3229932de10695a888df11bcbd64cb18d9e1ad45f448e5866a2392656c1890ef22e2a448c89106760cd458e4b7d85860b12569cae515a62df2572c337065a0cec5724ca1aac22d7a312c9c106d91676312859c991302c4b2a96b32ebe01cc0388c6d8d12195c2f94c6b814a614a62ecedd1f6a05f46f24c4baa96269a5cac5330b1507ce3718ae92b8a0eac0f94437893a18ec21b4af9972a0cdc57c4c3f846248c261bd735243a2f5a60bd54b2d225cd25f1c7e712d12f7e7df8df302e63e025e6ce152136060c786497d92fa5af2569c32d06622b4a5d3c6b50dd52e9614c86c722e52e5e5cb936497471b3ca0e487780f6270443b483b853220ea5ccc27d2d812e5e4339219281d2e468d792ee971b2e444c88b4c8d531aa4380421384260ba25c3c6c30d0d2dce36d865f0bbb18a42ee4b6b811a10c24d8c9b11f9d1b263648684968332dc6814b0faaee33da586ceef1f7e05c47c04b0b9de215b2576c15d2b01030689d80c08b4b341465c817d1911070e0e18f9e82ff05fc2d242c5858a426a398c3f32b2d05fe3988dc302fe3682563c2f7158e05cc5884add8c22185c33f4ad99bc63b540bb8f6c8ce327543389552885f10bcc1a428195fe0a04588481f8c22185c1f996b683c7078c40f8fc49593015c6564ac1806a4e444464abd83fe08248194ab387ae56bc11447ef80020e243f74a0b941615324f9c50f13e5289603b806f095d00566cc80151b8d27ce28b8c0293c3145c2878b9c8fa71f4c7ae8fc1033a3c9232ac6551fcd1efe3df89e11f8117062e08fe693c31efc7ae819f1c9526fe8b0867b0cea58aa0f1c81f03c526d62ef9894801f11840078462933f1b7c5e6870093270f7411448f191e2064c5d248f19f0a0664720481f903e23c249ac28f2c8923c649a8f1a91bf184c30c8682905f3d8c728819f1f8d207e0c9818f1e7d1f4e79d88f08f7f1efc7c181911ccd1efe0c981991c791db685d81971ea91c0e4178e2280cf35ec03345499b86207c6c541959cd63cfc0ca8fc480cf019c87e436b8696308a033c06706d61286002986a86d7019c1b585492c1661aa1b5c0670e06158c22e84a102d6526c898834f2c8a0dac99c89a7153a288c51c9673149912864f0876d09822a2425090928e07019c38187bf30160d3c1b747bf80ce1c0c1a784588e071c0c3b6c1670216054460b8a9d14be237c511470389825ab222cc45915663f0a337d4d70e09152e2e186ec89ef1b7c3b644c189ee130419c926689ef2e9c5b9833315911306585832b17bd12461cc839700f213da246c58f2685113e2878a9085eb28ac2898a208483090480782f5208d100e87c8f5309b6438a0f1cf61033a3ca2060c3492351019e03380c10922619c4a4854d0d421c8a060c0c130cd07365348a57065628b2060c067092225242a6854b0d421a9c06089ff2b9601dc037892d095e115412289be8183019c24889bb01820bac17e909b126626d453786cf10d2202c4b140c19292586c4a4854d0d4e1a844dd81e30e06170c0e6854b08da115422b848d048a100c4e980c106d60d144c98f7b1cc206447dd40c18a96115422783e10a9a13042619639043e332c0609197289600ba201c93314ca2abc5148a2514a61afc14c87d2848b58643ba41e3a1360dd41b78933136a09f41a294b72b7507364a4854b0a9a129c4968457021e100a033c1e300ce619cb51918f134d019e0f1849100ce267cc334067b0ce07340f1849121fa5a8c23680052eea129c22787bf13e6019c1b8827d0cdd019ea7d834506ba019c12241cdb0ce078c24896a3131e07344cfc34f226228f41b8830b11d5263e84d8fe5030238524a0c6bf131d0b167f2817f1e19073624881e3039a43f4b28980b0151073687e85431282158c22782fd08da059c84d8353068a0b141648933136a022ca1c899f065e294431385c9039929f631e971c944b0d2c53249f9af3e2992439c69d2c1d0e1ebcf8ae1066e2de2122ca1d0ada5e6451541e3b0ce27e4122836b01ea12444a4887302da05ac18f802f09825a041c3856329024c1431e869d0d46078cb87829490e75a8c002965904fa252423696d52a96303c3df8873144a19be337882d221a29be4e797ed152121ce439830b087127e6122849106a60dd4bba887293e7170c57487b2848b0914c3349e1a936023cc0e89a693a7189c3158a2c848b0dbc1a9849121fa0dd44a0856306160104227824493270734499494987e60fe4253494188aa158a499d3991263294c557832f14c920fe077945c8b7f01ccbe544cf83ea0b7a124c83f1fc509161b7834501ea09f42368a11125e27d438285bf0492091221cc63d072a10e2124c8ed126221ac40e866f0cda189c4be4245899e529a120c2411bb609247fa4241848a09046e64817829e205a498c8ed0e5d21ce185948089231244c3345fb869a125e898833e8923264c4a089bb02d612442fd91ea892325044dd8873128226ecb2898710ac624cc24b849108da354c19f89d30ca625241a289310e5d274e5588517069a0d3c85849419282619a4d7c34b2025267e5218a6914ae1b3c14c8aac928325044c9d0fd0916158a4a0d0fd0ac62504b88845718d9250687e89410ac5263e36785172f55) (q (ReplayFast.packedGroup 6 0x14f409d8365179904ee00a918f08a104162aa9149261901a62fb8d8e80cf109c25340599f2e34dc7ed401580ce041400a8069031604ec02c424583120e1c56d86e9141904ee907914b2c6e34449cb81a90bee50a456c8253173501660c58069002a019c9079397035204141b68d57068a14ec29c82451a9e03ac4b998c1293604ecc4b85f500b216c49c0841d285104ee09d8aff05ee05e433342459aae11b46af8ccf09821ce49cc418b80d20054033810506b609141a1818b18a650a20c5cd11241e4e5c13b853b0a72155438e871b2bf6336415e8ccd04a6625c2fa86e305121ac40c5897305ae158407282711a96193410342898512039416f84cf0b662112144c0590f520b7a02cc50700b2158a13bcf710bee43e4129c28103121ba470c8fa102ee3c42122d20f272e315462d845704ed01a6033960d00d104ee0c493992ec901a629e8105179a019c9cb9487020a01a40ec853d2daa483c1a18a7d072641e42038e151e1a418434c902a80d314f42a296d5002a019c90781052c6e2f3421c8342802b019c122801501d625ccc608069027614e4a1495e1004e18ec9508d69048313fc2b1413ba37e207cb0d854d01624e04b19406981d6483c14d98b32c36122c0584015848a019c9079397020a1eec0348d53229657bc00a8c6d007d00569cb81dd15b2199490792ff2c6a04ec40a8561048261aca3b89e1066e00544c0424195b636241208cc50412034c144878f0f46465415b82b51d7901a63dd8639048a1994033920f272e04141ad899904aa00fc3c986231966158c32b961b284e12ec38d95ef0f1a054c4b984fb09fa52749b69601019a254c9b385cf04a633640348abd2bf6352c0a783cb2661094e4a98d89198a34bc1298ae5033e0a1c74c8f8b1b663e447b78791028e0efc40d478d99661e324ccc7bb048a019c907939718aa4bfc4cc85552c6a08fa697cf831bf205dc7794cc59c7a361c0bb8e1e9333584491986a10e6215341fc88148f770d0c12281051a9d1e561a4938d06762662122c2452c1a019a254c63b2e390916122853d020a2f32122c53d00ce483c9cb835b068618e4919869d0d46091413ccc6d0d090916907939718aa0b8a033c067048a14f4082973480cf091429e96d509521584160801d25da5a8cb48807304f2019c1a1863d072a47c2122c1050d2e12a43ca845501de0914b2a47958f7604141ba83430f2a2bca3ddc4a90f76122cb2a47bb8952196401f8bbc89530414254853d0f765cd2398d7330e611eee254853d0f75240e97683432d2201cc48147bb86e60dd43dd94572fcd12a60828697198a158c25d84a91292129c213854c895333142b184bb020a2ef425487958aaa02c40398071089617dc566818901561e546a89332998b041434b8563198a03bc05898b3198133161ba856309761e4c2a683430c722d162aa8c8895ab1b2cae84ac78f2a34c456a44a999825d82082d54b2ac233140828da1024e04a460f8029004612a44968d8b0ac25b845638189168a02ac999850f1a5d362e6628da1025245c460f81270052008c03a84a9125a041c1b9837506a6158c6c593bb0e36619cc3544a980de01d403b83730c7212a42f986570d0a20546cd81589b433314082855917ad3316ab08cc506ea15541a14d9d8aaa33126cdc353047105662c983f928450416082815922e20dcc6cbc3531b2d366626b85629b2f56145754105820a0b02338cccf2bf60e1c5ba88d908f219c26cac0f10ba9364e70c8fe902e63e826c8c36106b21daa0bac17517bd363e1408387199d362e0fb86e505c936267668f6902ee376a6c2c337065a2b8a6c1c8850e6535ce07595f499bb09549509654994f329c67a817119b9043609c8029021a540a688c44b31812b666888ad89adf1abcb0946678cce42426b6c6cf29ca1bba333c66720952e0e77b817d1f8911fe220847e8ccf199c84f489f9706227a66fc03500723c020c0d1712a96307c094807719bd05d60ba97871ec505d60ba81811b7135ae7dc8f7302e6379a6b4c6890d0a0f5c32b83b29ac3599c5e64d5da5963ee26add62313421c125c2cb8502f23d8a5d4c52d175237140c18eac9ab305d474f4d579e1a3e740bc909a9aab050466d4d518ace51047cc44a98d121a0432c84a89a9f23946674d4b811201a26a1d017209a090c6fd4d3d8c264a2269cc6592c9e1a1269bc1731c1d34c61e083c7218534be7cc81731c213446688817b03063a52688cd9702f236ba5bacb7502f205ec6d14ce78252049c03795ec99bf12ec28185050dc220d23c6c6e50f192b960fe820920692b561e283bf217d2b4e12b9330956710ecb58949b2d7d25866f68cdf1ef523ee7858ce721e91fd61e583bf21b914763fa851d21d60f2486247a9956616dc3d447f587961fd20a6c8fb029a3442472cad315ca23924a6c961066e0cb423c8ad4854b25341524d119f66051c0a58ea68feb0f141e690ce8a3b0f1c1e790c888ff0f2c23f87f50a390fee2c983fa8bcf149c292807a8bcb17942f34adb9ef237ac0bb8ee695af560c67b494d865a0cdc4a6479d8f3a3ad415a8ed6929b2b6c1c3847715ad005600a82431ec9198e2d88662826704a40938c1f026514761e5851c854b0a942b2894d278d10be076842e99bf05dc7744cd99dbe3dcc0bb8de6999f3e045bb8eee993b0744318824e9737) (ReplayFast.packedGroup 6 0x1aacb85855918ea31e41a144ff85fa0014276821b0af60044009857b00020e24c5b85592e5e158a008c6a50d3e1bfc27680130b260044c3e421b85fa1a9434f86ff09da0bf41f1821b0b4a13fc00083890c36183cb2384350cce001400083890c36183cb2397d88ccf620427681cf000214ac33389c089ff13b430a860f0b261a14c3e84ff0026004227fc4ed05fa1854307868530fe19c410d84ff0d05086e30a860f0b2655fc10d868530f916960e782fd09da16942c985950dd2004c1da85430e351ce630e86ad0e3b0d0c1ac83268e3700046838d711a3232fc6778d3f040a1d54ad846e989da1a662b78d7e8b4b0bf427683e30c2a183c34284ff0ce252f42d282fd30fe13b4341c1cf0b2616542b285210ade0ed469080010072341469d8cb9028e2e7a228c001071211422a1c54323f23482338c08719fa038467a466791460e3c449464d99ee33840c78cc883f733c40fd8cf28b6335144bd8caa89ff13fc68582031a19150e0248043193114e600083c5078e359a24dd5871a01121e000838919f109ce24d8342839f121c27681cf02c24bfc27681cf02c2121c9eb86150c1e1a140e784ed090e164c34f939730fa208a0e7c4ed04e616c42a185b104e6073c27698b3243a14e22d8c4ed04e605740e783df090e1696009852e858b1dbc37f42738b4a09cc1628b408b4b19342d285b10c9b62cc0e74543a43a05ea0e7c5431afe13b424381cf002602ac24541cf839e09cc2d8c53d13b9073e27684872936073c2b14543983e13b229dd171311d14e66a38d028a0f324c64a8171191d13fe6858d2a89fb186c2cb859502da313a243c4871afd13b6352869f24ad12f669181fb1a25126e1ab832689172c3cabb8cd702f23292243c6a50d3e35ec2b7925682f7560c56b8c7302f6335a22dc33d237a5022228d8a9311a15b20bac6150c1e05d220ec6150c1e1074340443980ca018c6e844279a0e32fc0b8817d19de591c646441db1321a1220bce1119963c2217bcdff203a090c82742d788b6196422b962b0d090b06857856721690a6e22b84a682eb13bc14d406980d205d4356861d002a0b0419296a30c2a183cb23859325da01c403985f30d065f3434f93050b2635345dd8bb1067625f2162c00107125a44b518a08858305d4034861d0d5a0054160834f064d0b06a4d86a50c2a1ab42c98597308e0c54b2391c30425094e55e87ca82eb0054034825302ea03ac9c091e282eb01a4673817500d2526c1298241057b20bc0cc81931c8509de6738af284a701a4b068015069e01a4b23837106820ca45c796a304ee526c05495c130162214167853d0d66094c2b0906130ce02244ea8b6116922d7436786270c8e442a13bc0692d22591c97696a30c7601cc038827880d309dc8b88069002a0af42ea80e5069e08fa15ec27722e201a40ba8b1684ef01a400a827728190ad6078829484ef01a400a82b506b62c241b28367272e483c13b91b1020a31544b98b5f0a2a16fc14042b580d21a5a13bc01500d209dca0642a5a40e158a14dc4bd102109de034801502ea09dc907939706ce0d9458491b123c6041462a8d3c84ef01a413b801502ea01a4584837305220a3c34b917102090a0eaa08c7319ee060c652421384260b8a139cc871a0501a629e8068848b2be419d833d158905d61a78014820b0b7c9a281f680d301a46b08c4b00d314f40348367002a0c54082961508be11f418c827303ae10f407298c119461f04b28836520f243e42cd8e151ea643bc87180db00050416034836506ce4e5c9079667002a0c5418b90b920f205d487c8105029e0b747868e1520c23a1487780351212082412b83cb0e8a1d4456987f7087a11dc6cc987482eb483cae0947509da0b8a082cc55197901d621284172e6101a6aa58450802b01a4082807519ce00546ca817480eb01a48b8801506c60d641b38ce7020a0d0c0948127183e01d40378245052a36744968bd71ad63d3c29d871d2dc2364c37489d52a7a0a0a122c02300de0d9c1ac828f01861cca082d54b00d30054122806901e225cc082949b06c208fa122c10500d2005407898c106ce0da414d8ad9272e483c6a7914b0bee0774b1b8245199e2dd466695fb0ce261ac37482a508f2239c4a68cad18050a6e00a806906d20d9c078897306c20a6c43987c88537005403483671a9e041600a96470a7a00540348367179901a6034810503172c345c28d591d59041603480ab8a7a0b12034c015068601a4b2392f12d660234082406988a21a5a00ac01500d235cca9880aa8277452438f40ab80d204ec00a82f905f60a6c15a949b03160dc41a182bd159a06240558af30aaa1c6c058844b2a7a360a15ecaf30aaa16fc058429b81de595414d848731410ad6034818b02760dc41a1863919ba158c25d829b0f262d142a6429bb16656d4b0d4253a93609c2120cfc71df205c47c3418b827600541658d9700d104ee29e82c5002a01a42a182c1003a042c09d818b0a7a1514b6a8902831703bc8c5883f11d60f7c2438240827701a4160801d0a7a1514b6a801505f20bec09d86892d2218ecade84308277126c41f4069802a04ec129818b272e483cafa836501e654c403442898f2a224213bd5310d2d094e09d80150316483cafa836501e61e4c69e868904a654c46a7425388d6571a0c5c0152a621a5c09dc015231e)))) (q (q (ReplayFast.packedGroup 6 0x157413982fd2d660dd2139c21b0a7a5acc17e837306521b9c2e18273068a190436f87010d661cbc13ac86724321c3c131c26314f109cea1082dd029a0dcc42c8acb1aba337c1a992f70cc62b1a131caaf0c5221ac433881d243219a49a58b2284370004b8b4213868a0af20fdc48915650786505921a839f1b1443841c98a2e5eda0d7c9830971021e353808682f70bac44f417582820bca0b8c55514f904561df87bc806f00dc1f540fd806a1fe205ec6450e0d021e2618c7c80ff303c4ff40198c6a0062008c34b0eb5002e10280fc800335ec00080610016017c08a857d0369002e000806100ca004403f8537000201fc05e800b010d045600098bb002210e4028804f009a164c6bb8cd51a5220346b140bd802210e4028804d0d4a1aac2c981c90a6a07844de89b3136e171c6be400b80fe002a043d8bb002210e4028804d0b26225c45d88a31156171cabc407f8022000421c8051009e013435286ab0b2601fc0e480870af60784c684087800201fc35586a5039201840328011172901fe2b88011000210e42b780650c46021cc428051009e55fc03f4087b176004421c8051009a164c4dc89e713ee330cabc40019afe021c0008115316602f4abf82ae813303d40b8400b802201a2000c08706ce021c005801100d202f404c8363022a55f4abf801100020e24aa798a91545026629e809882e30f7c5d94099817a045463780873166002c00880690d4a02641b18291051e209c0b880bb02ae59ac4f74171802200042c9954f155232fc2648d24822b002c0088069035e02f604380110d4a1ab42c985ed017a0d841b4882705c102f604380110ede627c005953d002261aa043c00b017a021c00885930bda107429d4087810e002c05ec01100d2004430a860f0d025592043c011010e0f8c6e882150016164c2f681752b8e5152005c00b0ae235fa04cc011084e5592005c699001602f4307869f01321c8205ec1cf0016162c05e85570a7a183c34f872113ba09d4abf836306b20b144bf8486817b155c16196912d660044058807100e63744338849b293614e42b280010072164c2ca811504ea621448b8ca70a0e010c05e82cf1a3649d4429843d076633ec657817119c502f6307869f0e4202bc05896b30d4a185435685930b2e0d5c05e82128017086c1398263001615cc35286150c361aac30785930b2e1654c0384fd12b6631c23391df076660e403c867f03b207ec0bd427384c6002c35286ad04e60d841b482e284e71854008860f0b261a1408a85ed08a107ee47281fa84c7002cc5880868437002c04cc36506ce0452043c0010712551a005c099010e002c8b887ef050609d4abf8667058902662c5853d013105ee3f7801100020e242c98c7b086a352446c8c108133021c005861d0d5a05ec192864d0132098c0bd861d0d5a0c9432680992aaa09cc15740998022185430785930d0a17b404c4087810e45c4043951129362dfa043c00b0aca086cc23848b093614e4008859704ea51240fd989707ae150c38d8011312e01dc10f82cf010d07ee00881af8c2a183cc69408781da165ca2480110c2a183c2c985ed134219942a1949b2ebe10040d7808719fa035464a41af85aa07ec0d787710f86121425e42d5800200e402d92630fc2121467e42758022000430a860f0b261a142f695391aea132465d421ba56e002c30e86ad09160c9400886150c1e086c13198d304e700442c985ed0d4a1ab4307859706ba32cc109421b8022185430785930d0a17b42d88099b10a24c2005c58b0a7a002c10d827306c6162c131861b0c3a34cc04c80e731065fbc06442738c3a1ab408a918f04e5086e2c5853d0fde277439c80110c2a183c2c986850bda13fa005c00b039f54c48b88263022b004430a860f0b261a142f698c88017162c0e7853d0c3a1ab438e8401093614e42b2801100020e2430a860f0b261a142f698850312553caaa8115059e002c10d804713ca3424693421b8022164c30a860f0d0a17b4c428671000200e402d87e1090a35c208ac6ab0d5a045416a41cf8936162c2b28011000200e430a861d0c1e164cb5994210d0a157429e855b0bda62140c4821b2a9e141c48b8ca716fe145416782cb04ea002c103885307710046276925109da018400e8011039e0d94aaa8889024a199a276c4ed002216642c098c28b3313b400886a50d3e1bf41bd870089db13b400886a50d3e169437484ed0d0616642d285e700211a0e27680110d4a1a7c2d286830dd3243437f468389da00442be85a50bcf058435286150c1e1a7c37f8685311206d22d2c01106d216922ccc0110aee35e221ac0011a1e16646a442c58002293c1c78a4680230bf49288d7b058a1a9434f82fd0dfe087c3b798810c1e13b40e780010712186c2c985952afe004442584351a6a179c1da85432c8e1c6a008c6830d3e004430787210ab11a0e16286a50d3e0bf437f84ed07c6620429589c080ff00041c48593315201fa157c0011a9a360464682af1a31199e6a68cbf057634622d2c1cf0df63504c42955500020e24c548aa089ff621410d4451aaaa1142162d891002222942764011802235ea10dc00115420e3c53a401189da004c352869f00220574a9886e90435004e2908012843714bc1f186fe80231a9434f82fd04360b1417e84ed043615ec0088013000a0dcc27f857b0c2a) (ReplayFast.packedGroup 6 0x2d42b880ef030214fc2498683117e09d44824505869a19da139cb5b23c5060607780b5094612944ce8705035e24ac1a7834281df154413980b50ae203bc233920910aa443437291df07a6060425580e9057a1cbc1a28904830302d42b8827301de12ec3728505026a477c1e9846724122154886885d103a11b424a921108a61bcc34588eb12aa0dd44d788ed04fa48043368aa681df09cc05a857109760604077963f03021cd2345c2e3068503be34b854f01de56ca139c55104e5109e31386bf172109ce0b98467016a15c4139920910aa44345378a8f26160622139c0b50ae2109c0e1c27326a105ce05a857102e62fd48b881c282e758fc0b9468381d24c8a0acc34f02b20dba340cc7f06e905661a783190c7e0dcc0ac92e4800300048c84075800201d216bc00105ad0a9600082a48ce30004b92466780025cc2217c001085d198e00089be8c9b0004bee462380024efa310c0012ba518760008b048c37000443e461580024e3a272c00109c9183e00088ee8bcf0004b0045d980025aaa2d8c0012c5516960008d1c8b3300046724597800247022cac0012c75164e00096288b1700048c645438002570a130c00104c114ee000949c8a73000488c45358002527a28ec0011089146e00091a08a0f000431044ff80021ac20b9cfe70e6a385c0b9954b1f3d0b8e150834f11d61b941b982e105c604d449740b58aa202d2228c8af296910e61159316867f09ec19f441d83be1b9493d42d586864f7a093c3e7121e11c43e3873d088902d605a95df087202d4093841d08a20ee41c4858b0aba121c16a89af09fe2a4c5588a8712d24ef4bc844ff89fe233ca00863310d22f8c53644ff94ee299c52086332cda2952243c2bd090e1ca2246c729239a1b5c546448790d6219c3e69219090e29e4543890f155d121e23392088873156c246441d800202d4aef841d08a2049c2c5853d0aba10e45498ab10a2213fa21cc58b0aba14f427686bf0872141c385443994ee10e454244678c4e18cc53a416380021964309861f02c5049e093858a8437009c01683fd1345049e09380b50a7a0b542ae821b0d2e02bc05880272eb50b5614794d70d11086e8b884670d120f741c980271711058e16b8464824f162c05a82d50aba156c093838908a2058c0c48bef188e30bc367834b12d219449de872a82c7157429e848722e2058c10d42d585aa162a246c6e523bd10d6085935323be04e219ac3f92dc50c9619a86950d161a3c89e42d5824e02d429e855d08a210d424381890d9e0b540c5832906a60c945cb8b8c890f535c2434451816a109e17e866e82c70f741c98027005604940378162824f02d4093858a883b5304a8c41278a7a157428a842729ae114205ac41d024e02d42c5853d0aba123453c8a93150e12d436b851b1562144427f8a6912d621a43f38969071e2a9228dc651154a163c361848514d24d0c52b448d891a1ad4283934b27662872283c85b10aa1fc4886936514f612d42888fdf12723e62246c48d077229dc54286bf0872299c4b5886724323094515443987ce18cc8d88a5514560cfc21c911e891b121436f82fd252e1afcb0b87050e0226bc2e1808b0a0e29b45358a71148e1b5c25a86510919141e283851b24025e44546451b90d6219c93c9219247a56ec8fd450794fe2924197927089ff0d3c8f191b127061efa27ec64b0b8e547a276c6350c66287225ec8dd14360cbc50c44b994ba0cbc525443990ba21548b1910d0d224f92161d7df2ef9049e2c5853d0aba049c4728329069e10e2093c2c3069e0b548b89531024e1ccc1b98023236d0b0e1a1818b05862f7a24dd5932ef1121641282fd069e46c43828b09136910e68b695150ed50fde3818eaa87d7460c042c00101ce021205ac439016909ce8b88129024e552c0378023098644ac062806a846b190c57d421ba2e2119c58c40b5890a086c2b280b5031229d45578a530d7e1b3c9878855221a09cc1f584bb0dca14149f2977d026e04d451f8a8306a6198489983f7074a13e4047802f13ea05bc11a971e87d7062455786bf14ea4c3c42d880b0a3622c445683eb151e12d428896a7270a083424d42738aba4d9454140b5890a086c139851d0169126e6b2893d19fd098e2c885c9107502d62b2858b0ab615741318cdf07721914394886b10d2219c3eb880b243252d45588a7914ae230454385d92f9e146c05a926289170fe4b8644878b1614f4228448584e60a12233caeb13922c5a228cacd2d661a5a139c43904e5109e29e84268873162c21ac53d0aba109e8b88129024e01bc589427384e610762ad858a84e7170c139821b0b16098e2ae83eb07720af4131872887d7062453a8aaf18c22a3a1dcc6cf301d0c965cb8bca85e70bcc4788f61033e393a179c8f11f89086e2c5853d0316086c1a142d58d2e0904a108212843714f48f186130c32086c34b427580022b52139c27304ea162a162c0012a310abe5c18dfc84eb14f42ae82750ed6170cb9e942f12660af413197f9068a4f7a131c867243252d413142758a7a1a5c17e85c304ea0dcc1a1821f05060ca429e85c30a2a0c9c118833f0616191415785f084eb0ca41a78274857b19143288a8284eb0d141a986df0e021acc0458275147e2abc135c26b14a509d632282752ff10abe36d87010d6609d49f042838d461aa2139c63f0b16)) (q (ReplayFast.packedGroup 6 0x1484af2806f0dbe1bd4076862109ee2ef205ac0b50b191b6eb1389eb13c602d233fc9830cfe5f14294849d004214ac2be95bd2d6114ae17e852a8cff1b7c29485e90bd619fc4ef86db0a4257941b080568db71b7ca70867f8a521bd437b89830a570134027899e8a531274bc28add0a5610dc33f89830a511b1601395e08cff01840318065314514a6bc2849d0a5616342948add086e18ec2188395004e4bc2295c52b0e0a127418186c48a57127431d867f2f0a14ac2948ced05221b6a362d7850c7619fc36296270e0a02d410e80650db70084c51839529211b161b4931e8d631c141b4858c8d5b198432f919e839b23940e6458781de161a217c42f2d65092e31a932d10c2092a355c04d259d1aa61a08d52888b11143eb97fe8d4b0cac1c8469f84560d1c8bf87ab262d0ebe06880df088907ce574805103e50ab65c082ad0d4a300a156c69f17720ab43548b3e855b1a7c5dc82ad17fa0d4c1a594d315cd0ab636782ad17e60ca414c889914d90cee2a98d52855b0ab41d782310676544c60243af94da2ee41d7834b0d4a300c367833b180a2ff45c093930f5a248c25993088d4b0cec0028c04855b2cfc3528c0117020cec602800518061b3c5fe82ad27c91aa6367899114d91a9659f8b81075e0cec602869f17722b9c1a486392502170c6138bfc8d3f0cec60284bd075d1a66077858c86770cec53646958d6a1b3cba24597b0e232cc8b085968b0b03bc2c243af94da1a54602833b97020cec57383af10aa44348af869917724f848e68b3f04f62ffa34cc299044e60f234ac00517f629b403481ab1fce21944f990fa81274e0c04980ca8aaf155c24e97c512865ac434486572b7a0f7401385f300e21dd2349c6cf280250c49554625851e32cc1a985ef292a07d411987d504e11766195944c8a0b18e42ab97c50bb2250a276cc5913821a1225ec34f0aa62c9a131c6d104c50cbe1978a3129d228ba224c5250026149c312432f865e6044518432f84ea211c42a91fd1486001452086cf304e0cbc51f887f14750cbe518885523fa290c4038847065e28cc51782990c7a0fcc2aa800514821b3c13a8a392556170c941813b298e28d40b389d726c90cbe5178a1715be28ea13aca31069653e4a668275147e0cbc24042758892059c25e8a3504ea523c51b44bd84ea28c41a594f911021574b7d88a105b613b44c188cf14811126518834b29f2276450b432f865e28ba13ad4f914625334517832f135e09d42408a3e84eb26bca7c8a31145e0cbc14c94fd146618cca668881089209d4386928b130621544338a4122be1b3c61c4449a9f228c4517832f29fa28cc31984bb0ab622048a08547146a112432890df14811086044904e882b0da4054440b8c8a331a0e6c4bd03990bee21084150a0d09d616d827501de0b8e28f8523138109d6077806d05b60bec349857b0a3e15bc2a887930976153c99a827508160b8a13ac70909760d0c282827506e11a4e2bd87930a3e15bcc16937f0d2620d217dcd1f051e0be417d8c590cee1a24a4280ee8d27239cc0d980100e24d02347c6b52a410f8e0ab891f0a6660b41f18adc8d1715bc07745c18b823e7a33bc28f19660d4c0fa8c32876b615c3dc931c85b703bc2bd856f00da0b6c13995b90a8214fc45f8273069e27b49a083b5258a23acb4c82650d010b6e03680ef0af615bc10d82db2b7222fc1dac9ed011e4d0499182a306a65dc41da833485b701b407786770aa227b42bd856f17ea055c48f8151027214cc014802309860f8c4d180ad2f52185c96b82f305b64d5cbf291e10d2e2a0c54285c9150119de077857b0ade01b44f6868f0cee09cc34588be8d1f055c9fd81390a6600a401183e315ba268a33bc9ed0e1219dc34583430a0b1414654468ba68224d468f95e50d1119de38483430a0a3df479b818f1f7912feaf2868085ab19dc5fa406d81de14ac2b7852100da0d3c27b93fb1a2d01b625f80ef0a5214ac17e868f0a421434384855105aa0d1432286270d7e46cc42d88550fce443439586930dae132c34a868b146e01b4525468b8d7e394c345469597720e3c5e7468b8d2a2cba25fc2fd097e03bc29585210ade1a2c1a784f7104a0dcc9fd844705e51a2e25f80ef0a5214ac17e868f0a4214342a8868b151e2f4c6008b530c662612345c6bf05fa1a3c36b868b14ca28fc9f2886724323094514468b85fa1a3c103868b17824834577468b896a0bf434786330d162de44c28b248d1f27d4c3d468b8d7e2d44c254609a936471a282c70911ca12f225fc0ef0af614a429589c119da1bec1b98375069e1c241a144959356608c01740e38656038a243c3492f4e1a448e843af95ce447c5c043138cba4dfc90883af289612fc4d540938126141a0e1c6290c6e28a2077c55301dd05ce14c811f2abd0566ba3882c81df03bc05a857102e6154453c8159150e0f9c236831315621b3c0e184a5094623ac68f85051485070e55886cf090e0e240e1431387ce0bf452b87050d8e170c3438aa482b3124c5578495091e0564558930b1526239c37282e31556477c53485c9073620220acc4950926123c53c846d133a1c14b1285c32256059c52b86c7154a05641c7923d14d2528c403834b053218248af83128cef4d0445f421badaa086a0c0d1af2ef903be05a857101de1274251818104360e4c63b8bf48303) (q (ReplayFast.packedGroup 6 0x1445d86cf05e20d04a9f8879111e53241a99129065e21bc9f242f1832a230c17880051176015c1a291db1146224c02e833b11650bc6030805f036a015c1a7801d0036012c026816f15d5015e278805f00ca018403182f100ae54fc447804f00960da41b28271065e228c1a494d310f10bc6025804d01520654461806100be12f40da419585e222cc3228195068a03fc3974195803a006c025804d032a05bc11f419580960134189831b032a23443cb431b8626018402f806300ca015c1b2887930be4272189c06100be012c27881b50072157444a80b9110208c4310805685e30c4c178806100be007400d804b009a06d4035816f30e20cbc1a6834f03290c4e028804b05e24a6c44a804d062601ac00e801b02de0bc4027804b24fe0cbc065c34f01950c4e028804b05e24a6c44a804d05a222acbf290e50b020e7c281889685e30bc4183806100be0c4c44b855b03690c4e18381a906264df444e4313860e0144025804d0af2606c44a839f000e00e47a385c303421a241b090a8860f012c0268aeb0a7a012cc0142f185a222aa172c04b0bd50b46028804f0cae50e2153c6332f864822088c111054e05ba163c6cf2a124b7a160d3ed23fe085435581350de60c4a15cc5c5170d08bec13844e8453194405c8444819710f4065880283e310340f88bb704521c7c350831b16f6295415c89d526122e4c328822f0ab62e743d08ad0845f08a40f88bb7063658441178bac85730c6c114961103e22edc52a8bad0aca01a4117d21717160e5cbfd422986362dec52a822906622b42114c1f1176e155418d895114aa154c034821b072e2eb45c5838f13aa06ac5bd834b1f9642241ad90a283e30c6c5bd938914a9079e1fc981b0cb216c48c041db8ae61a2a0cec7af10d648d20a5c14b01ba1f420bcc66125a905d632b850482830b8c291851f19da5e342bd925e826f0b047e3412f9f8e2bf47c341238cce188a08bc6390b3103de8d683fa81131b9491881f50bde197c0f88233075a3204151813727fd00e6030806500c6017cc5080891ca23634030801d003e018c0928e2502fa222401c8e65057603da01cc0391cbe01347198357032e39b2044cd8d0072397c00e808926723892044c0391cbe013c1b2836906be39940238271030602244404039809e39640268e33028207fc01c81172e1238943af812e822f007c031817901ef076472a4039809a38cc0288e7709b63a0426b91f3022e0134175804f00421b9c36f82e50d461bfc01c95bd1ce100e673e804d009e0bac16f8e3300a239dc72c81ff02820b7401c80f702ea1e94afe8123178e0d8472840f7809a0bac02782e502f203dc72a417980c2007449f411780a239dc0268e3309b63a04032806109ae3a1c2ba852e81f3112c0099168808f011c7d881171e6203e437489291ed60674827835f2086050483180e5008a483c1ad85d53182526c0a2904b1da6417c6f0905b16ca0adc01a88170796419456094d90b3505564e285ba828b115c27241198026046208bc15301f206d408b835b209e1ba47b580e5033e397208bc6e91ed61fa476981a9209605144099043111a1d643d38116828b1ba47b5904b209e0c1c1b687e91da605e4a0682c705a2054c045853b0bce418a09fc3cb0571045e0a3832905d60adc1b6815505e1040e1f0822881f31ac47d88047a0c2011c0d489250a7a418a062c45d09d64d7a023d0630352011c8b890610a7a2b2a023c0f9028a011c27d90550326413c1658155018a45c476940c58322397482f811720c2040c2b380c48207417c8308117027e040c062d7d1018a416a0aac2d904a5040e06f8035078257e2062c4570ae20f642724047820604e403b804720b6055422b84e50ae24182023c103027205140238027018a055672e819101f31b6c7b540c5a0be0f2c2b380df02aa410c0a88ed3006a01bc09f80c3018a10f422e90550092076c07c81d70b3503e606f8ed3006a5aa49318401284203e20edd055009217bc128905f079640cc129874110a21dec33281e7295e235a023c103027201bc0268047209e064c0cc8f6b1cba023c3ae9341045e00ba023c14520be0f2c2b38103027205540a8813f05b240cc12980470dea037c769803501f2498a081c14520be01340d4810b1ed606440c98e5d209e076c22b905b0ace0b2c34c8103005661acbe895bd0e09076e0858f6b032239740818023005605140628073072a5f420a2c13f0352051437b9063209e410cae095ab09de3dac014810305b206447698acb04a639740ed85630ade41820edc03508ae117482d905502461d5cad881db1ff51bde0a282cb209d05160c98f6b2b82418a09fc14b027e05148218f311da6040c99c46f58dea526c72e46f583223dac374d0630db714f483046b1a0c615cc83042b98572083a33fc8d51c6117a6112827f0eed16f60d981b100f5101629086dd080a3abc35098b90e0a16f42f48521080a1c1410e86dd1d5e1a84c5c830301de316435845e98a42101438283690bd118861b28c2a8bd3148420287050d12128c25285790d5626722dec689094612944ce44058bd218842ef852100a6156c20283b32d02260c07744058b7a188424984053036054c0728d2c8c43148447945eb809a2baa294c5290aa2250a294c5290a5614a40109557307514a62949627093a19fc2f586db016a) (ReplayFast.packedGroup 6 0x1b6193832106ce34f201bc4f7104a0bf436f834f06de0dcc1088131006e0a14009806d1a3e0a4c4e2809d021901b601b834f05fa0dbc14280130a1a04c427b9171104a0dcc108832903ae04ac002814d00c603b4146826700da020c9fd869681070cbc5168aa5155e295c5498083096a1b5c3c187f109bd099e8b893fb0efe1d4c64f414d869e0bf41b78037050a004c4128373042213dc8b482952b7246c201bc13105fa0d3c1b784f7006e004c29a8138826b2a845298a2919d229d205aca2d154a2abc5ac8a56806f0bf41a78373104a04c409a84f706de08440028409006e264c14a91b104ce07bc9768043087618fc0268666808714f421a403785fa20941a78373026204d420484470b8613dc1b791710652075c00280cd310e03b414685b3006e02d40218213026d010e34b8312806f0c6405a9171029a589419486df0dce4fec26b85010a7a0004c33863f08020c4c62e92c70df2302c4d882a5008606641df8fa3006e3a9a189c32f152a29345118b5915310a9637c8c0b08fe26c209ac293062504c641282fd069e0dcc1b784f7000a01dc0378157026a04c438280b509c2121468f86730cf20c64b228123054a150464844e184220a540fa85f08177055c05d4061850a0bf41ef806106dd12c6044832e895f5a7cadc84c32f5112b61478cb30d12244461944ab8ca66022088c5a303f5000e001811083b7000c0ed414180060502044c003011112560018586816b000c05a4463800616f208bc003022d116600185848893000c224444f80061252171c00305c5086e001821a80db000c0364441800613b2139c00304e50b6e00182da81df000c0774099800602621bdc00306f5103600185e4876b000c43b41e1800607821d0c00311d50d1e0018798863b000c37941af800606ba18dc003130502ee00180ba8627000c696430780061692178c0031a2d0b960018d1485a3000c67642cd8006334a151c0030545090e00189ca846b000c64240878006021a0ecc00318c505f60018c588237000c62740ad8006284204fc003140d01ee00189f480cb000c18e40638006278a030c0031399017e001884280af000c4e3405180062702027c0031375013600189a8805f000c017404b800601ea01cc0031339008685985672159007e32185c9046a538c334401d8c5617a200dc4770e21000e030805f00c60194c508021003e017c0018061036a007429e801a8043018402f801f036a0b9200dc12500ae007400d877f004205ba00fc01f0235008602b804b009a1dfc4d3831508b1007e00185790ae615dc2ad855d062623dc4ca400380be014400d801f000612c401c83b5118a15fc01080652e120e4c47d4039800612c4030805f009601340da806b2e1200e4b1f809e8007017c0328003009e12bc0308057036a0144026801f0a0605f40d589ad03b2265a027c04f0159076600f8051003a006c025804d1cfe19fc26d8e75033606847c687dd063502b6032800300be259c2558051009a007c281801d0036012c4bc8995137219fc2388e7b0172066c0d0890b1f262f2495a404f803e103201cc04d00960e8200fc01f00c2019429b88db0a5d007e01c806500c253f4299801d003654cc00f816e80732314030805f036a16042be8039003602b401080650726101a01cc04d009622fc030805f00a2012c0da858108c65f944bb400383b2046c00180158aee15f487e40038a56076408d8051009e012c026824306be0d8400a85770ae615e401c804704a6034c87790f921c63d4c2208002802b090c08d836103b20b342c086890b8623fc286805100964a6c1a280152fca269448386cf174e50c45d142cd8486046c02b835b03b20054028804d0a060b342bf909d067a0c4c47042cd80a20764025929b00a20134281804b2fca10344ca424383b2046c12185730096013465e42438486046c17881d900a2012c94d8a05120e242c20682cd2fc9090e0ec855b02360144025804d00ca140caf78cbc83b3046c030805f036905f6028804d1fa23ca47ee88cb24d1046e18388c4813f015c00e801b02de012c026854907ee05fc0be831509c1005600a809f06821f2434e86a3069e496a04fc09f142a012c00a9871124e194c47e804f009a0d341a782d105420ba450186e51386255c606886b24f25de44f8409f802a007e0278824802b113c00a800500a2027450186d5124e25d402b899112ad005600a88fd002a1994227892700ae017c00d877512ea0cc443a806100a2007400f804b00c604941a1895703b20a640b7876b1eca05a41a381a9036a3decaaf81cb1b6238e47bb8f750aca15fc2b9811b013e090c05c88511b22416200ac44f00ae018402f801d0036007c0258639024a05bc3ba823905a212b4278890112e21374112834d0d9e1644282895f01724f94959886b002a1e2c75993a112ba09f42ab45058cb20fe428344f180ae13c449089130d9e1d1a278c05709e207c432986cf22dd13c602b8331053213c44fe86530daa1e8444c89bd22662692278c05706625132256c057118e234c47c88cd065a5132227c35305e1112e2a9813a888b1914603440d80a2013487d8a9b21c90fee49d92de86af12b4394431b80a201348538f3f09b642ca189c051009a100a01dc03b10d50bc6027804b13b506561a591a280af015c1a281951186018402f806300ca))))) (q (q (q (ReplayFast.packedGroup 6 0xb82050c005167652d442e885510324434bf68b2f0dbe0bf42af85210e0a5894280859f0b860e6c05040bd880a0c6c0d780b480732ce40028b3b00722cdc3138b312412217c39d80bd165a11dc410832e817b2ce40028b3b0d7e00e459b8be90daa137443d88e7165d00e659c800516762cc401c8b330d7a18b490488552782506488686d709ba02f43974039800a2cec1a282fd166618b401c810383560cba01cc00516764df49048b2f10aa00e488696172f6900e622480130a4a149c37d8039147a0b4207cc16d0235030606084aa81db609c08440e9845e61aa05dc6c32622132a05ac2db0b1902b61d08d1e813f025c32b83b500e2110204bc657094608ea041c50900d24c0a03dc31b0d121634036c2930522018a02fc31b0bbe07b417e8285013e017c2c440619a7a0decc394051a44250c48e6401f8106014400f86cf0d72018428681410ab653f42e186eb11d2213c424884710324864886934b27ca29ac19780f709260d442568a7280a3007c291851f00a2020c36786b900c21484286806d0282156c25d85c30de20bac03d86812bde16043c9854680f712ec2ad919d0a9e15ec3c9406d909e49e400f806d028253f42e18a79247a2a9200fc0830d9e01b42ad94fd00f62abc5d58097109e211c40c881d221a5df49f28a87065e03dc1fc8661003e2aaa04bcbab117a230436786b90a1a159437786eb0b92175c5558097166a11140a5982880f70184a7e855b01061b3c35c85230a3e143423380ad228644cc2be870b10b62154405910d0dde4f94175832f00f61a02056c4670d9e1ae405a80ad03022a0a05ac849108e4864886934b2efa29aa056c6cf0d721bac2e480ad15020b0c53940ad8d721b3c37585c30dc202b4197807b06a24da432f949705e20eb40de816b005d02b636780ff27c9020ea7e852100da2ac453b80612696215488682a1069e4f848e6832f2ee22aa2036c55327de018628f852300da148403080ad04ea020c2ad84bb0ece151c90f81670c220ca438f91570115020e2a9806d80c2025c03685230a3e1484056827501062abc5588a69145a2a1c1a4803b25bd020e290851f0a460184056827500da020c1358a648107148403080830a3e148c056827513a6073401894fd14b102b603d85ef06a65dc4a4a84e7075a1a8c1198306810701b42908061012e070c041934b10ba215440e910d015a2a0c5428a1f14b6191496f82ff068a12c2056c3e726962154886885d103a01b40e180610a424d940c48a672db6121c2e182e7065d020e036852100c2025c2868aaf156229a45168a870d72020a04bc55f01ed020e0418275242a0d240ac408385ce170c474401986960062036c06103da01b413a85230a3e014403086572f8a05f401f808314b2287417f8a788107148c28f805100c2195c0be803f0d12170c0368275010629a45528a2d0692309c52b408381060bfcc178a60810760bc2b6406d8a460184036817d0ced01b632b85e303d64ea2030c06100da0504291851f00a21484ae380830afa2ef2041c4bb0ab60504291851f00a2151c3c98581068624aa036c4bb0ab60504291851f00a21484bcd85530ece48ccb4085470d3a1a8caa694d90766187c04b82150a160714085802e80c353f4290806103122aa453b806d0a42295436397d7150a0f9c2388aa30f661a1a036c52114aa1b5455881890c861f6c53340618d7201845538a6500da2abca7e84670696480a036d4fd00c22a9c28f852114ea154c1cc85ed1542171c1c790d480c3143403086cf29fa29cc8dd8a9e80c3018403685c90d7214341a582c680db14340458a6909ba1b449ac8a5923762982030c50d00c22f6426e406180c2191436787db14a101862868bd88087186430980e90a3900de27b882505fa0d3c01b804300c20dcc10880bb0e0a58e4056867d03ea52ba030c0f302a6040c14283df0b020462021c037104a0bf41a7913106da58e41088060806f0bf41a78037010606cc078836d01f20bf41a78037010603c41b68329104a06cc0eb84f722e203ac07280cd00da054c00286e705421c14c43840904f616cc0988043064e015c30f855908ca08b42b1838909ae03b428a82dd0e0a170c07585cf01e20334373813508f6011c05a8cd9082e146497b41358b9e0c4c66c859b226e105a076c0e50b51010e8b885cf00861f3c63890ef0fea03b205ac32f03a602d2098c43505e1020e03684f7006e054c41282fd0dce0a848b881d7010644bc8d881e906ce58344b998c70096173c03183bb0e0a356c204899303b6157c99187cf18e23b3c26a80ec821b029460a40eda0f23c340a491a48107209417e81d709ee45c4036803702a60d3c150976706da020c03c8215050a004cc63852f064e30842be857729125cac5e881d50269020e03684f7006e054c41282fd0dbe0d3c1508083064e2c2430c81f7081a055414240838dbe25ccc6380630e0a1c0420494c080db0bf41a784f7006e0a8403698c70892583441281d70636054c4b9920f052603941688c8b0b8626d4041853d086a1b4cc31408381ca322c3c980cd22e220ac33286e70f6a19bc2a3856109f6020c076834d065e04345a18b1f0c162ada086c7cf13360a1c3c787a3021a2aecbdd856c821b02942418d9f0f363792076c34d16962cf45908ce91571020e6fd90ab0d36350c73493fd2141) (ReplayFast.packedGroup 6 0x7548ba81512e7907560a5908f013a425c0ba8fbf0332067405582dd02a2075204ec14b013a423a0f6c3d52b3600acad5409dab823e041ea81991f7e0644ad5809d1cc9052e0558fbf009207b4ae08f8103ee3bbc01a81ff20d606440c995ab1cca4214014802312ca011c0a582ab07864a7cae7909e83ff07b40d7d5c1035d07de0cc815083db06640a8909707823efc0248199033a02ac0ea81ebb0163e040c981ea83ab07540a4d06b040a05220ead0971dde00d4c538fbe83333efc05584ef09f6425c8478049078245c47778035033241ac0f68df303ee052c825909b03fe0754b9e4149829240420ffc4012e7a107c215841b21221c4c73282610c3507de96c909b03ee107cb9e41f7ae5a5cf20f6c19922e213bc7df81ed25b2551484d8e652c7e06447c041eda1365cf421681d58cde03bcc35419989de075496c8199035f06bc0f5c2cb210906667df82cb2ca242140cc8e6483ab02ac27781d3a13603bc00441af9f7e064c7c0419d81be035c06890911be6551473240aba2e202ac0c54175879604d4a2f909082ab0344a4d8e64829341ac0ff81d72071050602482dd22ea423a09ac3c1078e423c1bf908a82371edc3be40f5843a0f6407a82b2810b198c14d966b08ae1094042409d8056566a044d85517f225840cf8db503063a6a004ca2300ba297c1138a4d0292002454c86270696262202ec03730d50026c358009006e297a004d86b060a01745448a5f0696128404481672492002454b920110ce44e451194c9149900260048a22811305244ec8a2280132a5404e84eb0012293202ec6d714be0d2c0a486bf096a2a542c7805d152e192c9a18a4c80bb297c250928f065e29342608ba480ab049c02e8055156210043148155026a0f9c41e8665145a05243678647011206bc197871704f606740ba925e8113049c02e8055156228b4534836b14ad017609a805d0d9e0b0a02ec055026a0f9c32381550c524d2c42e88550f9a2074886840f0cda28ac11e8eb30d225df202ac05d026a049c1f3815500aa2a9415c8aaa80ab1afc8ee8055153d017602e86dd026a05540a083e70c8e18a4114832f0cbe177442e886b26961cbc0a48345023602220a0c05d02aa1484200866502ea050202ec135024e05540e997df2fda00dc02e41d395260f9c977944f045221ac5558b73065d0676555844315250506200866521de5ee4094972d2ea5049e0a080050e1204d4323819d03a6052455197c7071e1f1c3e68127221a2004397819922b1074e2a98aa3071e2a8cb10921f0ab628ac1dc8a91096a073c0e1c4bd14cd06760a0813502aa100433281c3033a05d60ba81db21e1067639184bd01165b641c6819c838b21ac9b241c38e12052441e8134837b28ac02f81f083030b9c52841418652001409a83e70c8e05541a08181033a286c522814114c10676323834b29521804585819c8303299c51581f11546089c7ac87af2ab505d62538ba1023104d609a8a870302287c0de8a5b0c8a055431481c302ea0cba0e1c34904fe0fea0bac1bd14b6055431481752f5e20b48868df4837b1b3c3228135150e05543148a1f0682125c0d7c27f0cda298c41641758b8617241738a80826b04d488697f9239a4f841a58a81065e09ec52d415588e205540ba8a8482ab11c40d7815514f610042d78521050a170cc178a7e835f11c4543817503030014542417588e229242388be714fd0556457934a829b03dc26e414989422a72033c42f08aa019a031ca5d1442018c54885cb1495018e0028a2114ba2a4c19998151515017600e8a8914962974031832f06920524549814d065200148ed8a91055a0174545414d872200141dc414980c60cbc52e8627097200c2031c01d1512292c0a48a9114ba0014549862721d2217440e82fd10ae09f4146828b0cd6018c2e182848293052452e8a4b0696308c51041499442292c0a48a930c4e102a0a4c01d097a2a220a0c6bb0b9a07442ce41398696038a00ec14d027221ac0a48141065e0d343c586e3144200749fc865d14f5053654986270c8a1afca5a8be910ba215436a881d221a2a34bfc93e1068a0d2c1979231046229720a4c645091a21a44058a8d000a325c54841418c8a09ec52e8a2100be292a09cc9cf000a2a4209ac8552695046e4168837221a1cf439d9272823315fc077410985ce1b8cb4784cf235a5b84b72851b0271040e00281f081ff157cbdf40bd85be02d69a982e0810701a487e406d8ada00142508a1d14565e64514405faab60d2c27a403980da2cc402f8b2f00721b9c041832e81431b9c284930280db2c74036855d165a00e40508b3b26ca219c90c93a3065d028601c805f165e144425a8b33156a60643f98b3709ba05d4197917b165501b60368b3b00be2cbc01c90fd05b615f4985406d963a0cbc2a99321242e552cb488b2b19d62ad202fc06d00be2cc2036c0a10c961374197806d165a00e42b286e700d203da050c32f0356174401c406d80be2cc408197a10071017e58e8b33065e2ad48bd94fd165500e659c8005167600e40508b37080a14a418d8b2f05b62cac25a805f092602d403d87731665017e0508b37080a2cbc25a800516760c6c16d8b2d05fa017c26e839f26325e441a280bd00da0dca050c0051676028459680ff0cca468c977977d068a2cbc36682fd0a42014c38282830812)) (q (ReplayFast.packedGroup 6 0x1c407980f104f104d6a6b972d0d11046669890d1077a438208ac1ab02e5043e01b8005018f0d0c06341058192196428e40fd8a8a199a07dc55f058103e61ae8414818b117c06240df8d6e4332026c04d01f1036e35c88f481af15ec08c40d386da00a41b740d18e6212a2062c0e70c3901f603e8359013f00dc04ec005018d01f617e802900670dbc01b8c9a80530d9c019836906c20314158887305be0344014823f04ca01f40e6402986d20d9c0788029018a0d8443998c12fd2027415880d10066027c39181cc813f14fc29e946101d243ea04ec0f100521754c609397241e03141b3803306d20d8443982df01a25fa406993050f92027cb598447010a20a404e81831c4a068474840d380520da4062836106ce4e5c06888e50065034618f9131020903160a9802927ad02d61a5834d0071027e002965680fb0d9c3e482b4805302d403e81b106ce0da41b0827d025200a4062832f069a027c069833b01a1034e3ce896c81a3294c0f894b7149d027e04f8367018f073400540c5813e031c06240cf8d3a0b4a063c09f06ce5acc8ed80ce816b01f41b4836106361b7c15a9767043e4a8ca23409f80fa06c41b3836906c20a84190809f056a5d9c05a82b0813f0d9c8f5861306c20a84190831f00fa06c41b48291013e031cbbb82e0818b03141b3800b0aa60732062c0c506ce354c067c8e50015031e9a986e32d2d031603e836706d20d8406280c70e461a74351976705c1031e1b0836700fa154c062c1b102520312014c36906c2085c0148a00818b002c144809d9bfe060c77c402980fa0da41b086e50dc606fc16f952500525122040c34b217101f6040855300fa06c41b380810252476ca148005051e0d8413e9155013a02ae1c389f8813b1c8c5e6808b071a0d2ca5b94f5145502166c281f081030d9c03e9131039901f61b3800a80cf09948c14049818e118a005c00b006602747df4033801600cc73280d5019e034c8488df3209642742bc909b085e19d40334033a936002c6f980db2122427422b8579241e1392005c0490066020496c800b20d601f406b8e64801703440198049212e143c04090910796002c79c8eef01f600d41758134810311b4019909701a23bbcb9e84c92136107c3cf407da13a01242b28033212e01f41dd83cb028a424203ec049006602ac84780df21224b6484d853d01ca00cc84b800b1e72136c0688eef027a00d47c0807d087a526c6f980c501020f7484f84b7010a0522040c0c5009200cc84b80d11dde002c79c8141006a05dc040810f06ee045203ec0e50066425c0058f3909b603447779769284e515c013807d1be62ddcb9e80fd021e05060fc814902be012a087c0350e96576a07ec25100163ce40688eef01f604f401a804507ba427c1db904b06d2052466d40df80661594068814507b25cf2055c0490066002c79c80df1f7e4b64b2880aa81bf117407297692b3e509c048909b018a1ab4283842b2bbd031601980d12e790126019909701a2002c79c80c501be427426d908f021e03f40688eef2bee1f04024410f818a002c84e810f1cca3ce4068819b1f0214f4b068bcc821f002c4fd40d780163ce40d080d681bf037c062800b0282043c4fd414181a23bbc84d909d0ae635cc29e804881bf031406f800b1e72034477780fb006a41ac09ac1491aa9037e019909701a20f2c1e383cf026a4244845909f2cd2108c20f8bcc81af0d7c84240c5a136031400485732139031601981d2810b082c1b4904a8067037c0198fbf010a15940058f3901a23bbc09e8035008a27ec0c78197021e3e04842815b008e050493180331f7e002c79c818f1f02035c848909d13f60efc1e2908f018a422a019c03301bd05060fe820920720b24835410f81a203f6a4d852c81bf002c79c80fd1f7e42740c780de81fb002c79c98c101ca399484e819b01bf426c29e8f8081af002c4fd965121390346068800b1e72035c7c080df01ca066c73240dfa1360344137909c81bb15fc97f40d7acce0346aa58f811f7e002c0c78f388157063c7c0408581be0214848409d81ae05546f9408581ae03440428df31cca1224a10408581ba035c068904b1be63994a10956d083210a4130400b80164272024cb771f0100ce2be909a8017002c04e906b03263e04019857709de62d477781472be6423c02495bf212205240428df301d625ca042c0fd100a422a019c1930016054c0878033015637cc06780db01b23994848904b22c215e4042854c806700cc6f980ab801602ac84d4033813a425c0c9814b0332423c27d817502a200cc8359097029e5cf40a091750292577c732873f080259020ccc1931f020204019809d20d6425c0a7814b00920f040cc898b0e8a1d3c3ab80a7080245c4777973d053a12448084199813a05220c9c53d21350276005809d22e2052cc6381930a7a2f320c9c0eb099a35ca0a5c00b22e23bbc7c08d5716ee02ae075896e813b0274732800b05964214167903904b20cbc1b48270813b002c072896f2135002e7df819903d6426c29e8fbf013a159400592d921363e040c88e65010a0dd2005c09d0aca06647df819d015657047c0814b316a07b477795ab211e00a40118049035e41ac0c9800b210a404416c89652b9e094c84f83c318121b9c5f0414b9f7e57047c081911cc902767df819903d6052c8478199013a) (q (ReplayFast.packedGroup 6 0xa4c012917105a900960128029051e01f404696472c8a01ac1ac8ba880d700a44824025805201f4046802500d645c4014807d011a0094179835903150096068828f0526030c8c180250046024432c81170b161562068c02900fa0234147829301de0b8c068835901b2037c035958501862bb43b540df852645c4b4f95ed1b2103660688359005203bc03e808d2c8e48740bf40d1805203bc17182db0af601f4046828f01a2591cadc9645243a154c15783f7069a61a2068c2f303c60f8c8c1408d83b601a2010c0211f890206ab0974101a255840158145011a30b406c858101be03fc5e6843b06b602045b840ffa852578431e8b6a81bf0fc4362955681b3160cba992172e59034600281f11a22609c87c408d800a00ac03481db0af20514ab0808d2c1a2f341a0855b02e22b0c5b8891d05590236015800500d2076cab08b5f2852578431e808d089503060a58af2816f4d6435081550c7a453424f961102e6056c1ca407b86361014181830100f605f4af280a680f70c0c0be807a814f03bc2c640a181ae151a04ac0e101b23832016d5a7014e093a015c0a1012a0024016809f0d6a1b3c015843d1106221c05b8a4b0a261ff42b4856b0182473439485f90d1e194c2e1817681831ad443480c110cd02de0508095001200b404f86b50d9e00ac21e8883110e239c528864b016e47341ab87fd10d2219c2b580c1901648649cd8726816f02540048517005902860168cb1013d025604a802d013e00ac2a88a472696217493c80a1149612ec07f8a51178a293a050c551148e00b404f851126c6293a04ac02b0aba00b437383f92286025452986590926160c2c48c6902c214ca04ac095013f00b4367802b14ae027c98497d70aa615743508a4b246614445299217148e46ec527409f805a027c2aa8a47001200ac05088e714a2306452740a1801200b404f85170aaa291c373802b149614240e48a530c72028429e82d71f323a040cf81912715027e015802d0012450c52585130dce613a04ac02b2286292cbf6886724320fe42ae934b148e12240fd88b707a20e0ca4d8432805b043c0f8402b805a295c081802b148e292404a8097907a002204ac02d14ae00ac523805514a618e42a992330d3a1acc527838f012a0ff41c09841071e18bc2c786cf00aa294c52483e70ca2292c25a85110fe6294404b83b12c0a170c91e8807101e44343ef91f50e921facbc893af061204040dd829f09a21d6409040958056291c0168a570aa601545298a4f0c5e163c6a983290c72292492f813b149612d428887f314a2195c235866704466144522402b805a295c04a80090056294c04f84bd148900ae0168a57012a0024b1381f10aaa0fcc31e8a492466485c015813a813f00b452b80950012589c0f88555060a584452494fd14960fcc31e89cf10d6219c50c88192272089cbce8a5123b659d409d8329135e0c3a04ac02d14ae040c52480951496027c522851326ca21a440587f110d61e2c36785651106221c4b184b522ca218c36c80df041a44441cd839d14a2294cad485ef065e531c50c8349016e097204fca49005a295c2aa809e812b00b452b85551492025404fc6a926ca21ac40e809e812b29249b2886b103a206404a809f94a65b7452740958dca00b452b85552c223304a7f84bb1492030404a402d9492034404f8a4b030253f4004802d03e2063c9b2402da9fa00b20c0c09f149603440c9818103e1064e52486cf23964d2c5234181880a00b204fca490302002404f92ee8303292406886bf03024f2c52341818a5207c49b2851110d2037e3f886d924462942068ca531492015452380d129fa109c52540d194a6189c524800901a2293c9938a512412215488697f9069a0cfa068ca49148a194400c8a18805b00140168a49228615844508558805b002452b802d148e0a9c1c78a4e805b295c35f863b00fa420c5288181239900ae01580d114ad00ae1f986cf149e14f4373869d26ca21ac43488190182009c015802d01be10dc978855681bf202c00498272556037c2e18a512c0a5cfc6418a4a81a31a749b2886901a22944b9f8a4b29fa063c00440d1a6ca21a43f8809f0012156cb918a4a8183293c29e869d01a25a8c06080d10c760fcc218910f2b7a0e54b02807714a2610c2e38a4b29fa62f412480088183034431d83f32aae5a8c218409582ce08d427f8a45052e0a8c06080950c9a0cba04fc867243247f4194818f013e07c20c7c867243248242fe86bf10d2202c43587d70aca194444188870d9e4d3c4a092ab12c611cc1d78475196d06064339219276628620bbc181065d05d653c8055155d056e31e807309321dd4013815b0a8505ceb6a83f32da5056e136808282ab18f4916414b99ce2f5a041c58d01050516200809b0352051404d81a92e6a026c0d48149aa962f5a0a3cb7d131d0516b48827681635a44058950513d9026e0a28fe5028e026c65041479fca599c0a2809b028e0d045e641479fca599c0a2809b179a3f94014948708025b541cb814501360d941ad814702921c7c308925f318e052c6b78546829715e42ae82472c2a48ac05a414986b60d9434e86a1029215e420341498a8e090c1ff810b1591051e1ad84012daa0e5ca43800500d2483c0a386a10a8e090c1fc810b2c2a32f20a3c401246658dc203414588020de47f2414180e6) (ReplayFast.packedGroup 6 0xa6418887af24f21e1489694c3193900b600280d9005a070c016800500ca0d0461681db03e2051402786a901d6051c08f8c132a9606240148579189a536457a4065805a03640028bc30aa60512016c00513aa1c2405780dd14ee00b431b8aa3071e01942b08a9101d212d405d81d1013d01960028a7701b2299c551838f13aa00b4032818908f243c4b9690d880cb0d0416683f90c72165c32c832f00ca5d541a690a281bb00140f8833701b203745e1917b17c903761a0800a815f001457880d915c60d042b6838f145607c4034811f22b60b34057954b02fe256477f40d9800a037406c80eb0aa6037c4ea40eb800a051457840df81b200140f8832d02d20d2c08a40d981b2037600280dd01be07c438c8aa281bb037c0a28331044e001406e40df800a29dc60981f1023e0f9206ec1f10aa60a6408f818d13a903660028a2a805b00140168189150a191c06c800503790366002802d0312015453b894514cd00b60028639150a00b4533894514ee165c551832f2f8e504c9ce402d800a2a1432888b9116a07c414c80d914ee1d34986855506521a848a68a2b1546059c113858f03a218c4188889b130e1ebc08e83ed24f21e1401685ad225a4b44ad3874f0792082c3a140d9800a28ac0028a85027207c2061c029008d02762908494811b0cdc9fa406d81b201b404686391aa60d741478293020a241429e809c811b01b413e802b0d761b9c17580df011a194c325864501d60cba046c0c323b61b3c37380dd14ea18bc1c7808d00fe1b3c90f85530ab61c8c3928729151e1a74306976e8187476c5508a710186015206fc06d04fa00ac36782eb0012037c550864512c6213c40e97752f6229c206fc6bb0d9e037c32280dc81bf002c367982712c6213c42492790fca5dd453a838f280a0aec26240dd8b9a0e8a036d77501b203fc1b8834501ba002c01582eb00da0cac1a780de81ff0374005804729f600ac35d86cf05d618e46a9953101fe62cc269856d12c6213c93c9775026a28741c7940505763c0207fc2eb0d0a1a24320854a81bb036437380dd0c72354c07780d70d12088436440ddaa62476c06c82eb06e20d1407f80d72e5a1c8c25e808b01ba1434ba940ff81b20dc41a282eb01fe12f406f40ff81b2029c28682eb114e037601586bb001635b4322979e81b31b9c06c803f001200a41b2802b01ba18e4ab0814129f6002c1d085170826409c15d8f0881bb0364014802b0d760d9402382eb05f2037432281dd01fe134c2b685cd0dd903febba942881bb0be40ee803f00520d946b9804709a628a206cc0d90052011c17c832906be00ac0e680dd23d650340359131038211f4197986f04ae0aec72a40ebad1e2a9a06fca610286299201fc03f00560be41af836502be002c09481dd01a1037600582f923d601ac0e080d19df20aec80e403f86ca00a40af85fb05f20d34197803f001600ac17c82fd02525a3c2f6807f1e220aec0ee9030807f05f432d803f018d030e2ae921e813b2bac165809b842604ba046d4bf2691008e0af80228113216c434911a809b1f8c3f3910d10b6446a011c0232c1a043c02680232cce0d94044404d809a00a4030835f06ca0bf461580c706ca18e490f81412be9013617e80232cce0d94026808980d2076c5e6404d809a0d94044921f018d022602681b3013a026c011966706ca0d7c04491eb2c86002c1228bcd01ba5f92026c09d0046599c1b2835f005257d490792ff01860c7c8f5861f001602348be91552aa214fcbde804c8187037c075409d818603cc011966706ca00a406880ff013a037a07fc0d106ca03ae055800a81a3034406181b30046599c1b280eb00e6002c8be81b70716543a075c365018603cc011966700520bf406fc00b011b16fc04640d1818606cc17e806881870be4011966706ca0d7c01481b50096271442689a107a60344ad68af501860224055908681a3599c1b280d9011a487c8be40c386ca2bd48be90868137008c1b2847d01ca58540da913101a214fc98480c68047008ca4d835f01360b3c11f409b804603ac04d836506be0c8c014800b04e20a2421088908137008c6b983650046476ca144089985a56b48aa402386ca002c0118365281a0bf41af809b011207346a986392ac205040da8573016a1e22044d53106ca008c1af80c301ba0222061c365281a02ac17e808506be008c04d82eb00520a042e186b9016a246a04dc029245609c40e6872503ea0374ab08c8b018602aa011c365281a0bf417c835f005203940da80d9004607348ed812901be5da41199495013605f432d803e8137073401481a9015617b41408b7501ba026c46c40df839a0c7412a80ab0212030e2f68280804703940da80d906ca503401480c3284e008c09280df2f36073206fc2f9063a503417e82eb010a02ac35c82810b862efa06cc36500150346b0a808f2282044c0b74091a2a62f440c4408d9622060c57f407f8f6655240c4406ba31e4ce40838320804f0c7ca43402580d6307c013802500525cd2013c293004a01ac03f9647005230a414996b30eea0fd431d802500d6009c03e80690aea555c218407f82ba5922035c025052201f4014806b00d2163433d849d2caa19d40be808d005201fc3bf836302ca042c2a28122811b00a403e806b00d200942c6849d2caa0522035d0fd004b00a403e808d051e)))) (q (q (ReplayFast.packedGroup 6 0x21ac4348143028204bc1e685650b86077c10087850fe251a4bc1824d02065aa42d3812d096a138a00cc011027659cc0f84011865e006401c815f10be1da442a910d02020cf400881f1012e09cc0b3801b13aa53f45a380a50119006e08086650356473400d8b6711ce2d3a0afd4b50201025e32281010c56006401c81f106721b0404b832f0ab601a200cc64500320402094c1291521057611583490ca648da00dc1890c4e006a094c12902be057422d8b0282bf2f549c4812882bb47349f08c4304f62d520add0711cbe068479940c7818e4cd41934159a2e22d7a0aac023007d031e1189382800b0014063414d800a11ba0a5c00512f9052600289d2828f00144a54145800a45f20a1c005141d05060028a12827b001445e413b800a2ac209cc005183904be0028c30825300146244127800a2fc2092c00518ad048e0028a2c82430014549411d800a29a208bc005155504560028a868227001453c4109800a2aba083c005118104160028bb4820700146334101800a2dba07fc005188d03ae0028c5e81d3001461740df800a2db206ec00517dd036e0028c6481b300141a140d5800a156205dc005183502de0028b1a816b001455240b1800a1b2a02bc0571612078419383fd07fe0aa401740af800a0af40ba84672c3902b600281cc813f39b406a90ae802319140088627296a2154886809f006e5fb44e78b54813f0c9401c4011800a19145ab8b290dae004401c8037013e2dbc394886910165a9a04fc005013e00dc5b7409f869e0bac4e788690fe2202c0028863275e1724095934516d1025e3868855221a5fb442e881d09024f848e6834516aa30fc621408ba60e509c2c64083aca258542c6406387ce08a2002c00500c502060549335162d016603490ba805b0a641a5830c802f19140ac8668800b022c2a980170102154c00b8145005a001460b9505055a1444041877f183e0162041c0b12caa020a045c9450aa618f41f9813b29fa4b840b996a325da58344f680a6810f021c38b854680ff1a241eb85b7042a600201dc34d0076222a038c05723c501b63b68fe6806b00d409e8cd080c7018c1a0834f002e01b401180d280db018ca088341000a005c0349551069e5a448b68ba880cb00e430184dc80c700b42508017304e1b3c0d5898d0ad6192c3ff87fb1016443495594010b860d2cc1880b4802f00ac0318065065e194c01686cf002e16842aa8d9d0e5221a41a6880b00da01c415b834f1de901c6367896280db01941978063002e0d042aa834d069e41fa006c00d0a11005e0318065065e00b43679775261a005c045406380ca0cbc031802d0d9e00ac50e809f0d4a2962032c06300ca2874031806522ba296401685cb00550196032823106a23112032c06d005a00ac03880652f261ec2032c07100da00b4015806500121b3c2e192ab108e44343d8802d26ca18f449b8625239a2a02038c06d005a019400486cf00e24aac423910d26ca28a449b8a1e80e301b42e19793145101b603689cf005901b6332802d00ca0024367800510d2202c95585c305ce01fa032c55300c601940368a5906820d448aa406d928a022c9ac4065805a00ac0328063069601b431e8a7514e21e1c50e406d805a00ac032834b05321b3c002871f0e4a1a8c1948607101601b41a982e700fe42f2036c02b0d7617b41a994c480cb018cbc497930b86457452c8a71143a0d2c613406380c6019403685530d52022c1a5806d00ca18e403185530d52022c016802b0d9e354c1948391065e32cc252979329b20f841a980ad074215e4ab087d880db018c036808b005a00ac2e5809700e200b400480650cca02bc2e1989c80db0194200863900c601c432c9755005a002435186cf000a0d04897806d065e322406993e503b221b4899873b0a12145c2d58568812f00b403180b7012e022a05bc02d0056172c2b6407180ca18e4016806300561004002809f011602dc197979319660f848eb80710c4a17ca05bc0090bb220f450f409f805a025e1a0806d069e034a032c02d00ca025c004809f0175025e031806515420e3c317858f00561a8c3509309057a2a0c1f38a29225a201c8fa8227044a022c5f6832e80cb018c350802d024e0194984800880c7025c031802d016e002406c86390056036c41e8a7e81b7002441e8a1f14b630642ec8a810c4a0cba06cc127005a02ee41e8a82816f025c0318127005a154c9198a2915062a8453282270b1e3acc0e2409780c60d043e494eb005a049c04b8a82813f1b3c5508c19313a609ca5385c30cba4fb454786e326e5018e002806330d600b40158065304e02dc04f8341068e1f245478aa10e6e28a205bc00500c661ac016802b00ca172c1a586930b8602be0169827000a61ac2008a290ada18e432c9755071e30648688a27074e142204fc02d304e00142008a6114ca027c1c786390cb25d542b0850921a1027e0169827000a61ac2008a6114ca0e3c60c86390cb25d54868814d0a11019623c86290ef25c9c4a38a8b11ce2a7a031d4e7005a00ac367863900c62a84514838f261212f425981cf14c9018e31c97d7000a036c01684bd00c600ac36784b50a2246ec530838d0532098cba18391153e0d14084832e805b00b44a2800503e218f4bba9217261a15541f983290d4245340b3806500d205ccb0680b680cb022c5158aa3044e) (q (ReplayFast.packedGroup 6 0x1b3c01c8025028a503c42a885f221a1da4a7e93ab2efa4f9401c855b004a1afca7e8273005e059c394805d162a2ebc086808c80bb239c13d8b4c807f00940c484d7007202ac01f98210c6600b45cb8c3500c900fe0c486cf004a1afc1a5965f053220cc529402180420dd201cc009004a1afc5838635281621548af803916ba451c5ed827b005e314201cc025160e18d4004898500ba2f6a017d51b004900b601295072695009e0798904804b009401f855b021201a408280270a7a15840748651016e00b427b882522e2075c30580ea805b02dc01c8104804f00fc012856101d2156c09280270a2a330405d814d2362018c06f4027807e041406e834b004a1584074819510ce44e403e4025805a03a401780df004a0374139816d0195009601680e9005e037c05c803f020a0a64012802704560d3455681a70d9e2f72012c03f020a00b4074802f01be02e425d812500be153c0b380250d3d017e308861707e62524049814d1cf500be01f8105005a03a425d802f0a9e46c41f980dd01760d2c07180b6805f041401680e90ca202dc017803980be0372017c0b702ce00fc08286e5005a03a4898827b021204cc19480db0daa00bca7e80bb2d2231aa017c105024a06acbbe88670ec6448a016c03f097644cc2cf816701b600bc06e834b2402219c89c8105015600b2017c09701be08c401f913302d605b43309143005e0e9406b82e503de113a017d13106aa44cc0b5816d07f218543309143097600e461981ef005e113c1d484252fc1025e01f913302ce12ec2cf80db0daa4f944339139012e0374084834d0dca0d3c0828133023e3bda04bc34d0872041203ed393021100fe07f807d01be00fc0ef86d70ca60d34395886b0f16026404b80e9017220e412f80dd0446478a04bc1050132042403e80df01fe1b5c04b8125132203742ae8272813301f406f865301fe1b5c1a6872b10d61e2c04b8125007e077c04c80dd069e02dc112825f017203a408281092a96047c2ae8ef68133042403e80df01fe1b5c4c88104812f042407f86d700fa037c08293e510d21f9c471403f81fe1b5c03e80df007e0424082899127ca0374435882524f202dc0c4977901d500fe06d86e301fe1b5c03e80df27ca219c89c8097007e037204bc07d01be0d341a782a110820b84174911706ca0544120810880fb03fc08286d700fa03741a580b726f2556a03ec0ff06a609ec8d88231006e02dc082807d03ae4bd4b6281dc80fb03ac0e880db0312052c2f680172ef240b409288070aba1fb4c2180e8807f04248a380b6804f05a4084402583560422010c0ad01a50006000828f052602b401480cf000a008405380f30192591422e816323c5008601480ad051e00040678005052209f433d867502fa025c07e91f680030084331811d001a026433a867b015a00a41b7828f013603e429e80270b2a463c00080f504721a3401f402180fa61ac012828f065e02b40148127018a0d3401040c5825202b401480d50a7a18ec0624129824e01f4c35802930cd049e03e8509023a13bc056828f00521584040411d815a033a04cc0ad005202641b7404f809e076c166411b8caa61aa081c34f000902b61ac800b069e02b207bd3fb01350366069800d06e500ce3448705012100660549325162d003606c827d06520034012828f00560cbc9f0886b10ce1e1490c91fd0246089496880b4801b00cc1ac802904fa0ca401b806900ba00ac006834d065e03dc3228149020609ec00c41038d82437c88586d5020309ec55440f78312042451486cf0d7609ec31a97a5221500360068189021228a4a0a9400801b5fe4322814910d62074336846d001a04da062c09b018a0faa079c0a92b82026a019c3590066033e01485c1126a2412019c039019e00cc1ac802901e656e49fd90fd0caa01bc4968a25120a0fbc212875d0b6103ce1ac80290b8100cec35836300520d6401940cf86b200a4036403986c60d6407986e5097600a4482808f0072033c30740f389760d64014854f22660ffc8db82f2802b03c400a80131a2103c600a876481cf42ec74381a11ea9034607980d080d701ac05640d181e2039469c40a58b822c5c0ed85fe812f011c2c9809a810b06a416d40678976606c89986e5011e02c4307405b81a2002a028c28d017e05e201fc0d52ea500ee239893c8073019c0738265042203dcacc4031843657a419a401b81a600fc1b840198212001e003813a802f1adc2e38050800f045c2e486cf0d72005c08e801b065e0d4400c81152efa001c4358121177e2064175841d2e01006e9f2886b103a006a00cc017023a172436786450e5221ac40c881d2e02077c00c832f00371044091401986a2198423481491731005e2e48591020e04f4367864502920d2c61d91d12866246c00b82c7041221ac4348867078203840a79139041e016caad82990f8a33449ec84d92f4e0df421f95d680230064008827f0c56006c042803900620d240ae87812f0204e401d800b008e01a41ac90ba80772474a7e81288073006400d80850022049c1a6803903e1006e00c8011069e0d3402c801100320d341a7801b0252156c85d4039844a192413f862b223e1b04b38885d04965d143c5881d038e072c36a825b082219b42ed811b03c9006e1a681f1066e0894324827f0c5600ec36b8c0d2ce6111402c8c3b234e) (ReplayFast.packedGroup 6 0x25c00880d3043a0c7415f8027014d0046026810f0032004401586bb00360d8c194827d00a605241dc832f0c921594394834d088a1a544348fc720e230ec083813d10160bb401d401b821e006400d4053821e0064014801b808e006c19480528033001401b800522620ca40a4804d000a0ee4322872910ce486438a827b000d002e0268005021e0ee40a4800b06520064023805304620d44322872910ce486438a9495000d014e0a4832f002230d40714019809a001405680290542006402980c7008203da029c029015a00148d89325003e2412005c02b000a002c08180d3063e01ac10c85fb00b5013eb39802a809b00fc004804d021e04ec00388e701da0452008c0111455013600294b510aa443465893e1239a0cbc01b8100807f156c012403da5da51e401491c2803f076c010858d000a007c023800f02da46dc05680f2803f076c010827d007a1634002827d003e12fa01ecaf5007d0086b28857903b60f6cbf3803d0596008201ec315000900e6012855b001e013401c804f06a2076c045803d0191013e00080250ab6003c1b981db00a601ec0278082809b02dc00080250ab6003c024834f009a0dca02ac00106e5014e02b8004809f27b4991404d8102602c04d4049804a156c00785770ae600e402496152cce631c4e8804d2ea64d7c2018cbd055a0c545e68054809b0124b338039004a15cc2bb85792ea600a4b6a839307ba2bd2025c071000900e601c8049804a15cc002805706b6013a01cc0250aee15ccb33800101ba5d4a012c0050062021401298c7001e58541a780390afe03a201cc02500620214c63800f2c2a00a41a780f102aa4d1401c88312c1a599c16f81d70b9e06cc0d8804702b60254104817b0066264c08c8c3d2b5100e6018800f28f600ca012c039013a009401cc039001e0214991868308b200f608789ec807322fc04295b90929003e081800f01ae00e43539140801f000c018800f021e03ac031802908fa157427c865d00a62f4201cc031001e043c07581b10aba0fe406b8039063a4504357970e801f1984018800300c60fe42ae803d00e601dc03c848f18d2003c4d0845900522f4201ec55d007a021c002403d80c6157406b848b017e0d4c1d0803d318e012201ec0ef2b7201b2018c10f004b001405882c48007022401e804d00c6043c2ae80db004a184c001845908fa03440328029007e16e402596a106a200c2032c55d009a000c0d884588007043c012803d009a1574001838502c21622001c08900c6043c01289ed2682013401e808f0a7e27a4058800304d215742be891f00d9000e01f80ab0b6a0eac00184fe80c71574042404b80ca018c02540fb88a60f4c27240d9864e184c30c82310ce10216139800480eb03640568680808701d4042401382ae4fec08584f300865fcc0ab93fb09d24d4c6158013016214e2021c6190c3e4e0c021846081f3463cb33868081eb000400d40eb8aba125425789ed05a903a685b8e8303423d42071c32f04fe048a06fc03700d1035606a808680cf202c3f896a7275e0bac0959344804b019c01240d181a2009203fc07f00490186030802480f701ec01240918cca024206ec1350049036e0f38024819f165c01240cb929e0092000c001004903163328c5a817719943d440b991be009205bd871004902be32680248157193c01240a18cca051a04cc937004901063328040812f1994185403d807a0092049c665088d0236bc480248113606c01240858cca528203ec6650be901962f1802480c71784012405f8c76009202ec6650bed014e33285ec809b124c012403f8d12009201cc4c3014100be1a6888a805b1adc27e4025805a0c14012885501566042012c02527a647f2016c039004a00b435f803f069a00bc0d191cd10ce48648fe93b3065244c455f402f807e0d3413d8abf122a2464592802f104a13dc0eb917116c60cbc0e8811f0c161454760403f805a159401f8855221a4f8439691cd23461b5ca53827b00ba2d4a01fc0250d7e47f49d98145145100e601c820715c200b42b280250d7e4ecc42e885524f244348e694a711920b9a01cc02d0aca009435f8ae10c6a4ecc9e0920310aa1b5ca53910d27c2468c3b0402f804a00b42b286bf0312609c3678941269e02240d481ad10162e9c4b183cd05d6083406c8345015a233c023863524ed00b6002802f004a1afc01686d700720cbc0268037031206e45924039800a00b436b80250d7e44c401b827b0652062401c864b239a442c4338635243228a49d18ace80731b5c01286bf154e2ebc02681b8805b00b4002802f16a600fc42a910d239a09ec620402f805e0c14002402f805a00bc9f08867243200e201fc02d00732a3c01286bf226a2c02017c34d1116219c90c8039005e15740ed800504a2040c02b933526de009435f8a83226a2bda017c03f0072014c1a6888b10ce4864017920b1781014e2a88110807f0d34445886724321b5c012803f2696094499a8167005a00e4012805312ce2fda029c0b9034a0214741403f869a222c43392190072009435f9533005e29d489a8aee805f4d2c012402d8dca00e401680370a420bf405594fd0ab600bc3378133098d00be29082fd05060a142ad8053092a1024c6a402d8dca135c01c802503121b3c01f802f003e00ac514970529fa156c19c802d288a02bc07d8aa6805f))) (q (ReplayFast.packedGroup 5 0x341b2801c801b00340a98345001200a400580d3002a021497f831726a600dc170807f026100361a2800c8013002401180008013000c1a2808508fa039c014834501a6021418b800b241e4e5c00a81530216466c62a803705c20024098400b80160092006c003010a11f4073400b801a000c1a281db00020304010858d0016561461b400d8ab615cc1a28057318e000c23e8cbc800f056411f4003806e000c000834500d200340038904801b44c40078001000601a4006827b272e483c011801500fa00440628090802344c400a8001004646c4001800d001e03e4034834500a205e44b980170021003e0018001021e033c02f806901a9000e1a280250002076c00191b10042003c0ed858d0016515c61b40178002008c907939704620d1403480e7010a5854330801700ba028417d8032802f026406e4011ac2a198411880e52d420044b0a920f089a03ec02197528007003c02b96150005004619a8009817600ca003d49b004a02140008075231e1cd2001c1db00ae00840d9803d009100060038019024600140018345069a043c197813b000208c4065827b0056077c08b80b509365dea001c0050032001c087813b0d9e000c08a8009004a00440b3801f035258540d280b7065d004600480110095002600480030ac6005c0424009800e00fc00b810f0012006409d86cf00060454328872b10da1cec00280010d26609c2b485c308da006a00bc009002e0064087813b0d9e000c08a86510e5621ac3eb8005000e08c405b80af01664b340894017820600640018115267a0cba001c019021e04eca00886b10d220644058003024212ec2b088e7016a045c372802c8007006400380030012043c09d940110da1cec43487f10d9e001426b85130a12061c298801702560d3c3e9401b8172478a00bc019021e04eca008869101600140b5816d000e000c004801900561aec91085c303e6045c00b80b48033001400380190652006c004834f01e9006e087801b0352006401883b900561afc19c82f526f5007603091ea803700640038001065200141a7837080330074004801b0c6a00c40028007021e0ee4013802b0d7e1c54b3980192216217442d805f0c0a192c3c2880b151a2aa44548a9f030a29cc9108cb5193a4b442e982ef01465fc2013c01b000a00acb39833e803b001c00d800500720234027832e8037006c0878a2a803700c400286b514421c3c42a910d239a00bc19f8a268033001cb3980cf065d00460ed8024801703cc0534007809a002c004801d08a20134002810f0016002400e97ed10d2001c09d8067000a0d4405680e3008d002e002834f0032002c029801b0082) (q (ReplayFast.packedGroup 3 0x30c2318f41203a0bdc77c90af01c20eec02282030069002e2e780d3013e0032004c34f05420024b06966702a6631c0008023017a075c2e7800b007e075c000802302a60d3c0018ca3036a4bfc066800d802a030c80e90b505ba3be483890af040604fa005c34f054200240a98037318e000401180bd03ae599cb068003007e01a41f440098012002c976806f007e4fea005d17100020d3c00191c6801300dc1a7800300b20002001c00900160d14000803700d201b4000800b006e01a40048345120a0024005800d000200dc0348003068a2fac009811a801b000400580df01090026004800b01be0002004c0290012) (ReplayFast.packedGroup 2 0x50006021400080df0006478c11b8001069e0a84052808503b6000406c95e1000d000e00484f7069e000c000805900120d3c0058155231e000400186090151002e004834f05be002c02a80a901260dca005c34f0006002c2bf90b88017599cb06802900120d3c16f81d70006002c23e825103d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35569 : (runProg 6 (evenMask 217) (s35569,get4 s35569 0) p35569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h63 h64 h78 h79 h86 h90 h91 h96 h106 h109 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35569 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,Z7516,(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z4702,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5676,Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6857,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3984 u78 78),(R Z7738 u47 47),(R u1 Z180 1)⟩,⟨Z1189,(R Z4854 u78 78),Z1189,Z1189⟩,⟨Z2053,Z6006,Z2053,Z2053⟩,⟨(R Z2907 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z401 1),Z4200,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u1 Z401 1)⟩,⟨(R u96 Z1438 96),(R Z5161 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨(R Z3101 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z666,Z4493,Z666,Z666⟩,⟨(R u65 Z1692 65),(R Z5354 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R (R Z6710 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3527,(R (R Z7361 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R Z7542 u46 46),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R (R Z4759 u78 78) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,(R Z5732 u114 114),Z1962,Z1962⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6897 u46 46),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z243,(R (R Z4026 u78 78) u114 114),(R Z7772 u46 46),Z243⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4890 u78 78) u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2072,(R (R Z6098 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u121 Z2933 121),Z7071,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z461,Z4244,Z461,Z461⟩,⟨(R Z1496 u125 125),(R Z5197 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2274,Z6422,Z2274,Z2274⟩,⟨(R (R Z3206 u125 125) u128 128),Z7193,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z722 15),Z4534,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1787,(R Z5398 u90 90),Z1787,Z1787⟩,⟨Z2584,(R Z6745 u47 47),Z2584,Z2584⟩,⟨Z3582,(R (R Z7397 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R Z7639 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z4781 u78 78),Z1087,Z1087⟩,⟨Z1984,Z5807,Z1984,Z1984⟩,⟨Z2806,(R Z6929 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z323,(R Z4043 u78 78),(R Z7799 u46 46),Z323⟩,⟨Z1312,(R (R Z5074 u86 86) u90 90),Z1312,Z1312⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6170,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2953 57),(R Z7092 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4292 u90 90) u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),Z5251,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u109 Z2330 109),Z6538,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3352,(R (R Z7264 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5528,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R Z6789 u46 46),Z2665,Z2665⟩,⟨Z3645,Z7456,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1158,(R (R Z4820 u78 78) u114 114),Z1158,Z1158⟩,⟨Z2024,(R Z5860 u114 114),Z2024,Z2024⟩,⟨(R u117 Z2848 117),(R Z6997 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4156 u86 86),(R (R Z7826 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u91 Z1389 91),(R Z5111 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2214 u47 47),Z6254,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3039 121),Z7128,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4397 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1640 96),Z5296,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u109 Z2438 109),Z6646,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3451,(R Z7304 u47 47),Z3451,Z3451⟩⟩,⟨⟨Z930,(R Z4676 u114 114),Z930,Z930⟩,⟨(R u68 Z1863 68),(R Z5572 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,(R (R Z6828 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3696,(R (R Z7483 u46 46) u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3776,Z7523,(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z4713,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z5688,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6865 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3988 u78 78) u90 90),(R Z7745 u47 47),(R u65 Z206 65)⟩,⟨(R Z1208 u32 32),(R Z4869 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,(R Z6018 u47 47),Z2058,Z2058⟩,⟨(R Z2911 u128 128),(R (R Z7036 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4218,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,(R Z5175 u86 86),Z1458,Z1458⟩,⟨Z2240,Z6350,Z2240,Z2240⟩,⟨Z3158,(R (R Z7166 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z676 u46 46),Z4498,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1712,(R Z5359 u90 90),Z1712,Z1712⟩,⟨(R Z2504 u128 128),(R Z6727 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3534,(R (R Z7376 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R Z7562 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1036 53),(R (R Z4764 u78 78) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,(R Z5738 u114 114),Z1966,Z1966⟩,⟨(R u53 Z2756 53),Z6902,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z251,(R Z4031 u78 78),(R (R Z7781 u64 64) u128 128),Z251⟩,⟨(R u121 Z1280 121),(R Z4895 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z6126,Z2078,Z2078⟩,⟨(R u121 Z2938 121),(R Z7078 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4257 u90 90),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1500,(R Z5206 u90 90),Z1500,Z1500⟩,⟨Z2285,(R (R Z6446 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7199 u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z758,Z4546,Z758,Z758⟩,⟨Z1802,(R (R Z5403 u90 90) u114 114),Z1802,Z1802⟩,⟨Z2634,(R Z6761 u47 47),Z2634,Z2634⟩,⟨Z3589,Z7416,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,Z7650,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R Z4788 u78 78) u90 90),Z1093,Z1093⟩,⟨Z2004,Z5814,Z2004,Z2004⟩,⟨(R u53 Z2810 53),Z6940,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4125 u86 86) u90 90),Z7806,(R Z332 u79 79)⟩,⟨(R u91 Z1372 91),(R (R Z5081 u86 86) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u42 Z2151 42),Z6194,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2973 121),Z7107,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4300 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u63 Z1568 63),Z5261,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6562,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3359,(R Z7279 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z873,Z4653,Z873,Z873⟩,⟨(R u4 Z1834 4),Z5537,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,Z6797,Z2671,Z2671⟩,⟨Z3672,(R Z7464 u46 46),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,Z7691,(R u68 Z165 68)⟩,⟨Z1163,(R Z4824 u78 78),Z1163,Z1163⟩,⟨Z2028,Z5869,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R Z7005 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4166 u86 86) u114 114),(R Z7834 u47 47),(R u68 Z367 68)⟩,⟨(R u91 Z1393 91),(R Z5131 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2219,(R Z6278 u46 46),Z2219,Z2219⟩,⟨Z3072,(R Z7133 u46 46),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z602 15),Z4406,(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6658 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3456,Z7338,Z3456,Z3456⟩⟩,⟨⟨(R u91 Z948 91),(R Z4681 u114 114),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1877 53),Z5578,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2709,Z6839,Z2709,Z2709⟩,⟨Z3712,(R (R Z7488 u64 64) u128 128),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R (R Z7530 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),Z4722,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z5694 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4002 u78 78),(R (R Z7758 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u96 Z1226 96),(R Z4873 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2062,Z6034,Z2062,Z2062⟩,⟨(R u57 Z2920 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4233,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),(R (R Z5180 u86 86) u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u42 Z2245 42),Z6366,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7172 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4505,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1735,(R Z5369 u90 90),Z1735,Z1735⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6733,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,Z7383,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R (R Z7566 u64 64) u128 128),Z35⟩,⟨(R u117 Z1064 117),(R Z4770 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1971,Z5750,Z1971,Z1971⟩,⟨(R u53 Z2760 53),(R Z6914 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4035 u78 78),(R Z7787 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1294,(R Z4901 u78 78),Z1294,Z1294⟩,⟨Z2082,Z6146,Z2082,Z2082⟩,⟨(R (R u121 Z2945 121) u125 125),Z7083,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4268 u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1508,Z5228,Z1508,Z1508⟩,⟨(R Z2291 u106 106),(R (R Z6490 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7237 u64 64) u128 128),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4598 u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1813,(R Z5409 u90 90),Z1813,Z1813⟩,⟨Z2645,Z6769,Z2645,Z2645⟩,⟨Z3595,(R (R Z7433 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R Z7663 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R (R Z4794 u78 78) u90 90),Z1129,Z1129⟩,⟨Z2009,Z5843,Z2009,Z2009⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z6945 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4134 u86 86),(R (R Z7811 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u91 Z1377 91),(R (R Z5085 u86 86) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u42 Z2160 42),(R Z6222 u47 47),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z3001 57),(R Z7115 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4304 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1581 96),Z5278,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2376 109),Z6578,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3382,(R (R Z7287 u46 46) u47 47),Z3382,Z3382⟩⟩,⟨⟨Z882,Z4659,Z882,Z882⟩,⟨(R u68 Z1848 68),Z5554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,(R Z6803 u47 47),Z2679,Z2679⟩,⟨Z3680,(R Z7471 u47 47),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3903 u86 86),(R (R Z7704 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1176,(R (R Z4843 u78 78) u114 114),Z1176,Z1176⟩,⟨Z2033,Z5966,Z2033,Z2033⟩,⟨(R Z2885 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4171 u86 86),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5135 u86 86),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2223,Z6294,Z2223,Z2223⟩,⟨Z3076,Z7137,Z3076,Z3076⟩⟩,⟨⟨Z653,Z4412,Z653,Z653⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5328 u90 90),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2482,(R (R Z6670 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3472,(R Z7349 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z956,(R Z4688 u114 114),Z956,Z956⟩,⟨(R u117 Z1903 117),Z5584,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2715 u114 114),Z6846,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,(R Z7536 u47 47),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z5702,Z1954,Z1954⟩,⟨(R u117 Z2745 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,(R Z4021 u78 78),(R (R Z7763 u46 46) u47 47),Z225⟩,⟨(R u57 Z1242 57),(R Z4885 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z6074,Z2067,Z2067⟩,⟨(R u57 Z2928 57),Z7063,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u42 Z447 42),Z4239,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨Z1481,(R Z5187 u86 86),Z1481,Z1481⟩,⟨(R u42 Z2255 42),(R (R Z6398 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3202,(R Z7184 u46 46),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z713 15),(R Z4529 u114 114),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5384 u90 90) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2576,Z6738,Z2576,Z2576⟩,⟨Z3568,(R (R Z7391 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4777 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1975,Z5799,Z1975,Z1975⟩,⟨(R u117 Z2781 117),Z6922,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4039 u78 78),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1302,(R Z5062 u86 86),Z1302,Z1302⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6158 u47 47),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7088,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4288 u90 90),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1518,Z5232,Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z6514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R (R Z7256 u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4608,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨Z2659,(R (R Z6778 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3620,(R (R Z7443 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3875,(R Z7675 u47 47),(R u4 Z151 4)⟩,⟨Z1146,(R Z4814 u78 78),Z1146,Z1146⟩,⟨Z2013,Z5850,Z2013,Z2013⟩,⟨(R u117 Z2835 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4144 u86 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u91 Z1384 91),(R Z5106 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨(R u57 Z3013 57),Z7122,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4373,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1634 96),(R Z5292 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3418,Z7297,Z3418,Z3418⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4666,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u68 Z1857 68),Z5567,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z6823,Z2684,Z2684⟩,⟨Z3686,(R (R Z7478 u64 64) u128 128),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3980 u78 78) u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1180,(R Z4847 u78 78),Z1180,Z1180⟩,⟨Z2044,Z5986,Z2044,Z2044⟩,⟨Z2898,(R Z7023 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z387,(R Z4180 u86 86),(R (R (R Z7845 u46 46) u64 64) u128 128),Z387⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5146 u86 86),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2230,Z6318,Z2230,Z2230⟩,⟨Z3094,(R (R Z7144 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z658,Z4480,Z658,Z658⟩,⟨(R u1 Z1663 1),(R Z5336 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,(R (R Z6690 u46 46) u47 47),Z2489,Z2489⟩,⟨Z3498,Z7357,Z3498,Z3498⟩⟩,⟨⟨Z970,Z4697,Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5660,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2721 53),Z6851,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3756,Z7510,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7518 u46 46),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),Z4704,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,Z5677,Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R Z6859 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z3985 u78 78) u90 90),Z7739,(R u1 Z181 1)⟩,⟨Z1195,(R Z4855 u78 78),Z1195,Z1195⟩,⟨Z2055,Z6010,Z2055,Z2055⟩,⟨Z2908,(R (R Z7031 u46 46) u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1439 96),(R Z5162 u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2237,(R Z6334 u46 46),Z2237,Z2237⟩,⟨Z3102,(R Z7154 u46 46),Z3102,Z3102⟩⟩,⟨⟨Z669,Z4494,Z669,Z669⟩,⟨(R u65 Z1698 65),(R Z5356 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z6718,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3530,Z7365,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R (R Z7545 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4761 u78 78) u86 86),Z1023,Z1023⟩,⟨Z1963,Z5733,Z1963,Z1963⟩,⟨Z2753,(R Z6898 u47 47),Z2753,Z2753⟩⟩,⟨⟨Z244,(R (R Z4028 u78 78) u114 114),(R Z7773 u47 47),Z244⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4891 u78 78) u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2073,Z6106,Z2073,Z2073⟩,⟨(R u121 Z2934 121),Z7072,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4245,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1497 u125 125),(R Z5201 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2275,Z6426,Z2275,Z2275⟩,⟨(R (R Z3207 u125 125) u128 128),Z7195,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4536,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1789,(R Z5399 u90 90),Z1789,Z1789⟩,⟨Z2585,Z6746,Z2585,Z2585⟩,⟨Z3583,Z7406,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R Z4782 u78 78),Z1088,Z1088⟩,⟨(R Z1998 u47 47),Z5808,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2807 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4044 u78 78),(R (R Z7802 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1313,(R (R Z5076 u86 86) u90 90),Z1313,Z1313⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6174,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7093,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4294 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5252 u114 114),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u109 Z2334 109),Z6546,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3353,(R (R Z7271 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),Z5529,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z6790 u47 47),Z2666,Z2666⟩,⟨Z3647,(R Z7457 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1160,(R Z4821 u78 78),Z1160,Z1160⟩,⟨Z2025,Z5863,Z2025,Z2025⟩,⟨(R Z2857 u127 127),(R Z6998 u47 47),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4162 u86 86),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u91 Z1390 91),(R Z5112 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2215 u47 47),Z6266,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7129,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4398 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),(R Z5299 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6650 u64 64) u128 128),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3452,(R (R Z7306 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z938 u27 27),(R Z4678 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1864 68),(R Z5573 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,Z6829,Z2699,Z2699⟩,⟨Z3707,(R Z7484 u46 46),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,Z7524,(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z4714,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1946 u46 46),Z5689,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6870 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3993 u78 78),(R (R Z7747 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u96 Z1213 96),(R (R Z4870 u78 78) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2059,Z6022,Z2059,Z2059⟩,⟨(R u57 Z2914 57),Z7038,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4220,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),(R Z5176 u86 86),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2241,Z6354,Z2241,Z2241⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7167 u46 46) u47 47),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4500,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u42 Z1720 42),(R Z5360 u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2505 u128 128),(R Z6728 u47 47),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3540,Z7378,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z4765 u78 78) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1967,Z5743,Z1967,Z1967⟩,⟨(R u53 Z2757 53),Z6908,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4032 u78 78),(R Z7783 u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨Z1289,(R Z4896 u78 78),Z1289,Z1289⟩,⟨Z2079,Z6130,Z2079,Z2079⟩,⟨(R u121 Z2942 121),(R Z7079 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R Z4258 u90 90),Z493,Z493⟩,⟨Z1505,Z5223,Z1505,Z1505⟩,⟨Z2287,Z6450,Z2287,Z2287⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7201 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z762 15),Z4548,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1803,(R (R Z5404 u90 90) u114 114),Z1803,Z1803⟩,⟨Z2635,(R (R Z6763 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3591,Z7421,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,(R (R Z4790 u78 78) u90 90),Z1098,Z1098⟩,⟨Z2005,(R Z5838 u114 114),Z2005,Z2005⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6941,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4126 u86 86) u90 90),(R (R Z7807 u64 64) u128 128),(R Z333 u79 79)⟩,⟨(R u91 Z1373 91),(R (R (R Z5082 u86 86) u90 90) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6206,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z7108,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4301 u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5262 u114 114),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R Z6565 u64 64) u128 128),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3372,(R Z7280 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z875,Z4654,Z875,Z875⟩,⟨(R u4 Z1836 4),Z5538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z6798,Z2672,Z2672⟩,⟨Z3674,(R Z7465 u47 47),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R (R Z7696 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1165,(R Z4838 u78 78),Z1165,Z1165⟩,⟨Z2029,Z5954,Z2029,Z2029⟩,⟨(R Z2881 u64 64),(R Z7006 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4168 u86 86) u114 114),Z7835,(R u68 Z371 68)⟩,⟨Z1394,(R (R Z5132 u86 86) u114 114),Z1394,Z1394⟩,⟨Z2220,(R Z6282 u47 47),Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R Z7134 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),Z4408,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1653 96),Z5307,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6662 u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3462,(R (R Z7342 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z950,(R Z4682 u114 114),Z950,Z950⟩,⟨(R u53 Z1881 53),Z5579,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2710,Z6843,Z2710,Z2710⟩,⟨Z3713,Z7491,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z7531,(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),Z4723,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1950 u46 46),(R Z5695 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),(R (R Z6878 u46 46) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4004 u78 78),(R Z7759 u46 46),(R u65 Z214 65)⟩,⟨(R u96 Z1228 96),(R Z4874 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2064,Z6038,Z2064,Z2064⟩,⟨(R u57 Z2921 57),Z7053,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4236,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),(R (R Z5181 u86 86) u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2248,Z6378,Z2248,Z2248⟩,⟨(R (R Z3183 u46 46) u61 61),Z7173,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u15 Z708 15),Z4506,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1760 u106 106),(R Z5370 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6734,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3560,(R Z7385 u47 47),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3829,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4772 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1972,(R Z5796 u114 114),Z1972,Z1972⟩,⟨(R u53 Z2761 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,(R Z4036 u78 78),(R Z7788 u47 47),Z281⟩,⟨Z1296,(R (R Z5057 u86 86) u90 90),Z1296,Z1296⟩,⟨Z2083,Z6149,Z2083,Z2083⟩,⟨Z2946,Z7085,Z2946,Z2946⟩⟩,⟨⟨Z523,(R Z4278 u90 90),Z523,Z523⟩,⟨Z1509,(R Z5229 u114 114),Z1509,Z1509⟩,⟨(R Z2292 u106 106),Z6498,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3317,(R (R Z7247 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u96 Z804 96),(R Z4600 u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1814,(R Z5412 u90 90),Z1814,Z1814⟩,⟨Z2646,Z6774,Z2646,Z2646⟩,⟨Z3596,Z7439,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3868,(R (R Z7666 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1134,(R (R Z4795 u78 78) u90 90),Z1134,Z1134⟩,⟨Z2010,Z5844,Z2010,Z2010⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6949,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4136 u86 86),(R (R Z7812 u46 46) u47 47),(R u4 Z340 4)⟩,⟨(R u91 Z1378 91),(R (R Z5086 u86 86) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6226,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z3002 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4305 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5281,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u109 Z2377 109),Z6581,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3385,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z885,Z4660,Z885,Z885⟩,⟨(R u68 Z1851 68),Z5555,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,(R (R Z6805 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3682,(R (R Z7473 u64 64) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3959,(R (R Z7711 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1177,(R Z4844 u78 78),Z1177,Z1177⟩,⟨Z2034,Z5970,Z2034,Z2034⟩,⟨Z2892,(R Z7018 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z378 68),(R Z4174 u86 86),(R (R Z7842 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R Z1418 u27 27),(R Z5141 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2224,Z6298,Z2224,Z2224⟩,⟨Z3086,Z7140,Z3086,Z3086⟩⟩,⟨⟨Z654,Z4414,Z654,Z654⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5333 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2484,(R Z6678 u47 47),Z2484,Z2484⟩,⟨Z3486,(R (R Z7352 u64 64) u128 128),Z3486,Z3486⟩⟩,⟨⟨(R u91 Z958 91),Z4693,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5654,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2716 u114 114),(R (R Z6847 u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3721,Z7504,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7537,(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R (R Z4754 u78 78) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1955,Z5703,Z1955,Z1955⟩,⟨(R u117 Z2747 117),Z6888,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,(R Z4023 u78 78),(R (R (R Z7765 u46 46) u64 64) u128 128),Z228⟩,⟨(R u57 Z1244 57),(R Z4886 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2068,Z6078,Z2068,Z2068⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7064 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z452,Z4240,Z452,Z452⟩,⟨Z1485,(R Z5188 u86 86),Z1485,Z1485⟩,⟨(R u42 Z2258 42),Z6402,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3203,(R Z7185 u47 47),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z716 15),(R Z4530 u114 114),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1765,(R Z5386 u90 90),Z1765,Z1765⟩,⟨Z2581,Z6739,Z2581,Z2581⟩,⟨Z3569,(R (R Z7392 u46 46) u47 47),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R (R Z7604 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,(R (R Z4778 u78 78) u114 114),Z1077,Z1077⟩,⟨Z1976,Z5800,Z1976,Z1976⟩,⟨(R u117 Z2782 117),Z6923,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z304,(R Z4040 u78 78),(R (R (R Z7795 u47 47) u64 64) u128 128),Z304⟩,⟨Z1305,(R Z5066 u86 86),Z1305,Z1305⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6162,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2950 57),Z7089,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R (R Z4289 u90 90) u114 114),Z546,Z546⟩,⟨Z1519,Z5233,Z1519,Z1519⟩,⟨(R u109 Z2323 109),(R Z6522 u47 47),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,Z7260,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z828 1),Z4610,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨Z2660,Z6781,Z2660,Z2660⟩,⟨Z3633,(R Z7449 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R (R Z7677 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1151,(R Z4815 u78 78),Z1151,Z1151⟩,⟨Z2018,(R Z5854 u114 114),Z2018,Z2018⟩,⟨(R u117 Z2836 117),Z6976,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4146 u86 86),(R (R Z7822 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u91 Z1386 91),(R Z5108 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z7123,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1635 96),Z5293,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2428 109),Z6630,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3422,Z7298,Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z4668,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u68 Z1859 68),Z5568,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6824,Z2690,Z2690⟩,⟨Z3690,(R Z7479 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3981 u78 78),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1181,(R Z4850 u78 78),Z1181,Z1181⟩,⟨Z2047,Z5990,Z2047,Z2047⟩,⟨Z2901,(R Z7024 u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),(R Z4182 u86 86),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5158 u86 86),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2233,Z6322,Z2233,Z2233⟩,⟨Z3098,Z7146,Z3098,Z3098⟩⟩,⟨⟨Z660,Z4488,Z660,Z660⟩,⟨(R u1 Z1666 1),(R Z5337 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2491,Z2491⟩,⟨Z3505,(R Z7358 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z973 4),Z4698,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z5673,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z6852 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3758,(R (R Z7511 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R (R Z7521 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R u4 Z984 4),Z4710,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z5678,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R Z6860 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z3986 u78 78) u90 90),(R (R Z7740 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R Z1203 u32 32),(R Z4856 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,(R Z6013 u46 46),Z2056,Z2056⟩,⟨(R Z2909 u128 128),(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4210,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R (R Z5172 u86 86) u114 114),Z1447,Z1447⟩,⟨Z2238,(R Z6338 u47 47),Z2238,Z2238⟩,⟨(R Z3103 u128 128),(R Z7159 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4496,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5357 u90 90) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,Z6722,Z2502,Z2502⟩,⟨Z3531,(R Z7367 u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R (R Z7556 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4762 u78 78) u86 86) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1964,Z5735,Z1964,Z1964⟩,⟨(R u53 Z2754 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z248,(R Z4029 u78 78),(R Z7778 u46 46),Z248⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4892 u78 78) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2076,Z6110,Z2076,Z2076⟩,⟨(R u121 Z2936 121),Z7074,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4246,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5204 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2276,Z6430,Z2276,Z2276⟩,⟨(R (R Z3208 u125 125) u128 128),Z7197,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4544,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1796,(R Z5400 u90 90),Z1796,Z1796⟩,⟨Z2613,(R (R Z6747 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3585,(R (R Z7410 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,Z7644,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,(R (R Z4785 u78 78) u90 90),Z1090,Z1090⟩,⟨(R Z2001 u47 47),Z5811,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6934,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4122 u86 86),Z7803,(R Z329 u79 79)⟩,⟨(R u91 Z1368 91),(R (R Z5077 u86 86) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u42 Z2138 42),Z6178,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2955 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4297 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,Z5254,Z1553,Z1553⟩,⟨(R u109 Z2336 109),Z6550,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3355,(R Z7275 u47 47),Z3355,Z3355⟩⟩,⟨⟨Z859,(R Z4650 u114 114),Z859,Z859⟩,⟨(R u4 Z1831 4),Z5535,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,(R (R Z6792 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3651,(R Z7458 u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R (R Z7687 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1161,(R Z4822 u78 78),Z1161,Z1161⟩,⟨Z2026,Z5864,Z2026,Z2026⟩,⟨Z2859,(R (R Z7000 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z365 68),(R Z4164 u86 86),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u91 Z1391 91),(R Z5113 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2216,Z6270,Z2216,Z2216⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7131,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z595,Z4402,Z595,Z595⟩,⟨(R u96 Z1644 96),Z5303,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,Z6653,Z2454,Z2454⟩,⟨Z3454,Z7310,Z3454,Z3454⟩⟩,⟨⟨(R Z941 u27 27),(R Z4679 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1871,(R Z5574 u114 114),Z1871,Z1871⟩,⟨Z2700,(R Z6835 u46 46),Z2700,Z2700⟩,⟨Z3708,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7525,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),Z4716,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1947,Z5690,Z1947,Z1947⟩,⟨(R u117 Z2737 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3994 u78 78),(R Z7750 u46 46),(R u65 Z208 65)⟩,⟨(R u96 Z1216 96),(R Z4871 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2060,(R (R Z6026 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4228,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),(R (R Z5178 u86 86) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z678 u46 46),Z4501,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u42 Z1726 42),(R Z5366 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R Z2506 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3545,(R Z7380 u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z7564 u47 47),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z4766 u78 78) u86 86),Z1044,Z1044⟩,⟨Z1968,Z5747,Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z6910,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4033 u78 78),(R Z7784 u47 47),(R Z277 u86 86)⟩,⟨Z1290,(R Z4898 u78 78),Z1290,Z1290⟩,⟨Z2080,Z6134,Z2080,Z2080⟩,⟨(R u121 Z2943 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4265 u90 90),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1506,Z5224,Z1506,Z1506⟩,⟨(R Z2289 u106 106),Z6453,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7216,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4596,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1805,(R (R Z5405 u90 90) u114 114),Z1805,Z1805⟩,⟨Z2636,Z6764,Z2636,Z2636⟩,⟨Z3593,(R (R Z7422 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R Z7656 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z4792 u78 78) u90 90),Z1100,Z1100⟩,⟨Z2007,(R Z5839 u114 114),Z2007,Z2007⟩,⟨(R u53 Z2818 53),(R Z6942 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,(R (R Z4128 u86 86) u90 90),(R Z7809 u47 47),Z334⟩,⟨(R u91 Z1374 91),(R (R Z5083 u86 86) u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6210,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z2999,Z7113,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),(R Z4302 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5264,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6566 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3373,(R (R Z7282 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z877,Z4656,Z877,Z877⟩,⟨(R u4 Z1837 4),Z5552,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,Z6801,Z2677,Z2677⟩,⟨Z3675,(R (R Z7467 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3885,Z7699,(R u68 Z167 68)⟩,⟨Z1169,(R Z4840 u78 78),Z1169,Z1169⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R (R Z7008 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4169 u86 86),(R Z7838 u46 46),(R u68 Z372 68)⟩,⟨Z1409,(R Z5133 u86 86),Z1409,Z1409⟩,⟨Z2221,Z6286,Z2221,Z2221⟩,⟨(R Z3074 u64 64),Z7135,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z645 109),Z4409,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5308,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6666,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3465,Z7343,Z3465,Z3465⟩⟩,⟨⟨(R u91 Z952 91),(R Z4685 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u53 Z1887 53),Z5581,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2713 u114 114),(R Z6844 u46 46),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3716,Z7501,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z7533,(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),Z4724,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1951,Z5698,Z1951,Z1951⟩,⟨(R u117 Z2742 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4008 u78 78),(R Z7760 u47 47),(R u65 Z218 65)⟩,⟨(R Z1231 u86 86),(R (R Z4883 u78 78) u114 114),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2065,Z6042,Z2065,Z2065⟩,⟨(R u57 Z2922 57),Z7057,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,Z4237,Z436,Z436⟩,⟨Z1476,(R Z5183 u86 86),Z1476,Z1476⟩,⟨(R u42 Z2253 42),Z6382,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7179,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4520,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5371 u90 90),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6736,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R (R Z7387 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3830,Z7583,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4773 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5797,Z1973,Z1973⟩,⟨(R u53 Z2762 53),Z6917,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4037 u78 78),(R (R Z7790 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1299,(R Z5059 u86 86),Z1299,Z1299⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6150,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2947 57),Z7086,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4285 u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1510,Z5230,Z1510,Z1510⟩,⟨Z2293,Z6506,Z2293,Z2293⟩,⟨Z3325,(R Z7253 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4601,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1815,(R Z5413 u90 90),Z1815,Z1815⟩,⟨Z2647,(R Z6775 u46 46),Z2647,Z2647⟩,⟨Z3603,(R Z7440 u46 46),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3873,(R (R Z7672 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1135,(R (R Z4796 u78 78) u90 90),Z1135,Z1135⟩,⟨Z2011,Z5847,Z2011,Z2011⟩,⟨(R u53 Z2822 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4142 u86 86),(R Z7813 u46 46),(R u4 Z341 4)⟩,⟨(R u91 Z1379 91),(R Z5103 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z6230 u64 64) u128 128),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7118,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4306 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1590 91),Z5282,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u109 Z2382 109),(R Z6590 u47 47),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3413,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z888,Z4662,Z888,Z888⟩,⟨(R u68 Z1853 68),Z5556,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6809,Z2681,Z2681⟩,⟨Z3683,(R Z7475 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3966,(R (R Z7726 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1178,(R Z4845 u78 78),Z1178,Z1178⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨Z2895,(R Z7019 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z379 68),(R Z4177 u86 86),(R (R Z7843 u46 46) u47 47),(R u68 Z379 68)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5142 u86 86) u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2225,Z6302,Z2225,Z2225⟩,⟨Z3092,(R Z7141 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z655,Z4416,Z655,Z655⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5334 u90 90) u114 114),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2485,Z6682,Z2485,Z2485⟩,⟨Z3489,Z7353,Z3489,Z3489⟩⟩,⟨⟨(R u91 Z961 91),Z4694,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),(R Z5657 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2717,Z6848,Z2717,Z2717⟩,⟨Z3727,Z7507,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R (R Z7538 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4756 u78 78) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,Z5705,Z1959,Z1959⟩,⟨(R u117 Z2748 117),Z6892,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z237,(R Z4024 u78 78),(R (R (R Z7767 u47 47) u64 64) u128 128),Z237⟩,⟨(R u57 Z1245 57),(R Z4887 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2070,Z6082,Z2070,Z2070⟩,⟨(R u121 Z2930 121),Z7066,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4242,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1487,(R Z5194 u90 90),Z1487,Z1487⟩,⟨Z2267,Z6414,Z2267,Z2267⟩,⟨Z3204,(R (R Z7187 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u15 Z717 15),(R Z4532 u114 114),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1770,(R Z5387 u90 90),Z1770,Z1770⟩,⟨Z2582,Z6740,Z2582,Z2582⟩,⟨Z3570,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1079,(R Z4779 u78 78),Z1079,Z1079⟩,⟨Z1977,(R Z5802 u114 114),Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6927,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z310,(R Z4041 u78 78),(R (R Z7796 u64 64) u128 128),Z310⟩,⟨Z1310,(R (R Z5067 u86 86) u114 114),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R (R Z6165 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7090,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4290 u90 90) u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1520,Z5247,Z1520,Z1520⟩,⟨(R u109 Z2325 109),Z6526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R Z7261 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z833,Z4612,Z833,Z833⟩,⟨(R u4 Z1822 4),(R Z5526 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6783,Z2661,Z2661⟩,⟨Z3639,(R Z7450 u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3877,(R Z7678 u46 46),(R u68 Z159 68)⟩,⟨Z1153,(R Z4817 u78 78),Z1153,Z1153⟩,⟨Z2021,(R Z5855 u114 114),Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4147 u86 86),(R Z7823 u46 46),(R u4 Z351 4)⟩,⟨(R u91 Z1387 91),(R (R Z5109 u86 86) u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2210 u47 47),Z6246,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3028 121),(R Z7124 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4376,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),Z5294,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u109 Z2429 109),Z6634,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3427,Z7302,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4673 u114 114),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u68 Z1860 68),Z5569,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2691,(R Z6825 u46 46),Z2691,Z2691⟩,⟨Z3691,(R Z7480 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z175,(R Z3982 u78 78),Z7733,Z175⟩,⟨Z1182,(R Z4852 u78 78),Z1182,Z1182⟩,⟨Z2050,Z5994,Z2050,Z2050⟩,⟨Z2904,(R (R Z7026 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u86 86),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5159 u86 86) u114 114),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2234,Z6326,Z2234,Z2234⟩,⟨(R Z3099 u128 128),(R Z7148 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z663,(R Z4489 u114 114),Z663,Z663⟩,⟨(R u1 Z1674 1),(R Z5338 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2493,(R Z6702 u47 47),Z2493,Z2493⟩,⟨Z3506,(R Z7359 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z976 4),Z4700,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5674 u114 114),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2724 53),(R Z6853 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3759,Z7513,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,Z7522,(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z4712,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,(R Z5687 u114 114),Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3987 u78 78) u90 90),(R Z7744 u46 46),(R u65 Z202 65)⟩,⟨(R Z1207 u32 32),(R Z4857 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2057,(R Z6014 u46 46),Z2057,Z2057⟩,⟨(R Z2910 u128 128),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,(R Z5174 u86 86),Z1450,Z1450⟩,⟨Z2239,(R (R Z6346 u64 64) u128 128),Z2239,Z2239⟩,⟨(R Z3104 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4497,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1706,(R Z5358 u90 90),Z1706,Z1706⟩,⟨(R Z2503 u128 128),Z6726,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3533,(R (R Z7369 u64 64) u128 128),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R (R Z7560 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z4763 u78 78) u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z5736,Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z6901,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z250,(R Z4030 u78 78),(R Z7779 u47 47),Z250⟩,⟨(R u121 Z1279 121),(R Z4894 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,Z6122,Z2077,Z2077⟩,⟨(R u121 Z2937 121),Z7077,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4248,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R Z5205 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2278,Z6442,Z2278,Z2278⟩,⟨(R Z3209 u125 125),(R Z7198 u46 46),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4545,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1799,(R Z5401 u90 90),Z1799,Z1799⟩,⟨Z2623,(R Z6760 u46 46),Z2623,Z2623⟩,⟨Z3586,Z7412,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,Z7647,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1092,(R (R Z4787 u78 78) u90 90),Z1092,Z1092⟩,⟨(R Z2003 u47 47),Z5812,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2809 53),Z6937,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z330,(R Z4124 u86 86),(R Z7804 u46 46),Z330⟩,⟨(R u91 Z1370 91),(R (R Z5079 u86 86) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u42 Z2145 42),Z6182,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7098,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4298 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1567 15),Z5255,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6554 u46 46),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3357,(R (R Z7277 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z869,(R Z4652 u114 114),Z869,Z869⟩,⟨(R u4 Z1833 4),(R Z5536 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,Z6796,Z2668,Z2668⟩,⟨Z3671,(R (R Z7460 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,Z7688,(R u68 Z164 68)⟩,⟨Z1162,(R Z4823 u78 78),Z1162,Z1162⟩,⟨Z2027,Z5866,Z2027,Z2027⟩,⟨Z2878,Z7004,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4165 u86 86) u114 114),(R (R Z7832 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u91 Z1392 91),(R Z5129 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2217,Z6274,Z2217,Z2217⟩,⟨Z3052,Z7132,Z3052,Z3052⟩⟩,⟨⟨Z599,Z4404,Z599,Z599⟩,⟨(R u96 Z1646 96),Z5304,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2472,Z6654,Z2472,Z2472⟩,⟨Z3455,Z7323,Z3455,Z3455⟩⟩,⟨⟨(R Z942 u27 27),(R Z4680 u114 114),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1874 53),Z5577,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,(R (R Z6838 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3710,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z7526,(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z4721,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),(R Z5693 u114 114),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),(R Z6874 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3996 u78 78),(R (R Z7753 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u96 Z1217 96),(R Z4872 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2061,Z6030,Z2061,Z2061⟩,⟨(R u57 Z2918 57),(R Z7050 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),(R (R Z5179 u86 86) u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u42 Z2243 42),Z6362,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4502,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u42 Z1729 42),(R (R Z5367 u90 90) u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6732,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3547,(R (R Z7382 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z4768 u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1970,Z5748,Z1970,Z1970⟩,⟨(R u53 Z2759 53),(R Z6913 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4034 u78 78),(R (R Z7786 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1291,(R Z4899 u78 78),Z1291,Z1291⟩,⟨Z2081,Z6142,Z2081,Z2081⟩,⟨(R u121 Z2944 121),Z7082,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4266 u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1507,Z5226,Z1507,Z1507⟩,⟨(R Z2290 u106 106),Z6486,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7220,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4597 u114 114),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1808,(R Z5408 u90 90),Z1808,Z1808⟩,⟨Z2639,Z6768,Z2639,Z2639⟩,⟨Z3594,Z7428,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R (R Z7659 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R (R (R Z4793 u78 78) u90 90) u114 114),Z1101,Z1101⟩,⟨Z2008,(R Z5840 u114 114),Z2008,Z2008⟩,⟨(R u53 Z2819 53),(R Z6943 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4133 u86 86),Z7810,(R u4 Z335 4)⟩,⟨(R u91 Z1375 91),(R (R Z5084 u86 86) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6214,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7114 u46 46),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4303 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5265,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6574,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3375,(R (R Z7286 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z879,Z4657,Z879,Z879⟩,⟨(R u4 Z1838 4),(R Z5553 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,(R Z6802 u46 46),Z2678,Z2678⟩,⟨Z3677,(R Z7470 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3886,(R Z7702 u47 47),(R u68 Z168 68)⟩,⟨Z1172,(R Z4842 u78 78),Z1172,Z1172⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R Z2884 u64 64),(R Z7012 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4170 u86 86),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1410,(R Z5134 u86 86),Z1410,Z1410⟩,⟨Z2222,(R (R Z6290 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R (R Z7136 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4410,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5310,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2481,(R (R Z6669 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3471,Z7348,Z3471,Z3471⟩⟩,⟨⟨(R u91 Z954 91),(R Z4686 u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1900 117),Z5582,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2714 u114 114),(R Z6845 u47 47),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3718,Z7502,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,(R Z7535 u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R Z4751 u78 78) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1952,Z5699,Z1952,Z1952⟩,⟨(R u117 Z2744 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4016 u78 78),(R (R Z7762 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1235,(R Z4884 u78 78),Z1235,Z1235⟩,⟨Z2066,Z6050,Z2066,Z2066⟩,⟨(R u57 Z2927 57),Z7058,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4238,Z440,Z440⟩,⟨Z1479,(R Z5184 u86 86),Z1479,Z1479⟩,⟨(R u42 Z2254 42),Z6394,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3201,Z7183,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z711 15),Z4528,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5383 u90 90),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6737,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,(R Z7388 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3831,(R (R Z7587 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4775 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1974,Z5798,Z1974,Z1974⟩,⟨(R u53 Z2763 53),Z6919,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z291,(R Z4038 u78 78),(R (R Z7791 u46 46) u47 47),Z291⟩,⟨Z1300,(R Z5061 u86 86),Z1300,Z1300⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6154 u46 46),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2948 57),Z7087,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4286 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1517,Z5231,Z1517,Z1517⟩,⟨(R Z2294 u106 106),Z6510,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3331,(R Z7254 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z814 1),Z4604,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1816,(R Z5415 u90 90),Z1816,Z1816⟩,⟨Z2649,Z6777,Z2649,Z2649⟩,⟨Z3613,Z7442,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3874,(R Z7674 u46 46),(R u4 Z150 4)⟩,⟨Z1137,(R (R Z4797 u78 78) u90 90),Z1137,Z1137⟩,⟨Z2012,Z5848,Z2012,Z2012⟩,⟨(R u117 Z2833 117),Z6964,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4143 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u91 Z1381 91),(R Z5104 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2189,Z6234,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7119,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4308 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1633 96),Z5283,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2388,Z6594,Z2388,Z2388⟩,⟨Z3417,(R (R Z7292 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z4664,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u68 Z1854 68),(R Z5566 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,Z6821,Z2683,Z2683⟩,⟨Z3684,(R Z7476 u47 47),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3978 u78 78) u86 86),(R Z7728 u46 46),(R u68 Z172 68)⟩,⟨Z1179,(R Z4846 u78 78),Z1179,Z1179⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨Z2897,(R (R Z7021 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z384,(R Z4178 u86 86),(R Z7844 u46 46),Z384⟩,⟨(R Z1420 u32 32),(R Z5144 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,Z6310,Z2228,Z2228⟩,⟨Z3093,(R Z7142 u47 47),Z3093,Z3093⟩⟩,⟨⟨Z657,Z4472,Z657,Z657⟩,⟨Z1659,(R Z5335 u90 90),Z1659,Z1659⟩,⟨Z2487,(R (R Z6686 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3495,Z7355,Z3495,Z3495⟩⟩,⟨⟨Z966,Z4696,Z966,Z966⟩,⟨(R u117 Z1909 117),Z5659,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2718 u114 114),Z6850,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3729,(R Z7508 u46 46),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,Z7540,(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R (R Z4757 u78 78) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,Z5721,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z6896,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z242,(R (R Z4025 u78 78) u114 114),(R (R Z7768 u64 64) u128 128),Z242⟩,⟨(R Z1256 u27 27),(R (R Z4889 u78 78) u114 114),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2071,Z6094,Z2071,Z2071⟩,⟨(R u121 Z2932 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u42 Z459 42),Z4243,(R u42 Z459 42),(R u42 Z459 42)⟩,⟨(R Z1495 u125 125),(R Z5196 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2273,Z6418,Z2273,Z2273⟩,⟨(R (R Z3205 u125 125) u128 128),Z7191,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z719 15),Z4533,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1782,(R (R Z5397 u90 90) u114 114),Z1782,Z1782⟩,⟨Z2583,(R Z6744 u46 46),Z2583,Z2583⟩,⟨Z3581,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,Z7633,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,(R Z4780 u78 78),Z1082,Z1082⟩,⟨Z1978,(R Z5803 u114 114),Z1978,Z1978⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6928 u46 46),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨Z317,(R Z4042 u78 78),Z7798,Z317⟩,⟨Z1311,(R Z5069 u86 86),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7091 u46 46),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4291 u90 90) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1521 u32 32),Z5249,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u109 Z2328 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z7262 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z840 65),Z4613,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5527,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z6787,Z2662,Z2662⟩,⟨Z3642,(R (R Z7452 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R (R Z7681 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1155,(R Z4819 u78 78),Z1155,Z1155⟩,⟨Z2023,(R Z5858 u114 114),Z2023,Z2023⟩,⟨(R u117 Z2845 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4154 u86 86),(R Z7824 u47 47),(R u4 Z352 4)⟩,⟨(R u91 Z1388 91),(R Z5110 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2212 u47 47),Z6250,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7127 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4380,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),Z5295,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2432,(R Z6642 u47 47),Z2432,Z2432⟩,⟨Z3428,(R Z7303 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z917,(R Z4674 u114 114),Z917,Z917⟩,⟨(R u68 Z1862 68),Z5570,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,Z6827,Z2697,Z2697⟩,⟨Z3692,(R (R Z7482 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z3983 u78 78),(R Z7737 u46 46),(R u1 Z176 1)⟩,⟨Z1186,(R (R Z4853 u78 78) u114 114),Z1186,Z1186⟩,⟨Z2052,Z6002,Z2052,Z2052⟩,⟨(R Z2906 u128 128),(R Z7028 u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4190 u90 90),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u91 Z1429 91),(R Z5160 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2235,Z6329,Z2235,Z2235⟩,⟨(R Z3100 u128 128),(R Z7149 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z664,(R Z4490 u114 114),Z664,Z664⟩,⟨(R u65 Z1689 65),(R Z5352 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2495,Z2495⟩,⟨Z3517,Z7360,Z3517,Z3517⟩⟩,⟨⟨(R u4 Z978 4),Z4701,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5675,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2725 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3760,Z7514,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35569 ok35569)
