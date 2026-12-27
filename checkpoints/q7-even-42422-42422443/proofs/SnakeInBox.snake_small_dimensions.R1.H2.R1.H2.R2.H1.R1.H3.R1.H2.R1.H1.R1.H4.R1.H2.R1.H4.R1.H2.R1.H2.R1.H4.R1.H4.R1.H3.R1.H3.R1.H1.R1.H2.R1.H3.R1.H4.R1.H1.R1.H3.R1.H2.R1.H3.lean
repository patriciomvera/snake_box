import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19158 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298167915131978907694) (lf 90117) (lf 90117)) (node (lf 12148056213) (lf 76969974956044) (lf 12148056213) (lf 12148056213)) (lf 1049465172316979368) (lf 3506547)) (node (node (lf 918828891648401540) (lf 9371909862027747311674) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486466154191170060422) (lf 81367618813972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 811091) (lf 963869285229969460)) (node (node (lf 50031738707979) (lf 1035945570093285462) (lf 50031738707979) (lf 50031738707979)) (node (lf 14027432081) (lf 882787996645490710) (lf 14027432081) (lf 14027432081)) (lf 208915598884972) (lf 837765192095219740)) (node (node (lf 3825541157) (lf 16846225440) (lf 3825541157) (lf 3825541157)) (node (lf 1126020867820241050) (lf 127557308121120) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3359035) (lf 8486340038001930223660))) (node (node (node (lf 1597603) (lf 9371864822732938641460) (lf 1597603) (lf 1597603)) (node (lf 11585104751532957843482) (lf 127552744570892) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1941707) (lf 3473789)) (node (node (lf 5435957261) (lf 9371981919621785370682) (lf 5435957261) (lf 5435957261)) (node (lf 15638143177) (lf 990883187419037716) (lf 15638143177) (lf 15638143177)) (lf 1859795) (lf 1035930177937129530)) (node (node (lf 1261710) (lf 1035951067651424352) (lf 1261710) (lf 1261710)) (node (lf 14698569923) (lf 120956614328346) (lf 14698569923) (lf 14698569923)) (lf 2089185) (lf 102260219002908)) (node (node (lf 12550758563) (lf 118753900298302) (lf 12550758563) (lf 12550758563)) (node (lf 1843297) (lf 127554489286694) (lf 1843297) (lf 1843297)) (lf 3440973) (lf 9298140892434703007788))) (node (node (node (lf 1368199) (lf 9298140896832749518900) (lf 1368199) (lf 1368199)) (node (lf 4228341807) (lf 738668406630514702) (lf 4228341807) (lf 4228341807)) (lf 7315693645) (lf 125353251864604)) (node (node (lf 14161240211) (lf 1008923970718318676) (lf 14161240211) (lf 14161240211)) (node (lf 44535388872717) (lf 882786897133862932) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813) (lf 126452763508820)) (node (node (lf 55528894341157) (lf 972854491970469900) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311441649815) (lf 91265773649952) (lf 119311441649815) (lf 119311441649815)) (lf 3162383) (lf 1008923970718318620)) (node (node (lf 34637904994343) (lf 639588115048153100) (lf 34637904994343) (lf 34637904994343)) (node (lf 1876195) (lf 114354578505784) (lf 1876195) (lf 1876195)) (lf 3391835) (lf 9371756733043346669614))) (node (node (node (lf 7379454317793767374980) (lf 9298077849736501100602) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97926681079912863791333380) (lf 675621310113693716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927727) (lf 1135001673023848492)) (node (node (lf 3825410071) (lf 1144040757645852756) (lf 3825410071) (lf 3825410071)) (node (lf 8707854107422429315212) (lf 972859988789952534) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975) (lf 125353252028516)) (node (node (lf 1368103) (lf 124804636852246) (lf 1368103) (lf 1368103)) (node (lf 66526426865689) (lf 107756703432736) (lf 66526426865689) (lf 66526426865689)) (lf 3162407) (lf 138546787581980)) (node (node (lf 3959857203) (lf 1044916486805815308) (lf 3959857203) (lf 3959857203)) (node (lf 9003074083391570215076) (lf 1044943978355015748) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533) (lf 1035923578652622894)))) (node (node (node (node (lf 548871) (lf 9371981913024715604014) (lf 548871) (lf 548871)) (node (lf 4228325415) (lf 738667308461096972) (lf 4228325415) (lf 4228325415)) (lf 893027) (lf 3408249)) (node (node (lf 1215997189231337478) (lf 981886981401952314) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 5973286983) (lf 972858889278324756) (lf 5973286983) (lf 5973286983)) (lf 2023669) (lf 1035926879268028468)) (node (node (lf 14698111115) (lf 1144031961552978006) (lf 14698111115) (lf 14698111115)) (node (lf 1728595) (lf 936831192174034966) (lf 1728595) (lf 1728595)) (lf 2072813) (lf 1008901980485435420)) (node (node (lf 15637749925) (lf 127558583877668) (lf 15637749925) (lf 15637749925)) (node (lf 139103322218715) (lf 15571058720) (lf 139103322218715) (lf 139103322218715)) (lf 3506491) (lf 9371864818334892130348))) (node (node (node (lf 303109) (lf 98964100251700) (lf 303109) (lf 303109)) (node (lf 12550758555) (lf 990906276626694156) (lf 12550758555) (lf 12550758555)) (lf 1958091) (lf 3383707)) (node (node (lf 9731956877) (lf 1135019264605585484) (lf 9731956877) (lf 9731956877)) (node (lf 6107521035) (lf 882786895388934164) (lf 6107521035) (lf 6107521035)) (lf 2007157) (lf 1144016568860000314)) (node (node (lf 1297089471455625232) (lf 1144037459111116896) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 46734814781461) (lf 990906277566218266) (lf 46734814781461) (lf 46734814781461)) (lf 3195139) (lf 102262634922012)) (node (node (lf 26941055131685) (lf 972885278296047684) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287299617) (lf 127554489401382) (lf 53332287299617) (lf 53332287299617)) (lf 3260753) (lf 9371981911925203976236))) (node (node (node (lf 598057) (lf 9298167918430513791028) (lf 598057) (lf 598057)) (node (lf 4765294659) (lf 936826793187606542) (lf 4765294659) (lf 4765294659)) (lf 7315497005) (lf 139646903238684)) (node (node (lf 83418980840614172431630340) (lf 1008926169741606996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 114912724082829) (lf 990906277163565076) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 139646433132549)) (node (node (lf 95119098552483) (lf 124804502126612) (lf 95119098552483) (lf 95119098552483)) (node (lf 1108004270019068102) (lf 107756703318048) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162391) (lf 1144031961552699420)) (node (node (lf 91277957880799342247591950) (lf 7969633027961332547596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1876069) (lf 120959432949816) (lf 1876069) (lf 1876069)) (lf 3539291) (lf 8043618181331607306286))) (node (node (node (lf 10403029131) (lf 1008908577555513402) (lf 10403029131) (lf 10403029131)) (node (lf 8412634141899923931268) (lf 990874391325884436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023) (lf 918829990421299246)) (node (node (lf 5972893717) (lf 8265123247394833252438) (lf 5972893717) (lf 5972893717)) (node (lf 13624729743) (lf 738672808569372694) (lf 13624729743) (lf 13624729743)) (lf 13872496543863466033208) (lf 1135033558256893959)) (node (node (lf 88859811084653856798556166) (lf 127558583795738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709622509769) (lf 14764458016) (lf 123709622509769) (lf 123709622509769)) (lf 3440943) (lf 783720901215895596)) (node (node (lf 12148170915) (lf 990874390789013516) (lf 12148170915) (lf 12148170915)) (node (lf 108203214782563297027211302) (lf 990910679236673616) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457387) (lf 8043744282121173909550)))) (node (node (node (node (lf 1204357) (lf 837768492375031860) (lf 1204357) (lf 1204357)) (node (lf 4228177943) (lf 936825693676109836) (lf 4228177943) (lf 4228177943)) (lf 909387) (lf 3506553)) (node (node (lf 1171595) (lf 1008908579166224442) (lf 1171595) (lf 1171595)) (node (lf 13490512069) (lf 738671706507608084) (lf 13490512069) (lf 13490512069)) (lf 2007219) (lf 918836587491065914)) (node (node (lf 18143888236557) (lf 9371954915616207143002) (lf 18143888236557) (lf 18143888236557)) (node (lf 5704933395) (lf 84666153697306) (lf 5704933395) (lf 5704933395)) (lf 69826438225983) (lf 1144009971319816220)) (node (node (lf 3959808043) (lf 124808529051696) (lf 3959808043) (lf 3959808043)) (node (lf 138553297944780) (lf 936838887815708708) (lf 138553297944780) (lf 138553297944780)) (lf 3195205) (lf 1135001672419541036))) (node (node (node (lf 1351813) (lf 8265105214304626065460) (lf 1351813) (lf 1351813)) (node (lf 2072763) (lf 127558113918988) (lf 2072763) (lf 2072763)) (lf 1663147) (lf 3506559)) (node (node (lf 1543675923) (lf 9298140910026889052236) (lf 1543675923) (lf 1543675923)) (node (lf 13758980235) (lf 127553281392660) (lf 13758980235) (lf 13758980235)) (lf 8121131061) (lf 1135019264605519879)) (node (node (lf 3422855203) (lf 1144039658134372452) (lf 3422855203) (lf 3422855203)) (node (lf 102762974708232082422267924) (lf 90163711868960) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3383707) (lf 1135019264605519900)) (node (node (lf 11611234469) (lf 1022435876628267088) (lf 11611234469) (lf 11611234469)) (node (lf 15101305049) (lf 114354578456624) (lf 15101305049) (lf 15101305049)) (lf 3391829) (lf 6862999539014284247086))) (node (node (node (lf 1384581) (lf 9371981916323250487348) (lf 1384581) (lf 1384581)) (node (lf 14161584323) (lf 6125057700878335901710) (lf 14161584323) (lf 14161584323)) (lf 16980484301) (lf 810742499852582956)) (node (node (lf 1237015) (lf 1035951066443415636) (lf 1237015) (lf 1237015)) (node (lf 121510062301325) (lf 127553281703956) (lf 121510062301325) (lf 121510062301325)) (lf 8523800679) (lf 1008923970718318599)) (node (node (lf 125905692565667) (lf 120956211978260) (lf 125905692565667) (lf 125905692565667)) (node (lf 1108003719927611542) (lf 14764343328) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178785) (lf 1035951066443415580)) (node (node (lf 130853629149350) (lf 6051198665889813790732) (lf 130853629149350) (lf 130853629149350)) (node (lf 130307766132933) (lf 15571058744) (lf 130307766132933) (lf 130307766132933)) (lf 3318163) (lf 837765196256067630))) (node (node (node (lf 11476885643) (lf 1135009369000935482) (lf 11476885643) (lf 11476885643)) (node (lf 12027664485213765386246) (lf 693635710233821204) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 202317522370640) (lf 1026916381478387758)) (node (node (lf 10268893333) (lf 9298140915524447191126) (lf 10268893333) (lf 10268893333)) (node (lf 130855844003982) (lf 7674593214670058078230) (lf 130855844003982) (lf 130855844003982)) (lf 1007675) (lf 1144052852743716988)) (node (node (lf 783718705347707014) (lf 16844783648) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 123159866572952) (lf 972885277557686304) (lf 123159866572952) (lf 123159866572952)) (lf 3309873) (lf 7896017206044386557996)) (node (node (lf 837768498751226002) (lf 693631311650439180) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076870068535266394310) (lf 120960775340120) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441009) (lf 9298122879135705120814)))) (node (node (node (node (lf 1335435) (lf 837768494790950964) (lf 1335435) (lf 1335435)) (node (lf 8120639513) (lf 120955674755084) (lf 8120639513) (lf 8120639513)) (lf 614443) (lf 3375485)) (node (node (lf 3288473615) (lf 9298185936127558189114) (lf 3288473615) (lf 3288473615)) (node (lf 14564270277) (lf 1044925283435839508) (lf 14564270277) (lf 14564270277)) (lf 2023603) (lf 1008908580038639674)) (node (node (lf 1279038238836817932) (lf 1135026961187274842) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102157552558725185994768402) (lf 84666556481562) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 115457101795695841518534718) (lf 98964099989532)) (node (node (lf 11611234467) (lf 124809065988152) (lf 11611234467) (lf 11611234467)) (node (lf 69825498701911) (lf 990906278237306916) (lf 69825498701911) (lf 69825498701911)) (lf 3227975) (lf 963864886311043116))) (node (node (node (lf 319495) (lf 9371909858729212428340) (lf 319495) (lf 319495)) (node (lf 2072757) (lf 666610814337318926) (lf 2072757) (lf 2072757)) (lf 1024109) (lf 95666571690012)) (node (node (lf 10134659219) (lf 9371981929517390020684) (lf 10134659219) (lf 10134659219)) (node (lf 14698504387) (lf 127553281441812) (lf 14698504387) (lf 14698504387)) (lf 7852564565) (lf 123151745449989)) (node (node (lf 11476983971) (lf 9372081023002843512934) (lf 11476983971) (lf 11476983971)) (node (lf 52232775721031) (lf 91263223513120) (lf 52232775721031) (lf 52232775721031)) (lf 3260681) (lf 126450682986524)) (node (node (lf 15906218149) (lf 127557845147736) (lf 15906218149) (lf 15906218149)) (node (lf 827491) (lf 6308741168) (lf 827491) (lf 827491)) (lf 3424599) (lf 8264952088618760306734))) (node (node (node (lf 1646737) (lf 7896125300132025040954) (lf 1646737) (lf 1646737)) (node (lf 55531042021443) (lf 936826793187737614) (lf 55531042021443) (lf 55531042021443)) (lf 909415) (lf 94566926155820)) (node (node (lf 963853893275631750) (lf 1135032458745249876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 130306960629901) (lf 82467130441750) (lf 130306960629901) (lf 130306960629901)) (lf 974951) (lf 1144034160575987717)) (node (node (lf 8412490009117514285188) (lf 1022408384944848918) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 66526963769431) (lf 118753161838624) (lf 66526963769431) (lf 66526963769431)) (lf 3326241) (lf 1144039658134208540)) (node (node (lf 3288719405) (lf 666609714825691148) (lf 3288719405) (lf 3288719405)) (node (lf 9003074085041039229124) (lf 14764720190) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375461) (lf 963865983540953134))) (node (node (node (lf 112711552835723) (lf 8412679170193105797178) (lf 112711552835723) (lf 112711552835723)) (node (lf 14430036163) (lf 1044919785877618708) (lf 14430036163) (lf 14430036163)) (lf 974965) (lf 1144009971790233646)) (node (node (lf 1269787) (lf 9298167937122211463254) (lf 1269787) (lf 1269787)) (node (lf 6510223437) (lf 936831191234314262) (lf 6510223437) (lf 6510223437)) (lf 2056379) (lf 963864884028997660)) (node (node (lf 1384489) (lf 124808529051680) (lf 1384489) (lf 1384489)) (node (lf 12765696389844702937114) (lf 120959567183904) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3473717) (lf 9297969755648862617644)) (node (node (lf 11363716797751741530148) (lf 990876589812301836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 128108608659657) (lf 3359091) (lf 9298140893534214635566))))) (node (node (node (node (node (lf 155653) (lf 9371954891426951331886) (lf 155653) (lf 155653)) (node (lf 1098977826827436180) (lf 936825693675978764) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 128108541313192) (lf 3539315)) (node (node (lf 1171471) (lf 8265123232001670463546) (lf 1171471) (lf 1171471)) (node (lf 1646665) (lf 81368021467156) (lf 1646665) (lf 1646665)) (lf 811059) (lf 981883683739484212)) (node (node (lf 12550627475) (lf 9298194958719975735382) (lf 12550627475) (lf 12550627475)) (node (lf 15101206729) (lf 990900779739562006) (lf 15101206729) (lf 15101206729)) (lf 1711436586065756268) (lf 95663149137948)) (node (node (lf 3825606697) (lf 124805575999524) (lf 3825606697) (lf 3825606697)) (node (lf 1126020867820175514) (lf 120960775290912) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3391803) (lf 837764096744439852))) (node (node (node (lf 7158066364012550996100) (lf 963869282075836468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11585104749883086422042) (lf 7674737324360576057356) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1941675) (lf 3506557)) (node (node (lf 3288604689) (lf 1135009369001230394) (lf 3288604689) (lf 3288604689)) (node (lf 8560262142083443769540) (lf 81367618945044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1859763) (lf 102263507845178)) (node (node (lf 1228942) (lf 9298194964217533874272) (lf 1228942) (lf 1228942)) (node (lf 14698569875) (lf 1044942876024799258) (lf 14698569875) (lf 14698569875)) (lf 2072801) (lf 963872580610506780)) (node (node (lf 12550758539) (lf 14764761150) (lf 12550758539) (lf 12550758539)) (node (lf 53332690018385) (lf 936839987327336486) (lf 53332690018385) (lf 53332690018385)) (lf 3457357) (lf 9371927868729675431980))) (node (node (node (lf 1630343) (lf 9371927873127721943092) (lf 1630343) (lf 1630343)) (node (lf 8523341883) (lf 747675606019473422) (lf 8523341883) (lf 8523341883)) (lf 7315693613) (lf 8926461980)) (node (node (lf 7748434236364146507923) (lf 1035945568885194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12249124497688531386436) (lf 1044942875622146068) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16443547829) (lf 8926462036)) (node (node (lf 88253503491431971867082756) (lf 120955675107340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 135804250415255) (lf 127554489204768) (lf 135804250415255) (lf 135804250415255)) (lf 3244303) (lf 1035945568885194780)) (node (node (lf 26941189316623) (lf 6124958620587021942796) (lf 26941189316623) (lf 26941189316623)) (node (lf 1892579) (lf 14764458040) (lf 1892579) (lf 1892579)) (lf 3440987) (lf 7527109347266800336942))) (node (node (node (lf 1138699) (lf 9371864826031473524794) (lf 1138699) (lf 1138699)) (node (lf 97926681115943860034904068) (lf 675621311187435540) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8523735087) (lf 1144008872278605868)) (node (node (lf 5972893719) (lf 138546787582036) (lf 5972893719) (lf 5972893719)) (node (lf 14027415751) (lf 120956345647126) (lf 14027415751) (lf 14027415751)) (lf 66528440164409) (lf 1135032459349426276)) (node (node (lf 6912548903) (lf 137998776385558) (lf 6912548903) (lf 6912548903)) (node (lf 66526963769417) (lf 108856349278240) (lf 66526963769417) (lf 66526963769417)) (lf 3440941) (lf 139646433427484)) (node (node (lf 483379) (lf 6124994649384040972300) (lf 483379) (lf 483379)) (node (lf 1892455) (lf 1044949475913236548) (lf 1892455) (lf 1892455)) (lf 3359079) (lf 95665565368366)))) (node (node (node (node (lf 548875) (lf 1135002771931463726) (lf 548875) (lf 548875)) (node (lf 4228325399) (lf 747674508118507532) (lf 4228325399) (lf 4228325399)) (lf 893003) (lf 3424633)) (node (node (lf 11745239183) (lf 9298140900131284402234) (lf 11745239183) (lf 11745239183)) (node (lf 5436416069) (lf 120956211429396) (lf 5436416069) (lf 5436416069)) (lf 2056437) (lf 98964972961844)) (node (node (lf 14698373275) (lf 9372081014206750490710) (lf 14698373275) (lf 14698373275)) (node (lf 5839167571) (lf 127553415921686) (lf 5839167571) (lf 5839167571)) (lf 2072797) (lf 1035923578652311580)) (node (node (lf 1400875) (lf 127558583894054) (lf 1400875) (lf 1400875)) (node (lf 139103053766861) (lf 120957285302308) (lf 139103053766861) (lf 139103053766861)) (lf 3522875) (lf 963864884029325356))) (node (node (node (lf 565253) (lf 1135006070466052148) (lf 565253) (lf 565253)) (node (lf 1126002723126591642) (lf 990910674673270796) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1958059) (lf 3408255)) (node (node (lf 14026940557) (lf 1144026463994544204) (lf 14026940557) (lf 14026940557)) (node (lf 1679563) (lf 936830091722686484) (lf 1679563) (lf 1679563)) (lf 8389599349) (lf 112159112495180)) (node (node (lf 10625756950164750401552) (lf 9372081019704308629600) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 48933972254741) (lf 1044953871141240858) (lf 48933972254741) (lf 48933972254741)) (lf 3416479) (lf 1135009369000722460)) (node (node (lf 26941055082509) (lf 127558584139844) (lf 26941055082509) (lf 26941055082509)) (node (lf 1585320401457315920) (lf 1044943976341749798) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342673) (lf 1135001672419835948))) (node (node (node (lf 79791760605869320014184452) (lf 9371954894725486215220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 5570601027) (lf 972855590743441422) (lf 5570601027) (lf 5570601027)) (lf 16980484325) (lf 139646432673799)) (node (node (lf 83572884127876) (lf 119854821228628) (lf 83572884127876) (lf 83572884127876)) (node (lf 121509793849485) (lf 990910675210141716) (lf 121509793849485) (lf 121509793849485)) (lf 8121147495) (lf 139646903238740)) (node (node (lf 99517145063587) (lf 124804502323220) (lf 99517145063587) (lf 99517145063587)) (node (lf 972895731106496662) (lf 108856349163552) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211543) (lf 119854821228572)) (node (node (lf 96218744414351) (lf 990869992742436876) (lf 96218744414351) (lf 96218744414351)) (node (lf 13134604257418382426180) (lf 972891874627551288) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162463) (lf 8264979110216524578862))) (node (node (node (lf 11476770955) (lf 1026922976333430842) (lf 11476770955) (lf 11476770955)) (node (lf 1026930679425286276) (lf 1044917586854330388) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2089199) (lf 95666437783598)) (node (node (lf 3825475609) (lf 8412697199984778100822) (lf 3825475609) (lf 3825475609)) (node (lf 16040648847) (lf 747680005273993238) (lf 16040648847) (lf 16040648847)) (lf 1024123) (lf 138547391594616)) (node (node (lf 96218610196643) (lf 124805575901216) (lf 96218610196643) (lf 96218610196643)) (node (lf 123709622509721) (lf 15569764384) (lf 123709622509721) (lf 123709622509721)) (lf 3457327) (lf 9297942734051098345516)) (node (node (lf 12148170899) (lf 675616916227932172) (lf 12148170899) (lf 12148170899)) (node (lf 131407277777095) (lf 1044953874765119568) (lf 131407277777095) (lf 131407277777095)) (lf 3285391) (lf 8412679163596036030510)))) (node (node (node (node (lf 1335429) (lf 7896044232040197341236) (lf 1335429) (lf 1335429)) (node (lf 11437512784544570687526) (lf 120955674689548) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 909355) (lf 3539321)) (node (node (lf 1433743) (lf 9298167921729048674362) (lf 1433743) (lf 1433743)) (node (lf 14027399367) (lf 7231862348601457147924) (lf 14027399367) (lf 14027399367)) (lf 2056439) (lf 102263507550266)) (node (node (lf 15944730714125) (lf 1035947769116541018) (lf 15944730714125) (lf 15944730714125)) (node (lf 6107619411) (lf 84666556350490) (lf 6107619411) (lf 6107619411)) (lf 14093884496544902529118) (lf 837768490630152220)) (node (node (lf 3959775267) (lf 15235514416) (lf 3959775267) (lf 3959775267)) (node (lf 138553499295948) (lf 120957285367844) (lf 138553499295948) (lf 138553499295948)) (lf 3260741) (lf 1144008871808499756))) (node (node (node (lf 1613957) (lf 8486466143189543338036) (lf 1613957) (lf 1613957)) (node (lf 16980074677) (lf 666610812324053006) (lf 16980074677) (lf 16980074677)) (lf 9224444023323630321834) (lf 3539327)) (node (node (lf 1812127763) (lf 9371927886321861476428) (lf 1812127763) (lf 1812127763)) (node (lf 1663171) (lf 936830091722735636) (lf 1663171) (lf 1663171)) (lf 8389566565) (lf 1144026464464650316)) (node (node (lf 11208532131) (lf 9372081021903331885156) (lf 11208532131) (lf 11208532131)) (node (lf 12544308434414017740820) (lf 936838887815544864) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178761) (lf 1144026463994478620)) (node (node (lf 95119232770189) (lf 124808529166416) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305041) (lf 14764408880) (lf 15101305041) (lf 15101305041)) (lf 3424597) (lf 810743596075876398))) (node (node (node (lf 1646725) (lf 1135006070466347060) (lf 1646725) (lf 1646725)) (node (lf 14161600707) (lf 747675607227482126) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 837764097616855084)) (node (node (lf 10256777027746147745798) (lf 123153356161108) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 130306155323533) (lf 990876590483390486) (lf 130306155323533) (lf 130306155323533)) (lf 8523800663) (lf 117656670634070)) (node (node (lf 125906229436579) (lf 127558583746580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1777753) (lf 15569649696) (lf 1777753) (lf 1777753)) (lf 3211553) (lf 123153356161052)) (node (node (lf 130853629149326) (lf 6124985642184786214924) (lf 130853629149326) (lf 130853629149326)) (node (lf 130307766132901) (lf 972885277557686334) (lf 130307766132901) (lf 130307766132901)) (lf 3375457) (lf 9297996778346138517550))) (node (node (node (lf 13624369291) (lf 1144016568389894202) (lf 13624369291) (lf 13624369291)) (node (lf 12027736542807803314182) (lf 693635710636474388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 202317522370608) (lf 1035923580733145134)) (node (node (lf 14563877015) (lf 9371927891819419615318) (lf 14563877015) (lf 14563877015)) (node (lf 130855843971214) (lf 747680007824130070) (lf 130855843971214) (lf 130855843971214)) (lf 2072827) (lf 1144052852877934716)) (node (node (lf 1035920284480454790) (lf 15234220064) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1794139) (lf 127556502716448) (lf 1794139) (lf 1794139)) (lf 3375413) (lf 8043591158634331406380)) (node (node (lf 1482805) (lf 693631312187310092) (lf 1482805) (lf 1482805)) (node (lf 9076870068535266394278) (lf 127557845106776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457393) (lf 9371909855430677545006)))) (node (node (node (node (lf 1597579) (lf 9297996781644673400884) (lf 1597579) (lf 1597579)) (node (lf 1531963) (lf 936825693676224524) (lf 1531963) (lf 1531963)) (lf 109412288176133264657432618) (lf 3391869)) (node (node (lf 5435957263) (lf 9371972912422530613306) (lf 5435957263) (lf 5435957263)) (node (lf 15638012101) (lf 747678905225494548) (lf 15638012101) (lf 15638012101)) (lf 2056419) (lf 1008908580172857402)) (node (node (lf 10403111055) (lf 1144034160576233562) (lf 10403111055) (lf 10403111055)) (node (lf 14698602707) (lf 120956614213658) (lf 14698602707) (lf 14698602707)) (lf 140204511772910) (lf 1135006070465789980)) (node (node (lf 11611234443) (lf 14764761144) (lf 11611234443) (lf 11611234443)) (node (lf 69825364451415) (lf 127558114115620) (lf 69825364451415) (lf 69825364451415)) (lf 3260743) (lf 9298122878036193493036))) (node (node (node (lf 581639) (lf 8265123228703135580212) (lf 581639) (lf 581639)) (node (lf 2072749) (lf 7969660050658608447502) (lf 2072749) (lf 2072749)) (lf 893005) (lf 98959536390151)) (node (node (lf 10403094675) (lf 1135019264605880396) (lf 10403094675) (lf 10403094675)) (node (lf 14698504331) (lf 7305793440084505690132) (lf 14698504331) (lf 14698504331)) (lf 7852564533) (lf 123154228576340)) (node (node (lf 12013854883) (lf 1144052852273938552) (lf 12013854883) (lf 12013854883)) (node (lf 52232775720983) (lf 891803990382395424) (lf 52232775720983) (lf 52232775720983)) (lf 3293449) (lf 8053751836)) (node (node (lf 15906218125) (lf 127558584303704) (lf 15906218125) (lf 15906218125)) (node (lf 843875) (lf 127556502716464) (lf 843875) (lf 843875)) (lf 3227993) (lf 8486313017503677579310))) (node (node (node (lf 1384601) (lf 8412634134196832010298) (lf 1384601) (lf 1384601)) (node (lf 55530505183301) (lf 990900779202691086) (lf 55530505183301) (lf 55530505183301)) (lf 1040495) (lf 981879285692973100)) (node (node (lf 1253401) (lf 1144039658134208596) (lf 1253401) (lf 1253401)) (node (lf 8707854109071898132676) (lf 82467533094934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974935) (lf 1144034160575987719)) (node (node (lf 8412526037914533249156) (lf 1022431474689376278) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 66526426882073) (lf 14764408864) (lf 66526426882073) (lf 66526426882073)) (lf 3178789) (lf 126451891093532)) (node (node (lf 11215841098488869093392) (lf 7231790286609372577804) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003074085041039229092) (lf 7674737355146901635140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391845) (lf 981880382318870574))) (node (node (node (lf 774698310208405636) (lf 8486466146488078221370) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15503777987) (lf 738671705165398036) (lf 15503777987) (lf 15503777987)) (lf 958515) (lf 837768495663366196)) (node (node (lf 32437539397643) (lf 9371954913417183887446) (lf 32437539397643) (lf 32437539397643)) (node (lf 5436448785) (lf 936831191234363414) (lf 5436448785) (lf 5436448785)) (lf 2072701) (lf 94566053412892)) (node (node (lf 3288670247) (lf 118753900298272) (lf 3288670247) (lf 3288670247)) (node (lf 12765696388194831515674) (lf 127556636950560) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3522869) (lf 9371756731943835041836)) (node (node (lf 11363716797751741530132) (lf 747674506507845644) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 128108541542600) (lf 3391859) (lf 9371927869829187059758))))) (node (node (node (node (node (lf 548869) (lf 1035923579860729902) (lf 548869) (lf 548869)) (node (lf 4228325427) (lf 120955674558476) (lf 4228325427) (lf 4228325427)) (lf 128108407095464) (lf 3252619)) (node (node (lf 1215980696489771014) (lf 8412697184591615311930) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 4899528773) (lf 882786895388737556) (lf 4899528773) (lf 4899528773)) (lf 679987) (lf 1008905281503756340)) (node (node (lf 14698111123) (lf 9371981935014948159574) (lf 14698111123) (lf 14698111123)) (node (lf 15101206673) (lf 891795195900248086) (lf 15101206673) (lf 15101206673)) (lf 2072821) (lf 963865983540641820)) (node (node (lf 11342766245) (lf 124805576065060) (lf 11342766245) (lf 11342766245)) (node (lf 1126020317460381850) (lf 127557845057568) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955) (lf 9297996777246626889772))) (node (node (node (lf 106501) (lf 981883680853753908) (lf 106501) (lf 106501)) (node (lf 94905178124557991190806554) (lf 7969885229540465754124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1958115) (lf 3539325)) (node (node (lf 5436088337) (lf 1144016568390189114) (lf 5436088337) (lf 5436088337)) (node (lf 1663051) (lf 936830091722620948) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 1135009369605242938)) (node (node (lf 10335993998) (lf 9371981940512506298464) (lf 10335993998) (lf 10335993998)) (node (lf 48933972369477) (lf 7674737332057157451802) (lf 48933972369477) (lf 48933972369477)) (lf 17047716064) (lf 981886979388424220)) (node (node (lf 6862972516324592599178) (lf 16846127166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53332690018337) (lf 127554489352230) (lf 53332690018337) (lf 53332690018337)) (lf 3211601) (lf 1008900882584829996))) (node (node (node (lf 598023) (lf 8486511179185817124916) (lf 598023) (lf 598023)) (node (lf 69823216705583) (lf 78068547059726) (lf 69823216705583) (lf 69823216705583)) (lf 8389501005) (lf 138547391594524)) (node (node (lf 1220629) (lf 117655797940308) (lf 1220629) (lf 1220629)) (node (lf 12249124497688531386380) (lf 7674737328758622568468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 138554908639412) (lf 138547391594580)) (node (node (lf 88255274378863047984037892) (lf 127558583681036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211661586583) (lf 3758489632) (lf 118211661586583) (lf 118211661586583)) (lf 3293455) (lf 117655797940252)) (node (node (lf 34637904994319) (lf 639588116121894924) (lf 34637904994319) (lf 34637904994319)) (node (lf 1859779) (lf 15569764408) (lf 1859779) (lf 1859779)) (lf 3473755) (lf 837765193840148526))) (node (node (node (lf 1006739467) (lf 963872580610719802) (lf 1006739467) (lf 1006739467)) (node (lf 125907840311491) (lf 675621311724306452) (lf 125907840311491) (lf 125907840311491)) (lf 17114718439) (lf 810743599364210734)) (node (node (lf 2214797333) (lf 139646433427540) (lf 2214797333) (lf 2214797333)) (node (lf 14027382927) (lf 127553415413782) (lf 14027382927) (lf 14027382927)) (lf 1693419988264583256) (lf 126452763656294)) (node (node (lf 6912532515) (lf 127558583762966) (lf 6912532515) (lf 6912532515)) (node (lf 66526963769369) (lf 114354578505760) (lf 66526963769369) (lf 66526963769369)) (lf 3457325) (lf 1144052852273938460)) (node (node (lf 417827) (lf 675616913140924428) (lf 417827) (lf 417827)) (node (lf 13208400242012121219142) (lf 1044953873959813188) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424615) (lf 1135002771931168814)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144009971320422446) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825524759) (lf 990883186882166796) (lf 3825524759) (lf 3825524759)) (lf 892971) (lf 3449251)) (node (node (lf 1187983) (lf 9371927876426256826426) (lf 1187983) (lf 1187983)) (node (lf 5973286981) (lf 127553281196052) (lf 5973286981) (lf 5973286981)) (lf 2007267) (lf 1135006071070359604)) (node (node (lf 981886983751221386) (lf 1008926171352268890) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6107603027) (lf 747682203089240090) (lf 6107603027) (lf 6107603027)) (lf 2089087) (lf 95665565057052)) (node (node (lf 3154485291) (lf 6644236336) (lf 3154485291) (lf 3154485291)) (node (lf 123160135155916) (lf 127554355068964) (lf 123160135155916) (lf 123160135155916)) (lf 3350935) (lf 1008900880974118956))) (node (node (node (lf 1155205) (lf 1144013269855010868) (lf 1155205) (lf 1155205)) (node (lf 1532085) (lf 1044953870201716748) (lf 1532085) (lf 1532085)) (lf 1859787) (lf 3441023)) (node (node (lf 114358941237388) (lf 963882478497087564) (lf 114358941237388) (lf 114358941237388)) (node (lf 13758980291) (lf 972858889278521364) (lf 13758980291) (lf 13758980291)) (lf 8121131109) (lf 112159246712908)) (node (node (lf 1335331) (lf 9298194966416557129828) (lf 1335331) (lf 1335331)) (node (lf 12544308436063486623812) (lf 120956614590490) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3449251) (lf 1144016568389681180)) (node (node (lf 11068532859376786292748) (lf 127558584156230) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1585320401457315872) (lf 7969930279830390702118) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277139) (lf 1144008871808794668))) (node (node (node (lf 1187973) (lf 1035926878395613236) (lf 1187973) (lf 1187973)) (node (lf 13356277955) (lf 120955808776206) (lf 13356277955) (lf 13356277955)) (lf 15906676941) (lf 139647037456412)) (node (node (lf 98966046916740) (lf 1135026961187029076) (lf 98966046916740) (lf 98966046916740)) (node (lf 121510062301381) (lf 120956211937300) (lf 121510062301381) (lf 121510062301381)) (lf 8121147479) (lf 139646433132551)) (node (node (lf 125905424130211) (lf 1130517865612050452) (lf 125905424130211) (lf 125905424130211)) (node (lf 1108004270019068054) (lf 114354578391072) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277079) (lf 1135026961187029020)) (node (node (lf 131403384938639) (lf 5534689831825006821388) (lf 131403384938639) (lf 131403384938639)) (node (lf 13134604257418382426148) (lf 120960238354488) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211615) (lf 8412553062806469427246))) (node (node (node (lf 13624254603) (lf 1035930175722389562) (lf 13624254603) (lf 13624254603)) (node (lf 1026932878448541828) (lf 6125012668180596998164) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114718383) (lf 963865983540641797)) (node (node (lf 5972959257) (lf 8486484176279750525014) (lf 5972959257) (lf 5972959257)) (node (lf 130855844004038) (lf 7231871356900223533078) (lf 130855844004038) (lf 130855844004038)) (lf 1040507) (lf 138547525812344)) (node (node (lf 127005338443943) (lf 15234105376) (lf 127005338443943) (lf 127005338443943)) (node (lf 123159866687688) (lf 891820483057057824) (lf 123159866687688) (lf 123159866687688)) (lf 3244337) (lf 9371729710346070769708)) (node (node (lf 12550824099) (lf 1044917586317459468) (lf 12550824099) (lf 12550824099)) (node (lf 131407277777063) (lf 120960238469200) (lf 131407277777063) (lf 131407277777063)) (lf 3375473) (lf 8486466139891008454702)))) (node (node (node (node (lf 1138823) (lf 8264979113515059462196) (lf 1138823) (lf 1138823)) (node (lf 11437512781245633052694) (lf 882782497342423052) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 811083) (lf 3187075)) (node (node (lf 1140973581) (lf 9371954898024021098554) (lf 1140973581) (lf 1140973581)) (node (lf 15638012103) (lf 7305649324896429572116) (lf 15638012103) (lf 15638012103)) (lf 2023651) (lf 102263641767994)) (node (node (lf 18143888187405) (lf 9298194960918998990938) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839151123) (lf 936833390257373210) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902529086) (lf 98961684070428)) (node (node (lf 3959775243) (lf 107758783856696) (lf 3959775243) (lf 3959775243)) (node (lf 53332690034775) (lf 127554355134500) (lf 53332690034775) (lf 53332690034775)) (lf 3293509) (lf 8043744281021662281772))) (node (node (node (lf 122887) (lf 963869284357554228) (lf 122887) (lf 122887)) (node (lf 16980074669) (lf 6124985643284297842702) (lf 16980074669) (lf 16980074669)) (lf 1941613) (lf 94566925828124)) (node (node (lf 3422773267) (lf 1008918474770874444) (lf 3422773267) (lf 3422773267)) (node (lf 1794251) (lf 972858889278570516) (lf 1794251) (lf 1794251)) (lf 8389566549) (lf 1144026464598868044)) (node (node (lf 11476967587) (lf 1135033558257041510) (lf 11476967587) (lf 11476967587)) (node (lf 1761367) (lf 120957285204000) (lf 1761367) (lf 1761367)) (lf 3211529) (lf 117653516222492)) (node (node (lf 11611234445) (lf 127558584238160) (lf 11611234445) (lf 11611234445)) (node (lf 15101272273) (lf 15569715248) (lf 15101272273) (lf 15101272273)) (lf 3473749) (lf 7896017207143898185774))) (node (node (node (lf 1253521) (lf 1144013269855305780) (lf 1253521) (lf 1253521)) (node (lf 8338874188302428700867) (lf 7231871352502177021966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1135037413527748780) (lf 918828890909671468)) (node (node (lf 14429659287) (lf 1135030259721961556) (lf 14429659287) (lf 14429659287)) (node (lf 130306960629957) (lf 747680004065984534) (lf 130306960629957) (lf 130306960629957)) (lf 1040503) (lf 1135024762163740679)) (node (node (lf 125906229502117) (lf 124804636344342) (lf 125906229502117) (lf 125906229502117)) (node (lf 53332287348821) (lf 108856349229088) (lf 53332287348821) (lf 53332287348821)) (lf 3244321) (lf 1135030259721961500)) (node (node (lf 130853629116558) (lf 666609713886167052) (lf 130853629116558) (lf 130853629116558)) (node (lf 128108474179749) (lf 972891874627551294) (lf 128108474179749) (lf 128108474179749)) (lf 3490145) (lf 9371783754641110941742))) (node (node (node (lf 42334217805837) (lf 8043744288718243676218) (lf 42334217805837) (lf 42334217805837)) (node (lf 14430052551) (lf 7674539170375017906196) (lf 14430052551) (lf 14430052551)) (lf 1657385143260282928) (lf 95666438078510)) (node (node (lf 14563877013) (lf 8486511197877514797142) (lf 14563877013) (lf 14563877013)) (node (lf 130855441318030) (lf 1044926383081701398) (lf 130855441318030) (lf 130855441318030)) (lf 2089211) (lf 783720896249823260)) (node (node (lf 1035923583082487942) (lf 16844832800) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12765696389844703002698) (lf 936857579513495584) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391797) (lf 8264952087519248678956)) (node (node (lf 31339638579221) (lf 693631312589963276) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076843046387410583718) (lf 15571058782) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023) (lf 8486484154289517969454)))) (node (node (node (node (lf 1335443) (lf 9371783757939645825076) (lf 1335443) (lf 1335443)) (node (lf 11585104751532957909034) (lf 972854491232059404) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1958125) (lf 3416479)) (node (node (lf 2214731789) (lf 1035930176930496570) (lf 2214731789) (lf 2214731789)) (node (lf 14564335817) (lf 747678905762365460) (lf 14564335817) (lf 14564335817)) (lf 2056403) (lf 1026922978548154426)) (node (node (lf 10335993998) (lf 9372081016405773746266) (lf 10335993998) (lf 10335993998)) (node (lf 14430134467) (lf 936833390257569818) (lf 14430134467) (lf 14430134467)) (lf 17114833121) (lf 1144013269854748700)) (node (node (lf 11745452195) (lf 16846127160) (lf 11745452195) (lf 11745452195)) (node (lf 1576312652513886294) (lf 936839987327270950) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3342663) (lf 9371909854331165917228))) (node (node (node (lf 1171591) (lf 8486484157588052852788) (lf 1171591) (lf 1171591)) (node (lf 16980025517) (lf 990873291411587086) (lf 16980025517) (lf 16980025517)) (lf 892973) (lf 102263507337244)) (node (node (lf 10403111059) (lf 1144026463994839116) (lf 10403111059) (lf 10403111059)) (node (lf 1679437) (lf 7674728321559367811092) (lf 1679437) (lf 1679437)) (lf 7852433461) (lf 123151745449991)) (node (node (lf 8338730055520019054755) (lf 124803965386764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103367511432038939215151126) (lf 936839987327189024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326217) (lf 138546787287068)) (node (node (lf 1062944631225090188) (lf 15571116252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 811075) (lf 120960238354480) (lf 811075) (lf 811075)) (lf 3277145) (lf 810743598491795502))) (node (node (node (lf 1646745) (lf 8486421110491804434490) (lf 1646745) (lf 1646745)) (node (lf 55531042086981) (lf 1044943974731137038) (lf 55531042086981) (lf 55531042086981)) (lf 909359) (lf 1026915281966759980)) (node (node (lf 1677910037) (lf 126451891093588) (lf 1677910037) (lf 1677910037)) (node (lf 8707800064226900869260) (lf 891795194289324054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783975) (lf 123154228772960)) (node (node (lf 8412526040113556504708) (lf 1022435872735952918) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 66526963769429) (lf 6308692000) (lf 66526963769429) (lf 66526963769429)) (lf 3195173) (lf 1135033558256893980)) (node (node (lf 1466419) (lf 7674512144379207122956) (lf 1466419) (lf 1466419)) (node (lf 8707908163813707907236) (lf 7969885260326791331908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424613) (lf 1008901980485746734))) (node (node (node (lf 918813498284261508) (lf 963872582892437562) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 127008023044291) (lf 747678904554356756) (lf 127008023044291) (lf 127008023044291)) (lf 974947) (lf 918833288956182580)) (node (node (lf 50031738724379) (lf 1026938370838528086) (lf 50031738724379) (lf 50031738724379)) (node (lf 12396644407632368042000) (lf 127553415659542) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1711436586065756268) (lf 1135001672419213340)) (node (node (lf 3825541159) (lf 124809065988128) (lf 3825541159) (lf 3825541159)) (node (lf 121510733373595) (lf 972891874627551264) (lf 121510733373595) (lf 121510733373595)) (lf 3424567) (lf 7896044227642150830124)) (node (node (lf 11363716796102272647188) (lf 76969035431948) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 128108541542568) (lf 3424627) (lf 8486511175887282241582))))) (node (node (node (node (node (lf 90119) (lf 9298194936729743179822) (lf 90119) (lf 90119)) (node (lf 3825623079) (lf 738667307924226060) (lf 3825623079) (lf 3825623079)) (lf 909421) (lf 3375481)) (node (node (lf 9961448974183116652550) (lf 8486484160886587736122) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 5436416071) (lf 936830091722489876) (lf 5436416071) (lf 5436416071)) (lf 111830139851395718072385586) (lf 1026919680013271092)) (node (node (lf 12550627467) (lf 1135024762164019286) (lf 12550627467) (lf 12550627467)) (node (lf 1008921229187940496) (lf 990906277297782806) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980484317) (lf 981880382318559260)) (node (node (lf 15637749927) (lf 124805576114212) (lf 15637749927) (lf 15637749927)) (node (lf 123709890977997) (lf 14764720160) (lf 123709890977997) (lf 123709890977997)) (lf 3473723) (lf 9371783753541599313964))) (node (node (node (lf 172037) (lf 1026919677798547508) (lf 172037) (lf 172037)) (node (lf 12550824091) (lf 7969930265536739541004) (lf 12550824091) (lf 12550824091)) (lf 2056431) (lf 3359103)) (node (node (lf 5436219409) (lf 9372080998813587701818) (lf 5436219409) (lf 5436219409)) (node (lf 6107537483) (lf 120956211560468) (lf 6107537483) (lf 6107537483)) (lf 9224480056518695862450) (lf 1135009369739460666)) (node (node (lf 1297054836503805968) (lf 1135030259722158176) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 48933972369429) (lf 990900780007997466) (lf 48933972369429) (lf 48933972369429)) (lf 3162371) (lf 1008908577555300380)) (node (node (lf 1417261) (lf 6644547646) (lf 1417261) (lf 1417261)) (node (lf 53332689952801) (lf 936839987327385638) (lf 53332689952801) (lf 53332689952801)) (lf 3244369) (lf 9371954890327439704108))) (node (node (node (lf 335897) (lf 1008905280631341108) (lf 335897) (lf 335897)) (node (lf 8523341871) (lf 891790796242812942) (lf 8523341871) (lf 8523341871)) (lf 8389500973) (lf 139646432673797)) (node (node (lf 46732801187861) (lf 1144031961552699476) (lf 46732801187861) (lf 46732801187861)) (node (lf 12249124496039062568972) (lf 990900779605344276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023543) (lf 138546787287047)) (node (node (lf 88255274414891845003001860) (lf 124804099604494) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 135804116066455) (lf 4161142816) (lf 135804116066455) (lf 135804116066455)) (lf 3195157) (lf 1135024762163740700)) (node (node (lf 91277957943850287122169894) (lf 639588117061419020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1859747) (lf 972885277557686328) (lf 1859747) (lf 1859747)) (lf 3490139) (lf 7896044228741662457902))) (node (node (node (lf 9597722763) (lf 981886979388637242) (lf 9597722763) (lf 9597722763)) (node (lf 918844288368394372) (lf 7969669061156398088212) (lf 918844288368394372) (lf 918844288368394372)) (lf 1958119) (lf 837765197128482862)) (node (node (lf 3825410069) (lf 1144052852273938516) (lf 3825410069) (lf 3825410069)) (node (lf 16040730767) (lf 6125057705276382412822) (lf 16040730767) (lf 16040730767)) (lf 1693419988264583224) (lf 1135033558861054054)) (node (node (lf 6912598055) (lf 1130517866014703642) (lf 6912598055) (lf 6912598055)) (node (lf 103971162662587912732344344) (lf 118753161887776) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3522861) (lf 6641611587432091074604)) (node (node (lf 12550840499) (lf 7969669056758351577100) (lf 12550840499) (lf 12550840499)) (node (lf 13208400242012121219110) (lf 1044949476047454278) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457383) (lf 1144009971320127534)))) (node (node (node (node (lf 1138821) (lf 9372080992216517935150) (lf 1138821) (lf 1138821)) (node (lf 4228276263) (lf 76969572433932) (lf 4228276263) (lf 4228276263)) (lf 909411) (lf 3473785)) (node (node (lf 11745222795) (lf 8486511182484352008250) (lf 11745222795) (lf 11745222795)) (node (lf 5973352521) (lf 738671705970737172) (lf 5973352521) (lf 5973352521)) (lf 2007251) (lf 1144013270325116980)) (node (node (lf 18143888236565) (lf 9298167939321234718810) (lf 18143888236565) (lf 18143888236565)) (node (lf 5704933443) (lf 84665616826394) (lf 5704933443) (lf 5704933443)) (lf 69826975096895) (lf 1135002771930857500)) (node (node (lf 3959791659) (lf 15234170928) (lf 3959791659) (lf 3959791659)) (node (lf 138553499295962) (lf 882795691481956388) (lf 138553499295962) (lf 138553499295962)) (lf 3547567) (lf 94566053740588))) (node (node (node (lf 1220741) (lf 8043744285419708792884) (lf 1220741) (lf 1220741)) (node (lf 1532077) (lf 120955675066380) (lf 1532077) (lf 1532077)) (lf 1859755) (lf 3473791)) (node (node (lf 1204243) (lf 9371909871923351961676) (lf 1204243) (lf 1204243)) (node (lf 14698520779) (lf 120956211626004) (lf 14698520779) (lf 14698520779)) (lf 8121131093) (lf 1135019265209892940)) (node (node (lf 2885984291) (lf 1135032458745413732) (lf 2885984291) (lf 2885984291)) (node (lf 12544308436063486623764) (lf 90163174998048) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3514795) (lf 112158239719452)) (node (node (lf 11068532857727317475340) (lf 972891875365814352) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1585320401457250336) (lf 4161208368) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445) (lf 9372080991117006307372))) (node (node (node (lf 1253509) (lf 9298194940028278063156) (lf 1253509) (lf 1253509)) (node (lf 13624713411) (lf 127552878542862) (lf 13624713411) (lf 13624713411)) (lf 15906676909) (lf 783720902088310828)) (node (node (lf 98966248267908) (lf 1144034160575987796) (lf 98966248267908) (lf 98966248267908)) (node (lf 130306960662733) (lf 127558113984532) (lf 130306960662733) (lf 130306960662733)) (lf 991351) (lf 1008923970718318597)) (node (node (lf 99517413499043) (lf 1022435872601735188) (lf 99517413499043) (lf 99517413499043)) (node (lf 1108004270018969750) (lf 118753161773088) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3490077) (lf 1144034160575987740)) (node (node (lf 96218677297294) (lf 666609712812425228) (lf 96218677297294) (lf 96218677297294)) (node (lf 107598678076771388835266596) (lf 120960775290936) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151) (lf 8486340039101441851438))) (node (node (node (lf 10403045515) (lf 102262635135034) (lf 10403045515) (lf 10403045515)) (node (lf 1630279) (lf 693635709696950292) (lf 1630279) (lf 1630279)) (lf 1958063) (lf 963865983540641799)) (node (node (lf 5973155865) (lf 981902374564741206) (lf 5973155865) (lf 5973155865)) (node (lf 114362766901390) (lf 7305658333195195957270) (lf 114362766901390) (lf 114362766901390)) (lf 1007707) (lf 139646903238776)) (node (node (lf 127005338427555) (lf 15234170912) (lf 127005338427555) (lf 127005338427555)) (node (lf 123159866687640) (lf 936856480001851424) (lf 123159866687640) (lf 123159866687640)) (lf 3260721) (lf 810742496564248620)) (node (node (lf 12550824083) (lf 6125012663782550487052) (lf 12550824083) (lf 12550824083)) (node (lf 128108608413863) (lf 127558114476112) (lf 128108608413863) (lf 128108608413863)) (lf 3408241) (lf 963865985822670894)))) (node (node (node (node (lf 1204359) (lf 8486340042399976734772) (lf 1204359) (lf 1204359)) (node (lf 8120639541) (lf 972854491232010252) (lf 8120639541) (lf 8120639541)) (lf 811051) (lf 3219847)) (node (node (lf 2214731791) (lf 1026922977675739194) (lf 2214731791) (lf 2214731791)) (node (lf 14027399365) (lf 990882087907393556) (lf 14027399365) (lf 14027399365)) (lf 2023635) (lf 963872583764852794)) (node (node (lf 1279039888305635340) (lf 9371981937213971415130) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6107586579) (lf 120956614082586) (lf 6107586579) (lf 6107586579)) (lf 14093884496544902398014) (lf 1035926877187244060)) (node (node (lf 11745468587) (lf 118753900298296) (lf 11745468587) (lf 11745468587)) (node (lf 69825498701915) (lf 1044942876695887908) (lf 69825498701915) (lf 69825498701915)) (lf 3162439) (lf 8486466138791496826924))) (node (node (node (lf 188423) (lf 9298122882434240004148) (lf 188423) (lf 188423)) (node (lf 1482925) (lf 666610813397794830) (lf 1482925) (lf 1482925)) (lf 893029) (lf 95666437472284)) (node (node (lf 5570256915) (lf 9371972922318135263308) (lf 5570256915) (lf 5570256915)) (node (lf 1663115) (lf 120956211675156) (lf 1663115) (lf 1663115)) (lf 8389566517) (lf 117656670355540)) (node (node (lf 12013838499) (lf 1144040757646000230) (lf 12013838499) (lf 12013838499)) (node (lf 48934106587207) (lf 90166262005792) (lf 48934106587207) (lf 48934106587207)) (lf 3227913) (lf 123151745450012)) (node (node (lf 11611185293) (lf 120960775381080) (lf 11611185293) (lf 11611185293)) (node (lf 123709823844560) (lf 14764458032) (lf 123709823844560) (lf 123709823844560)) (lf 3490133) (lf 8043591159733843034158))) (node (node (node (lf 1384593) (lf 9372080995515052818484) (lf 1384593) (lf 1384593)) (node (lf 1613893) (lf 7305658328797149446158) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 918828887084204039)) (node (node (lf 14429642899) (lf 1144037459110920276) (lf 14429642899) (lf 14429642899)) (node (lf 121509793800333) (lf 82466593570838) (lf 121509793800333) (lf 121509793800333)) (lf 7986798679) (lf 119855693889626)) (node (node (lf 6641602578041397330052) (lf 137998775877654) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66526426882133) (lf 114354578456608) (lf 66526426882133) (lf 66526426882133)) (lf 3277089) (lf 1144037459110920220)) (node (node (lf 1071952929991475342) (lf 666609714423037964) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705543946405) (lf 120960775290942) (lf 134705543946405) (lf 134705543946405)) (lf 3514795) (lf 7896125293534955274286))) (node (node (node (lf 81000834017446539126980612) (lf 8265105217603160948794) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503794375) (lf 990876590349172756) (lf 15503794375) (lf 15503794375)) (lf 202317387923504) (lf 1135002772535476270)) (node (node (lf 118757524684948) (lf 1008923972329013334) (lf 118757524684948) (lf 118757524684948)) (node (lf 1712209) (lf 82469680709654) (lf 1712209) (lf 1712209)) (lf 2056411) (lf 837764092583575580)) (node (node (lf 1035923583015338118) (lf 124807723647008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12765696389844703002650) (lf 972886377069330464) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424565) (lf 810742498980167724)) (node (node (lf 31339638464533) (lf 7674539165976971395084) (lf 31339638464533) (lf 31339638464533)) (lf 9076870067985174806694) (lf 3539313) (lf 981880384332185646)))) (node (node (node (node (lf 1597587) (lf 918833288083767348) (lf 1597587) (lf 1597587)) (node (lf 11585104751532957909018) (lf 120955674804236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1941731) (lf 3441021)) (node (node (lf 3288473613) (lf 9298194943326812946490) (lf 3288473613) (lf 3288473613)) (node (lf 15638077641) (lf 747678906165018644) (lf 15638077641) (lf 15638077641)) (lf 2056371) (lf 1035930177802911802)) (node (node (lf 1261718) (lf 1026943868396666976) (lf 1261718) (lf 1261718)) (node (lf 14430134419) (lf 120956614279194) (lf 14430134419) (lf 14430134419)) (lf 2089213) (lf 918836583665713180)) (node (node (lf 12550791339) (lf 15571116088) (lf 12550791339) (lf 12550791339)) (node (lf 1576329145255452758) (lf 91265773731878) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3375437) (lf 8265123224305089069100))) (node (node (node (lf 1237127) (lf 981883682867068980) (lf 1237127) (lf 1237127)) (node (lf 138550948823212) (lf 675618015739559950) (lf 138550948823212) (lf 138550948823212)) (lf 8389501029) (lf 102263641554972)) (node (node (lf 12013756563) (lf 9372081008709192351820) (lf 12013756563) (lf 12013756563)) (node (lf 44535388921925) (lf 7969876226739257507860) (lf 44535388921925) (lf 44535388921925)) (lf 16980549861) (lf 125353251864660)) (node (node (lf 1351717) (lf 76972458180620) (lf 1351717) (lf 1351717)) (node (lf 103367511405016791359471638) (lf 120957419438112) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195149) (lf 139646433132572)) (node (node (lf 1433647) (lf 5460875833932270125068) (lf 1433647) (lf 1433647)) (node (lf 811043) (lf 127557308121136) (lf 811043) (lf 811043)) (lf 3359067) (lf 9297969756748374245422))) (node (node (node (lf 1646761) (lf 918836586618650682) (lf 1646761) (lf 1646761)) (node (lf 97926090784102505085681668) (lf 1044949472289357838) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523735143) (lf 94566926450732)) (node (node (lf 2214797335) (lf 1135033558256894036) (lf 2214797335) (lf 2214797335)) (node (lf 8707854109071898132620) (lf 936831191234117654) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783959) (lf 123154362990688)) (node (node (lf 8412526040113757855876) (lf 138003474464790) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 66526426865737) (lf 15569715232) (lf 66526426865737) (lf 66526426865737)) (lf 3309861) (lf 1144040757645852700)) (node (node (lf 434227) (lf 990873291277369356) (lf 434227) (lf 434227)) (node (lf 9003056068993060733092) (lf 990900782826569796) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457381) (lf 1026916379263664174))) (node (node (node (lf 918828891447050372) (lf 9298122885732774887482) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15503909063) (lf 81367081943060) (lf 15503909063) (lf 15503909063)) (lf 974899) (lf 98964972666932)) (node (node (lf 50031738707987) (lf 9298185951520720978006) (lf 50031738707987) (lf 50031738707987)) (node (lf 15101206733) (lf 7969876227838769135638) (lf 15101206733) (lf 15101206733)) (lf 1711436586065756268) (lf 1144008871808172060)) (node (node (lf 3288670245) (lf 15571116064) (lf 3288670245) (lf 3288670245)) (node (lf 1126020867820241098) (lf 120960238354464) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473719) (lf 8264979109117012951084)) (node (node (lf 99517816152213) (lf 76969572302860) (lf 99517816152213) (lf 99517816152213)) (lf 1049465172316979368) (lf 3473779) (lf 1008901982096457774))))))
set_option maxRecDepth 524288 in
private def p19158 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa40a142618056098212fc02b04bd01de012807681a700dc06940c9804e0322043c035010d022601a808882d300e40b442638056098a2edc4f117f509ce01d827284e300ec13845b18c3a16c22ebc61d0bb514ee314853a8b5318a42f145938bd6164a2b7c5eb0add166e2f585a88b3317ac2cd458f8c0a16622bdc58f0af5159e2c785668b6f175c2db454f8bae153a20dc5f5083517762fa85f28ba3183430545778c1a15da2d9c60d0b6516ae30685dc8b1b16342d5459d8b1a16722b8c5d10ae1157e2e8855e801b185c00645918c2e1642293c6150a4d172e30a85ca8ac318542b044878c06121a2d6c601090d14f62ff84868a7717e424343198b5a0c62025c53d009514d629d804a8a6714d402545298a66012a006c5290019325e22c83e787760f9a10ec4f1043908962788224843f13c410f422389e2088a280c4eb0a012ff62758bfc8a3313b428c437989de0de21bac4ef06e90dde277837686f713bc1bd43cd87720f32163c449058d30b60c28c2c98af0f0462b4c4388de310a5ffc4f717fd30ae27b8c2a984b06146124171808205c20b9c04102e505de02081768503010c140451b89ea146a0bac04102e905660188158870313dc1c0438589ee0e121bfc4f706fd01fe016807e80fb00b403e413d878e04f212ac3c504a9033601780cc819700bc06543f787860fda1e7c02f079d036601f80d8810300b404040cf805e033a1edc3c107b50f7e1e083de87eb0f0c1fa43f387860fca1f8c3c307e1055e018815682bf00c40af415d80620572134c03304d1099e019826684db00cc136426b806609aa605c4eb18150f761e083dc87c30f041f04c8f89d6323a55bc4eb156d149e293800c84a70a041e28253094d325621781a30342129c649c31d063e008a648c45f07cd323e27784f111152ade27784ed123924b61dc83bb1259287e50f8ab7022a2da24fcc10f022a27e2646c2ab05e1322e5668115145d14c62758530991316840e84c878c9e09043294c2f8776118426c816707cd13fe27584fe8ad315a40e3450389d6140a601c4b3087e30da2bcc5790acb17d42b24b0f961e29fc08989fc961b064460149fb961a27ec0898a7c95730c4c1cd837689ff13fc23fcc2f08fd28861cd85128b032ae4510811516d514c62988580990b13c40c882410439320e2b585868a5b14b42434c81818e19122efc5f50bbd021601a808498ff117c1f24c7d825216a42f585568a6f181429b804a98f71774306861e98f30d0409145498c2a15222fdc61d0bf6121a2a3c6170a8d04ae2aa812a98ef15c42e88544816302c4069457d8c1a15f22fec60d0bfa121a2bac61d0ae916ee30285ba8a8318542a04c758bce161a29fc6170a7d16f62d7832e8a73012c29c85bc97f300f40eb44fd97f212d420584fc98e713dc23582b50a36125c1bf458b8b16163c2e44c3d831e064c0a145b98c1a16e2313c58f0b1515fe2bf85e78bea179a28ac4f1048630f223fc6270b0213b428a847f043931c660a861898df0c4c1ca837498db0ad42194c6b88de10ca634c55718cf14e4025440187de10022f4c45b0a25106e2f4841a856313e425281ed03de0ac41c2461b896a20a2295c52b0c35175604982f08b7f18a42df451789aa145a297c52f0ba9319626a851286df1434292436d86da01741b7422b89f208aa631c4f90a350d3e0b581d686970d3c24b834a98c3118c27684d5048e145262fc2b70566008a62ec4ed09fa30fc62dc4ed09a2117c28a43e987760fa262cc3c308ce09fc27083f698af061c0c283da8b8f14bc2e345c18c3a170262ac2bb05630ae401142ad85620ab40114c1198221702629c5e50c5931461e283c70045168e2fa85a2989f11cc626c61b0c3a17ba625cbf70bd9312622d8c4789da1452622c3c1097e112c1ed4c43812631060cf81d2987f30bc31345698ad2179630685e4987b078c10e4c3b8322078c1124c39887230de27584fc9867109420e8c328a2713b42894c3585ee11c2619c4bf07b5167e1ba82c50b7e18a42cf4c318b7e30be31486188ad717d42b54c2d808205c42348c048a7317ac29c415b80620614099815a98570c6c1c04c27893212941a44b77984e2ddc1438b7c98532e141478b80984f0a241478b74984b04cc0ac4b6d96da0a1c1428b6e96db2dd41458b6c96e72dec1428b729847119c610c2ab0865307e021829500c130761e184f509ba129a60dc1b700f700b403d455d8c2e15722d0c0410b4130160c28041026605ca2d0c173002601822cbc6150b2d14c629885038c32140a163c141058d158e2b185030c3214c42c085f9043a105c243456388121034243821d0a5b17f43068584879f02e406642c784ba12e403a83b9079e177429685630b42301420c82c6983311bc17a4c17820a04240114c158c521602609c4ed03c613541128c090a290eae2e983aa982314ac315438389ee0e0a1fec3fd0709303e13c80228b0713b42c185890a5614bc31585c70a2610441bc4c05889230121ecc3c107b1174e5fb85d2981b13dc18d82b506fd300627b8c00981712dc22384fe981318ac603c61d0b05301603a81ae9807078410e440789da16fc2e085310a56186431584fd080e144a600c2b517ff0c6c1c24bfd8956111427f4bfb83c6088a5fcc4ef061a0dd25fbc6290c4d0ff6190832300450fee1fd805f07f9) (ReplayFast.packedGroup 6 0xc4c1bb463787820f1413542cd8c6e18e40304269859a0a5c1344d85862613626bfc02f1afd26264c4895303ee267a4b5c96b0e2935ae29b8d6a9827304c0ed4d83821204146284d81885a00f402182f492d725bc4b581f7129135fe05d806918a10ffe1e083c300ba016c1ff4d7d8b92189c10f4d7b88b613246234155898605526bcc39b072e21da6bbc8750732220a200c295080114e629c83669aeb0a3c1d182710b1e0bf26b9c41d0846074a09dc13b03e135c60ad8d67089e0f621a0c0f3068110060c384009adf09341354d6d856a0bc21a2c345068e129a6b5c555025135a605c80f101b1359e0998156993b0fdc64e83f09acb0f840c483d89ac7113413283e09ac312b41e545d386ba13242e983ac824b00fc01e81248563042c15881a29abf0abc1c383828347042c0d1822a8563129415841a3886206840d183fc9abb13546234d3f855e0dfa69cc60709d11c262358c628e0f34fc387870d0872357438287070e2234e46af85210e11357e2668359186e355e6ab861e9abb1c1c3888d5389be333a69fc7071a7d35266a484709aa316a430c4cc38c4232562ee847085630e1415d82b08e0f325438382b51aa212946614d51856a330c31b863906420c8c085822b0342068c0114cc382160e1264acd510e12148c38784391a7230dc310861f0c32179c5fb8cc3061232546ae870a992b13e422d8d510e12148c387861917ee28843828cc3092e18e431b8d53094a325418486210b7e177421c847105ee32bc152837b01f208aa661c45b0c322fdc51087051aa613e46af870b078609fc672846709c20fdc25381871985357e381830d0c322fdc31085e70c3e35762688d5d18b5356e13f84e1069128862698a20825714dc0954d5389aa1c0c6ad848f0912354438485230e1e10e422d8d39186e188430f86190bce17445fb8c471aa61c1c1cd830d0e0a3574385827f0e1a329c1a44d5d89da34e41dd8601041e17f26a9c48f1aa5356e6a887090a461c3c21c845b1a7213546544d5189aa1c3422d8d5b0a2618ac2958d350e1e148c384851f0e22132422d8d5b0a2618b42e884c90a461c2469c8d5109c9356e1cc8705072e1c1c18d8d5298470f0c6114d598c5a355e2e884e49aab189c3198c469aa7042c6874d5186ba1c0a6a7cd3109c915d62ba86089a9b311c209821c9a9715dc2e885fd03f60c9c2744d498ba217c20fac1f50a75351e0c4815e9a8b077c29d4d438b8e350631185009a7f147c3884d3d88760be42384d3b831e087269ccd390e051bd60c786f49a7312bc3864d379a5e18ba69ac4390a01175e2eb85ee9a0f341c3164d33879a139c698c5d70c1117de5fb8c468acf159c2fb4d2f8bba11ca2e9c5d30a25055622781549a5b12d461b4d2b83ee050a66dc2ab08de336a694c16f1a4f11a40e84d25883a10a416e4d2385b20b2c21942f3851a07dc17981430abe1652690c5a705f930861358267089a308268fc4c307c10bce195824904bd0bbe17782f2960b00ec01b8b049a1b119428d4c8d88d6323266dc45319b50b4e21c8d0c85930b241698432817f02fc0348227021914f62f3853c9a3b02fc2534d1b830a05c268cc3d508090d061a080d89a2f0fbc2014d1580d201f223ec47d0906344e6238d1198120872687c2b50709303e6498cf70692035c6074d0d989e30da685c31b069934262d886089a0f17442734cb3873632ca682c53b0c0d340e0f185629a03026404b8b4c99ff029404d8a4499fb009c0158029152526ce4ad833b136533ee189830b119d20b64168855097a2392416c4af096220b267ccc3d187133de649834c99eb134462d8c530bf133ce2e8862c819f03d40674cf1987e1402677c355018e0c2c1974ced8aee07ea675c0c703f533a625a8bfa99cf11142804ce588ce138413f83f099c7050425d83cc99c3077c2fe4cdf899617f266ec19703a5336e0cb843299b30c341bb4cd789c2129a66ac2ff19a70aac657c467195d334620a8374999f11ac28d4ccd80ce008a665c46d0a3533262558c36998f12dc61b4cc586ae0cb20aac15507b515fe6298c2e8427059c617857f042513661dd84d90bf9330e0f68170998312dc61c4c698a761862093cc69024d32fe0f1821e997b01541834cbb82aa32e622783e0996f063c0f08222996b063c1114cb3899212ac2034cb180d601ea27ec30d09f91876157861c995f09fc1764407880e0dd42058411195132ae25e85fc89fb12d427e840706ea18ac655458f8b1e169a656cbf706ea32ae2088512995332942894ca786a61392652cc3f186d328e23483f0994330dc64fcc71043d32760c38170993717041ba4c99896a2ae2648c4e518ff16a43034c6f833e075a61ec52b0c1130ee0e981d5033a05ca609c5710a691836220860c97f7111c61b44fd8b8214ac27e4b0d85fe0aac17645eb854e17aa2f0c3cb065a16dc2f04ab9888a30da314c2b507120dfa30ec38706fd185e257835d09c9185618d837e8c1b09741e5460b86b21392177c42905dd18161ab84e48b3f13bc2cf456389d6158a27ec4eb09f90ff627b83fc8c07090c6094601877632422ffc4f1161902c601b80b08bf30eec63f45f589da2ae22f9c029187917ae2778c6e869f06741a745e3848230ea28bc4ed0a2d0886278822087970ee41e543e587760f920a2c0290289051e01481468287)) (q (ReplayFast.packedGroup 6 0x138e0f084af0b8617242e385b30aee189c19781fb0446138c20b85ac9cef17443024e758c3e300a739c4af1bd6388c47a4e7182a206f2737c50b145539b6019802f17910f6e6f683da9cd7137c28d4e6981f2300264ec27f09c2119c64e4e678b7e03e403e4e658126073a731c30d090d39860858dd49cbf0bdc2ea4e5d8bfa1704668448789da121a72dc39b09f939662318c469caf116c21c8dca8bef17dc30c4e558126048a729c5851ca5121e23e84870bfa189c729c62d1a9911f620b847c9be3042c6f84e5189be318a727c2ab05b9362e2e08c071b1539362678d449c971334724cd050c09391e17b82ee9c8b137c6654df98c0a20c26f6c03300620f821edcded07b52ad61858df8943b28745b381151569390e45e8e0d0ec5337e1dd8cde9c8315ec3124e3f885a129a2b1c1e3096a158a6fbcdf7044538261c38e08864307a41904e3d896a13ac1858dfe8907105c241821c8ac70c2c2b14e3b85ee0eda71cc113140938de063868e9bdf0bfc6f7456389b6158a71ac4e5064a3582709cc150b7e0c3407e8e129c67043c1974e31863630341d88d5a9c5f010402183f69c5b10c40de4e2b88b211ca681c4cf1a0538a626781df05310f9e22c84cb07cd389e2ef8e109c4b0bec04e8475058b10441624333804e00ac1994e238996139a6ffc3bb1bfd388615a83829c3f0ad42ea45d7897210ec2eb860c9c3b12e42ef860c9c37022c0564e1989960f922dbc5b70b59385e4cd82989c2b34146f54dd98636129a010c02104ca3762302c4af0c09384e1bd8419044137ae2578dea998b0c2c6624dfd895e37f2636c46f18d9384612e8d609c1f01a408643319a3e095c1984e0d81fa01f2705c46f05d90cc62578203018a0cc2302c4cd0c09159e2b384749a13017402d8404866334241984e099abe0ae460b4dbd9b7a01f2703c10f163d38162c28e0386f610542fe4e01963e36545574dff89ae17f26fec3bb099637726fdc46509ba0fca6fcc357065d352e27885c30b9217f4313841704490a662578d4a84cf0a641334df3855637ca1edcd1f1bf20f6a128c2511bf1055665d81551bf30a6c1334df78906106a670c4cf19c137d61758120835b01d422481ac9bc3059c6f04df385fe0bc26f8c22b085610c428d8497070901f6186807c9a6710dc699407d854e0dea035c06b00f9175e2eb84729bdf0aac2ea4ded82a6008a6f1cdd91bc6099a127c24f04cd37ae266835709d12c6e5a88aa7021e2c6a6f4c04304fa008a6f3c42907093796055807a979f16a42f642df80e601a416f4bc9979e2abc1958bc89b530c341bd4d65807e00f40914d099a1213921eccd6508060f62619c1851b5230ca6f1cdd900be0a6c0ab83da9bc3132c22c83e718fe139a6efc43d03593776277830d0bf5376e04981209bb30f846b281569baf132426988c48bab11bc2ea4dd5833e08aa64dca2106260e6c64d862a80ff01a403f4c55811a0bba1c0c43f09660f321bfc2af07050c8625281eb18aa0e1215dc38107060c8c15d802285730c8415c837e9ba7341c6bd456982ce15a46174d3788b610dc69b8d7a9ba312ec6e04dcf863618726e6c4ed08c60644122841b0b0e1714112848506f534c622184bb1b8234c46714dcb994a311a663ccc718e217fa69dc1e11a75370610b84cf09cd0bce0c082f29af310e46e0459980761662129c04304a5167e153859e9aab13546aa4d779af235da23ec40f08f9370e0f18dc29b93116c6ae4077813e01da042c09b010936a60c38da89a57060469540d981e6036268cc1891a31369e0c38da69b8f0ad41bf4d61886e3582680c09b1a0133fe0538cfe8c03134430040b181ba02c22fcc4d10bf1178e27885e28e031c1c38042eb80ce0baa6b7c2911add371614c86369a1b13746864cbb898632ea616c133185930960188c2483af11bc04981d69aab090c6aa85149b87063c121821c9b5f07ac6d74dc1994a35726dfc6270c4a30e21bcc0fd06f11e366df843d0f1936fe11d843911a9314e1238c2f18a635ea6dec58b044536ee60885189b73179c1f3434385420dc206cc34301b136de14780a70a510206055808087eb13841fa400b8016021a6dac42105e136ce215843105e915be2b785569b6301cc03884329b5f07a40114d1b8266346a626cc4d08e9075666381df18d1073e0ea842b039d01ee034807a9a3b0644301427184ce367c12782ec8183030468e4249849209c26d6c02b0516319a095c03b025536ae15e82fc85a302ac1684da987da100a6d3c3ef02e5369614d826a9b470a541404da185ae01f26cfc24d0522099a138c28704e1359e05e80d881eb019c054807c802f062460f4015817603d2008c011002e0182007c00f002a0182036c28705f9015602a805906e101ae035806d086506160c28d6685d702a403d42e985d20bac2194077835601da68bc05b00ba345a68cc29b1a3103d607a80ca8b331664633800504e135ae0518d6a9b3b2524074897c929f03b4072894e9a4314dc69040f181e202e40654d9b87860f041fd49bb849235d2168c2d100f909b616b826c936b26d41d489ba9b3326d414789ba9b2f1cec46580fd10dd35d619c8d749b2b02ec0664d93982a15ca6c8c0df01a5363e04682f09b1b0f0c1e381729b17088c6c4c41906f51786220825d0bc125de4bb832b12f9361e07e8639872a) (ReplayFast.packedGroup 6 0x133c257824303c6121c185830d08fa08ec11c8d7b0c56301c65f8dc301f21dc4600877299db12bc6818243099e078c67685231a3a08dc73187a10e83063c3a04d1d8a4633b42578243099e078c73184af1a0611f4420494380ea250a681c4cf19d5211625781e3108933b62578243099e078c291848708fa0c2c6758ced106e116c11b8d55031e1e6a676c2431af618ac6038e69197d33ae0f18cd784863532668c47308e236dc2724c9f877614f629e8c2e9787118c68e4ab590ba01f41dfc0f91bb507961df81e50a75265e272847106a638ea132c44d055a0994011427d863613dc270879f04fa0d22132c26505b50f6e26183da92f7174425783b91d0d08966a58e0504491ff625787fc92470644298479f87861e7a47ac62b109314ac6014845842e33aa3dcc44d184514c6298821c8eab12bc12e8d4e8ea310e427584af186e2054310861f0bbe174471a41f98aee07e2309c0d506e115ee2578ab481f703ec47a851f0ea21ee4491822d1092085c25781df0eaa031c0fd857b0c26388a3dccd0d11e91d4647a8d0d01f613ac11684af1872188430f85e70ba21d443dc8e451bf11d462bb84af042e077c71481fb0776031c3a847b9908a3a7c3dc49118932333a47dc4150b7e36a247cc1d905a523d607d88e984621492449c5c1061a0dec20a8ddc90ef081c7114815877231a460147fd842e077c675477584f209523abcced0c3d138e27c819f18d9117e27582171c5103ee07d851f0eea20543ba87fd01f6117c3ab823909c51ff607d851f0eea24443ba87fd102b23ec1b680fb08be078c27883570616133c25782391096085c4cb8e148ffb03ec3ba845f0a161ff2400c2171bc11ff60f184cf09e208ec11c87a71096063c10b8e170b0a36242ed432186f610642ed427d83d20c8413e8c168f3f0c6c66b477588be090c26484af0eea085c6e9447d842e090c0f184c909e2394c23e8e288eeb117c12180fb0f3e35ec3158c071b8608ec3ba479f847203ea3bfc07f18011d0622d8d548d9f063c6aa4699861a0c2c4744573818e14ec2b9445f81f6147c44a8699111e117c36782470f9603ec257869b0be211bc0498e85047617543bf82f7087a11c234dc4cf0bca17441f3820909cd1a6644a86cf048e1f2c34c846510ee35dc3a04699912a1b3c12387cb0d321a6c15a8093183209ec0e78ddb02de305a3a0c30b1d3a18b42dc85d117851b3e44a80fb095e35ec31685d11b8208e440a446581261b3a045c057011630ea07dc0fb11261d0427881e3048211944008e4511f225ec686874088cb03ec449874108ca34343fe8e4506da078c26784f1095e1e7c30f88f506160d5c2fe838f136d1ff625787fc986b187c30c85fd0b7e33425e1c4cf06ae0cf66f5820b067924ae61a85d48e83119425784cf048624ac4888c39061a078c278861f0c3217f42df84151cf636a2232c52508ca13c40f1874111f234344bdc9230776392a3a0cd0d095e13c40f184cf06da1e7c30f86190b6630543a088f506160d5c2fe841712f638cc2ed48f58c3e174431085e711ea0f9c1048e728f3f12bc61c47418e820eec3a8446588ca090c120892b1c8a2002232c4af0f3e391473584650ffb09043fe8925887230dc188c6210c3e179c2e88310910711c417b8e1e8f3f12bc1218241100610e461b86210c3e179c2e8879f062224923cfc469061f09fc18746d1840a139a367c46f04fe36cc0e943119c4608241f3430f89c20c6c1a8834907e2059606a834281f7224c3cf84af1786149464f888309e2078c3a080fb1c9623e207dc1e3099e12bc61c85631a06188430f86190da21b3c47a8311061e179c2ee85d1182a10e422c83e708e611c473984e5043e058c0b2821901f6149c6db47419c961d0264fc31b1c8a39ac214838501f2327c49188011d47178c63a8c2e993f078c64f8c389a9b353461c4d8981f230aa449cd8910ee224c726c4af1b7339e461c4d89899e224c2578bc3111e14947228e6b18721f2c22b862102ce36e25e1cd0d0a49268e7268d38921f116c6bc488386da0eec4d0835711e91e7e64784af071e268c751879f061a133c2fe85850b86187c44182251872224a112c0fd0449220e61c8754844b3624112479f9d460e3c48788831d4a1e7c11b883b042e2f0a751cea30a49180e07c86029d4f103c2fe4e35895e38d2752c18f19d231c410e4d4f9a9e3582751c4af03c6224c21c8c370c3e17447518deb1aa621da751c4af03c610e461b86210bce081c1f38d0d111d15ce2b981fa9d43061c0ba4e9f82ce0f9a74ec4c90bd130462fa8c111441362e22d8a2089c703f418684ef109607842968d8b09c6132c2f7837b124a102c1528411186a32ba271c0fd061a13bc06384e29d3736c40864e9989de144c72ec62d1cba18aa6fbc18f087a37da725c4af0616392a74bc38b18193a562e884af09c9364e0f0818f0282088c6c981fc9d27142c4db45bd899a16f2748c1e10992344e12284630322344a2dec4af06160d5c29d85bc9d1f07642394e8d83b234da745c5fd0b860dd2744c3b9099213b4257862f0c5a177c2e88e879c6a17f2742c43103a53a0e2a881288a5b0c3406384af03c203f4271837b0832105429682229d03187c197c5b3065d353630c8bf7182a353273fcca71ab539f622f83e89cf703f43ab4e799cee187a2d6c1910445))) (q (q (ReplayFast.packedGroup 6 0x36006852101f603fc26785cc83cb04e40bb40ff83ca0c2c07f830d001a147c4788383061203ec6e38393055e13d426781e3070a03e413288ff07821134686890318fe1fc430b846d0c1210cc603818b044509960f2830b01fe0e0c07d835d06da003426783c9086e343448183fb073e2fcc1d38b8483cb12bc26781e303ca0e0c07d82650812374c61b4265895e13c42fe826483cb00341c483bb05be0e0c07d835d0a3e343442781e50eb90b7e1c483bb001a03fc25784cf070603ec1b6835d136e147c1c78393055e0b7c261844d1372185c30485b1065a095c4d082411a1a0f64403829509f50e2625784cf03c613c42fd86090706185c07d43838a420032198c0a31c490b7e0068d0d125905561c98dc6801b00340aa42658c3e30e2006c00d01f60d7407f836d136e0896285852482ab05540f184f11c95055600680fb06ba03fc23e874903ca20e411c8524801b03fc257847d03c60034240830b0a46242c61c861f0c32117c60a8839190a1fcc11b879d031e0efc111400d895e003461c861f0ba2181427881e3095e133c23e800d1872187c2fe84170c32305407f85db190a03e46ed87f2801b099400680ff08fa08941ab82df02aa0eec1c48939117e0ecc1d889af056a119c6b682ed01ea367c4a082c1135105561dd83b9001a11f415c89b70a460ed43b288bf126624e40f2885702aa119c6b687af05d6250a16fc4f103c611f407f8e4b0449099600682af070e099425784cf03c613c461c861f0c3217f460a84170bb603e41c14265801a0e1c23e84cf09060d5c29683b9136e148c1da86f10de61d94499861d1abe0794226848f094a0c8c42b82df04ca054c198452d890612bc26781e309e23922241c0ff08fa0896291890a801b0894257847d01fe00346dc88f2801b12bc6dc800c844b11f407f83bd095e133c0f184f1044a148c48e8765117e03f42968e0d054e215c2e285c30b9217f43138237081e37dc3d7422588fa133c0f18523123a1d9411282411bf10ef6186830b11e503fe6a980fe864f112c6f6430f8a4203ea161cc710bb503fe16180ff0a49084e233830e81ff03fc7188213077a10ec23e84830586079407f84af099e078c60080f90c96193442b84e5046e18243d78c071969084e1a983bd087603fc1618483063612bc23e84cf03c630046ad80f90c96193419387af0f2208dc40788570482085c109432783c613c40c78075044616142c484d90a9e0c9c08c464d895e078c61c83111941192e0f189391872328430c8241182a20242ed8791031e1ea2323c52719a111966ab8c38877b03fc6e782c3090612bc23e84cf03c622fc35a86b318721d4430f88b70aee17444228821046e0ef43c488b90d363a92161c0ff0906133c23e852301f60d740f28e970586090411c88210f8210ec17c839f08ca2142161c0ff0906078c267847d0a4603ec1ae81e51d2e08e4410843b05f2185c30785d10bba0b0c209847089f7024c60c448381fe11f426784fb090603ec3b285cd887215d66e98d2c890711f407f84fb063612bc26781e31b9e193432487330eca2ae430f87510ba21d64241869b0ebe0ef438e8cf906a6356a1dec4c30779120e23e81e30e6612bc55c8619182a187c2788ea50dfe08dc38e8217090638a227dc4cf1d2e148c07d873308760be41cf875f0c2e183c2ee847108ae0c3a1decca704f90e7e22c8d48871b31c464242c38b0a087207fcd53071a149407f847d071a24742578c390c3e18842ee85a3099e078c21c84f1073e22cc1c885d1095e13944cb82c31d4d0e7e23e80ff071a24742578c390c3230546428def0ff50e3623e80ff0e9e148c07d835d03ca08e442141e5895e133c10b88450aea13a2080c45908e103fe19a838d001b078c26784af11f611f418686470c9613c427d8439186e187c30c8c350bfa16fc0f28415077a36a408080ff001a173429283a1073d224e12087c0871b377407d8893071a149423e84cf03c608ec11c8d891336085c6de48939bba149407d84cf08fa078c4498c2301fa3852611c45109e61c4463f875f09c2308a449c4af1c0a03f44498d589c2b0c346e085c306f610546c44e059b120eec232875e9bbb0c34257847d099e078c2788ddd0a461d9445f80fd1c1a380e2e185c90bfa189c20b85da9b7b1c74410877b01fa36f26eecddd048211f42918df99bde203a6eec47d099e078c11285230ec936f60c78dbc91f703f418684f11872187c30c88fb0bf9374e61e861698ff133c74f8c7f0c2d37062e886169b1312bc6ee8d589a93352430b4cf9899e085c67c84e8858712bc1a98325076e0bdc1618411132d308e13f84671846327409c83f6990b078c6424d598c12185a243c4e1090d355604680ac9a9f116c2384d4d87421492636c4f718d9352e121890e88830ee422084f108c6064420d4d1d8ba232fa112c0fd044912b625684e49a0703e46874ced899e35646bd422589e212bc186822499bb12b422083cc997f12c46e04791812611bc66e477384de17e23b7c84101fa1c6a23ec76f08fa1dcc65f845b1aaa063c11b8790997f133c65f47738ede11f42678773105632fe2558cea8ee712c43b9476f88fa08ec11c8cbf09621dba65fc239047611f43b9876f8e821dba3b9c4cf0486078c72985d11b811dc607e8e02890f09fc1a8447d8a1a11f4676852488fb) (ReplayFast.packedGroup 6 0xdcc26084a908fa1832376c6f30dda084a306c88b1d3a178c31783570bbe21fc3068dcf10c11bb647a8e9c8d5b11f443845e389923a7467984ac8baf063c2ed458f84861f421a8cc610e19084e2f1821308b60d4426a86f30982238c47a8c4686a3178c10982430f9d084e3ef82130bae178c254890f048608b444442138bc6116c37985d7091e1ab41578c030c322fdc1c2861d06a2084c2698c470216090c448421386a2178c22d86f30bae123c3568c030c4217742f385df0c3a0af421f84a911ee084c49082d3079611c42fc80a70492163c036435190d6178c1cc86f30bae123c35682af1806186460a8385091a122c085835110fa11fc3f78cdb1b861e621a8c48f0d5a0abc1c2810b0bc6116c37985d71806188430e843f0952084c1a886f51af11ab635685e30a1a13046a646ad8de6175c60186210bbe1bb419a85e307121ab237ac2430b411bb62eb86f30dda1bd464c46ed8bae178c27686f30952123c45684d306160ad41c2810b102a078c42f46ad895222d435586ad121e090c158887a8baf21ac3ef85e30982246444d89270982123c30e88bb0de6175c70e862e8baf187445d845b0dd61bb42eb890709a6311c15888a3048a22dc40545d7856a116c21b8e310712175c49a85d90b56134462d85a90be2325c2fc8471038209bc17b8e0b1015226e37984c1086e1f7c48c85e3091e0e841cc89071a1e084c085893511460d44317824318b50d4622d848f0912179c2ee85f908e209bc17b8351112f046c177486b8bc61434260852509821f7c43589190bc6116c37988f518ca178a435c86b0bc521ee43e8dcf10bd21ae22d86f30982123c632862f0c56177c295861d180621aa3efc5e30fbe13041b7486d89a6396a3efc5e30de6130425487df0f9e21ec25484c10de6178c3ef8897048e21b46f7822d0fa121b611687d110da217a44bc5e30f9a21ee25484c10de6178c3ef822d11451f7e27683b90fbe352c471830d08b6135412181e30bfa14ec31685d90a320e6c4838cd510d70e2445d47df9a9613b41dc88e3126a0c3426a81e30a76327c2ec880b071237bc45d47cf845a21ba37ace1d0c41178e26084890bc6333c49d45e38912333c2f186f31236239460186190b7e08b44528e430bc6246c472822d114a0c343798c030c3e13ac254848f03c6205426c84db126e242466a889e8bc71e7c26084a9091e149461c8619182a343c45b80f9021620342f188a48de71bcc261822d112e078c3e784a90f3e24c426a8cd68de71f3c37984c30f3e236c37a889b0fbd1f36254890e8f3f122466746f58de6130c24486f51996236a37ac47d045a21aa379c7cf0986124437986f509921e7c07d84fd087234b430c8bf70c521f3443d8e61042622723cfc79f0f9b130c3e688b30c322fdc63086f4917f12a42478e7e91671f3c2548c388f3f08b437986f50f9e130c247843908b622cc30c8bf7116e21ec510889d19aa376c3cf88b981f201f245bce1f0766371a43dc00d10f522ce3e784a9186d228614a818908091bd63798d0d0de9227e6728d5b02cb0594243489d801a21e203ec07d1862326237ac4c30de911fe2318191048a11fc22143d9807600e41ec489b8952226661c888f8c32221e5fb8c60910b10e44038c5d03820b4a422cc3d19311bce42286f30f9d21ee116888490db326430c8e671bb5217621c8c5c8f9b003411687cc90b7132c64886008deb08b437a4845801a08b42d0481789961192403c43907ce354461b47eb9b8218b23e7c4c3098224bc46c822d0f9d17d61cd8dbb0be91f3e00688988f3f003442d47818992341c74e46f5801a226a379c439095230dc6a884cb08b20f9413783e7098610e41dd84eb095212442478489186e188430f86190bbe1744273860509ca0d4c0068167040e25ec29d830d069223ac3f58e6110f11ad600687248d673a7417c83aa8c2311ac17645c3856a13ea2d0c5c30c2216822cfc44900ea167a350c26f1c8d18a61cc84d30bd11846045887b10da0d542e1851f114222741cc84d31d2a18b474e45c38b86227a2e6c0930baa306418182808b8721b4045887b1c9a2272203c4d3080d022e6a988a10b9a221c15a86111d2e0c6c314808b0f9e223c42e85c318c21a7e31785dd1a79022e23785d509f60a4c04583068c231a7c35085cd110e30046c182b5181a21b444f834f0726354c45086110f9e1754326c5b1059e192e0ce8c6c8c233184315852b19d233043c08237102d173643685cd069e21b429185cd911e354c45084d50b9a13f61cb84fc8b9b173444f45fb83be12f42fd45cd8b9a22721a7c34f113d17362e68e9d072e16822e6c62d1d2a0d742d0c523111d0d3e21c889f0b9a1f3c1a784ab11390d3e4368c370c3216fc34f86a10c22221c0498c01056a16c42378e1f1832048c0ce834f05260c1406a85a103ad18466f78ab48b9b227c44e8d53114231842558ca48b87116c22e88a11c8a1f3a00cc019003a04322d8c093056a305c13c8c188b1318146798a20875b0e541ab86090c2217042d8852f19b215ec08783ac83f3302c0a081f90c3d14b60cf8c6a890711641f242c5858a11c222fc20719bd110e25a8c3880431134010440989ee1e7a1ecc4d11cf90e2625c860c8707110c671432d983e018401e82ee83ab12dc0ea42df99162e1a132cc8518ea3a7a07fc1910de9)) (q (ReplayFast.packedGroup 6 0xb1425a88d2838f090464281671906071a0d0c1ed034208aa0d1c22d108e08c449383150f4a302c31085650ea607540d18c430ffe06340ec8ddf163204445a341d583aa042c48641d5869e24a418a87a509f2147c4938447044e08b442383190e12122424b84ef094e307426384df124223dc1dd831303a90d3e118836e8633211c0d183150f4a0f1c1e0815d123e05044c341a3834608b442341a3834612641a787091251068e36f86dd0632068c486433386260e6c203431986320ccc494834f848e310c3ff43338626354c47b431983be08c449383150f4a302c30f84b709d61364490831909aa3434494431989d60c543d28c0b0c3e12dc0ef84d9124218642df844703aa1054686837b125203e41238dd50ffd0c5618a8235124d0c5618a8929045a211c25b8c390c322fdc63083178f221ffa18ac22d108e077c25b84eb0dbe1b74158890d1872187c38484df09ba23dc6c28920861301a401142fb89ee3762162c4d70776078c16283090626243415a838501f2084e1098c36858b078c275853b0a050afe098892906aa242212fc11f00de048a12dc0b5006200bc101424b8602363a10cc153184a0fdc45083f2842731c41114195871e2fc2045cd0d0115064e006877c8193379c28d40b798e2300a05ac79f066602d405b88cf0de613044738c030c42177c21f84a90796186460a861f0ba2177439f84eb0d9a1b2410983b9099e139c1c480c9045a21ca064c5d1099e139c10c80fd03c6088c2fe8413032a064c18b824b0c8d02de37980b509820ccc4738c030c42177c1c0843f09520f2c30c8c150c3e174406488ab09d6084c1dc81f3091e0dcc26784e709ca0e24146822d10e6078c2fe824b0c3a097c46b85950b2604bc2af83190be602dc2ed424988ba3a3a097c4cd0c15032605a84c10666239c379843f180618842d185dd01920bec23b809f058903263798213016a130419988e7180618842ef861f0ba212a421f85dd025e1164470834f118e1334273838906b611741e5825b19ba168c36686c90a6a15c40648477058a06ac0ed40c98de602d4260833311ce10fc2548213180618842ef83cb04b61b3430f85d1025e1164470834f118e133427383890d920d6c299854705821bcc10980b509820ccc4738c030c3e174425484cd06b6188c2a784eb03e6123c116887303c6205467d83151a1e032439f80f9023104be05a83330de6084c26088e7087e177425485df0796096c66e85e709d61b3436483b903e611cc23880a702fe0afc20d812f0ab615742cb853306b6231c124834f1c3223821adc4cd06b613921a7c213099e22fa0d4c0a71a41050e20e82ec825f05fc0d4812f02850cce2bf86f306661bcc2bf8e7509521bcc2bf85ab0426179426184ad08aa13ac05a84c1099e25ec273800d040e0f9c116834f19aa218a256c6f30afe10fc10981311a5a187c2e884cf095914462ba80fa8987084c05a8511045a130a2bfc0b5042613042bf4511816a084c26085110aff003411688a68a231bcc10983330c09130e0068880891700344534441987a33221ecc45d11f10966233827f090e046c17a416588fa168205ac21308fa096410986f3095202d4601861917ee187c2e884c2816b110415a822d04b202d410986f3098212a4247843708b6122c43f81650b420f64123869b0fa617c4495448b89920d5c1cc875501f61874430416599ca356c718816487b3084c26484a9091e12241ec4441842611f4260848b088208b444544418882122c116821304b202d41cb80fb07360c3437984c10952123c24487d310fe37bc43085110b4238442f085d906a616a43b983488a2312a42478d5b06a61782245c25904261bcc254848b0ba2300c30c8bf7098713246bd86d10ea1122e73a86f288ab384463d8c98888308b410986f3098212a422081d9046e22643c24441848e34da192c57f18c1096605a821304b20e5c192847d045a219a192c0b504b20e641d08511064a08b4260848f091a1a543e2869310ca05546878e1f0c9a371a12cc259064b110419242598426096423e822d0f89110637988f518c1096610984c104b2084c220822d0a4d110622084c309821234245822d1bde11bc6ed87910126048c22a80bd1d35110622087cc8a4f11f4434451188fa084a220c0b50a221bcc21f8c030c42177444143d999ea316c137862d06921744653438983020e0205ac2131d3a1bcc47a80b48667212430440b5816a0c9610984c104b10aa623e888a816b084c37982a9064a02d410986f30986130424784890c3a3a742f1862f06a60d5c2ef88f11ac233541a6832b07f603c45684325895213043798213016a0af415483a1061a132415385d90b5e17b430383330c0a13941af83611d3a10dc22d847108e618bc1e6817f014e179c17e85a70a6e0f643748cd50da90aa609885e2854f16fc6564259845a1ab205ac50d098202d4292413186ba03ea05ac2130de6130425483a108823a7421b845b0bc61e04317862b01de177c2ee85c11ac20f3423884730056060437682a71d120e2412c832502621ac4458837506ee36dc15480b50a4d0a9e22d84370bba11c423980a70bbe3584146802b11521b1c4668539054e326a220c6ed045a084c37984c11d3a10dc22d862f0bbe17746b0847105ee18344548871057e110470f87e48c1b084c37986ed045a) (q (ReplayFast.packedGroup 6 0xb401886af0cc2065c22981bc8437097437585970d1a08d435786c504361a9427c819f00a2014c69886e30f72100210dc21b0afd101e228802d00660abc1c582e084bb08d412e83270dc20c9c35f82310ae90dc6206841284bb09741878231080e0dc423e863c880f08c411c825d061e05042034371846208e412e830f06e2101e23e867a86e308c412e832700a2014c1b88693018e1014017803115310dc623e830e84bb00bc01886c30d5612e411c868b028208c432186a3018e101c36b838b152d08d61b8859d046a08ec12e865f04721a2c163864284bb08ec2ce825d001a08c4329425d84721674006825d0b4e08c433d45a7806200cc10b85a6846b0dc42ce83270dc215d411682350d0e197410b8641005e00b403a80c713ad169e0a08b8e8b3b0c3c361847d0d2608b433f830f08fa1a4c19386bf045e34c432c43718d8a1bac257830f09920af4276802f005a00cc2bf822d0d1a151c1b8859d142a275c49f83290656268a1b8c04f00a60dc41c98e6c8b3b1b14375857f045a151c346802f0066169c2ce802f00662f2416083b51799169e36286eb0afe08b42a3868d0b4e0b040178c8107662aaa2d3c02f006616766408aa88b2f165c187444188822ac212cc2591801165e23e822d0d49165618785f90c02075e137816103ad110625581f7088107e60ef821703f1164e15582e08acf35f41bb4503951638e458b440781fa364a187c407061e140a26fc0eb1559120637786cb009e014c291850b06e204c4240802f1595075e0498db303ad11b626f8d0a861f101c236830f0d4613c40f1851f1c8a1bac36984b508860c2c30f8dff1a1a1b92187c40708da0c3c203846d0ace187c221851f0aff0034352456788da17442b34575801a15be34e83270d49159e26786168ab7132c30b446d8d86147c3628d350c3e186460a86930d8a1744016803108da19640cb8237037a19fc2278dd10d7d11b60f184ab031e087434d8d0d0d81101e2368406887f10fc223865c88db11b40cf804f009a01440298d0d1911151e34682170dd5101e37786cb045a1a3c10b81df095e08c411786f10902198c22384068a071b2c377800d0d5113ee22384fa880300c4019844d08060f721e9c8450c090f460988816864f12fc19341e580722c1457981e507a2113420043d1806a28fc58285031616159c2ad854713d607941e883d316022ba4160865703562bda2b3c03915e61004582455b960a00e4579855b03c9151e0f2803915e62c142a3855b889e10062008b0a8a8f00d41758a3e8a6b15bc094450385ca2c220f2cb0500722bcc0f283ef16150796582803915e6140c4b18035147e25840f282e88a0700d451f803915e62c144b1896103960ba20f7c10303de3752230c4610e6d13fe23e876085a318b42e886170e4109b6291872a84d300b41e383c50a6905ce05180a509fe15d44c8806705a2264a095c28718cd032e2818dc50a060f041e28da50a06151c1e083c50256032c1368944825705e41e183c7133e05f40b9898a819715fc2ad85670a06151c1348d990196156c04e80250a060f046b7812b1359032e2ad8503022a04444a980cb12d115fe2ad85030a8e09a44da45478a8e26f22b7c56f03b515d6051809d127915ce07680df12b9159e07680eb1331157e23e87228a8f151c281455b8a060f141e08da512fd0c2601f80bd0611151e1e083c51b49032e05d80ca8a77109417840cb8c6e01740654535807a3332140c3c3078a0a0205cc0b9005e00fc6288425085a019c1784309878e0f1401683088a370a741b84515836e0baa281cd9b135513fe04b80a3128d136626c8041084a10bc5fc84d98946136227dc18f0a61122e24588e684d30f041e2826889b3130c6ea44d792ee2522261c103020e3142260c8931039110622084e6895b06040c18982894f0be43d3447988f2068a240ce370c9111fe3b18855018e239223cc0fb11ad11de59a8b5103562812230c0fb0345106e20e8db4882703ec35d4271853609c2206c4c9072e12bc09882a71a71101e3ab8c3687970c4c65943898956205a1c0c31b1a7d0d3e2ea828109f50aee15c8c1705750cbe6608e4103f9005e01880168193042c6f88499094a032212cc31b056a0962139c1df1bfd08660ef8d848017012c29b859d0a86002c139414f829e08620e3c461038d0c562318314863313bc18684bd0ae50a4e21d845d03b2159c0d641d5818e0cba0d1c1d5124e068c11d87a483470a4c494845b03461b3c448429383aa0d3a140c29305010c5e0f084b70a6107560d188910632078c18b87a5088e063c2808619182a075410e4317862e068c448837b88720e34280436f89ee38fc1c2435b861a32aa1a7c51f124d07b60d18891069e08dc42384b703c21d4c07e8dbf03da171c0d188910446103420c819106b60dec3ff89290626391447b434f8f4a1d4c0d1889101fa111c0c7834f0bb50d6e0f685c7034622441bd84811b9a0c5a18cc319088e1e9418b81a3112224a423f88d2863324a40d18891048624a40d188910632104c28a834f8c4e189428043199252140430c8bf71ab90c5627f831508f6344218acc4708f213fa162c2431b9107b60f68927087235020f6c51f1252068c44882430a3e24a43188dc883ab068c4488d0d04821ffc3c887a5031e10f46a988f703462244490851f124e) (ReplayFast.packedGroup 6 0xc425982cd00fa004c33383d903f5004e0178237009a00c40a0803300a201f40098171009a00c425983c9005a014c05b86790cea10146fd8c03062219ca05bc02f046e0b3403e8c87009a00c425983d8806702dc10e4031859a00c435182cd00fa00c43338033005e1a7465d865303b21174026816189560b4a018c02f046e00c4026802f016a0c5c32e81610caa197c6428c7117f90c5e18b8031064e17bc1244327980e3212018c02f016a01f401880330ce20f7c03e802d0cf201440298d0d08050c5e026802f006200cc21a8d1f087d0b36116802e835b271408a8a36809b00bc116804d059a1abc03e86770d4a064464285870aca0c9c3308317035a191218bc04d064e0c5c3304327846e00ba18bc04d00fa076433b42cd805e02d40b082cc861f293c0e18b42859b013403e8677005e0b340ec82370cc10b360288053080a013403e867708ba00b4378802f0026014411686a502e206441208dfb0ad21b9a12ec43105b900be017802d00fa19e416686a903220134378825d0872090418b42cd805a00bc12e830f059a013401686f1087201f433c845d189e302a187c02d00fa19e40ec82cd845e198a017c2cd005e11ac12e8439064e01f433a830f0d450c9e12e84b709d601f46318e510192131c26e86d30dae1b9433a83130776077c29e402f84ba0144029832701923434201804d005e00c4290838f17a22e6c0fb8ace864f097401780310066014402982cd199e343424484c708060f7c1978217087212c42208d32862b10e4187c241198d0b36026807d0cee097468686eb0a8e1b9c2588de0853307dc597425d805a1a3c29086850d1601f43328d0d0d1231fc33f4233822a043c4f841c78322071a026c51f0099050603e8191031e193a027c0c706ba2b2a026c02d04721202016c2330476013432f804f03b20a64026868b009a197c119804d059a05041198031005a281c0178a8f0462097408a8b2e859b0c9c370404d84660b34118804c859b08ec1194299846608f41168299009b013c026824708fa194c746856e853308cc116823d009e118c32f86cf0d4508ce026804f05320764330822f0d4a08cc3754299809a013c3758299110e17b214cc299009e118c2394299809a10f4330822f04661a9212ec04f0c7a3a44321423583c2344a119c4c9009e013468981e1046e1a320fac37d0219013e027807d009a19dc22d823d0c9e08cc3678666809f01f4335807d0cca01f40268677009e08ec327404f80fa013433b83270ce2050403e804d0cee0c9c338843709760ee4276802f006200cc02880530cea10142648d33079a2a645cb85d9065207d2026c04d046a013c03e825d1a96199a027c4a9096a12cc0b086be809b08bc116807d009a19ac32c867f096e0c3a026c07d009e01340288053096a30e430f86190aee2fdc14c830f0cca0b343fe8674861f116c47c429980fa31843274235846a0976123890f095612d43614235846a08b403e86650cd219ac64c861f0ba232fc33a423580fa08d4334866b0cce07b464c4235846a1a4c25a8898846b10e410a421b896a243a10ac24503220c520fdc237045a194a0fccc3f1871065e2ee8d4e82c300c4019844d07c1046622d847280fb0c3c10d81190956065c03e816108fa1a4c11681f90cfd058618784ed04360464264807d1806188430f85df02c225ec08c821b061e12ac102890e82c3046403e821b061e300c30f85d1099212ac273407d861e086c08c84ab099213b4019825d0c3e17441b8807d0d7e1a1c10b81fb09d101f6187811908fa0dc412e861917ee187c2e8857d046a0c3c10d8119095600c4019838507be0f74244848f09221074211844d02c2085433d867d045603e403e8e610d05085612e861f0ba20c3c10d81190956132410a821709d1085610d825d0c3e0c3c08c84ab099213b401981fb8aee085c0ef829903f60cac4ca416189921b0433f83f3042e077c74e816109d208541a980d106760d3435b438586e2097430f85d1061e086c08c84ab099213941c28357197e19fa1c2c25d0c3e174410d811909560c3c26484e7042e097430f85d104360464255830f099213941a98371046a004c344867b0d0211a40cf8d271b4e074c613834b023637521b8c25d0c3e174410d830f023212ac26480310066014402980b5045a0cbc1ef840309ca0d4c12d84a508fa1a4c1ab8d5b0d2d0cbe35f800d0d39097610d8197088e332408c42358436065c2238119095630dc31085e70b29065e08c830f032e1964117847d0d25065e10d8119032e08b411786510c6a330430f85770ff9065e10d8119095600b401882350ca6065c0de8c3908a6113c31086911c4e1a7211ac30f08fa046610d830f0d8612d408c865f045e352c35141ed8c322fdc162411984361b0c25a830f006200cc26a8ceb0d4608b43458119092212940f686d702160e143218421055e0f8435582c70dc107b610d86c3096a0c3c26a8ceb0d4608b434581df088e30dc30c85bf0c3e13b418685fd1bb6105407c8da88233086c36184b5061e135467586a3045a1a2c0ef819f088e30dc311854f045603e432180c7065e04640a080750dc21aac1e0844d09c61b5c27e8def03d9086e10d825d046a08ec32f423584ba086c11a823b0caa0dc411c865086e308ec32c84070cb60c341878523042e0dc212ec21b046a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9209cc13902e108ce1198b0e8ad3028c2b4457d88a606640de45758afa15d20fbcb9903ee2b22281c60d0a0518d65bf8ac9022a28a2211ca1b022a2aca0d5c1ab16650976211825c85b7371416d420d95fa2ea41068bc48c172b3c08a8a30883f107c5a842338c1608cc08889d48c3b043c08a89f68bdf17bc51e441f9426045455342db883e10b416d461b883e10b417045e5885e074a061c4a30942030a2cbca11022a2a92032c0650bc916562cb8595176918364fc8a770222277a305c23314dd18064f9811514e117f6087811113c117ee4f4811514d115b629b856d03b607040e28a428be7082c5b240df96fe17cc59440a181be02822fac113140517ce0878ac88bdf04544e545ed9ace048a2f5c4211c59179604381c3038a2e9a0fbc1f71799178e2f18a86853329fc14c8b448bc72d5c0fb8b328bc300ec01c803514ad027e013802b004a276a04ec09d013d0a160188be7050a2f8a070c18302fe2a42050c0a114c2038454045d982f205d423245978b2a165a2ebc039006e2b5204ec0a30139027e04e80a7013e280a2dbc027005200944e845b197de0e9c5fa4031850e00c2108c21117822bec1068ba68423084457c820915e108461058211174516ae013802b157916a60c1817b1671030e06183848b1300dc2c445a7814602945df457d814615f22bac5750af9037e07280de8b3b05fc0c18b308aeb029c2ba459582fe060c2ca8b948b27164c5df45978b1e16560bc8d7108c9164e1458bba8b1f06045c64589807600e457745879562060454c44df81d2137a06ec0650109028607380e501ba2b6204ec0a1013a029450840a193fa02845a64097873e306204ac097148a02544fe414b8296026a06fc0eb01be29922bfc03d015201822becd0119fe296204bc09d012e2712183c593060d15e6211813c8aeb0264524456f80860a4403045698132027c4e045658382071451a44d9849a008a268c4d909a1151e20f842d05b913fe01c80351485126601d8039167512162428bb302fe2e4a242c18103062e2a232c465090a05ec5d24485976a11960be8183174110465ae817d1681101e27f872a869332fc74f87b286630c3419842d188b61a7c24242cd82f6060c57541eb8a3e1d8a0f3c30d072e104474c413583ce04d40f58701048e244439641f982ce096a0f5c1e7026a1ca40f584af0e4107ae09a81e703f21c9c390813503ce1ca40f587230a421cb4291872b0c7e07a44368725080e0f4c38f41f9826a079c0f587230e52133c0fc872b0a3e1cb4168862883f304d40f3849903f2333c39641f9826a079c0f581f90e4507ae09a81e70e520d2439584ab059a07a40f5849908ca129649285a088cb11a46518401011e151c090434983ce04d439483490a461c9a1a4c1e7026a391439684cf03d212941a442cd83ce04d4722872d0e52133c0f484a5059a119439585230e4e0d261a482d11d3911961a984cf095611921a4ce450e5a18fc1cb87250826343a166c1e9094a12641a48da71cc906ce06a80f6826b24441218763001a1cfa009c013059903be21d8c9481db06cc09a815681d303a407680ef1501151e037807103a50eae1aa862907320eaa26ec46f09b914f65398b13022a27d2296c2430e41149e5248b3d03862d32149c18d05f20a4a28cc519072e0e643ca45198f460e543ce41c783b2071a196cc55065913a608981111505138e12f810c808301040c3806089bb024c61d4303860a0c0c03044d989b20e5c1cc882e89b320ec1cd883089a3212c42183951071131612387008833091c3b34379812635ca1bbc377112a090440143778486091c3e5401181fa3042007c00f002204320fecc070b8203f41bc8377083207f2261cd1d0c3d130630f85d1025d08860c8824504410cde26685e50ba2337c1f2833709c9129e25387888977085c26784e889730634149405d80ba32f2254c0f90bad040621d82f9020111162228d430bd507e60fc86288923130412182470f61121626483970a251046208840f1d15105626a84810b8e0e5c276830d06ea104420a85190bf618aa240c3970c62145a220c6fb0e3234ec394443f804a00a40158027152e274416b8a92886b050425e8434886f10e46788628886b0c2c2db43d5805200ac0138a9507aa2aea0fec485044506be0fe8579035d004e00984d8883b004c26142bb80260aea209c0130b610cb6009832c84fb004c13e440d8026305a203c0131c1110060098de88563004c15843fd802636ba1f9c0131b050f660098c0e879b004c67b43b98026324a1cfc01318bd0ab600982ac870b004c628437d80260ff2011c01300450186009806086e305ec0c18ba286b705ec0c18a528677091c2c7433187421032197c43b066104ae01d812a865313bc1ad432781f6149a18ec45b0b110c5e26985f4859b13e429642c1895e3312125c2ab0495096e2558806843b0c743ba4203816a13120f2c03703c907ee265839e83bb18dc610419b89623382095c0a50255050625e8cee816f06e40d882e8813702d4101407d80fa289c1448a2280fb0a1c1478a2480f30b0403b405980b2015c2014053812611bc637405189921344489404d895612dc30d40339abe03d2018c28b17c1007e0138025139d006e00d801f021900be229819b00f206f2016c09b0111004e017801303ba096a009c02f009a) (ReplayFast.packedGroup 6 0x376a05ec3570b7a254406789b680670c8429183210a42036c0198321114e0acc6f7886110fe1e446ed87851caa02f415b82b5033a387a15bc6a711160064189839b073e397c2cf42b381b600cc45387d310e221fc12388a31af639dc316403386421484019408191c61f9413288de8067036c190803309160acc6f78093056e0e443c8808104860b0a15bc2b3056a06760ce85cd07660ae20cec5c304f6010c6ed840d033a34a2159c0930baa387c15982b71bb6086e00c83068067036c019821b06f2122c07e867708c60c5c33a40338642036c245837906fa03e4019437d978619da1bcc2430c3900ce090811f01e200cc274432f881a0df2161c1231ad2287a10dc91908fa247206dc3210a42036a0f6c1e30cd1036e06d832103da220443984b51872187c2e88605114907b60f688c70886186460a8c850fe61e446ed84a90f3907b60f68def0f22376c07c821b09b6078c6738619182a176c20b818f0aca1e4a10dc8ab0f12110c0c782c283db34d430c8c15190a1f9c2b1800d0c81045e05e810c81b70c840f680db022e219443a821b048e1f1c6f78ddb1172216208bc3e7066630e44338e791111036e190837306f2219426a84b5043630e412386210c32188c3e385a30bba2fdc2a78def0f22376c72a85e910b21df407c8d67073a01d408b80db0b960cbc74143799aca19ec0498e1f07fe0de41d985f88cf70f9c61c861f0ba2134c72b8641048e19e630287c483db07b469a43e7896a12ac43743e58bce075e22c83e703ae0f922f6c4d30fea17b43fb467788fa202a33ac47d120d193e0f0864e8ce718ac2958d348cd318642df861f09d60c4c3b841dd818e0d5c0ee464f818e16f2308cd4b190a1f9a190c32108c1117e5e78e2a86430c8428f86688643068c07d86690642032446088d511920c4c27584ab1872187c2e88d0d11a2117c12d43379d3e2f3c12442079c46081c19b43218cd2068c07d8869118223542558c390c4218642f385dd0b7e305430888c901fa193c19046118346133407d878d1a1a234422c83e508e209bc17b82b50c21117e22f8e228ce334342d04221848a0882335c50b145d004e15580128cd323a404c4667896e0cca092c10b024a0ac22fcc64b057517d62788e028bdb10e4255845b187232a4310861f0bce17442fc833909c9159627584b5061631a4221453d881a343a089c5f5022513a629e84e91402043c4ec437f87160dfa0e7c4a1092a073a089ca8113fe044c58842df8a160b7a110ce59181208821f9c5ed0241070e0e181150ac9073e25183f306dd05ae0b581ce855f0f445ca817f176901ae27b842108520abc0354295852a345c02045478196095c2a344b3896630e21aac66706ba0d5441a466790460d64414461b8196095c30d437182fe060c1b881851721093e14b824e85370a6c0204665807600d45234663833215fc02081490279191e25b86468cc312dc0f082128593082c57240ab81560b24040465f8df60d6437c4089838a0222164ccb1059119765178a2b074a281232dc46f03a5195632a8bd88cb3157c3a246578156345232acbd7074a2da2329c65306ba0d543f746538fc60d643ec44b3896a12cc25b88268ca3375c3818715046a1c82245c48b12751676395859d0ec1193e189869911810ea622d8c10857f0afc46383a786b20d5447243a387460ea41d283a717d10e8e5c18b8707462dfa1d4cbed07522fc2324c6490ec510be1198181030617d220ec42f09461074115461d901e090445341e985be01ec30e414b83d2052a2fdc5fb15c517be2f78a4c8c9b28345508115167d167623e87648acb15940e081c5138515962ce89c68387159454f81c31471192639f800d0e59111e2238647831e084a309c28705162f7a154c919055224722f2ca7d03822a0a2d8c4b1095e20aa2c7c42d07e62ffa01ec03d00860bba194c3bb03be0ca213cc2790045146e21c8c4f1a69030621c8c4d1a690076060801c89bf043c55540c18a160302059c0b31b2106ae50181ab1699104e2098c0088f3039426f41f580e607d2124c43d04910ffe21285e487a3060c2c7421d856608721bbc45d1a5d0c9e25783d084fb02d413e43078246359405e802285cf2d140738a7e841b00ec01a8a5a803b0074060c20d08d6149200ec0c1003a0b9a051c0a3014a2ef2173c23b1be9030600e80c101e2047a14ec0f102390836735852483bb140425a8e80834b1bec23e86f681830074281811f01aa146c1a184610b622e22037c1c500dd02660d1832708f101be04c808900ab31dc0ed401d9aa60ddc309852509e61424118823b181a0bac037811b0036043400e8055034a0a841a1805b07fe100c27080c0834b024c6728177171216c4106405580aa0a74183809305ce06940ee46138c26191663c82ee8a7710b429d4613853a184c091463d8fce0e643ec459d8386282a0a1c63d0bd6050a0c0c59d165e06045a2464395ae2d141058b468c830cec32082411149190619d880c8c7f255c4b8820b12e905660db8c1b00ae056208ccc491896046231ec5eb037a10ac1764637879e047a30ecb2d159a043c5c343778a0a1492106c3770419182e3058b888c1b10e421d87308c0304545044569822a283a04ac569012917d63008111021e275a211c42314ea187458a44238846187408889dc884717d454341718846)) (q (ReplayFast.packedGroup 6 0xd6406380ef872a0db40ca40bd923224d427781df077610d447140759a1a049466784c7009e13ac25b8cc10c3e18642d985d1028201d41ac84ba80eb232c46e831307763512029c0110f2234346678497045e014c05e8075010203e407e8d0f062a1fa205ec87f120e1fc41328902810312dc660861f0c32305403a81e10b5a058410f407590fa16840fc87c680a71e446868ccf045e131c027805300ea078404080bd09620944063c19d0ff102f648c880b06260e5407e82410acd01d664785a100ea1f4c0cd88a280eb12dc660861f00ea08644444081896e3304128861f0c32174460a8c85022d01d61ac838880a7333c1178495098e125c6868791009e11ac27a82b51a1e03e402984530866062c03a81e10446161431385b30c4a0504660808080eb16841dd807506b20e243e980ab98fe21c203ac8a310de13ac0ef843480a7333c24b804f07420552027c3210a3a014a008c37900220ddc0f783a1009e20e441a807509a220bc74e862b046207f44094075906a0494411800d1025013e0f780bd009e031c11880ef099212c4055807509ce116c74e862d0c5616cc2e084a910c903be3a0887c818f14643cc87950962116c74e862d0c5616cc2e084a90f1501d623e8874809f02f40f7807503de02f4092812f07420db41bf8451071604140848d9505720e8c32a8d6500460e141808de50c9607a420f850f082e013c0ec863c80eb04941d08317025e01d426483a106da031c3eb865301dd031e11a829310b101d6462887d115a10f425e80c703c2063c03a82f909720b1c0d787ef11fa04fc2e1844b097e367c1f0412f8f32064c3c540bd83de0e843ce8909046212c444081e1031e02f447980fd03aa088a05ec9090f3a07bc1d0836d057e231c02780ef115d013e1bf838b1b2a013a055c3a108fa35da008c12f03de0de405e837701560a9c15b823108b60a0400884af10210ade22d823107cd0a9e2698629077a18b2097c1ef06f202f41bb812f03de12c41ac86290c5a174425d428189a60d641cc8313054e181c272412f815608c4314862d0b6605044658d97075102ae1d0836d073202ac1aa812e81570e841b6839901560d64097c50b17e102ae09284f307320df4314846f0b86387c315863105020bdc0558c070a5e0eac1d7866b10de1e3c0888cb6817b0de40f783a1017a0ddc11882b709a22154421877b103a07f407e818f0c1218e42e48627044611ec09742b7846202f40f782b7099a12c418c825109620ffa18cc1ef017a08c415b835907422234278836d119e3a4c32742b79236229418c87ac84a30c4c0f080fd056d02f60f783a1017a0db41d38d4d07160dfc6ca83a31bca2e0c56581150cb902f60f783a10a9e0db41d380bd0ef62084077c075081d02f60928251074e103c0778863115613c40f080c70a1602f2077c07501dd103e207807f1cdd103e2858e2081df0e843c984a70f0e0504278864f0b6a103c0774251905a22f445288e50f5a11fc03a818f03c205041638449035e16bc498813f182a112c25f8c4507c2088c1288d028a9f049411f44e7831e078407e85830445136e33b87d289530e5c1ae830d19b238cc2e9441790fa08d43f743498692230a1dec8251b8220fa0eac2bf118e16141de81d487ff22344528873075a04ba1f3c819002220fa1cdc359096212ea1bec4d30c5218b42d9814110de08d43f1437984760dde6a681ee86670784323431781260c5c70f431983c2063c07e82230b1618e218bc05d07e50b0e07e8212856f17d431c427396b6381c5574217955e2d6c08a8a1883df0c842918052822f1edc65f87f680a70c842908051806608b401980511886045c0928ab7024a014a0cec919122a066e258880080a708bc02988370f7e21040ce877882df10f40ec83770c5d014e26a80530fe21fe440583130736362c0ef84b11cb9014e0b7805303b2066c0ce81dd842e241a0cec1d90736091c5dc419b848e2eba029c4630f361eac189839b1442091c4d3805282df24643d08217048e07645d74117824a247462188571276085c48584cd101e08bc3d781d9131a085c0ef831911cd014e0cd862c80a300cc0298c43022e116c028816f056e025c3da8835110a20ca0b7c4b719820ccc30f861917ee116c26a8c4718c205863f6869b0fdd01460198c43022e0494028883f0f6e314c41e405180a217b43f44051896e01441238e56822f00cc092811702c21f0442a81f910a1058666086210bce05843f989091d3e24120b0ccc10c3e12dc275831302c209cc40441618626330430f84b709d6077c6ff8937045e077208bc91b122e1fec22c816103b208bc3d14097895612dc41a4053887200cc0298117012e12ac61b861f0aee05bc3da87fd0fb105be21c84ab186e18645fb861f0aee318441c87fd118d025e48487ef106a223c66040539aca07bc04980531bb605bc083830704f6025a08bc439006608bc08b84ab033a0ccc61b861f0ba20774159ccbf0f8107762558439186e187c2e886210bba0ccc26684e70492085c3bd419d8956049421c8c370c3e15dc0ce87b70ffa1f6a0cec439095630dc30c8bf718c20674421411783ba0acc22e82b7022e23e43d642b7809a0cca159c80d0cce1ef20eec1250872246c3fb883f08b612dc12384d31b95067648e88cf19f6077208bc855096e24ea06dce55022e) (q (ReplayFast.packedGroup 6 0x15442aa8549022a022407081610b0d022604e8088822b04340b88079041602c455540898a6e00dc03cc9ed022a29aa011c29507de0162003c34b008616dc04e8335027a0f34011840109120e446928d6303a20fec2ec80070bae03a42948549151a02c45724007808616dc04e81290aa2154c2aa85490a7e001c2c981610a6e00dc5314007808616dc0038d6b021a0842003c039006e001c57389e315e201e457640778086004406a811b015a02240b6819b053630a45a98391057a35941d082ef030202b42db809d049a15bc011816b00ee05c40d585e308321dea03bc2fd1a42169401a80070a7e270403b8a40815300b45274089802205b41c8811b015a03541d0819b053602241e8858701c215a2044c11b015a035414d8043013a04a42a885410aaa16dc04481ad006a14dc06e85968113046c05680d505360af4021809d025215442a085b7015203740b8808914bd0376147812f01ba28b2054c0430252155c2cd82fd0151066e09e8307049a0bba0b6c16d0721064e6b2813d07b105b608d8d251be5056e17e859681c305fc07081830c0102a60218d6b006a297a017c00f1aca004407785250762047c0d0812101ae0f3c2748043022610bc09f802f0722107415682d5015100be0178390827f056c10489fa815313e4054819f039a10ca017c011023e068415e83cf09d2108c04e83a1066a09741158c27027e376c017413f825215542dd813f1b4e056e104815b13a60444536415b822a043c4f7413f821a17f45958b2314f20cac1b3402f884616dc04e80e9005e27ec054cc9d02ed00be01c8d20801f00bc11f81b7001d019e690802700562a12007c23f01de14941d8800f007e004406b80d5079e00bc7078066814b14dc1308039006a2952033c1210152019c07a81b50376368421f8ddb014903a60748b7d051a2dba074c28f05162dc2052c12101ea0af413480670152010c1d0801119aa087401180e904ea0ba424f86631302056c0528c7d027d056e4b3810f129904fe17e810d851e064a074c12d034e004419a8c27027a3a842ec80e902b604342d3813e82b7029c0528b5281d3010c074810d027e04a42ab815b050a16620adcb25021e2b1209fcb7d16ea2dbc59982f3150d043658e84df16ad03a60188d2105fa00ec2c6855902522dea017c00f0022035c11f80ef0a4a0ec4017811b003204340fa81f101d20bbc1c88547033a0bc2074c071083606f2047c1c30a69010e23c80e9033500be1e7801101aa035c01f8121022604fc01784e1008606c40dc8e1b011e349c694846902da056c20083f107f201820dccd1b18b106762138d25068a0f5c6b7405389c20fd41fb8d1900a5010e2f58cae805f0f3c119842309d2048400880d501ae00fc1d08043068e00bc6aa809104ea0f640cac14900c100be1c885eb08a600bc2be84d905b9050e03a8b84808702740a181b9180a069c0218d191c9e0e42021c043004e00944f04043833a010a09fc0e90329010e0c18043025214d42ab81c102562eaa021cc2909323482007c23f01de14941d880110696010c00781b50376048c12f811f027e124c24a82e8835f029c0528642833b0af41c8400f802203bc29283b1047e395408f825f021a02ec07b834b008604fc24a8493024602dc0078081143a06741058a67022a279a0cec20b15c1003e08f834b0086097c09f84e107420e4422982bd023e00640bb825f021a02ec050809d0bd610fc0de82dd08560a44125800f02f2084414782fd1a4216342eb85590251066e5ac819581ce03ac544412f939204bc525419385162f920c8c289051a2f6a0c5cd1b185a31020abc15702c22a8c0be8a9a82c302c44f2811515ad055e0c182cd02f602c454e4155851a2f8a0a0c02700562b0209fc019079a035c086412f822a28ea08bc18902ad03be6a98010815702ac2d040c18fca00343e94097834603ec3ee408196b22ab408a8a1680eb0a3c29c4055807200d452940539a4a0e42009c4510025013e02a808680432b2c5c1811514550046008851f0022014c0108837106a025c2678d0d187220cc310825b0bce059c0eb87b48043014c008804f01023434010877910a6213c19b87bf188608fa010cccf098e343402780c100ea03bc1ac802109560e2461c85a103da20f2010c4ab199e125c2448d0d07420ad46e3834f0726008426084b281df343466784c7109a20641dd81e30aca20a2060cd0d009e049462180c106b20e841c480ef107903063de884d0eee20fc69a845d03b206340b384450c42030440f856b05ee07240418c8c81031e446868ccf092e08bc03a87bf109e206c75180f91a1e1dba03ac07506b212ac21c83890f761684120819103c614c203ac7bd06f62062029c01100a6343466784c700ea020448381dd120612c46f08e230fe20f9430740819a1a333c03a84c7198218842f3812f0102045c09f843903ae23b42d0879701fa0cca09fc4b710fa1e64477843903be063c16140819a1a333c2448497198218842ef8495009e0e8423584f5056a343c6e380f90102387c1a7839300420b3c21c8433031619843be838310f104be6868ccf00ea131c0928c43022f330430f85d10aee18842f381170ffa0d2208bc90111de0ca4462407580ea08fa063c8a30f56202c0e38934817b0e242d0407580ea34346218125199e131c02783a1017a) (ReplayFast.packedGroup 6 0xe8427b83b7049e195c50f809f047e107c04a81d3042e010c0d385eb1a36060c09b81510292023c1018017068a0a0c2028b7280173654600400781ea048a001c00100220ec41d98523024a373c1d0831b09ee0dcc19a823f1aca163c003811f0246000c1a6834b1b2a03d42708d9f0086027404f80b719720fec157800b01c204a42a885550b9614dc1ce81e4800f00440008d650a46049411f83b10766373c1d080ef066a035c06a83cf1c3e300415a82590212046c17882ef0836001c2158d9f04ea04b400e80ad032a06f200ec5750086069c0db8d1519fa015c02c81750bb2002c0078129003a13fc5b28a8316ce2d841958142803b33f42ba804301d2005c14c8490802f13fc2b6400f8aa615542ae8537007200d402a8a511a5628d2003c03d04f20bba001c489091e0d32000c0110006001c00b8001000e003c077801d0a060bac11d8524803b001c090400f800e18dc00080070a06000c09082ff01e9001e07780290a4a08c40038029002200740778003004e00a429282310476142428280110002107c10b818300360064077852500060b7c04c800f012a00b46f1815d004200bc1d28476805b186c50f801b003213cc18380731b620b8414b826b186600b2014c00300220ed401483cf003d003e08d800e805f287c18385ef00c6071402740298022000400183b501de009c10b81b30052182a016c2090c9900a60008003053e287c104864d060a0102013c6571bca08ec17f85248007000c0138011003a009c0028001083e085c0c180430c6a0274008833500420e8c0d180fb0d721af403a4005804e03bc2928011047608c41758004804f009c00083b7019e140c10b8a1f0052046c10585fa8053191400840278a46004400083b7019e0e8401680df1636029c139811f0242035c1a082eb01ea06dc15e802701d604a42ab859b00da2b1c0878b26804f0af458d82730306037c05383a1004e2a2c5bc80e7007600a2016c01100020edc1b58369019e0e8419a802d1c1e006411f8005015e035c0da81bb036e03d42bf82bd05b605e466a8def02ee00bc01882e90b120af4050843f014604a42a8854901a62c0c0228b06806326744d2820b12bd00be31f85d705d200c4013802f008b02840d78029850e3482013c027005229ea017c02f15bd00c656e8b6304162d52017c5f316ad00b600883b7045e0bac322402599fa083424280230252154c2aa855d0a6e184c0fb81471731008e07580e51c01007e0078122802f0f3c067811d001f0b941a5400180020ecc004c0ef0449001e1e780bb09c500062858000800b048c09080d71c1d00060778011001e000429283b100120e8400280068013048c11782ea800b359420e84f9079e08bc0c282eb024201ec03f8057057a0b5c16582d901da057c021843307920014004802700562b0a004c00b08ca15d4004812909fe2d4c29b854317020c3c054400b821a05545f540098aa616442aa853700120292002c0430aea01641f183eb000a002c00f8017025216a420880891691007e1b88b9d02fa2ec200bc5570b36012417e400b8bc2010c2ba800b16ee04a42ab801703222f545d682091795005e6d6812b051e2f72002c027005600142d5814107aa35d455f400b8bc215d429b85550252019c5248b750a4e002a003c525076208bc1758123079e359420e84f90742010c11782eb0aea048403480bf045201fc03d82bd05ae0b2c16c843f1a46001c00b83dd04060abc1a2801f006214dc2aa812900ce2e0200fc03b006a297200bc3ed00b1001e0908d65027a0c1c1dc8255068e064a000c00100070f3c6ca811e8003003c00380ef0a4a0ec400080110742027419a804301ee08bc0c2801708ca000c00f85d71852012c294858d0a9200b401183a11b560e42011c17104122d5a001c043025215442a48003004601e410840238252155401185368007009c012800301a62732011c039006e2bd200bc185008600441a5809d07420cd468c8017022e351c02c812d07920e441f182bd004601240ab854b0a9216442a881290b5229fc5a48b4f0656098a011c09f0086027401185d701d2319c294854d0ac200b40b4802f02c229fa017c02d0bca07040588ada805b2b540588a7c804704a42ab8023042201146d6828f178e2bfc1058bd28047154c2c885550a6e00e401b800904c22bb2000c00f000e03bc29283a10762008c08d818b020e359420e84f9045e089c017802d00ee11942f08043013a04a42a885550a82000429b80dd00fa2efc0328a5e8003009c0128001137e02144ee4031806206445f5402d8022014c021809d1a320624201828307220af4040802d0b5210445a48b4d01132d3c4dd8b4a805b04a42a885570a82166c0ad81c306b600b41b84081813e1784021809d0a6e1554094806702e22d5c1048b3c805f02b400880d51aca0d1c00b834507b200bc03bc581168608245af402f80ee027c056801708ca010c017407787ae080a017c09d025202b401785530b22155402f828302be14dc1e4800907220af4052402f80c205341014023845e13a40c2813f0225001e0178d95001e00bc07785250762041c0818d65083a004427c8229045e089c03b834b0246001c011839080f30a3c2c0807904160202011c2d505d1001e1a583a1066a001c011808901c32d7c16485808113010c2db809d0252)))) (q (q (ReplayFast.packedGroup 6 0xc01884b5005e1922018c73f005b00f439d40278016000c01387650e7a1d8418e87471bde334c3838c530eb9009e0058003004e12d4016802f9bde010c487402d804e12d461c86210c3e179c2e8802d0e921d8c6698def0ebe08b461782b2805b12d461c861f0ba218143b140278e7e1cec26484ab079630e439a861f0c322fdc6698c490d361ce2005c52100060e1c013800b002e0aa2005c027001600c4001801719aa13546f78011005e00ec01680fd044100be45180fd1785009e001803100160e1c00b867319aa34d430f84d5189200dc013400b8016122c00bc22d000d002e001800b00620e1c61c86210bba005c467891b08721b6c36c82bd0742335448b84590712096c715847106c200ba00bc0030062005c003402f82f60d7c0d44017801630e430c8c150c42177430f8387156e08b401f830d008237bc11b8cd5002e00bc4048c850b4100be2e88cdf049200ba00bccd51bde005a020c8a51bde1904709403f90e637bc308402f901221dc12d40178f5a1ea400b825a801712ac25a88e48007148400183911b3e00fc00180410722011c3248d9f04ae101c01486210c3e18642f385b317ee135415a8e1f05da115c2338513188e00bc00582c10e460914382400b8e6a002c39c404785620e42022c47d0e5d010e12184c4808314840018391074201446cf803f86360d2c44b8d0e8077059449c402d864a229a005c3890672002a013cdc90676036c6ed80730ba900762558c390c3e17442758459040e096a005c4cb0905000e000800b0006007407880c5004e0e4429087630eca1ccc39f802908aa00b4310861f0eb202d42f385b307be15ec0ff874905f610241a584c70ebe09bc241400b800600740788391024a00fc18d800b069a09f420384c70052187c30c8bf71892008c255803a807f049406284d5080e00a430f86190b662fdc62480230abe15ec01ec47d0e41008e12187288007007407883910742008c158800300660c6c236834d069609f424584c704de34d431085e7007a120c2d0800d11c100f6241893680470074078839107421434158800300a209f418d834d0696131c1378023007a11f42d083251c3e004201ec9351146090c67a40239a6a187c30c8bf71892008c01bc4ab0069008e70f833a803b008c00e8521006e00e61168648806f00740118391045a00dc20384ab0052187c30c8bf71af604d401d82b508ce0bb46b6827704f60244046832f0296018407b809b0236053c24b8d0e806f1d84014861917ee08b416287288047007429080230ec61d9438e84c30051008e1c8801d0c1a00dc01182b1080e00a430f861917ee00e418d8d5b007700d46bd4039805218645fb8d7b0c3e17442dc84c90abe1a6c01c82b51c3e119c32882ed06160d5c6f5826f04160cfa01cc5a1042a387c38540378ec20134487824305621ca200ec02707220e8415880030066007411b877e803b06cc00e4035858a1a6c2d0401d8636087429e8d5502960074030403187420142016c0cd1b2a0c8c687402787220ac401383911c3e300410e82591d420424082840d07f600b411f83db07fa054c2bc402d87f601642278c01043a345420681991ce1009e1c882b1074200cc2908391004e135422d8407005a17dc014402f8e520914386402d804e101c014861f0ba2387c320855f0c0a14b2015c52b005330e425a84ab0e75009e3b187650e921ccc1e9873e804b0d743594023895616c2004c307024100061e183c107f626f42128d810a160004004838e80030ecc1d885230001002624681ce800b1c540068718800300042a3848d039e0e42000c0011afe02e401c803d057a128424a834d004a009c018802f0742032c01584250946126c1e183c5091a2c346d1825300be363401185291a4225a42a4897912b626c44d980b28003125425084a3091a0014184836f1b36002428a809b005200044c4863a8053145401384a3013600c4016802f0742032c01585370aaa0004094802880130c240904005807600f41c383c1078e01a40ac80270946026c018802f07860fec0028009006a00dc4b2403d81ea14ea01dc25f018500d6065802b006900e61e083c7036e08040ae4035824e0394075894a8053128c04d802912d500c60b98979014e25b2013c027095a05fc4c240258ae60092017c0cb05160a344d8402d929e3672014c0cb04ae135a013c4ad131d00964be80e312a9008e01c803712b1008611b8006803b09d415140178eda059c3d4401189b6203a007c58f0c96104a004c95512de082c4b940078002004460680090007004400081250a46000c30a8c2b1b2a08fc007801706d2001c2f58d65057605440a484050c15001e00880011b9e003c0034017876e0b8c1a5400f800200446e781250a46000c30a8c2b047e041415c803f01aa046c15d812d003a0da41da834104ce036400785eb015a0652007c0110c2a04942168c2b1b2a08fc0d3810501f20e840358057036e00841e48203080a0bec2ca813b004633f42ba801702520a1400740178aea2db45b5801716a500860d380111856365407c80210047008c02382e7004a28cc0378a82804b039c5ad4021802230ac6ca8cfd0aea069c07c8373066a00942ba8b6d0cca060463385330b9e15740a2839d166d00760008011000600fc15d8c2b0236365430a842d085210c429181251b9e) (ReplayFast.packedGroup 6 0x1eba01ec00b047d00d60058784805f00fc324402d809e3032012c4390091004e01f800f8a4a002e11c8007001e00d4264800b0076118c2918231008600b4623803d0c59002e0128035001608c4017400b802600d40168035001e148c230800b0d6a0e2c02083990702005a005c00b08c100961188024807b003c01a84c902623a52012c52308c2011c01a800f08760be40128399002e096401681fb007a1682012c035001e009401640478a46118401a800f08fa003c01a82d10e4900d628f82310472001c324400f8a3e011c3b1800f008e08ec37d400f806a011c0d3845b00960494394800f180203fc3014035808e069c29181a30e8a18a43158c07047208c401a404b809a012c11880470045013602381ea8097147c0238763008e1d2c02385230346012c39d8415047a0132025c45b0a46068c02583970902171c18683750816145c31785dd08e20bdc23982a5008e1bec0ec85d50e19012e023873a801f3034283800e808f011c11c804c806b008c2204033800e0012015c03f0e5900160028713005608c438d402b805612ac026402b800a1c4c01f871d187218645fb802b00a63122015c03f09aa1c72013c791007500862908460803b007401082ea803b00742818b1f1642082c0788ad2803b140c01380f10039009e068811e803b27a40888ae2802f007432c80170e91007628f86590e91002e1cb80408003002c00087c70fa2133400e87d50bd218b42e88678803b00ac00e400b804e1f2c00087c70732002a015c0270f9600043e384370015009e1d08001006600ea005c03f0fa9000600587d500020072005c00b0002148c3e9400b8fa21f2c3e284af06ba00ac67640018fa210e400087cb0f8a34b430f85d100161f54264861680171f443e28001064e022a000c7c50fa2002c21c84ab186e18645fb80011af5002e29087d4800312bc000800b0f92012c01385a10d3617c430f810108861f0c3e9838b18e5009e6868000803b147c3e9400b800214846a987c70ce2025c2ad83ad003900063ea80270f96012c3e4800b00021682013c4cf00560d743e3830b073218a431685b90ba20cf2000c7d5006a1f2c3ea831d0f8e0004257800305ee148c0088439004d002e3ea830d09de12bc34d85f100aa0d4c001852305ee002c00840558776133c42d84e5041e3412025c4af0f96012c28e87d31a1a1292025c7cb0faa012c0198042809712bc6e787c30a46004455c861f0d3609642d0402b80561f4c0258042806b12bc26a84ed03ce0814198402b8f8a135425a84fd08861f2430f861917ee096401a87d0801b1484006852306a61d8c3b2838900021d7a006c00d07623032006c00d0a4601642648055095e0d4c272874d00561822006c52300b2132402a84af06a60034000875d19da139442d8609041e37f2006c00d00b20154257805680b3148c00680550ec212d402bc053121d0036000800d0eb6148c02a8761096a015c290876280af008c42e400d80ae09b4006805480af0d4c05e803d06a60e2202ac0550a421cfa02ac73b0a461cf402a8353095633b202ac02d00a7310c021400184fe0002027c3b30762000e6b28002801f3594007404b8472001a024ccc31991010674e84c90fd500060248001090e03cc1a18ce4800333941a1831f091e339462c84e108ce38bc00082ed19a609c4210839f02660f846844001893a123c6728c5908ce342402e82ab089a0bd400081cb0081012667282a118b2061c27084671c5e0dac181832c807f147c00bc5211aa60c846868d53002e024c26e805b07e5005e6868017009210f402581d900a6168401f804f1145014e024804b009e3434024801700a6012c6868265001a237a029c1a7018d013e0ec845d0a35012e0248d53199e125c68680170096013c3e887ef00a62012027c43d0956013c2d087ed03c6063c1098bfb01f2186468785bf0fea361c01d404f89560e241ac87c703c62fec18884fa809703044054049802e012c027876b046e0122027cd0d009e20142d0800d0fc1013e6a9804f0fa21fbc029c1e31a6a187c71e87e2809f116421c84ab07120d941ac83630cda19bc12d82d3186e058c3108c130bba029c238404b9a1a005c027804b0b42059c12d80aa8097013c132800d1a1a237c0f182410095013e00b804f0df61ca43b08315046e0132027c007009e08dc3d5404f800e005c21c82370a020e343c1401788d603243848e511a1a131c2908c43009e0c840298017087208bc383874b0e8a1d6c37d845d072a059c0c681d900aa03e431c85c50ad6179c2ee81c907d211d404186a080ab06840bb8b9e80a711ac72885210642013c1178d0d188612ac21c822d000e30dc38386210c3e17742e880530712092432f40538e2e0e6c3a1404f845e343462180170e0e1d743b083370df901360038718809710e425589228093001c01d404783e6001a022c1a50dfd01062338c590002315c09c403f88be3a7a001c003076d00f63ad800d0e7100ee00e871100761c0200ecd530a3e1c34686801c807711f4386403780861c44120872c804f009c61c402f808a1c7a001c523000500763878705003a1c2a014c5dd0015009e0cb862080070ecc0014001800210ca005c4391a9d000e00183870016009c3a68521070e1d3c3a584c9005218645fb8c491bde010a013c5210016009c2ce80270016)) (q (ReplayFast.packedGroup 4 0x9c01d8c6102de00ea013cc43004d005e029803f002e042c015401d809e0072012c237045e009a008c0110049009e0038033001600f46a98027004206fc01b85ff0c4e18cc02c8e910c9100ae016800a8023013400881d908fa00d2012c04103b2010a00bc3a1005a0142005c017005e0084015803b004a01145e180f9009e002c710874a801700fc005886d0061011601f800b09560084012802b007609142698463188e18b42e8862f0bba013c21c899680571e44015803f0042011423e80568057008401f86ff031e011c3b184ab00aa2fec01d8619182a0efc2ed402588c210dc02d402180921ca4010872d00560bdc22d8024805700ac230805d0e3e01243948003001a1c841e9801680bb012439484ab005611846f7803f0e5a132401b8e5680430084015c02b09aa0e84390804908721444394405b807e002a02ac0470e5a12ac1c68bfa809b01543c780550ed2013421c8d2d0c322fdc01f8c610f59015602a805b03b200ea02dc055007e00ec3b1843d09aa091c08c405986a21d8a02bc7630e821ca202ac03f000e01540ec880d08b61b3c116800080ab001c01f822d0c82003c0278bb680a7013c710400b80161672008c00b002101460058050809b002c3d5404b80161bf2024c00b0e55011e00587648087002c40740418016) (q (ReplayFast.packedGroup 3 0x7c00140018026013c000800b0a050006009804f0002046c00385fb143e082c10b4007804a0baa000c013002e0004003800900d20032004c00b0003001c0098017009e140c00c801b01f217bc50f8025083e02540e28009042e018c0388183010e15142b881db0cb6004c29086410022000425581e3088d003600d821a801700946fa4007845a001c002c03f000a009c0054005800a009c010800d08fa008a006c00f001a000c17b800509aa116c0158c47005218ba002c039000900ae02d8027845a001601280050056330430c8bf7004e00ec6308027007600140158cc10c42177401f82490dfd00ae01f80470096) (ReplayFast.packedGroup 1 0xa000c000829d000600740094003802614841d08051000203c400080150026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19158 : (runProg 6 (evenMask 217) (s19158,get4 s19158 0) p19158).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h27 h46 h52 h56 h64 h78 h79 h91 h94 h96 h103 h106 h111 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u94 Z1636 94) 96) 128)
  have u92 := (R u128 (R u96 (R u94 Z1645 94) 96) 128)
  have u88 := (R u128 (R u96 (R u94 Z1647 94) 96) 128)
  have u80 := (R u128 (R u96 (R u94 Z1648 94) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19158 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5296,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1331 94),(R (R Z6784 u80 80) u95 95),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R Z2716 u124 124),Z3840⟩,⟨⟨(R Z280 u78 78),Z5558,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1815,(R (R Z7071 u80 80) u92 92),Z1815,Z1815⟩,(R u57 Z2926 57),Z4278⟩,⟨⟨Z619,(R Z5808 u124 124),Z619,Z619⟩,⟨(R u103 Z2060 103),(R Z7269 u111 111),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z4770 u78 78)⟩,⟨⟨(R u4 Z984 4),(R (R Z6344 u52 52) u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2344 u111 111),(R (R Z7477 u52 52) u80 80),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3589,Z5110⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5362,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1471 u30 30),(R (R Z6854 u52 52) u95 95),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u117 Z2740 117),Z3877⟩,⟨⟨(R u4 Z347 4),Z5580,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u68 Z1864 68),(R Z7103 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2942 121),Z4404⟩,⟨⟨(R (R (R (R u79 Z755 79) u80 80) u95 95) u111 111),(R Z5844 u124 124),(R (R (R (R u79 Z755 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z755 79) u80 80) u95 95) u111 111)⟩,⟨(R u121 Z2126 121),(R (R Z7366 u46 46) u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 (R u96 Z3300 96) 128),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R Z6581 u95 95),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2454,(R (R Z7576 u52 52) u88 88),Z2454,Z2454⟩,Z3674,Z5170⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5395,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u27 Z1564 27),(R Z6932 u80 80),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u53 Z2759 53),(R Z4026 u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z5754 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1937,(R Z7149 u111 111),Z1937,Z1937⟩,(R u121 Z2979 121),(R Z4570 u106 106)⟩,⟨⟨Z882,Z6009,Z882,Z882⟩,⟨Z2224,(R (R Z7420 u80 80) u111 111),Z2224,Z2224⟩,Z3382,(R Z4869 u78 78)⟩,⟨⟨Z1134,(R Z6716 u80 80),Z1134,Z1134⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7699 u92 92) u95 95),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735,Z5207⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5530,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1735,(R Z7038 u80 80),Z1735,Z1735⟩,(R u53 Z2819 53),Z4182⟩,⟨⟨(R u4 Z554 4),(R Z5782 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1975,(R Z7197 u80 80),Z1975,Z1975⟩,(R u121 Z3039 121),(R Z4682 u124 124)⟩,⟨⟨Z917,(R Z6222 u111 111),Z917,Z917⟩,⟨Z2258,(R (R Z7453 u80 80) u95 95),Z2258,Z2258⟩,Z3498,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨(R u57 Z1242 57),(R Z6746 u52 52),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2611,(R Z7801 u52 52),Z2611,Z2611⟩,Z3782,(R Z5272 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5306,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z1346 27),(R Z6795 u92 92),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u53 Z2722 53),Z3859⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R Z5563 u124 124),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u4 Z1827 4),(R Z7077 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u121 Z2930 121),Z4294⟩,⟨⟨(R u79 Z640 79),(R Z5815 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z2083,(R Z7280 u111 111),Z2083,Z2083⟩,(R u128 (R u94 Z3199 94) 128),(R Z4777 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R Z6394 u52 52),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2377,(R (R (R Z7484 u46 46) u52 52) u80 80),Z2377,Z2377⟩,Z3595,Z5137⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5379 u106 106) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u94 Z1481 94),(R Z6870 u46 46),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u117 Z2744 117),Z3881⟩,⟨⟨(R u68 Z361 68),(R Z5670 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u53 Z1891 53),(R Z7120 u92 92),(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2946,Z4418⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5851 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2145,(R Z7384 u46 46),Z2145,Z2145⟩,Z3319,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z1077,Z6609,Z1077,Z1077⟩,⟨Z2472,(R (R Z7603 u52 52) u95 95),Z2472,Z2472⟩,Z3692,Z5186⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5401,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u1 Z1663 1),(R Z6940 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2763 53),(R Z4046 u78 78)⟩,⟨⟨Z464,(R Z5761 u106 106),Z464,Z464⟩,⟨Z1954,(R Z7159 u46 46),Z1954,Z1954⟩,(R u57 Z3000 57),(R Z4585 u106 106)⟩,⟨⟨Z891,(R Z6110 u80 80),Z891,Z891⟩,⟨(R Z2236 u111 111),(R (R Z7426 u80 80) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3422,(R Z4875 u78 78)⟩,⟨⟨Z1152,Z6726,Z1152,Z1152⟩,⟨Z2560,(R (R Z7708 u46 46) u92 92),Z2560,Z2560⟩,Z3741,Z5227⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5544 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1761,(R Z7049 u46 46),Z1761,Z1761⟩,(R u117 Z2845 117),Z4206⟩,⟨⟨(R u4 Z561 4),Z5789,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u103 Z2016 103),(R Z7212 u111 111),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z3075 u64 64),Z4703⟩,⟨⟨Z940,(R Z6286 u52 52),Z940,Z940⟩,⟨Z2273,(R (R (R Z7457 u46 46) u80 80) u95 95),Z2273,Z2273⟩,Z3539,(R Z5070 u124 124)⟩,⟨⟨(R u121 Z1270 121),(R Z6760 u46 46),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2639,(R Z7833 u46 46),Z2639,Z2639⟩,Z3806,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5330 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1358 27),(R Z6823 u88 88),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u53 Z2728 53),Z3863⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z5569 u124 124),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u68 Z1848 68),(R Z7084 u92 92),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2934 121),Z4374⟩,⟨⟨Z654,Z5822,Z654,Z654⟩,⟨(R u57 Z2093 57),(R (R Z7296 u80 80) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3231,(R Z4783 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z6470 u88 88),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7516 u92 92),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3633,(R Z5155 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5383,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z6879 u46 46) u52 52),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u117 Z2751 117),Z3885⟩,⟨⟨(R u1 Z389 1),Z5685,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u117 Z1907 117),(R (R Z7126 u52 52) u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2950 57),Z4507⟩,⟨⟨(R u1 Z819 1),(R Z5861 u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2160,(R (R Z7400 u80 80) u92 92),Z2160,Z2160⟩,Z3341,(R Z4847 u78 78)⟩,⟨⟨(R u94 Z1107 94),Z6654,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u128 Z2492 128),(R (R Z7637 u88 88) u92 92),(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3708,Z5194⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5411,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u65 Z1694 65),Z6946,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2787 117),Z4126⟩,⟨⟨Z493,(R Z5769 u106 106),Z493,Z493⟩,⟨Z1965,(R (R Z7170 u52 52) u111 111),Z1965,Z1965⟩,(R u57 Z3010 57),Z4595⟩,⟨⟨Z897,(R Z6153 u46 46),Z897,Z897⟩,⟨(R Z2241 u111 111),(R (R (R Z7430 u46 46) u80 80) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3469,(R Z4884 u78 78)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),Z6734,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2598,(R (R (R Z7728 u46 46) u52 52) u92 92),Z2598,Z2598⟩,Z3756,(R Z5232 u124 124)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5549 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1787 u39 39),(R Z7057 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4230⟩,⟨⟨(R u68 Z574 68),Z5794,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u103 Z2027 103) u111 111),Z7221,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 (R u53 Z3123 53) 57),Z4730⟩,⟨⟨(R Z964 u91 91),(R (R Z6308 u80 80) u92 92),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7463 u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3550,Z5079⟩,⟨⟨(R Z1282 u91 91),(R Z6767 u88 88),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2660,(R (R Z7843 u46 46) u111 111),Z2660,Z2660⟩,Z3828,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5337 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1404 27),(R (R Z6835 u46 46) u92 92),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u53 Z2735 53),Z3873⟩,⟨⟨(R u4 Z340 4),Z5575,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u68 Z1859 68),(R Z7093 u52 52),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2938 121),Z4394⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5835 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2105,(R (R Z7334 u88 88) u95 95),Z2105,Z2105⟩,Z3237,(R (R Z4796 u78 78) u124 124)⟩,⟨⟨(R u117 Z1056 117),(R Z6514 u92 92),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2407,(R Z7553 u46 46),Z2407,Z2407⟩,Z3645,(R Z5162 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5389,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R Z6892 u95 95),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,(R u56 (R u53 Z2755 53) 56),(R Z3984 u78 78)⟩,⟨⟨(R u65 Z415 65),Z5701,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u117 Z1914 117),(R (R Z7143 u52 52) u95 95),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2954 57),(R Z4561 u106 106)⟩,⟨⟨(R u65 Z849 65),Z5868,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2194,(R (R Z7412 u80 80) u92 92),Z2194,Z2194⟩,Z3355,(R (R Z4863 u78 78) u106 106)⟩,⟨⟨(R u94 Z1120 94),(R Z6681 u52 52),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7657 u88 88) u95 95) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719,Z5201⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5523,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1720,(R Z6976 u88 88),Z1720,Z1720⟩,(R u56 (R u53 Z2807 53) 56),(R Z4150 u106 106)⟩,⟨⟨(R Z543 u91 91),(R Z5777 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1970,(R (R Z7191 u80 80) u92 92),Z1970,Z1970⟩,(R u57 (R u27 Z3014 27) 57),Z4645⟩,⟨⟨Z913,Z6182,Z913,Z913⟩,⟨Z2248,(R (R Z7439 u80 80) u92 92),Z2248,Z2248⟩,Z3475,(R Z4893 u78 78)⟩,⟨⟨(R u56 Z1186 56),(R Z6739 u95 95),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2607,(R (R (R Z7791 u46 46) u95 95) u111 111),Z2607,Z2607⟩,Z3775,(R Z5268 u106 106)⟩⟩,⟨⟨⟨Z264,Z5553,Z264,Z264⟩,⟨(R u103 Z1802 103),(R Z7066 u52 52),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u57 Z2914 57),Z4250⟩,⟨⟨Z599,Z5800,Z599,Z599⟩,⟨(R u56 Z2044 56),(R Z7242 u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 (R u117 Z3149 117) 121),(R Z4759 u78 78)⟩,⟨⟨Z970,(R Z6326 u80 80),Z970,Z970⟩,⟨(R Z2319 u46 46),(R (R Z7470 u46 46) u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3568,Z5086⟩,⟨⟨(R Z1310 u30 30),(R Z6775 u46 46),(R Z1310 u30 30),(R Z1310 u30 30)⟩,Z2695,Z3833,Z5290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5297,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1338 u92 92),(R Z6787 u80 80),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R Z2717 u120 120) u124 124),Z3841⟩,⟨⟨Z281,Z5559,Z281,Z281⟩,⟨Z1818,(R (R Z7073 u80 80) u95 95),Z1818,Z1818⟩,(R u57 Z2927 57),Z4282⟩,⟨⟨(R u79 Z637 79),Z5809,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u103 Z2061 103),(R Z7274 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R Z3183 u30 30) u46 46),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u4 Z987 4),(R Z6354 u88 88),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2345 u111 111),(R (R Z7479 u46 46) u80 80),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3591,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5373 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1472 u30 30),Z6863,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u117 Z2741 117),Z3878⟩,⟨⟨(R u4 Z351 4),(R Z5584 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1865,(R (R Z7107 u88 88) u92 92),Z1865,Z1865⟩,(R u121 Z2943 121),(R Z4410 u124 124)⟩,⟨⟨(R (R (R (R u79 Z756 79) u80 80) u95 95) u111 111),Z5845,(R (R (R (R u79 Z756 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z756 79) u80 80) u95 95) u111 111)⟩,⟨(R u121 Z2128 121),(R Z7375 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 (R u96 Z3306 96) 128),(R Z4817 u78 78)⟩,⟨⟨(R u117 Z1069 117),(R (R Z6585 u46 46) u95 95),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2459,(R Z7582 u92 92),Z2459,Z2459⟩,Z3675,Z5171⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5396,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u27 Z1566 27),(R Z6933 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u53 Z2760 53),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z436,(R Z5756 u106 106),Z436,Z436⟩,⟨(R Z1945 u46 46),(R Z7150 u52 52),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2981 121),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨Z885,(R Z6013 u46 46),Z885,Z885⟩,⟨Z2225,(R (R Z7421 u52 52) u80 80),Z2225,Z2225⟩,Z3385,(R Z4871 u78 78)⟩,⟨⟨Z1135,Z6718,Z1135,Z1135⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7701 u46 46) u92 92) u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3737,Z5223⟩⟩,⟨⟨⟨Z175,Z5531,Z175,Z175⟩,⟨Z1738,(R Z7041 u88 88),Z1738,Z1738⟩,(R u53 Z2821 53),Z4186⟩,⟨⟨(R u4 Z555 4),(R (R Z5786 u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u103 Z2004 103),(R (R Z7198 u46 46) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3062,Z4686⟩,⟨⟨(R u27 Z926 27),(R Z6224 u111 111),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2259,(R (R Z7454 u80 80) u95 95),Z2259,Z2259⟩,Z3530,(R (R Z4902 u78 78) u124 124)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),Z6751,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2613,(R Z7806 u52 52),Z2613,Z2613⟩,Z3784,(R (R Z5274 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5310 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u27 Z1347 27),(R Z6809 u95 95),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u53 Z2724 53),Z3860⟩,⟨⟨(R u79 Z315 79),Z5564,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u4 Z1831 4),(R (R Z7078 u46 46) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2931 121),(R Z4302 u124 124)⟩,⟨⟨(R u79 Z641 79),Z5816,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u57 Z2086 57),(R (R Z7290 u52 52) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u94 Z3200 94) 128),(R Z4779 u78 78)⟩,⟨⟨Z1023,(R Z6442 u52 52),Z1023,Z1023⟩,⟨Z2382,(R (R Z7508 u46 46) u88 88),Z2382,Z2382⟩,Z3596,(R Z5148 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5380 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1499 u95 95),(R Z6874 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u117 Z2745 117),Z3882⟩,⟨⟨(R u68 Z373 68),(R Z5671 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7122 u92 92),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u57 Z2947 57),(R Z4502 u124 124)⟩,⟨⟨(R Z784 u32 32),Z5852,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2151,(R Z7390 u52 52),Z2151,Z2151⟩,Z3331,(R Z4824 u78 78)⟩,⟨⟨Z1088,(R Z6622 u52 52),Z1088,Z1088⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7616 u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3696,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5402,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u1 Z1668 1),(R Z6941 u80 80),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u117 Z2784 117),(R Z4047 u78 78)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5765 u106 106) u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1959,(R Z7163 u46 46),Z1959,Z1959⟩,(R u57 Z3001 57),(R Z4586 u106 106)⟩,⟨⟨Z892,(R Z6126 u92 92),Z892,Z892⟩,⟨(R Z2237 u111 111),(R (R Z7427 u80 80) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3424,(R (R Z4880 u78 78) u124 124)⟩,⟨⟨Z1167,(R Z6727 u46 46),Z1167,Z1167⟩,⟨(R Z2581 u52 52),(R Z7718 u92 92),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3750,Z5228⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5545 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1762 u106 106),(R Z7051 u52 52),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 (R u103 Z2846 103) 117),(R Z4214 u106 106)⟩,⟨⟨(R u4 Z563 4),Z5790,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u103 Z2022 103),(R Z7216 u92 92),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4722 u124 124)⟩,⟨⟨Z944,(R Z6294 u80 80),Z944,Z944⟩,⟨Z2275,(R (R (R Z7459 u52 52) u80 80) u95 95),Z2275,Z2275⟩,Z3540,Z5071⟩,⟨⟨(R u121 Z1271 121),(R Z6761 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2645,(R Z7835 u52 52),Z2645,Z2645⟩,Z3823,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z1363 27),(R (R Z6825 u46 46) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u53 Z2729 53),Z3864⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z5570,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u68 Z1851 68),Z7087,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2935 121),(R Z4382 u106 106)⟩,⟨⟨Z657,(R Z5829 u124 124),Z657,Z657⟩,⟨(R u57 Z2095 57),(R (R Z7298 u80 80) u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3232 u64 64),(R Z4785 u78 78)⟩,⟨⟨(R u53 Z1041 53),(R (R Z6478 u46 46) u88 88),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7518 u46 46) u92 92),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3637,(R Z5156 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5385,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u94 Z1533 94),(R Z6886 u80 80),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u117 Z2752 117),Z3886⟩,⟨⟨(R u1 Z398 1),Z5686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7139 u95 95),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u57 Z2951 57),Z4510⟩,⟨⟨(R u65 Z840 65),Z5862,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2161 u46 46),(R Z7405 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3351,(R Z4848 u78 78)⟩,⟨⟨Z1108,(R Z6662 u111 111),Z1108,Z1108⟩,⟨(R u128 Z2494 128),(R (R (R Z7639 u46 46) u88 88) u92 92),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3710,(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5415 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u65 Z1700 65),(R Z6960 u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2789 117),Z4134⟩,⟨⟨(R Z515 u15 15),(R (R Z5771 u106 106) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1966,(R Z7184 u46 46),Z1966,Z1966⟩,(R u57 Z3011 57),(R Z4610 u124 124)⟩,⟨⟨Z899,(R Z6162 u52 52),Z899,Z899⟩,⟨Z2242,(R (R (R Z7432 u52 52) u80 80) u88 88),Z2242,Z2242⟩,Z3470,(R (R Z4886 u78 78) u124 124)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z6735,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2599,(R Z7771 u95 95),Z2599,Z2599⟩,Z3758,Z5233⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5550 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1788 u39 39),(R Z7059 u95 95),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4234⟩,⟨⟨(R u68 Z581 68),Z5795,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7224 u111 111),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u121 (R u117 Z3136 117) 121),Z4732⟩,⟨⟨(R Z967 u91 91),(R (R Z6314 u80 80) u95 95),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2295,(R (R Z7466 u52 52) u80 80),Z2295,Z2295⟩,Z3563,Z5080⟩,⟨⟨Z1288,(R Z6768 u92 92),Z1288,Z1288⟩,⟨Z2661,(R (R Z7846 u52 52) u111 111),Z2661,Z2661⟩,Z3829,Z5284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5338,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1447,(R Z6850 u95 95),Z1447,Z1447⟩,(R u53 Z2736 53),Z3874⟩,⟨⟨(R u4 Z341 4),Z5576,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u68 Z1860 68),(R Z7095 u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2939 121),Z4396⟩,⟨⟨(R u79 Z742 79),(R Z5836 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u121 Z2121 121),(R (R Z7339 u46 46) u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3263 u95 95) u111 111),(R Z4797 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6517 u46 46) u92 92),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2413,(R (R Z7562 u46 46) u52 52),Z2413,Z2413⟩,Z3647,Z5163⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5390,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6896,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R u56 (R u53 Z2756 53) 56),(R Z3987 u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z5705 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u117 Z1917 117),Z7145,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2955 57),(R Z4562 u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5872 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2196,(R Z7416 u80 80),Z2196,Z2196⟩,Z3357,(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R u94 Z1122 94),(R Z6682 u52 52),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7665 u52 52) u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3727,Z5203⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5526,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1724,(R Z7018 u46 46),Z1724,Z1724⟩,(R u56 (R u53 Z2808 53) 56),Z4158⟩,⟨⟨Z546,(R Z5778 u106 106),Z546,Z546⟩,⟨Z1971,(R (R Z7193 u80 80) u95 95),Z1971,Z1971⟩,(R u57 (R u27 Z3015 27) 57),Z4647⟩,⟨⟨Z914,Z6210,Z914,Z914⟩,⟨Z2252,(R (R (R Z7440 u46 46) u80 80) u92 92),Z2252,Z2252⟩,Z3488,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨(R Z1203 u32 32),Z6740,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2608,Z7797,Z2608,Z2608⟩,Z3776,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R Z275 u78 78),Z5554,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u103 Z1803 103),(R Z7068 u80 80),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u57 Z2918 57),Z4258⟩,⟨⟨Z607,Z5801,Z607,Z607⟩,⟨(R u56 Z2046 56),(R Z7259 u95 95),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3158,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u4 Z976 4),(R Z6329 u80 80),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2320 u46 46),(R (R Z7472 u52 52) u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3570,Z5087⟩,⟨⟨(R Z1311 u30 30),(R Z6780 u80 80),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R (R Z2713 u120 120) u124 124),Z3835,Z5291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5304 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z1342 27),(R (R Z6789 u46 46) u80 80),(R u27 Z1342 27),(R u27 Z1342 27)⟩,(R (R Z2718 u120 120) u124 124),Z3854⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z5560,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u4 Z1822 4),(R Z7074 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2928 57),Z4286⟩,⟨⟨(R u79 Z638 79),Z5810,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u103 Z2065 103),(R Z7275 u111 111),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u128 (R u94 Z3197 94) 128),(R Z4775 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z6358 u92 92),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2347 u111 111),(R (R Z7481 u52 52) u80 80),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3593,Z5113⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5374 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1473,Z6864,Z1473,Z1473⟩,(R u117 Z2742 117),Z3879⟩,⟨⟨(R u4 Z352 4),(R Z5585 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1871,(R Z7112 u88 88),Z1871,Z1871⟩,(R u121 Z2944 121),Z4414⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5846,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z2138,Z7377,Z2138,Z2138⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z4818 u78 78)⟩,⟨⟨Z1070,(R (R Z6588 u46 46) u95 95),Z1070,Z1070⟩,⟨Z2461,(R (R Z7586 u52 52) u92 92),Z2461,Z2461⟩,Z3690,(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5398,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1568,(R (R Z6934 u80 80) u88 88),Z1568,Z1568⟩,(R u53 Z2761 53),(R Z4042 u78 78)⟩,⟨⟨Z440,(R (R Z5758 u106 106) u124 124),Z440,Z440⟩,⟨(R Z1948 u46 46),Z7152,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z2998 u106 106) u124 124),(R Z4582 u106 106)⟩,⟨⟨Z887,(R Z6022 u52 52),Z887,Z887⟩,⟨Z2230,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2230,Z2230⟩,Z3388,(R (R Z4873 u78 78) u124 124)⟩,⟨⟨Z1137,(R Z6719 u88 88),Z1137,Z1137⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7703 u52 52) u92 92) u95 95),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3738,(R Z5225 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5542 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1744,(R Z7042 u92 92),Z1744,Z1744⟩,(R u117 Z2843 117),Z4190⟩,⟨⟨(R u4 Z557 4),(R (R Z5787 u106 106) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u103 Z2010 103),(R (R Z7200 u52 52) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z3073 u52 52) u64 64),(R Z4698 u124 124)⟩,⟨⟨(R u27 Z932 27),(R Z6226 u52 52),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨Z2261,(R (R Z7455 u80 80) u95 95),Z2261,Z2261⟩,Z3531,(R Z4903 u78 78)⟩,⟨⟨(R u57 (R u27 Z1250 27) 57),(R Z6752 u88 88),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2634 u52 52),(R Z7810 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3787,(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5311 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z1349 27),(R Z6814 u46 46),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u53 Z2725 53),Z3861⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z5565,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u4 Z1833 4),(R (R Z7080 u52 52) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2932 121),Z4306⟩,⟨⟨(R Z650 u78 78),(R Z5820 u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u57 Z2089 57),(R Z7294 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6449 u88 88) u92 92),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z7510 u52 52) u88 88),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3613,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5381 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z6876 u52 52),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,(R u117 Z2747 117),Z3883⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R Z5677 u124 124),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u117 Z1903 117),(R Z7123 u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2948 57),(R Z4504 u124 124)⟩,⟨⟨Z811,Z5855,Z811,Z811⟩,⟨(R Z2157 u46 46),(R (R Z7392 u46 46) u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3333,(R Z4825 u78 78)⟩,⟨⟨(R Z1100 u30 30),(R Z6646 u52 52),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7618,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3703,(R Z5191 u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5409 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u65 Z1689 65),(R (R Z6942 u46 46) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2785 117),(R Z4048 u78 78)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5766 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1961,(R (R Z7167 u46 46) u111 111),Z1961,Z1961⟩,(R u57 Z3002 57),(R Z4587 u106 106)⟩,⟨⟨Z894,Z6148,Z894,Z894⟩,⟨(R Z2238 u111 111),(R (R Z7428 u80 80) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3427,(R Z4881 u78 78)⟩,⟨⟨Z1174,Z6731,Z1174,Z1174⟩,⟨(R Z2582 u52 52),(R (R Z7719 u46 46) u92 92),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3752,Z5229⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5546 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1763 u106 106),Z7055,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2847 117),Z4217⟩,⟨⟨(R u4 Z564 4),Z5791,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u103 Z2024 103) u111 111),Z7219,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4724 u124 124)⟩,⟨⟨Z950,(R (R Z6302 u80 80) u88 88),Z950,Z950⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7461 u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3547,Z5072⟩,⟨⟨(R u121 Z1279 121),(R Z6762 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2646,(R (R Z7837 u46 46) u111 111),Z2646,Z2646⟩,Z3826,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5333,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1365 27),(R Z6831 u92 92),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u53 Z2731 53),Z3866⟩,⟨⟨(R u4 Z335 4),Z5571,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u68 Z1854 68),Z7088,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2936 121),(R Z4384 u106 106)⟩,⟨⟨Z663,Z5830,Z663,Z663⟩,⟨(R u57 Z2099 57),(R Z7301 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3233 u64 64),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨(R u53 Z1043 53),(R Z6501 u92 92),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2402,(R (R Z7520 u52 52) u92 92),Z2402,Z2402⟩,Z3639,Z5157⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5387 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u94 Z1535 94),Z6888,(R u94 Z1535 94),(R u94 Z1535 94)⟩,Z2753,(R Z3978 u78 78)⟩,⟨⟨(R u1 Z404 1),(R Z5690 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7140 u95 95),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u57 Z2952 57),Z4512⟩,⟨⟨(R u65 Z843 65),(R Z5866 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2189,(R (R Z7407 u46 46) u80 80),Z2189,Z2189⟩,Z3352,(R (R Z4859 u78 78) u106 106)⟩,⟨⟨(R u94 Z1110 94),(R Z6666 u52 52),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u128 Z2497 128),(R (R (R Z7641 u52 52) u88 88) u92 92),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3712,Z5199⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5416 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1706,Z6963,Z1706,Z1706⟩,(R Z2805 u120 120),Z4142⟩,⟨⟨(R u79 Z526 79),(R Z5772 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1967,(R Z7189 u80 80),Z1967,Z1967⟩,(R u57 (R u27 Z3012 27) 57),Z4615⟩,⟨⟨Z908,(R Z6174 u80 80),Z908,Z908⟩,⟨Z2243,(R (R Z7437 u80 80) u92 92),Z2243,Z2243⟩,Z3471,(R Z4887 u78 78)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z6736 u88 88),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2602,(R Z7782 u95 95),Z2602,Z2602⟩,Z3762,Z5234⟩⟩,⟨⟨⟨Z248,Z5551,Z248,Z248⟩,⟨(R u103 Z1796 103),Z7062,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R u56 Z2883 56) u64 64),(R Z4242 u124 124)⟩,⟨⟨(R u68 Z587 68),Z5797,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7225 u52 52),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u121 (R u117 Z3142 117) 121),(R Z4751 u78 78)⟩,⟨⟨(R Z968 u91 91),(R (R Z6316 u80 80) u95 95),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2316 u46 46),(R Z7468 u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3564,Z5081⟩,⟨⟨Z1291,(R Z6770 u95 95),Z1291,Z1291⟩,⟨Z2663,(R (R (R Z7849 u46 46) u52 52) u111 111),Z2663,Z2663⟩,Z3830,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5339,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1469 u30 30),(R Z6851 u95 95),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u117 Z2737 117),Z3875⟩,⟨⟨(R u4 Z345 4),(R Z5578 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u68 Z1862 68),(R Z7096 u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2940 121),Z4398⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z5837,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u121 Z2123 121),(R Z7347 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3293 128),(R Z4798 u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R Z6520 u46 46) u92 92),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z7572 u88 88),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3651,Z5164⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5392,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u94 Z1544 94),(R Z6897 u46 46),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u56 (R u53 Z2757 53) 56),(R Z3994 u78 78)⟩,⟨⟨(R u65 Z424 65),(R Z5706 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1924,Z7146,Z1924,Z1924⟩,(R u57 Z2956 57),(R Z4563 u106 106)⟩,⟨⟨Z859,(R Z5982 u88 88),Z859,Z859⟩,⟨Z2212,(R Z7417 u80 80),Z2212,Z2212⟩,Z3359,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨(R Z1125 u88 88),(R (R Z6694 u46 46) u52 52),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7674 u46 46) u88 88),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3729,(R Z5205 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5527,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1729,(R Z7020 u52 52),Z1729,Z1729⟩,(R u56 (R u53 Z2810 53) 56),Z4166⟩,⟨⟨(R u4 Z548 4),(R (R Z5780 u106 106) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1973,(R Z7195 u80 80),Z1973,Z1973⟩,(R u121 Z3036 121),(R Z4662 u124 124)⟩,⟨⟨Z915,Z6214,Z915,Z915⟩,⟨Z2254,(R (R (R Z7441 u80 80) u92 92) u111 111),Z2254,Z2254⟩,Z3489,(R Z4896 u78 78)⟩,⟨⟨Z1235,Z6742,Z1235,Z1235⟩,⟨Z2609,Z7798,Z2609,Z2609⟩,Z3778,(R Z5270 u106 106)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z5556 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1805,(R Z7069 u80 80),Z1805,Z1805⟩,(R u57 Z2920 57),Z4266⟩,⟨⟨Z609,(R Z5804 u124 124),Z609,Z609⟩,⟨(R Z2052 u39 39),(R (R Z7263 u52 52) u95 95),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R (R Z3179 u46 46) u64 64),(R Z4766 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z6330 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2330,(R Z7474 u80 80),Z2330,Z2330⟩,Z3575,Z5106⟩,⟨⟨(R Z1313 u30 30),(R (R Z6781 u80 80) u88 88),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R Z2714 u120 120) u124 124),Z3837,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5305,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1343 27),(R Z6794 u88 88),(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u53 Z2721 53),Z3858⟩,⟨⟨(R Z304 u39 39),Z5561,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u4 Z1825 4),(R Z7076 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2929 57),Z4290⟩,⟨⟨(R u79 Z639 79),(R Z5814 u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z2082 u120 120),(R Z7279 u46 46),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u128 Z3198 128),(R Z4776 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z6366 u95 95),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2376,(R (R (R Z7483 u46 46) u80 80) u111 111),Z2376,Z2376⟩,Z3594,Z5114⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5376 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u94 Z1479 94),Z6869,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u117 Z2743 117),Z3880⟩,⟨⟨(R u4 Z353 4),Z5586,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u53 Z1879 53),(R (R Z7114 u46 46) u88 88),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2945 121),Z4416⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5850 u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2140,(R Z7379 u46 46),Z2140,Z2140⟩,Z3317,(R Z4819 u78 78)⟩,⟨⟨Z1076,(R (R Z6589 u95 95) u111 111),Z1076,Z1076⟩,⟨Z2463,(R Z7599 u95 95),Z2463,Z2463⟩,Z3691,Z5177⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5400 u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u27 Z1571 27),(R Z6939 u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u53 Z2762 53),(R Z4045 u78 78)⟩,⟨⟨Z459,(R Z5760 u106 106),Z459,Z459⟩,⟨(R Z1949 u46 46),(R Z7154 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2999,(R Z4583 u106 106)⟩,⟨⟨Z888,(R Z6054 u88 88),Z888,Z888⟩,⟨Z2235,(R (R (R Z7425 u80 80) u88 88) u95 95),Z2235,Z2235⟩,Z3413,(R Z4874 u78 78)⟩,⟨⟨Z1151,(R Z6722 u95 95),Z1151,Z1151⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7707 u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739,Z5226⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5543 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1760 u106 106),Z7048,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 (R u103 Z2844 103) 117),Z4198⟩,⟨⟨(R u4 Z560 4),(R Z5788 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u103 Z2013 103),Z7202,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3074 u52 52) u64 64),Z4702⟩,⟨⟨(R u27 Z935 27),Z6272,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2264,(R (R Z7456 u80 80) u95 95),Z2264,Z2264⟩,Z3534,Z5057⟩,⟨⟨(R u121 Z1268 121),Z6759,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2635 u52 52),(R Z7821 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3789,(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5312,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1352 27),(R (R Z6818 u88 88) u92 92),(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u53 Z2726 53),Z3862⟩,⟨⟨(R u79 Z321 79),Z5567,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u4 Z1836 4),(R Z7083 u88 88),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2933 121),Z4310⟩,⟨⟨Z653,Z5821,Z653,Z653⟩,⟨(R u57 Z2091 57),(R (R Z7295 u80 80) u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3230,(R Z4782 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6450 u88 88) u92 92),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7514 u92 92),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3620,(R (R Z5154 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5382,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),(R (R Z6878 u46 46) u111 111),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,(R u117 Z2748 117),Z3884⟩,⟨⟨Z387,Z5679,Z387,Z387⟩,⟨(R u117 Z1905 117),(R (R Z7124 u46 46) u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2949 57),Z4506⟩,⟨⟨(R u1 Z817 1),(R Z5860 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2159 u46 46),(R (R Z7399 u80 80) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3337,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R Z1101 u30 30),Z6653,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7634 u88 88) u92 92) u95 95),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3707,Z5192⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5410,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u65 Z1692 65),(R (R Z6944 u52 52) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2786 117),Z4122⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5767 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1964,(R (R Z7168 u46 46) u52 52),Z1964,Z1964⟩,(R u57 (R u27 Z3003 27) 57),Z4593⟩,⟨⟨Z895,Z6150,Z895,Z895⟩,⟨(R Z2240 u111 111),(R (R Z7429 u80 80) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3456,(R Z4882 u78 78)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z6733 u80 80),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2585,(R (R Z7723 u46 46) u92 92),Z2585,Z2585⟩,Z3754,Z5230⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5548 u106 106) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1765,(R Z7056 u88 88),Z1765,Z1765⟩,(R u117 (R u103 Z2848 103) 117),Z4219⟩,⟨⟨(R u4 Z566 4),(R Z5793 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u103 Z2025 103) u111 111),Z7220,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4726 u124 124)⟩,⟨⟨Z956,(R (R Z6306 u80 80) u92 92),Z956,Z956⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7462 u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3548,(R Z5078 u106 106)⟩,⟨⟨(R u121 Z1280 121),Z6766,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2649,(R (R Z7838 u46 46) u52 52),Z2649,Z2649⟩,Z3827,(R Z5282 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1398 27),(R Z6834 u92 92),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u53 Z2732 53),Z3868⟩,⟨⟨(R u4 Z339 4),(R Z5574 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u68 Z1857 68),(R Z7091 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2937 121),Z4386⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5831,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u57 Z2102 57),(R (R Z7303 u46 46) u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3234 u64 64),(R Z4794 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R Z6513 u92 92),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2404,(R Z7544 u52 52),Z2404,Z2404⟩,Z3642,Z5160⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5388,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u94 Z1537 94) 96),(R Z6889 u88 88),(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,(R u56 (R u53 Z2754 53) 56),(R Z3982 u78 78)⟩,⟨⟨(R u1 Z405 1),Z5697,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7141 u46 46) u95 95),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u57 Z2953 57),(R Z4554 u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z5867 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2191,(R (R Z7408 u80 80) u111 111),Z2191,Z2191⟩,Z3353,(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u94 Z1119 94),(R Z6673 u46 46),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R (R Z7656 u46 46) u88 88) u95 95),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3713,Z5200⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5417,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1712,Z6964,Z1712,Z1712⟩,Z2806,Z4143⟩,⟨⟨(R u79 Z532 79),(R Z5773 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1968,(R (R Z7190 u80 80) u88 88),Z1968,Z1968⟩,(R u57 Z3013 57),(R Z4638 u124 124)⟩,⟨⟨Z911,(R Z6176 u80 80),Z911,Z911⟩,⟨Z2245,(R (R Z7438 u80 80) u92 92),Z2245,Z2245⟩,Z3472,(R Z4888 u78 78)⟩,⟨⟨(R Z1181 u95 95),(R Z6737 u92 92),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2606,(R (R Z7787 u46 46) u95 95),Z2606,Z2606⟩,Z3763,Z5249⟩⟩,⟨⟨⟨Z251,Z5552,Z251,Z251⟩,⟨(R u103 Z1797 103),(R Z7064 u46 46),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4246⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5799 u124 124),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z2030,(R (R Z7235 u88 88) u111 111),Z2030,Z2030⟩,(R u121 (R u117 Z3148 117) 121),(R Z4754 u78 78)⟩,⟨⟨(R Z969 u91 91),(R Z6318 u80 80),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2318 u46 46),(R Z7469 u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3566,(R Z5085 u124 124)⟩,⟨⟨Z1302,Z6773,Z1302,Z1302⟩,Z2665,Z3832,(R Z5289 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5360 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1470 u30 30),(R (R Z6852 u46 46) u95 95),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u117 Z2738 117),Z3876⟩,⟨⟨(R u4 Z346 4),Z5579,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u68 Z1863 68),(R Z7098 u95 95),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2941 121),Z4402⟩,⟨⟨(R (R (R (R u79 Z754 79) u80 80) u95 95) u111 111),(R Z5840 u124 124),(R (R (R (R u79 Z754 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z754 79) u80 80) u95 95) u111 111)⟩,⟨(R u121 Z2125 121),(R (R Z7349 u46 46) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R u96 Z3294 96) 128),(R Z4814 u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z6526 u52 52) u92 92),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2426 u15 15) u39 39),(R (R Z7575 u88 88) u111 111),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3671,Z5165⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5394 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 (R Z1551 u78 78) 94),(R Z6914 u111 111),(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,(R u53 Z2758 53),(R Z3996 u78 78)⟩,⟨⟨(R u65 Z430 65),Z5707,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1925,Z7147,Z1925,Z1925⟩,(R u121 Z2977 121),(R Z4566 u106 106)⟩,⟨⟨Z864,(R Z5985 u92 92),Z864,Z864⟩,⟨Z2213,(R (R Z7419 u46 46) u80 80),Z2213,Z2213⟩,Z3373,(R (R Z4867 u78 78) u106 106)⟩,⟨⟨Z1129,Z6713,Z1129,Z1129⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7676 u52 52) u88 88),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3733,Z5206⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5529 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1734,(R Z7025 u52 52),Z1734,Z1734⟩,(R u53 Z2817 53),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z551 4),(R Z5781 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1974,(R Z7196 u80 80),Z1974,Z1974⟩,(R u121 Z3037 121),(R Z4664 u124 124)⟩,⟨⟨Z916,(R Z6220 u46 46),Z916,Z916⟩,⟨Z2256,(R (R (R Z7442 u52 52) u80 80) u92 92),Z2256,Z2256⟩,Z3495,(R Z4897 u78 78)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z6744 u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2610,(R Z7799 u46 46),Z2610,Z2610⟩,Z3780,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R Z279 u78 78),Z5557,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u103 Z1808 103),(R (R Z7070 u80 80) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u57 Z2922 57),(R Z4274 u106 106)⟩,⟨⟨Z618,Z5805,Z618,Z618⟩,⟨(R u103 Z2058 103),Z7267,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R (R Z3180 u30 30) u64 64),(R Z4767 u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z6342 u52 52) u80 80),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2342 u111 111),(R (R Z7475 u46 46) u80 80),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3577,Z5108⟩,⟨⟨Z1322,(R (R Z6782 u80 80) u92 92),Z1322,Z1322⟩,(R Z2715 u120 120),Z3839,(R Z5295 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19158 ok19158)
