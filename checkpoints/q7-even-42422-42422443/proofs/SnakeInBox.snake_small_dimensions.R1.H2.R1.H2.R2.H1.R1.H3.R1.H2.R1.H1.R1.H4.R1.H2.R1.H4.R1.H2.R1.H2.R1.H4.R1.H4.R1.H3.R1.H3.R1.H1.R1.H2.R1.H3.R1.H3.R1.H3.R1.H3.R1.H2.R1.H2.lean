import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s34780 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 990879889286758426) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 8486466138791496826924) (lf 7046832169) (lf 7046832169)) (node (lf 15101206729) (lf 1144034160575987788) (lf 15101206729) (lf 15101206729)) (node (lf 8523751535) (lf 6051198665889813790732) (lf 8523751535) (lf 8523751535))) (node (node (lf 7453250302387237781643) (lf 1035926877187244037) (lf 7969876233336327274528) (lf 7453250302387237781643)) (node (lf 11879686289) (lf 126450682921006) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 1026943868396666976) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 990900779068473356) (lf 2072821) (lf 2072821))) (node (node (lf 1253401) (lf 981902375437156438) (lf 8560289150480558047288) (lf 1253401)) (node (lf 1126002723126591642) (lf 8265123228703135580212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287299617) (lf 1022439170734014478) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 990896381156114446) (lf 3227907) (lf 3227907))) (node (node (lf 6375858199) (lf 1144040758250029158) (lf 6375858199) (lf 6375858199)) (node (lf 7047028807) (lf 125352379449398) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 1022424878559035428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 6493947550754970746902) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106501) (lf 810742499852582956) (lf 990896381961420826) (lf 106501)) (node (lf 3959808043) (lf 9371954890327439704108) (lf 3959808043) (lf 3959808043)) (node (lf 14698602707) (lf 1144046255204073548) (lf 14698602707) (lf 14698602707)) (node (lf 13577312604388730732592) (lf 7674521151578461880332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140973581) (lf 123151745204229) (lf 1044956070567280672) (lf 1140973581)) (node (lf 3825639461) (lf 1144034160575987758) (lf 3825639461) (lf 3825639461)) (node (lf 1008925627905540248) (lf 1080989262948466788) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 990873291411587086) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 1008926172358901850) (lf 1044956074325377112) (lf 12416393365)) (node (lf 69823216705591) (lf 1035926878395613236) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305041) (lf 124809334915092) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 5903633724897170210836) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 94561624244268) (lf 2886000675) (lf 2886000675)) (node (lf 15638143177) (lf 1035930175722324026) (lf 15638143177) (lf 15638143177)) (node (lf 1049465172316979368) (lf 1022439173015715888) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3359067) (lf 7674566193072293806102) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 94566926450732) (lf 990882088712699936) (lf 1630343)) (node (lf 95119232770189) (lf 837768490630152238) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443482261) (lf 1026938370838528086) (lf 16443482261) (lf 16443482261)) (node (lf 974965) (lf 6789122472035066576908) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1026922978548154426) (lf 6789194543922755797030) (lf 14026940557)) (node (lf 31339772796951) (lf 1144046255204073518) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 1022395190134030348) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056411) (lf 6493947546356924235790) (lf 2056411) (lf 2056411))) (node (node (lf 119859250946186) (lf 1080987064797626464) (lf 119859250946186) (lf 119859250946186)) (node (lf 1515697) (lf 1144016568389681206) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280612) (lf 1130491477735243802) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391789) (lf 6789122476433113088020) (lf 3391789) (lf 3391789))) (node (node (lf 125905692598437) (lf 9371756731943835041836) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124497688531337228) (lf 9298140900131284402234) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 124809335308356) (lf 1941707) (lf 1941707)) (node (lf 3424613) (lf 8191147084731138834454) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1384593) (lf 131948911902725) (lf 8560081971703559094304) (lf 1384593)) (node (lf 34637770743847) (lf 138546787041326) (lf 34637770743847) (lf 34637770743847)) (node (lf 122610110882003) (lf 8486529214475047567450) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 6789194529629104635916) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 126450682920967) (lf 990896383437815856) (lf 12013756563)) (node (lf 66524279119913) (lf 837768494790950964) (lf 66524279119913) (lf 66524279119913)) (node (lf 6376087639) (lf 1022439170599796748) (lf 6376087639) (lf 6376087639)) (node (lf 17114783935) (lf 990879888481452046) (lf 17114783935) (lf 17114783935))) (node (node (lf 4228128795) (lf 1080989262411497479) (lf 4228128795) (lf 4228128795)) (node (lf 15369576645) (lf 1144031961552699446) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 1022413883174158368) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391803) (lf 7010591491709087449108) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120685952419553286) (lf 8412553061706957799468) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1071978771065159878) (lf 9372026955618059157562) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7584194605) (lf 1044959922616074328) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 8191246163922941165590) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 7010510430214329516058) (lf 1597573)) (node (lf 12416524455) (lf 9371909854331165917228) (lf 12416524455) (lf 12416524455)) (node (lf 132506252353681) (lf 123153356161100) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735087) (lf 7010429357724455305228) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 98964099989509) (lf 7674737335355692335136) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 139646433067054) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 9298194964217533874272) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007221) (lf 990910674673270796) (lf 2007221) (lf 2007221))) (node (node (lf 5972893719) (lf 1035945568885194757) (lf 8560262132181328658494) (lf 5972893719)) (node (lf 8389091381) (lf 9298140896832749518900) (lf 8389091381) (lf 8389091381)) (node (lf 12986944728738332016672) (lf 1022405086275698708) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 7969876223440722624526) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613844508686) (lf 1135039056553410672) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5973352521) (lf 126451891093558) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 1044959919126413348) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490125) (lf 7674539171474529533974) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155205) (lf 837764097616855084) (lf 7969930273233320935450) (lf 1155205)) (node (lf 11611234443) (lf 9298185928430976794668) (lf 11611234443) (lf 11611234443)) (node (lf 14698569875) (lf 8265123247394833252438) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 5903651734897633214476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 125351036895237) (lf 6789194542823244169252) (lf 2214731789)) (node (lf 93091568007182266614972436) (lf 123153356161070) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12765696389844703002650) (lf 1144039658134372452) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 66527500640313) (lf 6124994650483552600078) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139161) (lf 1080983766262743130) (lf 14564139161) (lf 14564139161)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 15101272225) (lf 1022405086409916438) (lf 15101272225) (lf 15101272225)) (node (lf 3408159) (lf 990874391325884436) (lf 3408159) (lf 3408159))) (node (node (lf 11476983971) (lf 981879282806931500) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 1144016568389828666) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 1022431476971077688) (lf 893003) (lf 893003)) (node (lf 3490139) (lf 8560009908611962896406) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 98959536537605) (lf 7010510433512864399392) (lf 598041)) (node (lf 130303739076749) (lf 1026919677798285358) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854691476) (lf 9298194958719975735382) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974931) (lf 990879888347234316) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 1144016568860000314) (lf 7010591501604692099110) (lf 7674638256168252850316)) (node (lf 34638307680279) (lf 837768490630168628) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 1022405085738827788) (lf 15101305051) (lf 15101305051)) (node (lf 16980549869) (lf 7674539167076483022862) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214813709) (lf 123154228772960) (lf 2214813709) (lf 2214813709)) (node (lf 1597507) (lf 125351037075510) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 1130507970409906202) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440943) (lf 8191075026037589147668) (lf 3440943) (lf 3440943))) (node (node (lf 8412526037914533249156) (lf 981879282806997036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14966988999) (lf 8855446063959214129210) (lf 14966988999) (lf 14966988999)) (node (lf 1958091) (lf 124809335324742) (lf 1958091) (lf 1958091)) (node (lf 3408231) (lf 8191183113528157863958) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646761) (lf 8926461998) (lf 990893083829141536) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 981886979388424238) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110881943) (lf 8855473103149164445786) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 8191147079233580695564) (lf 1859795) (lf 1859795))) (node (node (lf 10182836929063844724740) (lf 131948912148487) (lf 8191291214212866113584) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 981883680853688372) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195735) (lf 1022401787338113038) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 7305658328797149446158) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375612439) (lf 1144039658134208517) (lf 6375612439) (lf 6375612439)) (node (lf 12027736542807803314182) (lf 1080983764853276726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 135805324288167) (lf 1022425977802244128) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522875) (lf 7674701299961603538964) (lf 3522875) (lf 3522875))) (node (node (lf 1035920284480454790) (lf 9371783753541599313964) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978771065127054) (lf 981902372551442508) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8389501005) (lf 1044959923018727518) (lf 8389501005) (lf 8389501005)) (node (lf 3359091) (lf 8191327228716233981974) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 990888685379911706) (lf 1204363)) (node (lf 15637749925) (lf 8855419034664868462636) (lf 15637749925) (lf 15637749925)) (node (lf 5839151171) (lf 125352379449420) (lf 5839151171) (lf 5839151171)) (node (lf 1958119) (lf 8559955859918876213260) (lf 1958119) (lf 1958119))) (node (node (lf 94567463469188) (lf 1135006071070359604) (lf 7969930276531855818784) (lf 94567463469188)) (node (lf 3959857203) (lf 117655797940270) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987498056) (lf 9372026976508780085344) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 1044956069225103372) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1080981567373705302) (lf 8560226106682844512324) (lf 3825475609)) (node (lf 434221) (lf 1008905280631341108) (lf 434221) (lf 434221)) (node (lf 123710025212065) (lf 828743701940862996) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227913) (lf 8560226076996030562318) (lf 3227913) (lf 3227913))) (node (node (lf 794657) (lf 138546787581959) (lf 794657) (lf 794657)) (node (lf 14027399367) (lf 1144046255204073526) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 1022425978204897318) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 8559982887014198624278) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1105927) (lf 981879282806915079) (lf 8191327230915257237530) (lf 1105927)) (node (lf 1417261) (lf 9371981911925203976236) (lf 1417261) (lf 1417261)) (node (lf 14832787605) (lf 9298140915524447191126) (lf 14832787605) (lf 14832787605)) (node (lf 16175177937) (lf 7674539165976971395084) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436088337) (lf 126452763508790) (lf 7231952429390097743908) (lf 5436088337)) (node (lf 101716973625493) (lf 125352379449390) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 9372026979807314968678) (lf 122610379350227) (lf 122610379350227)) (node (lf 113643491687329514818043960) (lf 7305586271203111387150) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959644179) (lf 1135026961187028997) (lf 3959644179) (lf 3959644179)) (node (lf 17114325179) (lf 102259682132022) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1022424877619511318) (lf 843875) (lf 843875)) (node (lf 3195173) (lf 6789095454835348815892) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1144008871808188460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504387) (lf 8855401027962940342330) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 1044959920468590648) (lf 909387) (lf 909387)) (node (lf 3375457) (lf 7010510428015306260502) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253511) (lf 102263507337262) (lf 8560036935707285307424) (lf 1253511)) (node (lf 1062946280693907596) (lf 102258474139694) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1135024762164019286) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 7010501415318493364236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 119852807847943) (lf 8191210143922015158310) (lf 1812127763)) (node (lf 93696104730989123407757334) (lf 1026919677798301748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1022418279878557708) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8559982882616152113166) (lf 2089087) (lf 2089087))) (node (node (lf 221197) (lf 1135030260460388448) (lf 221197) (lf 221197)) (node (lf 13624713411) (lf 138546787221558) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1130517866014703642) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565))) (node (node (lf 30239321546787) (lf 1080958476085542956) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966988943) (lf 1026922977675739194) (lf 14966988943) (lf 14966988943)) (node (lf 2056395) (lf 1130522267685158992) (lf 2056395) (lf 2056395)) (node (lf 3309929) (lf 990896381692985366) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10403029131) (lf 139647037456430) (lf 7305766425083811184672) (lf 10403029131)) (node (lf 62125695688745) (lf 1080966172666970158) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976631495) (lf 1080983765390327898) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 7674674273965792755724) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 8053686279) (lf 990896383974686776) (lf 1237015)) (node (lf 4228341787) (lf 98964100186164) (lf 4228341787) (lf 4228341787)) (node (lf 140202699612375) (lf 1022413881966198798) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089201) (lf 7674638246268285353998) (lf 2089201) (lf 2089201))) (node (node (lf 1812127759) (lf 1080990361923141637) (lf 1812127759) (lf 1812127759)) (node (lf 15503777987) (lf 1026943867054456886) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 138003474546720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 7969930269934786052116) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 1026915279751970860) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 117655797940300) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980517101) (lf 6124958620587021942796) (lf 16980517101) (lf 16980517101)) (node (lf 3375481) (lf 8560289131788860375062) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 8191183115727181119514) (lf 1597587)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 1761491) (lf 1135033558256894028) (lf 1761491) (lf 1761491)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154239499) (lf 5100716039) (lf 990910676015448096) (lf 3154239499)) (node (lf 12148170899) (lf 1035947767908483118) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 8855473108646722584676) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800631) (lf 5903624714399380570126) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780631) (lf 1135024762902249558) (lf 8560262142076933308496) (lf 10805780631)) (node (lf 1423205655862738988) (lf 8855464075059188760628) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 123710025113761) (lf 1022425976996937748) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195149) (lf 999920073085534222) (lf 3195149) (lf 3195149))) (node (node (lf 6509830161) (lf 139647037456504) (lf 6509830161) (lf 6509830161)) (node (lf 14564270277) (lf 963872580610654266) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 1022425978875985968) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227993) (lf 6789122477532624715798) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 1035922479140667397) (lf 6125057710773940551712) (lf 581639)) (node (lf 3020201997) (lf 1135001672419835948) (lf 3020201997) (lf 3020201997)) (node (lf 14832836757) (lf 1008923972329013334) (lf 14832836757) (lf 14832836757)) (node (lf 16175145137) (lf 8559982881516640485388) (lf 16175145137) (lf 16175145137))) (node (node (lf 11879456911) (lf 139646903238710) (lf 990906278237306916) (lf 11879456911)) (node (lf 1098979476296319124) (lf 1135033558256893998) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 1135039055815180400) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007707) (lf 8191029986742780477454) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868939) (lf 1035951066443415557) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564857) (lf 1035930175722176566) (lf 1564857) (lf 1564857)) (node (lf 1859747) (lf 1022439171270885398) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 8191048004439824875540) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063587) (lf 8264952087519248678956) (lf 99517145063587) (lf 99517145063587)) (node (lf 12249124497688531386436) (lf 8265123232001670463546) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133264657432618) (lf 1044959920871243838) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3514795) (lf 7010555464011580047382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 119855693643822) (lf 7674638256163890004000) (lf 1253509)) (node (lf 34637904994347) (lf 123151745204270) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232641372183) (lf 8486511200076538052698) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 6494001588452941152268) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 125353251864652) (lf 7010591507102250238000) (lf 14161191059)) (node (lf 31339772813337) (lf 837768491838160948) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701911) (lf 1022431474018287628) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544365527102) (lf 7010483402019495477262) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 172045) (lf 1035953265466703877) (lf 172045) (lf 172045)) (node (lf 55530505150531) (lf 1026938369496236086) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 7010510426915794632724) (lf 3277113) (lf 3277113))) (node (node (lf 56628540203047) (lf 837764093791649836) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040845511) (lf 9298194943326812946490) (lf 16040845511) (lf 16040845511)) (node (lf 1941613) (lf 1130525566220091472) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 7674728322658879438870) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11476787339) (lf 963869285229969460) (lf 8191210140623480274976) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 117653516156974) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653068439) (lf 1144034160576233562) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566565) (lf 8191210129628363997196) (lf 8389566565) (lf 8389566565))) (node (node (lf 83573018345606) (lf 138546787221511) (lf 8191291218610912624696) (lf 83573018345606)) (node (lf 105015911211163) (lf 8265105214304626065460) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 1022431474152505358) (lf 1843297) (lf 1843297)) (node (lf 1974497) (lf 8191183109130111352846) (lf 1974497) (lf 1974497))) (node (node (lf 6375563279) (lf 1135033558256893957) (lf 6375563279) (lf 6375563279)) (node (lf 1646665) (lf 1135030259721961526) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1022408385884373028) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1044956069761974292) (lf 3162439) (lf 3162439))) (node (node (lf 3288670245) (lf 1144008871808434220) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192721) (lf 1026940568519524428) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484269) (lf 990869992742436876) (lf 16980484269) (lf 16980484269)) (node (lf 3473785) (lf 7010483408616565243930) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 8191075029336124031002) (lf 1138821)) (node (lf 7046897705) (lf 8855401020266358947884) (lf 7046897705) (lf 7046897705)) (node (lf 16174948553) (lf 1026943867054456908) (lf 16174948553) (lf 16174948553)) (node (lf 7584210991) (lf 6124985642184786214924) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 1035926879268028468) (lf 990899680899006496) (lf 1155085)) (node (lf 16174686381) (lf 131948912148526) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061472918) (lf 9371972933313251541088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 990906276626694156) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910037) (lf 1008923973335646294) (lf 7674728344649111994430) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 8486484157588052852788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 1044959917650018318) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 8191210130727875624974) (lf 3260675) (lf 3260675))) (node (node (lf 6375858191) (lf 131950321795184) (lf 6375858191) (lf 6375858191)) (node (lf 5436416069) (lf 1135032458745249846) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 1022435873675477028) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391821) (lf 6789095455934860443670) (lf 3391821) (lf 3391821)))) (node (node (node (lf 172037) (lf 94561624227845) (lf 8191210137324945391642) (lf 172037)) (node (lf 3154468875) (lf 8486529189186280128556) (lf 3154468875) (lf 3154468875)) (node (lf 14430134467) (lf 138546787582028) (lf 14430134467) (lf 14430134467)) (node (lf 16175194345) (lf 7969669056758351577100) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731791) (lf 123154228576310) (lf 8560289137286418513952) (lf 2214731791)) (node (lf 3825639445) (lf 1026943867054456878) (lf 3825639445) (lf 3825639445)) (node (lf 1794139) (lf 9298240002412830916708) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 8191020979543525720078) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1026940570734198874) (lf 8560289168072744091736) (lf 14563877013)) (node (lf 4228341807) (lf 9371981916323250487348) (lf 4228341807) (lf 4228341807)) (node (lf 123709890896033) (lf 1130525562193559572) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 6789077440436839301140) (lf 3391773) (lf 3391773))) (node (node (lf 11208532131) (lf 837764092583591980) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1080966172667117626) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 1044959919931719728) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391835) (lf 7969714098252183502870) (lf 3391835) (lf 3391835)))) (node (node (node (lf 204817) (lf 1135001673023848492) (lf 8191093047033168429088) (lf 204817)) (node (lf 97318390243469) (lf 98961147199534) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443285653) (lf 9371972927815693402198) (lf 16443285653) (lf 16443285653)) (node (lf 958563) (lf 7010483400919983849484) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 1080966174076698682) (lf 990888686185218086) (lf 11879587985)) (node (lf 34638441930791) (lf 138546787581998) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 1022398488668962828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056379) (lf 6789095451536813932558) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 1080987063388209159) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515681) (lf 117653516156982) (lf 1515681) (lf 1515681)) (node (lf 107598678076771388835266596) (lf 1022407285701640218) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 7010483405318030360596) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 837764092583657516) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415751) (lf 9371927876426256826426) (lf 14027415751) (lf 14027415751)) (node (lf 1941675) (lf 1022439174357893188) (lf 1941675) (lf 1941675)) (node (lf 3457381) (lf 7010591492808599076886) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1646737) (lf 131950321729582) (lf 7010591498306157215776) (lf 1646737)) (node (lf 34637770711055) (lf 139646432886830) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748167) (lf 8855464095949909688410) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056419) (lf 7010555458514021908492) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 126452897726540) (lf 8191210149419573297200) (lf 14161240211)) (node (lf 66524279119897) (lf 9297996781644673400884) (lf 66524279119897) (lf 66524279119897)) (node (lf 8523604059) (lf 1044959917515800588) (lf 8523604059) (lf 8523604059)) (node (lf 17114718431) (lf 8191075022739054264334) (lf 17114718431) (lf 17114718431))) (node (node (lf 6375612443) (lf 125352379449349) (lf 6375612443) (lf 6375612443)) (node (lf 1026930679425286276) (lf 1008926169741606966) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726957799) (lf 1022418281220735008) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440955) (lf 990893083023835156) (lf 3440955) (lf 3440955))) (node (node (lf 127004935774371) (lf 8855274919476792344620) (lf 127004935774371) (lf 127004935774371)) (node (lf 999913480043151502) (lf 1135009369001230394) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8389501029) (lf 124809469722718) (lf 8389501029) (lf 8389501029)) (node (lf 3457393) (lf 990906277297782806) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 6789194537325686030362) (lf 1138823)) (node (lf 15637749927) (lf 8265123224305089069100) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 1144037459110920268) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743115) (lf 98964972961844) (lf 990900780410650656) (lf 95117487743115)) (node (lf 1080961228892078224) (lf 981902372551442478) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882121) (lf 9371981940512506298464) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 8191327223218675843084) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1035945570965700694) (lf 999920076306759742) (lf 2214797333)) (node (lf 483373) (lf 9371927873127721943092) (lf 483373) (lf 483373)) (node (lf 1585320401054597152) (lf 1022407285298987028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 990899679691046926) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844475918) (lf 1144046255673950320) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 7047094345) (lf 1144040757645852726) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 1022413883576811558) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539277) (lf 7969687076654419230742) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1220741) (lf 94566926090284) (lf 990906277566218266) (lf 1220741)) (node (lf 12550758563) (lf 9371972904725949218860) (lf 12550758563) (lf 12550758563)) (node (lf 14832836819) (lf 8412697199984778100822) (lf 14832836819) (lf 14832836819)) (node (lf 16175177961) (lf 6493947545257412608012) (lf 16175177961) (lf 16175177961))) (node (node (lf 3288473613) (lf 125353251864630) (lf 7010555471708161441828) (lf 3288473613)) (node (lf 101716973740197) (lf 1135030259721961518) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844702937114) (lf 9372081021903331885156) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872496543863466164312) (lf 6493929531958414721038) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1080983764853276679) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 1135006070466347060) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101206689) (lf 1022408384944848918) (lf 15101206689) (lf 15101206689)) (node (lf 3490079) (lf 8191029990041315360788) (lf 3490079) (lf 3490079))) (node (node (lf 12013854883) (lf 1008900880973807660) (lf 12013854883) (lf 12013854883)) (node (lf 1663171) (lf 8043744288718243676218) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 1022435875017654328) (lf 892971) (lf 892971)) (node (lf 3539291) (lf 7010501420816051503126) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 98964972404782) (lf 7674593220167616217120) (lf 598057)) (node (lf 792728653582860428) (lf 98964099989550) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070428668052) (lf 1080981566367072342) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974899) (lf 8191075021639542636556) (lf 974899) (lf 974899))) (node (node (lf 1204243) (lf 117656670355532) (lf 990893084231794726) (lf 1204243)) (node (lf 34638307581975) (lf 98961147215924) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353243) (lf 1022407284762116108) (lf 16980353243) (lf 16980353243)) (node (lf 16980549853) (lf 7969687072256372719630) (lf 16980549853) (lf 16980549853))) (node (node (lf 270363) (lf 123153356161031) (lf 270363) (lf 270363)) (node (lf 4765294659) (lf 126450682921014) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022424877887946778) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 8560009907512451268628) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113556504708) (lf 1008900880973873196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040730823) (lf 1008908579166224442) (lf 16040730823) (lf 16040730823)) (node (lf 1958059) (lf 1022439174492110918) (lf 1958059) (lf 1958059)) (node (lf 3424615) (lf 7231979443291280621590) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7379454317793767374980) (lf 138547391594542) (lf 8191183119025716002848) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1008908577555300398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 1035947769116541018) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 8560081960708442816524) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 131950455947340) (lf 8560226095687728234544) (lf 12147925139)) (node (lf 12416622745) (lf 1008905279020564532) (lf 12416622745) (lf 12416622745)) (node (lf 15101321435) (lf 1022405085873045518) (lf 15101321435) (lf 15101321435)) (node (lf 17114833137) (lf 990883187016384526) (lf 17114833137) (lf 17114833137))) (node (node (lf 4228128783) (lf 1144039658604183652) (lf 4228128783) (lf 4228128783)) (node (lf 98531217821732469624815622) (lf 119854821228598) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1022431475360464928) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244349) (lf 990896381558767636) (lf 3244349) (lf 3244349))) (node (node (lf 126455112851590) (lf 963864884029259820) (lf 126455112851590) (lf 126455112851590)) (node (lf 1071978770662473870) (lf 1008923970718318668) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 8389500973) (lf 5460875833932270125068) (lf 8389500973) (lf 8389500973)) (node (lf 3424627) (lf 8560262110191096102934) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 8191147086930162090010) (lf 1335435)) (node (lf 12416589993) (lf 981879284820557868) (lf 12416589993) (lf 12416589993)) (node (lf 6107586627) (lf 1144039658134208588) (lf 6107586627) (lf 6107586627)) (node (lf 2089199) (lf 5682272791614206427148) (lf 2089199) (lf 2089199))) (node (node (lf 94567664820356) (lf 1144013270325116980) (lf 990906277968871456) (lf 94567664820356)) (node (lf 3959873587) (lf 1135024762163740718) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 1135030259722158176) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147447) (lf 8560289126291302236172) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 117656670634070) (lf 8560262135479863541828) (lf 5972959257)) (node (lf 8389042221) (lf 9298167918430513791028) (lf 8389042221) (lf 8389042221)) (node (lf 123710025179345) (lf 1022418280415428628) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260681) (lf 990910674807488526) (lf 3260681) (lf 3260681))) (node (node (lf 6509830169) (lf 139646433427461) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 138546787582006) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 124809335062566) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408215) (lf 6051252714582900473878) (lf 3408215) (lf 3408215)))) (node (node (node (lf 122887) (lf 1008900883591462956) (lf 999920073890840602) (lf 122887)) (node (lf 3288703013) (lf 1080958476622889004) (lf 3288703013) (lf 3288703013)) (node (lf 14161584277) (lf 9371927891819419615318) (lf 14161584277) (lf 14161584277)) (node (lf 16175177905) (lf 7969687071156861091852) (lf 16175177905) (lf 16175177905))) (node (node (lf 5436219409) (lf 131950321729590) (lf 990893084097576996) (lf 5436219409)) (node (lf 134702322458773) (lf 1135032458745249838) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610379350219) (lf 1135033558257041510) (lf 122610379350219) (lf 122610379350219)) (node (lf 13872496543862660726840) (lf 7674521152677973508110) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6107389979) (lf 1135026961187028999) (lf 6107389979) (lf 6107389979)) (node (lf 17047216314) (lf 981886979388424246) (lf 17047216314) (lf 17047216314)) (node (lf 1876195) (lf 1022425977131155478) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 7010456383720266088468) (lf 3309861) (lf 3309861))) (node (node (lf 88255274378863047984037892) (lf 6862999537914772619308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 963872582892437562) (lf 14698504331) (lf 14698504331)) (node (lf 909355) (lf 124809335259198) (lf 909355) (lf 909355)) (node (lf 3408225) (lf 7305658333195195957270) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 5100650501) (lf 6789194540624220913696) (lf 1384583)) (node (lf 1062944631225090188) (lf 5100716078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 1144031961552978006) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 119855827861580) (lf 7969876236634862157862) (lf 10134659219)) (node (lf 93696104730988573316399126) (lf 1080962874132054068) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332690034775) (lf 1022421578413490188) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 6125039686479826386958) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214764557) (lf 1144037459110920197) (lf 2214764557) (lf 2214764557)) (node (lf 14161600707) (lf 139646433067062) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022435873004388378) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424567) (lf 990882087907393556) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 94566053494828) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040730767) (lf 9371972912422530613306) (lf 16040730767) (lf 16040730767)) (node (lf 2056363) (lf 124809335406672) (lf 2056363) (lf 2056363)) (node (lf 3359083) (lf 8191210135125922136086) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11476770955) (lf 837768495663366196) (lf 7674701306558673305632) (lf 11476770955)) (node (lf 62125695688721) (lf 102262634922030) (lf 62125695688721) (lf 62125695688721)) (node (lf 122609976631447) (lf 9298239996915272777818) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 990893082486964236) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 9060679756) (lf 8191210153817619808312) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 1135006070465986612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587355) (lf 1022418280012775438) (lf 17114587355) (lf 17114587355)) (node (lf 2089185) (lf 990888684574605326) (lf 2089185) (lf 2089185))) (node (node (lf 4228079639) (lf 1080990363332509798) (lf 4228079639) (lf 4228079639)) (node (lf 127008023044291) (lf 1035951066443415606) (lf 127008023044291) (lf 127008023044291)) (node (lf 8781695141208057757862) (lf 1022439171941974048) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178821) (lf 990906277163565076) (lf 3178821) (lf 3178821))) (node (node (lf 3288670247) (lf 1035922479140929580) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395921) (lf 1135024762163740748) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177901) (lf 6493893502061884063756) (lf 16175177901) (lf 16175177901)) (node (lf 3408249) (lf 6125039693076896153626) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597603) (lf 9060139013) (lf 7231979445490303877146) (lf 1597603)) (node (lf 3154485291) (lf 8855446056262632734764) (lf 3154485291) (lf 3154485291)) (node (lf 1794259) (lf 1144040757645852748) (lf 1794259) (lf 1794259)) (node (lf 13577312605488510992464) (lf 6789077436038792790028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961448974183116652550) (lf 117656670355510) (lf 8191327234213792120864) (lf 9961448974183116652550)) (node (lf 12550824099) (lf 1080983764853276718) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 1035953266674679908) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 6124985643284297842702) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 1144031961552699397) (lf 999920077514719312) (lf 12416393367)) (node (lf 1564735) (lf 1026919679140855860) (lf 1564735) (lf 1564735)) (node (lf 15101321377) (lf 1022431474555158548) (lf 15101321377) (lf 15101321377)) (node (lf 3162383) (lf 1044956069359321102) (lf 3162383) (lf 3162383))) (node (node (lf 15100813457) (lf 1144052852273938437) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 981886979388571706) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 1022431476434206768) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277145) (lf 7010483406417541988374) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1171591) (lf 1035922479140667399) (lf 6493992592248802672672) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 1144008871808794668) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564237461) (lf 9298167937122211463254) (lf 14564237461) (lf 14564237461)) (node (lf 132506789224625) (lf 6051252709085342334988) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 139647037456438) (lf 999920074561929252) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1144040757645852718) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 1144046255204139120) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007675) (lf 8559964868217642598414) (lf 1007675) (lf 1007675))) (node (node (lf 102264984453258) (lf 1035951066443415559) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564849) (lf 1080966172666970166) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 8559982885914686996500) (lf 3309863) (lf 3309863))) (node (node (lf 99517413499043) (lf 8855247897879028072492) (lf 99517413499043) (lf 99517413499043)) (node (lf 12248998395249496195084) (lf 8486484160886587736122) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958125) (lf 1022425980218163268) (lf 1958125) (lf 1958125)) (node (lf 3539297) (lf 7674638250666331865110) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1384581) (lf 123154362794030) (lf 7969786161343779700768) (lf 1384581)) (node (lf 34637904994343) (lf 125351036895278) (lf 34637904994343) (lf 34637904994343)) (node (lf 103367511432038939215151126) (lf 8855446081551400173658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 6789149493632830849036) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 125351037075463) (lf 7231952435987167510576) (lf 10403111059)) (node (lf 66524279136309) (lf 8043618184630142189620) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 1022435872064864268) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 7305631307199385174030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1279039888104259596) (lf 1035953267547095140) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 11953832472922519257092) (lf 1080981565829988406) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1044959918455324698) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309881) (lf 7010555462912068419604) (lf 3309881) (lf 3309881))) (node (node (lf 88858040197222780681601030) (lf 7896044227642150830124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14966907023) (lf 9371981919621785370682) (lf 14966907023) (lf 14966907023)) (node (lf 7584194661) (lf 1044959922079203408) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 7969876227838769135638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624270987) (lf 981883683739484212) (lf 8560145022098342395936) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 119852807847982) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061571270) (lf 9372081016405773746266) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566517) (lf 8560145011103226118156) (lf 8389566517) (lf 8389566517))) (node (node (lf 963853893275631750) (lf 138547525812300) (lf 990910677626060856) (lf 963853893275631750)) (node (lf 1126004372998078634) (lf 963869284357554228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018385) (lf 1022435872199081998) (lf 53332690018385) (lf 53332690018385)) (node (lf 139654890127584) (lf 7231979438893234110478) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 6375858203) (lf 1135033558861054054) (lf 6375858203) (lf 6375858203)) (node (lf 4899528773) (lf 1144037459110920246) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 1022413883442593828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 8560289130689348747284) (lf 3211591) (lf 3211591))) (node (node (lf 3825541157) (lf 8043744281021662281772) (lf 3825541157) (lf 3825541157)) (node (lf 12396644407632368042000) (lf 1035947767908483148) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1135039063399366828) (lf 8190993956846249820172) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506553) (lf 7305631313796454940698) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 8560009910810986151962) (lf 1204357)) (node (lf 11342766245) (lf 963864886311043116) (lf 11342766245) (lf 11342766245)) (node (lf 16174948497) (lf 1035951066443415628) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 6493920523659648335884) (lf 8523735143) (lf 8523735143))) (node (node (lf 5167521805) (lf 1080962874132037637) (lf 8191237162221244547104) (lf 5167521805)) (node (lf 132503030833297) (lf 8053686318) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 8855473106447699329120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007269) (lf 8191291194421656813580) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 1026938371710943318) (lf 8560226103384309628990) (lf 2214797335)) (node (lf 3959857197) (lf 8855419039062914973748) (lf 3959857197) (lf 3959857197)) (node (lf 1585320401457315872) (lf 1022399588717477908) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293443) (lf 8560145012202737745934) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850932691550222) (lf 131950456012912) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5973286981) (lf 1144039658134208566) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 124809335046180) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440973) (lf 7010456384819777716246) (lf 3440973) (lf 3440973)))) (node (node (node (lf 303109) (lf 94566925910060) (lf 8560145018799807512602) (lf 303109)) (node (lf 11611234467) (lf 8855464070661142249516) (lf 11611234467) (lf 11611234467)) (node (lf 14430134419) (lf 139646433427532) (lf 14430134419) (lf 14430134419)) (node (lf 16175194321) (lf 990874390789013516) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473615) (lf 123151745204231) (lf 6789149506826970382372) (lf 3288473615)) (node (lf 31339638464533) (lf 1035951066443415598) (lf 31339638464533) (lf 31339638464533)) (node (lf 50033349713947) (lf 9372026978707803340900) (lf 50033349713947) (lf 50033349713947)) (node (lf 139654554501334) (lf 5682272792713718054926) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12416458905) (lf 1035947767908483077) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705583) (lf 1080962874669400116) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304993) (lf 1044959918052671508) (lf 15101304993) (lf 15101304993)) (node (lf 3522845) (lf 7010438369321756573716) (lf 3522845) (lf 3522845))) (node (node (lf 11476967587) (lf 94563100639276) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 102262635069498) (lf 6107537483) (lf 6107537483)) (node (lf 1080992018976014504) (lf 1022424879901212728) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3440987) (lf 990879889018322966) (lf 3440987) (lf 3440987)))) (node (node (node (lf 335889) (lf 1144008872278605868) (lf 6494001599448057430048) (lf 335889)) (node (lf 130304007577765) (lf 981883680853491758) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098999269854691524) (lf 8855473100950141190230) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 958547) (lf 7674566187574735667212) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 102263507845178) (lf 8191147093527231856678) (lf 14027071633)) (node (lf 34638441930775) (lf 139646433427502) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1022399588180606988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072701) (lf 7010456380421731205134) (lf 2072701) (lf 2072701))) (node (node (lf 981886983751221386) (lf 1080987064931844192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1450145) (lf 119852807847990) (lf 1450145) (lf 1450145)) (node (lf 130307766132933) (lf 1022413882771505178) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522861) (lf 7674566191972782178324) (lf 3522861) (lf 3522861))) (node (node (lf 6641602578041397330052) (lf 94563100704812) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14966989003) (lf 8412724206189379584058) (lf 14966989003) (lf 14966989003)) (node (lf 1958115) (lf 1044959921273897028) (lf 1958115) (lf 1958115)) (node (lf 3506533) (lf 7969822184643240591382) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384601) (lf 131950455947310) (lf 7674674284960909033504) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 102259682132014) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122610110881991) (lf 1026940569861783642) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 7674638245168773726220) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 131948912148485) (lf 7969930285327948841008) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 9371783757939645825076) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 1022398488803180558) (lf 8523604055) (lf 8523604055)) (node (lf 17114718399) (lf 8560009904213916385294) (lf 17114718399) (lf 17114718399))) (node (node (lf 2214780943) (lf 125352379449351) (lf 2214780943) (lf 2214780943)) (node (lf 1630279) (lf 1026940568519524406) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 1022421579755667488) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473723) (lf 8191183112428646236180) (lf 3473723) (lf 3473723))) (node (node (lf 92370185240710) (lf 837764096744439852) (lf 92370185240710) (lf 92370185240710)) (node (lf 1071971074081079438) (lf 1144016568390189114) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315693645) (lf 138003609256030) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 8191291199919214952470) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 7010555466210603302938) (lf 1204359)) (node (lf 11879653541) (lf 8412697176895033917484) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 1035953265466703948) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 990873291277369356) (lf 1974511) (lf 1974511))) (node (node (lf 774698310208405636) (lf 98964099989511) (lf 8191246169420499304480) (lf 774698310208405636)) (node (lf 1466419) (lf 1008923970718318638) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1080987063925211232) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 8560262104693537964044) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 7674737355146901635140) (lf 3825410069)) (node (lf 8389091373) (lf 8486511179185817124916) (lf 8389091373) (lf 8389091373)) (node (lf 123710025212121) (lf 1022408384810631188) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 990906276760911886) (lf 3178761) (lf 3178761))) (node (node (lf 10551960982613441822734) (lf 138546787581957) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 7047159881) (lf 131949449314358) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 1022418281623388198) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211601) (lf 990876590483390486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1351813) (lf 94563100622855) (lf 8191291202118238208026) (lf 1351813)) (node (lf 12550758539) (lf 8855473077860397006892) (lf 12550758539) (lf 12550758539)) (node (lf 14564352149) (lf 8855419057754612645974) (lf 14564352149) (lf 14564352149)) (node (lf 132507057856721) (lf 6789095450437302304780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957261) (lf 125351036895239) (lf 8191147092427720228900) (lf 5435957261)) (node (lf 101716973740181) (lf 1144037459110920238) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 1080990362460094566) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466164280) (lf 6789077437138304417806) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 483355) (lf 1080983766396960858) (lf 483355) (lf 483355)) (node (lf 8523341879) (lf 1144013269855305780) (lf 8523341879) (lf 8523341879)) (node (lf 8302034753247350751392) (lf 1022413882503069718) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522847) (lf 5903651739295679725588) (lf 3522847) (lf 3522847))) (node (node (lf 1351717) (lf 94566053429292) (lf 1351717) (lf 1351717)) (node (lf 1794251) (lf 8265105217603160948794) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 124809335210040) (lf 909411) (lf 909411)) (node (lf 3293535) (lf 8191093041535610290198) (lf 3293535) (lf 3293535)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921326) (lf 990883188224344096) (lf 79791760605869320014184452)) (node (lf 1062946280693907620) (lf 1135006070465789998) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098999269451923604) (lf 9298239994716249522262) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 811091) (lf 8560009903114404757516) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 117656804573260) (lf 8560118003799113007142) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 981883680853508148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980386013) (lf 1022408384273760268) (lf 16980386013) (lf 16980386013)) (node (lf 16980484317) (lf 990876589946519566) (lf 16980484317) (lf 16980484317))) (node (node (lf 1812111373) (lf 123154362990688) (lf 1812111373) (lf 1812111373)) (node (lf 5570601027) (lf 131948912148534) (lf 5570601027) (lf 5570601027)) (node (lf 130307497435301) (lf 1022425977399590938) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244337) (lf 6789140490831622602772) (lf 3244337) (lf 3244337))) (node (node (lf 8412526040113757855876) (lf 1026915279751790636) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027382927) (lf 9298167921729048674362) (lf 14027382927) (lf 14027382927)) (node (lf 1859787) (lf 1044959921408114758) (lf 1859787) (lf 1859787)) (node (lf 3457383) (lf 7674701301061115166742) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1006739467) (lf 139646432821253) (lf 8560118000500578123808) (lf 1006739467)) (node (lf 1450033) (lf 1026922976333217838) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 9298194960918998990938) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 7010591487311040937996) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 8053686277) (lf 990910677089189936) (lf 12147957909)) (node (lf 101716906541208) (lf 1035926877187440692) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321431) (lf 1022407284896333838) (lf 15101321431) (lf 15101321431)) (node (lf 17114833121) (lf 8191102044336818536462) (lf 17114833121) (lf 17114833121))) (node (node (lf 6375612431) (lf 1144039658134208519) (lf 6375612431) (lf 6375612431)) (node (lf 14430052551) (lf 1135026961187029046) (lf 14430052551) (lf 14430052551)) (node (lf 131407143297191) (lf 1022435873407041568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309885) (lf 8191210134026410508308) (lf 3309885) (lf 3309885))) (node (node (lf 126455045701766) (lf 981879282807177260) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 1026938369496236108) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 5534662810227242549260) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 999920073622405142) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 7010591495007622332442) (lf 1597579)) (node (lf 15637815465) (lf 9371927868729675431980) (lf 15637815465) (lf 15637815465)) (node (lf 6107586579) (lf 1080990361923141708) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 5903633720499123699724) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 102263507337270) (lf 8191291205416773091360) (lf 1171471)) (node (lf 12550840499) (lf 1144031961552699438) (lf 12550840499) (lf 12550840499)) (node (lf 12691900407449987498008) (lf 1144037459111116896) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8523800679) (lf 5534689832924518449166) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 117656804851798) (lf 990910679236673616) (lf 5973155865)) (node (lf 1024053) (lf 9371954894725486215220) (lf 1024053) (lf 1024053)) (node (lf 15101321433) (lf 1022421578950361108) (lf 15101321433) (lf 15101321433)) (node (lf 3293449) (lf 8191327224318187470862) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 139646903238776) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 139646433427510) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 1044959919260631078) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424599) (lf 6125039690877872898070) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 1044956070164627482) (lf 188423)) (node (lf 26941055082509) (lf 9298239971626505338924) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832836805) (lf 8412724221582542372950) (lf 14832836805) (lf 14832836805)) (node (lf 132507057660081) (lf 990876589812301836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9731956877) (lf 8926462006) (lf 8560118002699601379364) (lf 9731956877)) (node (lf 828761849185206420) (lf 1144039658134208558) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610379350171) (lf 1144040757646000230) (lf 122610379350171) (lf 122610379350171)) (node (lf 1024123) (lf 7969669057857863204878) (lf 1024123) (lf 1024123))) (node (node (lf 6107389979) (lf 1026943867054456839) (lf 6107389979) (lf 6107389979)) (node (lf 12819308721) (lf 1008908577555300406) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 1022435872735952918) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 7674539170375017906196) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 7896017206044386557996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388921925) (lf 9298122885732774887482) (lf 44535388921925) (lf 44535388921925)) (node (lf 811083) (lf 138003474792510) (lf 811083) (lf 811083)) (node (lf 3440993) (lf 990883187553255446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1646727) (lf 8926101550) (lf 7010555469509138186272) (lf 1646727)) (node (lf 1062946280693858444) (lf 117653515976750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775720983) (lf 9372081014206750490710) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 7674584201973245181964) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 123151745384453) (lf 8560226090190170095654) (lf 10403094675)) (node (lf 1515577) (lf 98964100005940) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 1022424876948422668) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902529086) (lf 6493974567954688507918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 270357) (lf 1144037459110920199) (lf 270357) (lf 270357)) (node (lf 8338874188302428700867) (lf 981902372551442486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 124809334964250) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473719) (lf 8560027921910960783380) (lf 3473719) (lf 3473719))) (node (node (lf 56628003282983) (lf 1135001672419295276) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729743) (lf 8855473085556978401338) (lf 13624729743) (lf 13624729743)) (node (lf 1663147) (lf 138003474939984) (lf 1663147) (lf 1663147)) (node (lf 3391851) (lf 8560145016600784257046) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13624254603) (lf 98964972601396) (lf 7969849211738563002400) (lf 13624254603)) (node (lf 62125695672337) (lf 1135009369000722478) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 9372026973210245202010) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121131109) (lf 7674701295563557027852) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838921751) (lf 138546787221509) (lf 8560145035292481929272) (lf 5838921751)) (node (lf 105015911276715) (lf 1144013269854945332) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587351) (lf 1022424877082640398) (lf 17114587351) (lf 17114587351)) (node (lf 2072817) (lf 8191147080333092323342) (lf 2072817) (lf 2072817))) (node (node (lf 6375563287) (lf 126451891093509) (lf 6375563287) (lf 6375563287)) (node (lf 15503909063) (lf 1080987063388209206) (lf 15503909063) (lf 15503909063)) (node (lf 9076843046387410583718) (lf 1130525562998865952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195205) (lf 8191291198819703324692) (lf 3195205) (lf 3195205))) (node (node (lf 3825541159) (lf 1080958476085723180) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418129) (lf 1144031961552699468) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 7010402336126691033100) (lf 16980484325) (lf 16980484325)) (node (lf 3424633) (lf 6493974574551758274586) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 7158066364012550996100) (lf 119855693643783) (lf 7674701303260138422298) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 1008900882584829996) (lf 3959791659) (lf 3959791659)) (node (lf 1728707) (lf 131949449314380) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 7010438364923710062604) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174434898054) (lf 119852807667717) (lf 8560262115688654241824) (lf 79174434898054)) (node (lf 12550824083) (lf 119854821228590) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 9298194966416557129828) (lf 14564384969) (lf 14564384969)) (node (lf 7986667575) (lf 6493920524759159963662) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563877015) (lf 1144031961552699399) (lf 1044956073788506192) (lf 14563877015)) (node (lf 34638576148527) (lf 9371972909123995729972) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961617) (lf 1130517865612050452) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195157) (lf 8560289127390813863950) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 1144052852743716988) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564335817) (lf 1008908577555447866) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461608) (lf 1022435874480783408) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293529) (lf 7231844335302459260950) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1237127) (lf 1080958477495304236) (lf 6789140497428692369440) (lf 1237127)) (node (lf 97318390292645) (lf 9372080991117006307372) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443449493) (lf 9371954913417183887446) (lf 16443449493) (lf 16443449493)) (node (lf 16174948529) (lf 6125039685380314759180) (lf 16174948529) (lf 16174948529))) (node (node (lf 10805715085) (lf 102263507484730) (lf 1044956070835716132) (lf 10805715085)) (node (lf 1098977826827436180) (lf 131949449314350) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 9372081028500401651824) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072827) (lf 5903651735997144842254) (lf 2072827) (lf 2072827))) (node (node (lf 119857170497674) (lf 1035951068658057312) (lf 119857170497674) (lf 119857170497674)) (node (lf 1564833) (lf 102262634922038) (lf 1564833) (lf 1564833)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326247) (lf 6125039689778361270292) (lf 3326247) (lf 3326247))) (node (node (lf 125905692565667) (lf 810742498980167724) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386380) (lf 8855419042361449857082) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 1022431477776384068) (lf 1941731) (lf 1941731)) (node (lf 3375461) (lf 7969786155846221561878) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646725) (lf 125353251864622) (lf 990888685782564896) (lf 1646725)) (node (lf 26941189316623) (lf 131948911968302) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511432038939215052822) (lf 1008926171352268890) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023651) (lf 7010510422517748121612) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 126450682920965) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 66524279136297) (lf 8264979113515059462196) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523620447) (lf 124809334849548) (lf 8523620447) (lf 8523620447)) (node (lf 17114783983) (lf 7674566188674247294990) (lf 17114783983) (lf 17114783983))) (node (node (lf 2214813719) (lf 1035953267681312868) (lf 2214813719) (lf 2214813719)) (node (lf 11953940559313576148996) (lf 117655797940278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 1022407286104293408) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326265) (lf 990888684977258516) (lf 3326265) (lf 3326265))) (node (node (lf 88859811084653856798556166) (lf 8043618180232095678508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040648847) (lf 1080966173204283450) (lf 16040648847) (lf 16040648847)) (node (lf 8389533805) (lf 1022439175700070488) (lf 8389533805) (lf 8389533805)) (node (lf 3375473) (lf 990899680227917846) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11476885643) (lf 1008905281503756340) (lf 7305793446681575456800) (lf 11476885643)) (node (lf 11216124826914660876304) (lf 123151745384494) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8191327264458147414166) (lf 8486529217773582450784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 7969876222341210996748) (lf 7852564533) (lf 7852564533))) (node (node (lf 117657945956486) (lf 139646433067013) (lf 8191327247407931654200) (lf 117657945956486)) (node (lf 1126004372998078618) (lf 9298122882434240004148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690018337) (lf 124809334865934) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162371) (lf 7674701296663068655630) (lf 3162371) (lf 3162371))) (node (node (lf 4228046863) (lf 1144040757645852677) (lf 4228046863) (lf 4228046863)) (node (lf 5436416071) (lf 1035953265466703926) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1022418281489170468) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 5903651740395191353366) (lf 3293511) (lf 3293511))) (node (node (lf 7046766629) (lf 8265105209906579554348) (lf 7046766629) (lf 7046766629)) (node (lf 12396716465226405969936) (lf 1080983764853276748) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 7674566195271317061658) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 1335429) (lf 3441021) (lf 6789140494130157486106) (lf 1335429)) (node (lf 11879653543) (lf 9298122878036193493036) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353737) (lf 1080987063388209228) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449927727) (lf 6789068428839538032652) (lf 7449927727) (lf 7449927727))) (node (node (lf 5167751181) (lf 1080962875541815348) (lf 8560172043696106668064) (lf 5167751181)) (node (lf 16174686377) (lf 138546787221550) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1035951067651424352) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8560226075896518934540) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410071) (lf 1026938371845161046) (lf 8191327250706466537534) (lf 3825410071)) (node (lf 483381) (lf 981883682867068980) (lf 483381) (lf 483381)) (node (lf 1585320401457250336) (lf 1022401787740766228) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613844508694) (lf 1135039056419192944) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 7047028805) (lf 1080990361923141686) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 1022439172210409508) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457357) (lf 7305604289999667413014) (lf 3457357) (lf 3457357)))) (node (node (node (lf 565253) (lf 94561624227847) (lf 8191237158922709663770) (lf 565253)) (node (lf 12550774955) (lf 1026915281094344748) (lf 12550774955) (lf 12550774955)) (node (lf 14698569923) (lf 1144052852273938508) (lf 14698569923) (lf 14698569923)) (node (lf 16175194289) (lf 8191029985643268849676) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957263) (lf 123154362794038) (lf 8560036937906308562980) (lf 5435957263)) (node (lf 3557072917) (lf 1080987063388209198) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844703002698) (lf 1135032458745413732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 66528306077785) (lf 5903633721598635327502) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563942553) (lf 1080983764853276677) (lf 14563942553) (lf 14563942553)) (node (lf 8523341883) (lf 9298239976024551850036) (lf 8523341883) (lf 8523341883)) (node (lf 15101272273) (lf 1130488178931875862) (lf 15101272273) (lf 15101272273)) (node (lf 3359007) (lf 7674521155976508391444) (lf 3359007) (lf 3359007))) (node (node (lf 12013838499) (lf 963864884029014060) (lf 12013838499) (lf 12013838499)) (node (lf 6107521091) (lf 1135009369000869946) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421)) (node (lf 3473755) (lf 8191075027137100775446) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598033) (lf 1144008872412823596) (lf 6789149504627947126816) (lf 598033)) (node (lf 130304007577741) (lf 1008905279020367918) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679371776148) (lf 1035945570093285462) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 958515) (lf 7969714092754625363980) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 1135009369605242938) (lf 8560081975002093977638) (lf 14027202705)) (node (lf 31339772698647) (lf 1144052852273938478) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 1022401787203895308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756268) (lf 7305604285601620901902) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813717) (lf 123153356161029) (lf 2214813717) (lf 2214813717)) (node (lf 104465954111648) (lf 123151745384502) (lf 104465954111648) (lf 104465954111648)) (node (lf 130307766132901) (lf 1022418280818081818) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359023) (lf 990879888884105236) (lf 3359023) (lf 3359023))) (node (node (lf 8412490009117514285188) (lf 963864884029079596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027415695) (lf 8486511182484352008250) (lf 14027415695) (lf 14027415695)) (node (lf 2056431) (lf 1022435875957178438) (lf 2056431) (lf 2056431)) (node (lf 3359079) (lf 990893083158052886) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646745) (lf 8053440517) (lf 7969822190140798730272) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 963872580610506798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653084887) (lf 9371972930014716657754) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056371) (lf 990888684440387596) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 131950321729612) (lf 990906279042613296) (lf 1220629)) (node (lf 11511308765289616048152) (lf 963869282075770932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12913288357932669026390) (lf 1022399588314824718) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 17114587327) (lf 7010510423617259749390) (lf 17114587327) (lf 17114587327))) (node (node (lf 4228128791) (lf 1135032459349426276) (lf 4228128791) (lf 4228128791)) (node (lf 12027664485213765386246) (lf 1035947767908483126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805324288199) (lf 1022424878290599968) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506491) (lf 8560117993903508357140) (lf 3506491) (lf 3506491))) (node (node (lf 1035920284480454790) (lf 9297996777246626889772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978771065159822) (lf 9372080998813587701818) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7315693613) (lf 127558584336488) (lf 7315693613) (lf 7315693613)) (node (lf 3506545) (lf 990910675344359446) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 7969786158045244817434) (lf 1335431)) (node (lf 12416524453) (lf 8486484153190006341676) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 1080989262411497548) (lf 6107619411) (lf 6107619411)) (node (lf 17114718439) (lf 8191020978444014092300) (lf 17114718439) (lf 17114718439))) (node (node (lf 79174300680324) (lf 98965107179572) (lf 8560181050895361425440) (lf 79174300680324)) (node (lf 3691421747) (lf 1080981565829988398) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 9298240000213807661152) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 999920072951316492) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1080981567239487574) (lf 7969930296323065118788) (lf 5972893717)) (node (lf 1024059) (lf 8855446060660679245876) (lf 1024059) (lf 1024059)) (node (lf 15101321437) (lf 1022413882368851988) (lf 15101321437) (lf 15101321437)) (node (lf 3211529) (lf 8191291195521168441358) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 138547391594616) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1135039055815114806) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1022421580158320678) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244369) (lf 8191048005539336503318) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1613957) (lf 963864887183458348) (lf 990910675612794906) (lf 1613957)) (node (lf 837764100167843978) (lf 1035922480349102124) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14832787653) (lf 981902374564741206) (lf 14832787653) (lf 14832787653)) (node (lf 132507057856689) (lf 7010456379322219577356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288604689) (lf 126450682740741) (lf 8560081973902582349860) (lf 3288604689)) (node (lf 99517816152213) (lf 1080989262411497518) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 9298240003512342544486) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 7010438366023221690382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 745499) (lf 119855693889626) (lf 745499) (lf 745499)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 1022418280549646358) (lf 827491) (lf 827491)) (node (lf 3178789) (lf 6493947549655459119124) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 1135001672419229740) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663115) (lf 8486466146488078221370) (lf 1663115) (lf 1663115)) (node (lf 1007727) (lf 1022439173552586808) (lf 1007727) (lf 1007727)) (node (lf 3318163) (lf 6789149499130388987926) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 102258474074117) (lf 8191102054232423186464) (lf 1187975)) (node (lf 8707655931444491223180) (lf 1144013269854748718) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269854576788) (lf 9372026971011221946454) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 679987) (lf 6789140486433576091660) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 119855693643852) (lf 990896382766727206) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1008905279020384308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553499295962) (lf 1022413881831981068) (lf 138553499295962) (lf 138553499295962)) (node (lf 1139548161054703836) (lf 8191048001141289992206) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221205) (lf 1135030259721961477) (lf 221205) (lf 221205)) (node (lf 13356277955) (lf 8053686326) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1022431474957811738) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 7231862348601457147924) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 1035922479140749356) (lf 1368103) (lf 1368103)) (node (lf 16040845521) (lf 9371954898024021098554) (lf 16040845521) (lf 16040845521)) (node (lf 1859755) (lf 1022435876628267088) (lf 1859755) (lf 1859755)) (node (lf 3539303) (lf 7969849206241004863510) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9597722763) (lf 139646903238702) (lf 7231979448788838760480) (lf 9597722763)) (node (lf 62125695688749) (lf 1035930175722176558) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 9371981937213971415130) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 7231952416195958210572) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 8926462028) (lf 8191327243009885143088) (lf 810731505810817156)) (node (lf 1531963) (lf 1080962874132234292) (lf 1531963) (lf 1531963)) (node (lf 14967070935) (lf 1022408384407977998) (lf 14967070935) (lf 14967070935)) (node (lf 2089213) (lf 7010555459613533536270) (lf 2089213) (lf 2089213))) (node (node (lf 6375858209) (lf 1144039658738401380) (lf 6375858209) (lf 6375858209)) (node (lf 14430036163) (lf 1144034160575987766) (lf 14430036163) (lf 14430036163)) (node (lf 9076870068535266394310) (lf 124809335013408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 8560145015501272629268) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1008900880974053420) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1080981565829988428) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 5903597691702104670220) (lf 16175177957) (lf 16175177957)) (node (lf 3252619) (lf 1044956069896192022) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 990893083426488346) (lf 1335443)) (node (lf 15637881001) (lf 8412724198492798189612) (lf 15637881001) (lf 15637881001)) (node (lf 12470404365078690807826) (lf 126451891093580) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 62129722499121) (lf 6124994649384040972300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3154255887) (lf 5100716037) (lf 8560226086891635212320) (lf 3154255887)) (node (lf 12148170915) (lf 1008926169741606958) (lf 12148170915) (lf 12148170915)) (node (lf 12691900403601495359512) (lf 9372081019704308629600) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 5682263785514463297550) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268893333) (lf 1135024762768031830) (lf 8191327260602071187536) (lf 10268893333)) (node (lf 1024045) (lf 8486529193584326639668) (lf 1024045) (lf 1024045)) (node (lf 15101321425) (lf 1022424877485293588) (lf 15101321425) (lf 15101321425)) (node (lf 3326217) (lf 8560262105793049591822) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 139646433427463) (lf 6509830169) (lf 6509830169)) (node (lf 14027399365) (lf 1144052852273938486) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205487591464) (lf 1022424879364341808) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490135) (lf 6493974572352735019030) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 1026915279751708679) (lf 8560289133987883630618) (lf 319495)) (node (lf 3288702989) (lf 9372026947921477763116) (lf 3288702989) (lf 3288702989)) (node (lf 16443482329) (lf 8855446079352376918102) (lf 16443482329) (lf 16443482329)) (node (lf 16175145169) (lf 8191048000041778364428) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805715087) (lf 138547391594550) (lf 7674701308757696561188) (lf 10805715087)) (node (lf 1098979476296319140) (lf 1080990361923141678) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733439131) (lf 9372081023002843512934) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040507) (lf 990874390923231246) (lf 1040507) (lf 1040507))) (node (node (lf 120409073868947) (lf 1026943869403299936) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308705) (lf 1026922976333217846) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 124809334931478) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 990876590349172756) (lf 3211559) (lf 3211559))) (node (node (lf 88255274414894044227608580) (lf 8043591158634331406380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535388872717) (lf 9371909862027747311674) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 999903577525436478) (lf 614443) (lf 614443)) (node (lf 3490145) (lf 8191102048734865047574) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 117656670355502) (lf 7231916398394055458848) (lf 1187973)) (node (lf 26941189349415) (lf 119852807667758) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 8412724223781565628506) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 8191093036038052151308) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 123154362794060) (lf 8560289140584953397286) (lf 12013707411)) (node (lf 31339772813353) (lf 1144013269854765108) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338139) (lf 1022425976460066828) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902398014) (lf 6789122473134578204686) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 270349) (lf 1144037459715145824) (lf 270349) (lf 270349)) (node (lf 1613893) (lf 1008923970718318646) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 138003474497562) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522871) (lf 6494001592850987663380) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199971) (lf 1144008871808253996) (lf 30239724199971) (lf 30239724199971)) (node (lf 14966939791) (lf 1035930176930496570) (lf 14966939791) (lf 14966939791)) (node (lf 9224444023323630321834) (lf 1022439175163199568) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3441003) (lf 7305793441184017317910) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10403045515) (lf 98965106819124) (lf 990896382364074016) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 1144016568389681198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976533143) (lf 1135026961187274842) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 990896381021896716) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546404981246148614) (lf 138547391594572) (lf 7969930289725995352120) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 8043744285419708792884) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479638) (lf 1022425976594284558) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072801) (lf 7010591488410552565774) (lf 2072801) (lf 2072801))) (node (node (lf 4228079631) (lf 126451891093511) (lf 4228079631) (lf 4228079631)) (node (lf 8486466154191170060422) (lf 123153356161078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1044959918857977888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 999920073488187412) (lf 3342661) (lf 3342661))) (node (node (lf 7046766631) (lf 94566053675052) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192777) (lf 1008926169741606988) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 7674485122781442850828) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 6789122479731647971354) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1089541) (lf 94566925844524) (lf 7969849208440028119066) (lf 1089541)) (node (lf 3154468899) (lf 9298167914032467279916) (lf 3154468899) (lf 3154468899)) (node (lf 1728659) (lf 1135039055815114828) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 7231799293808627335180) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 119855693643830) (lf 999920074293493792) (lf 1187857)) (node (lf 1482805) (lf 1135026961187029038) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 9371981942711529554020) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 7010429358823966933006) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1008926172224684122) (lf 999920078051590232) (lf 10805780629)) (node (lf 4228341815) (lf 8855473082258443518004) (lf 4228341815) (lf 4228341815)) (node (lf 15101305049) (lf 1022435872601735188) (lf 15101305049) (lf 15101305049)) (node (lf 3277077) (lf 5682272796012252938260) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 1144052852273938439) (lf 2617548835) (lf 2617548835)) (node (lf 15638077641) (lf 1026922976333365306) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 124809335144496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342681) (lf 7305631311597431685142) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1368199) (lf 1080958476085460999) (lf 7010501426313609642016) (lf 1368199)) (node (lf 97318390292621) (lf 98959670804526) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832672917) (lf 8486529212276024311894) (lf 14832672917) (lf 14832672917)) (node (lf 8892402629997261095088) (lf 6493974566855176880140) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456909) (lf 963872583764852794) (lf 8560289139485441769508) (lf 11879456909)) (node (lf 1098979476296204436) (lf 1135039055815114798) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675210) (lf 1144052852273938552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 6125012664882062114830) (lf 2089211) (lf 2089211))) (node (node (lf 119859250946194) (lf 1080987063388209157) (lf 119859250946194) (lf 119859250946194)) (node (lf 12416589985) (lf 1135009369000722486) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 1022405086678351898) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 6493974571253223391252) (lf 3375405) (lf 3375405))) (node (node (lf 99517413531813) (lf 9297969755648862617644) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124496039062568972) (lf 981886981401952314) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056429) (lf 1022435875822960708) (lf 2056429) (lf 2056429)) (node (lf 3391845) (lf 990888685111476246) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1253521) (lf 126450682675205) (lf 8191147090228696973344) (lf 1253521)) (node (lf 34637904994319) (lf 8053506094) (lf 34637904994319) (lf 34637904994319)) (node (lf 103367511432038389123694614) (lf 9371954915616207143002) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 990883186882166796) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 126452763508812) (lf 7969849220534656024624) (lf 14161207443)) (node (lf 66524279136281) (lf 8855274923874838855732) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451415) (lf 999876089734742028) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114783967) (lf 7969714093854136991758) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214813711) (lf 1080989263820882020) (lf 2214813711) (lf 2214813711)) (node (lf 15369543875) (lf 1135024762163740726) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1022408385615937568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359035) (lf 8191147083631627206676) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 8264979109117012951084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040845455) (lf 9298239979323086733370) (lf 16040845455) (lf 16040845455)) (node (lf 7584194637) (lf 1130525566756962392) (lf 7584194637) (lf 7584194637)) (node (lf 3408241) (lf 8191237156723686408214) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624369291) (lf 1026919680013271092) (lf 7674728328156437577760) (lf 13624369291)) (node (lf 11879686313) (lf 125351037075502) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 8560172032700990390284) (lf 16980549861) (lf 16980549861))) (node (node (lf 117657878806662) (lf 139646433067015) (lf 1044956072177893432) (lf 117657878806662)) (node (lf 1126004372998013082) (lf 9371909858729212428340) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332689952801) (lf 138003474399246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195139) (lf 7969849201842958352398) (lf 3195139) (lf 3195139))) (node (node (lf 6375530511) (lf 1144040757645852679) (lf 6375530511) (lf 6375530511)) (node (lf 5973286983) (lf 1080989262411497526) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 1022421580024102948) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 6125012669280108625942) (lf 3342663) (lf 3342663))) (node (node (lf 3825606697) (lf 8412679162496524402732) (lf 3825606697) (lf 3825606697)) (node (lf 12396716473473078722576) (lf 119854821228620) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211047) (lf 5903624713299868942348) (lf 7584211047) (lf 7584211047)) (node (lf 3219847) (lf 7969714100451206758426) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p34780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43cc18b89bd044e0bec330829b003a2b548f487b10e161c9c0c380f5058e2bec86891a106e646ca8f4c1ff0a0e14140598389022a462e026918b05cd078e18d91e902562cac35a8b1109060cc4596833b067a292c30486d9101a205c38587090f621cac0c881e2a41712ac25485a90c8a1b1a0f1d05f0a0e062412e83ed012a413c0f183e6a41302540c451e9a41247a41988b2ca3d3482418d8b2b074604ac35a84831496182436c88110e0e1e8c25591e8a4132cac2419209165a46b4905520d81b604f2905c6b524161e843d1870b0e0e200440886d70db219042d386c6a4170e8c095910b095612e458352098baa172436186e90cc20bea903c0db01fd48163009162a4071b4437d52018d0211228ffc6ef165547f616a826d068d47ee52586090d72120c56a832b0db6204438387a3094e0e9457851f9883a107c00e51f781ea0ca48fac1d91f6147a61d68b06890747d457d91e9165a136c24151f5a3d22cb430991e9165a1a8426891f38d860cc437451f1812a0f9a241c6f3162111f6241865f08f91b5630486b70d320cac36a51ef8c1a175a8f6c7f7102547ae1d783ab003947a627184dd160e457c58851e78d6e1b1c8c791e58d6e1a5430286d48ac314c42b051e38a6a18441ba86a30aed478610582050aa1079e29a853903cd477e38587d30b7147760438e788f531c243d451db900a1e8a8ecc3b323a9475e03f813723ab0ec400e5157a2ae1e8a8e9c019027947462fc824ca39f1f2c40951cd8c921b4a8e5c5370a7200723c3c7e50f0d472640691a7a34e1b4a8e3d1ad0c021adc8d386d4a38b187440188050fbd470e89887dca38317848d8861d0e8e46fe40787dca37b0e9435b91bb90221c1c3d1880d0e1620043638645094d46e630091b78d6e1b528dac5330cfe17d42a851b3835607b28d7c5330bee45f28d6ca4b23530cac56a518fa31e20320f1c5bb235208140f18b2b040e172c1269195862e26f20f1c1e3111e18440f641e383c61bd459241e3835646a45258ad5235e078c590869b040a082c8ca8b1b0a5e17f40e791ad2366157c3a4c7490f971fdc3e551af86360c748d751b3a35217f42e585bb039e46c483f89bca363086c1378264a35f46ac57051ad8af215ec8ca8b1aa357172c2e382fa8fab1f542dc51a9911e18440f551a78d322b528d2c5b90f4e1f943ec51a384420a4c17951a1911e11ec242919f823a03e28cec5dd23371ad436351958b8a16ec8ca51998c1a2c92369c6b70da5465e40086c6a32b19fc2a851938f42203c3c051918f42463e40788008e971f943a5518d8e961f9440a41e5807e07928c5c7590e271f6c38942bf805a08140d181c8856b0ad432c82be81b3036406b866ea3130a5417d51878cc219b423d518588c2119c337509da30a42741c59090a30b0e341c49096a30700ac090806aa303068c0e3517f8d120ae2844c5330a6e0d8a83fc207040a093283ed07d06fa0dec83f507da1120e0c83e517d8d86089c2eb503983e607e481c517b81aa03ba8bcc1ff05c945de09d813d05f212f42eb517581aa0484077447188ea11c4337517380820e540355171805245aa8b7c0e3083604f28b6c5350d7e1a7c337516b81aa0ac4077516986720d0482a408d80520232398c7ff0e61459e102803f034607a23bcc7fd0ef11ca6179818d0ec220143945165844e094c126830100e202fc04751638d6e1a6419686daa2c30e7c035515f8836132489dc6c109d644ea3afc80f0ebd457635b82930d320bcc60a86d4a2b7451c2815159901e1ec28abc7071021455633684c6a24b449426351538d86089c17f51518d6e1d843b387070e1220443d486d30b6212aa8a7c5f904a1453614a82bc8a9f14cc2a7514b85fa0bfc32c85c30d9d44e60979138a29304d41795147a2621ec24b9c9731959451607a8186a2831b0421084ef22770eb425f512b8d82108427783ad098d30564088b87900a1d824b9d141195e25cc33a8c990bea19c435e84f90d9e132c89d8c6892e732c48a2914717aa450465786bd19621a3426e86b712e61b5c5c38b1f052a1a0c8a585c30bf20bec1808c15145a44ac0958c69027202440c8808722920cf4724514ba28232bc35e8cb109ba1adc8a586ce970f32c426e868d0d6e1b5c406870b0fe24504657914d0d5e0b6c5c3514d901a1c2c3de86bd090e122462286810832452c36784450bb217d42fc8357193228b429781af0a85452e2659149025e31a28a3c12d1962137434686b7064e1b5c8a08caf2292451c1838b1ea293204438387a30996305489c8c68a28f1a0c35e86cf0bf20c2c516514199621a3426e86b722822004385880d0dae45161968b86a28319cc65886b70d8e17642f185eb193228b48a0830f17a9450e1cd85a2a2831b0c113914322820c028a1c22722860bdc18a8b1f0d0e070c19ac24d066a0ada8a1c6c305f6450614a8315163d44fe35b87a10f461c2c383880110221b1c2d386d2a27b04d411084a90c9e0bca89dd12b190944e61d284aaa26f1adc36b88110e0e1e8c1d285ed226a1934253512ba256305289ac6b70c12086c36a91338b7220443eac8050fa944c6407880ca25f1a04367512b8d7232c426a83a52256204438387a3225b04bc255512b970e1a6419686d6a25313143368300a24f1314892c427085200722cec4cb097d166e2cd80690b39) (ReplayFast.packedGroup 6 0x495e33780e524ad496e2e7822d045619bc92cc423084a007292bc5cf0b9a02048e552558c0a157a8c6d18d04d5494e35c86b718f5494630386950db5493e304860515714936841853d2081492e20c844aa493051c0a98e34a48f3ddc0a98e8e854b410c7a482a520d549168008fa502e23b82921c00b001a04f23ded1310f7948a629886070d36490a401d2291005490e0ec855ea4830a0c12a47498e92099291fc283044e093a3a1c7e50e8548f60a68d3ea477103c26f84a8a473137c369446388c619ba3a3c80f0e8d48de0f88d94a34f182c2b847c38fca1f0a89cc6050ab91c463f7871100990ffe1ff9139009906c602691a7036148d63e087f7100d48ce08d806a8e431ff4390471d8ffe1c72917c9c1061227a2204c40900d51d4e3fb8752a45b19f43f5c7f70fd6194238dc7fd0e3547fe34a860507ce0f9426883650db6473c2ae47198f1a1ffc38c51c9861a0c2441051c7818a01aa8dfc4d51855469e398870ea2b31264389c04d0e261e6a89cd1390e211e663cc91398fde1e3a4b7c96b12de01aa896c0bb00d50506094806a827f0504008813e889f0a24143806a888f111c32b844e911b1b0430983ad0dd2197c25f480da33213142eb8429084e08a4112801c8fb3064428347d38ed21dc43d547cd8d760c8490547a18a0e1e568ac87a08ec31a7489c46d98fee1e522cec41b0b391b1e2dc861b237e1f4a2dfc7710ed113a63f287cc83c7078c59686d915c213a459285f30be226f41868b2a89d32bc42df880d101e20043b08b1b0a5e20543f287d903c62cb430084e9160e1b6457086b70bb20e942dc821d137a17e4363476183c62cb436c8ae10bea1b1e3638b2a8b7f078c8e38b2c89d3078c59686d915c21adc2ec85c10b7e13a42fa85f10bf21b343648b1b164a2bc44de8601043a106c2ce84c509a204ac8e4880f0f62457c8d38b1110220fc42818805064e121c3b082f3088a191c1ab852f0f7a1e042a18239078113a60f18b2d0db22b842e085bf16561b1c8ff89bd0be62c9437d8601225a2bec21084e9111947fe0f18b2d23671b641858ae0a25b2004407880d03c62cb4385c69709ca1b4a0f1d1ff03c60c3c5704483874a120a363c6bb0bb21b1c33c830d163617dc4de46ed881e134c25344838d7604d426b84aa83c746cc583812f0b8646cc58381e309ea2bec20785c10dda2cac35a84830bb212a43d0880f100248b436346ed8db22cb438586ed16211c2e8d98b070db22cb40f1870b0d861b9c37185d70cd60bea385c6b9090617642f885f915e22c944de83a507e2021c1de87810e161e84896522ba396175a914c8050f6546ce0f186d909e62cb28d6c70b101a22268d68888a3531a5430286d291131adc44451998b9a19a4262513981ea0b4a3d1d1a123651b6636c8a4a8e0f0fc428346d98db21c1c8cc87a3160e04e40f184b52352200c89c9229165648ac916c679163617dc8ca52298d8648a289cd1990f462c1c09b813903c612f489c860d245a1bd45955139a3321e8c58381370272078c25a84bd235244e4361922d245d48c67b5815520ed44e68d491990f462c1c592813903c612d43619139245f48a45955139a33246a40f187a3160e12d489c922f05ee222c44781370272472c25d86d10d6e1b0c2ee86c70ce219bc30886a4a45f2bec4478ad5240e03d47e8522d9116223c8e5917d232948ae35b85d90d8d48a6445912f0be217e45788b25137a024413780871cee0cec733513989de078a3d1c6b709061b6438387a322711b668d486090d6e120c40886d8a44f0e6c0355199890646a430486b70db2204438387a323322c1c89cd13915e146668d486090d6e078c241888f111644a4259922716561b64406870b0f62200491486c70cf22c6c2648b1115e2064418b8507137a0fc48cc91aea45317ac2ee85e3137a2c9458d860d235d489e445888f099644a63619127060244a414d829d23b14896389804ca24f1b0c2ea822b045a449a911c79d0eb71ebc3ad5221881e116a907c49b241d487e3009196a43b1804369521b8fb216e290cc5f3242f0eb48f751d58d8619b414d829d23aa131a90ac4270039223626484be83c72234583915f03c5484e3838802911b04bc44651bb8d720e942f491baa4231bcc59651978d7246848cb91b2a3db47b43ca520f883211fa8fdc6590cda1122446c6b903c6120c4468b2b23421bcc37c8b2d164a46cc2ee8601232f1e84369870b0c82465a8e6c80f0f4146ce35c84ab095216c48e6488d8dee078e4468b070d722c440c881e3090646cc37786f5165a2c9430086d9101a1c2c3d8850707e22bc28aac6c302720ecc8aa914a911b223426581e2a3d31adc36c514b8d8608b409c83009b6f018c033819c911b2c440c88483213e46cc19e910a9113482c56a44a58d86452a0f1d1b303c62c4459586b509062234444833106760cf419c8b2d15aa482c406870b0f6212923dbc60d22f912960c8905f23d241aa0f1c1e31656454c4de85eb090636dc81186c305fe0bf42e585d50cc219b42638a4b0dd22b545838b2d0d3244d425291fa83c7120c3db81e32366133c885520b8d321b5a8d0c6b5101a2044385870710021e8c90547b79656078c8d991a08e131c243db51b394960ca456a51a19622064409b81390256120c361888f11162234444910b20f212dc1a2834321c6)) (q (ReplayFast.packedGroup 6 0x8240f54b5b80c201940ce4a3596b60c541888a3496b72c9c18b89ba96772cec9748b5aa45704e409b82f924554ba637786f7172213745ba52a780c60d8a5adcb3b254e2d6c956c3ad0b392d6e5b48b3b0dee2dd43778b8d0d022d341d28191025e12ac8e687b10a0a12249568b5aa5cf1124223868506c54b9620c8448a5c346442554b3b96761bcc5c892e109c6457c5b452e19676457c9708b68a5c70cec17d52e1971e2cec5c686730de62e4496fc68d25554b7620d92d2a5b71c243fd52d981f24b5e02f840a96772cec37d52d5852a0ae259dcb3b171d4b4e1d684bea5a30cec37452cf9fd2059478a52cd823203e238ec71d0e194aee0e185f70aad2cee1878317062a2cec4e88ad3255f0cc495c52a7a54e13ac5ba92a725762e345c8868d09a206442778b5b091214143d89131255d4aee95d86c5254e4b2e27986faa593089c17d52c7852a19ba961c8030a094a9e5b492c725864a9c3408b8ea54f1b1495386faa5872da496192c78de62e445c684d109da2d6c207913f0dee2e3a962c7a9102e1b5a89fc68d0ce644fa961c4d1254e13dc5b492ad96ea2d3437d86bd17222e343468419074a04bc25587a9102e46a436989730bfa14d435183750cde15bc9568576a583178c95fc67923354af636286faa5771bbc5c752a796ea2da42688b8d09ea2d6c931c40f254d116e22d926309514ae61139188a56f08ac95ac22d23f14ace039808ca56306ec12652af8dae0cbc52e52a1a54a14122bac3750ae944fe89f84a70b5216c495052ad841606ac0f252aba27e1e8e09787a2a553122428252a789121c828f6d1ed08b54a963d987b1242644c48cd85a70da54a8e3d484a8a5431b4c94dc8112426466a2bac56f0aea16ec8f0929b03c94a7e20d8444a53b069c0e2529b8346154294cc60f0d3e0e4c1d0856ea52f183c34f85770ade082c2d2529588321112949c36308894a4610581e4a51f476c253476f86b61dbc026528d8cea14fa945c07b07c94a263b887f0a50f0b5415b46518f521942937c5f524dd4a1603b809ca507484c3f9528181b649fe08d80f8a4fb19d42be86aca4f7085c2d152798f3e1e9293bc6d90f4949d63a7870ea4e70484077527181b203ba13dc70f0e9e09ea3cac1c3056d1c860c8812f0f2903de07b87210e0549be33f854ea4db036c09d46ed874a1bb23cac4a90f2a1412935c5e9233549a633992678bd24904930d19123354956062819ca4a311942505241881e48fe1d284a6a47708542cf521b850209fc035520b81b603e28ffc12f23830e9425551bd8e1e1d3c13e51b189121aaa8d1c22105e545ae10a85a287c717241f15169869e0dda8b2c6fd0e05457635b91fe901b1b0440651498d864592394c6bb0e5144f6191913c80f700ec03d513984de4702892c6c12249203e2ee91bc900b1aec8a447ff864245723fec6b724c11fde29892548feb1adc92847ef8a6244e23f6c5f324811fa62f9923e8fcb1adc91d46ed8d721bb23f1c60323611f6e18e91a28faf1adc90547d1868645a23e3c12122d51efe038916e8a7f14bc29f455d8a6215720d9c025036506d601281b486b7009c1ad435d804e0d72044c021011103de01a80f681d3008c074409b8066026a0eec03703b9077e01b81de83b700dc0ed41b7804a06da0f0c03703c10da601c836886d700e41b5436780720d9a36bc6b70dad157e298855e8e8320143a04723900a1c8a3c1c8050f051ee640287be8e2b203c38a4771901e1f1a393c80f0e4d00063ed80008e031fbc38047398fde1ce23abc7710ead1d163b887448e5b1dc439647258ee21c923cbc7b90f2d1e263dc87888e571ee439547c18fca486a3d7c7e50fc51e7e3fb87f48ea31fdc3a847778fee1f023b7c76f0eed1e463b7879e8eff1dbc3bf47758f5e1f423b6c7af0ed91d3e3d7874e8e771ebc39d47338f5e1cca37fc7ff0dfd1cd63ff8774882f1ff420b46fd8ffa1bf238bc7fd0e6919463f686508e2b1fa432845b98fae16e220bc791082d013638b804c8e1f1c54026470d8e1e0132381c70d0099000638180008e0b1c1400047018e02000237fc6ff00011da63b4877110321b6a179c6bb05e51b6e35b86da89571ae425544af8d7212ba253c6b9094d12a635c84a8895b1ae425645418a5e15022a1c52f0a85467e01e919ea34f14d48d3488d89e62232932c20503c944be35e912ea3c314cc8f051d1844e4742903c03d240d46263619188a30308148c05175805645d28bdc02b22f545c6090917083d300fc0f441ed807e07b21bbc04106ed1ba635f86e883d700fc0f541c7805a071a261c6c10985130636084c086071b0c18144c78d82131a25fc6c1097d131636084c48b3b1b042ce409180520242047c029011d0d5629b835481df00ac07745778a6a15da07dc03d01f503fe01e80fe81fb00f407e409d80760272049c029012503e601e80f88aa314cc2a845558a6615522bac5350ae915ce29a85728ae314d42b8456f8a6a15ba0e2c02d0389073601681cc839300b40e441cb805a072a1b1c02f06c50bee36182fa85fb1b0c17e42ff8d860bfa180c6c30601154e29985528aaf14cc2ab46cf8d7a1b3a929c6b524a54666360919883cf00fc0f35089805e4222931c15d0a09498619784e524a11bf637e800080f7027403c807b0bad497e25a813ea4bb0ddc29b83530cdd) (q (ReplayFast.packedGroup 6 0x1e3c1fd53b78d0e155a1f4c0e708950f8e1f183e89fc300e401a8fe0a76b183c37442798e1e1d3c13c53b38b464ec603284a0a75f031c20553ad80be12829d5c6530cbe11229d4c12709414e9e06d919ea38b17748e24269871618641328269043e088c0539164a74b17042ea824ca7470ba41a353a18bf24e7e34186cea73b149c205539b8a4e12829ccc0e10cdd4e5e0d381c8a72b0abc07742b38422005c06c82b30a9315240e453938a9616929c8c061080a167a9c7c1591e854e36038808ea71701f409e472f8e2e1cba0efc2c7033e077a9c4c1a900ca07929c3c2990039026e036809aa70b01cc9c1c0c1011d4e0610681c8a38b47148cd43f3a3d60fca913c02f244d4dfe1c4850101620ffa9bec42108fd4dee3cf86aca27f137c89f53798d1247e4225537789b2137c62b53758d721adc63c5373814a028c82c53718162029c76a536f8712376a876d05d21da1404873536d8cc219b423f5169871e45a29b5c2250bad4da63cf8812a62f090c0e351bf988646fc61a50d9a3d2451c28341d183a2132c86c5209865a2cea86cd3170a1e1bea6b2c1d722c924b632c830092573e6c70e8927817a024a3cac11901f90fce30885d683a32cec0e8850f18b6064498b8c7526b6205c384850707da14141c4872b10221c8c409879f0ea61a6419684f70f2a1b2c493892b18e2123c5fe83f321b224b46b29209160a19dc16d83110d5a418c3e88201237948263618295231246ac17e84710baa04ac90483e4925b1b2c63890d9124e24ac19c833b125a2c1414782db059a4da4829492d97fa106449689290d860a5415c80e7087e03ac9b58a11010e056c0959329060211d42ea822b045a0d5400e536b844e453c180934f80e204f286cc92712560cf41a18345269e2c1414782db059a43649b4c31103e646f29a7c343067a0a549a782fd01aa0ae29b3c07702794d9605a80928f2b07443ca8c72a62f1bbc98b536382e23b6298bc4f3262d4d861d283be8e33489438c53558d1a1b5a38cc79b092d022638c8088a69b036c07d532d851e0b3a986c1ad06ae155a931c68d231d192e344866e8aeb1a6459d41d1a69a498c0e8850f025e15d498683270c964c74324864f22a24cb2325c7ab0f5216fc40b864aa61b2e8c1d288e589561ea440b82c08aeb04bc5f093550f5616fc35c8b3b0fb62b02160d35b1675074628782c116764c642ba9341065a4d6c40988170ea61cac384812f263a104c20a864f09560e941d488e511d2301c0c885050a0e0624247848d014e07422bad1ff18410b0625184f70d7a1e9c3d287a9239a1f0c3a9879f102e1ec436686cb16764c649ad8c91197630840c88505058219143278575194a17949868b2905b64d8a986c29515824c3416a86a9056e4c9e0d685408aeb262c3d2879f0ea6128c27b853326c215d459482db15824c36194930c8aeb0a5499342c18f52205c59d935b1922064409787ab0e5a1e943cf84a309ee1ae42ba8ca50a5e19d43f58ac10652061c16093638d5a49f42bc8cb12617184435183750add15d625184f70832262c59d87a50d7214cc2ba866f0d4632c49b0914903862ca4147867726154d866108a370bda4d822bac79f051a198414a8b2905b619dc356930b0af215d46585361894613dc20c87ab0e4a1e9c3c38c91146e30841d2812f0322021c18883bf02b62ca41ab80e7052a4614225535f874216929aec1af0cfa15029adc32d0fad4d6614787eaa6af16dc179535597c232442418c20a6a70cbc36b52638946498a325c32723d21b5c2d9864b05e54d46197860923d14d3e17d82fd045a04f29a6c4a30dde4c5a9a5c68f0fd54d26061819ca68f0c8c1108804a68b0c8c11087ab0b7e20124fac5e913e94d0e2f185eb14494d068ff8c1ca67f070c15e533d88e20f92993c1c322914c0614a925b2311498e9809263167631cc5ef81350d722afc3ed87670f524c9a931cb3b26024c5c6399263197a0cb434c86d71022476c097932789560e9460f526386621bcc65c8c8f24c64c9c6265333a2ae12aa980d3010f2a4cca99dc1d90ec14ce68f585d6a6670c3c5de4795a6022cec99b8c750d320cb436b881124260c54582829518e219cc8cd85e30bd64ccc6318a1106721a1c3ca518fa336463c36b533786624cca99ac19120d54cce18b831514224ae4582530196764c04196869926094ca692d8300a6034ca465d8673184204bc2f483a526014cc6343854ea65f16d42535323825e4c8a996c4ab0b6e0e941798ba2a65717a460353298de6133a993c6a1264b184c3745323827e408a990c06f00394c7e2f5919a995b1a6c3498caca63b04bc2544ab78c122ada98dc295044e1a1c19ac1c3066a0bea98cc6990d2632ea98bc50f099d4c5608b80f8a6270a54180531183861542987c6990f4a1ea43f588170b5a458a4fac5eb13e9473e8e79228a61b1a4c35682cd0af2073c0ec8cb10c221a8c2b8530b8a621a6c3f55309852a0bf2983c31516511c0618f8be083a30ff43c787110e020b740e882cca60b04bc8d086d6a60708b417f5301a5c2466a20bc4170e054bfe09784aaa5fb1e7c35752fb82ba05847e752f981fe481c06e82fca5ef0d3c22552f5851a0bea979c67324d54bc62ea8250a5df03d434e9220a5db047407e52eb86520c7c5384b27a5d62c9c1838bdea5d70c541878adea5d3) (ReplayFast.packedGroup 6 0x19ac21c82b92702094c05f834529394e0629985392701528629985f90caa1b3c3ae851f087219ac13c82b90b9e14e4128824d03920184032938d033a4272a4fc1511a7d52762e78253271a10e484e54798166029467c475d8bf21954367875d04f24224a3c83451ac551e62fc86550d9e09e43ae90890b9e19ac299853928f2094c21f820d29370ae40e454798cd617e432a86cf04f21d748448243087e0adca4b86f5068a51e46b650898b9e19ac29985390caa093421f9089057201a40e4475d8bf2195433485cf0dee1d741a28251017a51c42255499817a51c608f819c8ebb09e429a85330caa1bd42cd8d771ace358c6b686a928e2080c1c281150cd214e4225949b053e06fc07680eb05ce1d743c8849708a207a407d9498a93714cca1982bf2933357c29a85330b3635dc6b18d29058e2e045c4857b171951e629a85330b36358c6bb94778a6614d43549478964351dc590549785460a84685549585463432a38cd630cd614cc32a8d5d056e0a84a3854938a42512a13cc279292314d4299948f8dea166aa43c1fd03ee35e20d8c19f036151360aa814b1a0d09e61a186f504f1346e05480b119b1343e66481591a1109e62fc85cf04f20d0412642798bf219543678669288a0ac413c85211a1e5134a25839d0895343e2e7834104a109e61a08278927f055449f4279a88a0ac410782790a6a14e411886f703d214d46878d771ad635a46af8d610ab6186437793c29a1f521429a8d1b290e00dc0aa8d191a4a343c2ad837d0c3225c4642819728c952363b6870ea917002c027808ea88f17142e683e084f317e432a86cf0b9e511c13c8341049a52261589444a8c3376c2808de0a88f01042e785350a6e14841c883772896094c128802d041e031ca23946100d5521e0aa8d0ca13b34fc0a78d0884f317e42e785350a7209e483fd07f03d109e61a08278927f055c6614935a7ce187213cc5f90caa1b3c2e7823104a2520c28783db28a6521449f8935213a35b46bb8d091ad635846af8ceb021e008c0598619006e09e284ec15528f924fe84e8d1b07160e246f04935926a5214a43893f1ada34246b58d611abe33ac08780230166186413c493f927e346aa43cd77127e376aa42d4851b4607cc6ca5485840207dc6c5493f82aa24fa49ac037126a365249fc0b11a3e34946879485022624d430c874d127e1c42a29c39328a552160588d251a1e186413e4d1b82aa346aa41c5c50b9a52069df83e6a8ff01bc04e4dd79bae35b46b984fb1ad5375ea3f8dcf09fa375aa3fc50109fe3772a3ecd1f0a02346aa3dcd6b028e353a682cd1908ae34129eec5db27b951e65908b1b28ef15ec5925475963215f458f5473a2f60144a2154718a7a2c6aa19c117286551162998539288951bea368c7d0b123212a36c57d0b0231faa35c011011d51a629e8d66a8cf00e401a8d32a8cb02bc8de5463802203baa30c11b28bf19743348481079211fa045c06b0116472aa2ec5330a72516e10881c8a8b304cca2bc4d3081e12a2a2ac7750e1d514e29a853708ca0dda13cc25d04f151461cb8362a89f0b1c69454438056510aa26c3972895250e6b78cdd02a60524690941f1aa924d62998535126a24ec2bd8942a89703042055449a4ea09daa23c12900d6084c107824ea88b083c0e44dcb9b96377422b8d38a8870354a20c071239550fe33f86cea87b180434691b6a6231a1c988543b89be13545d65439975613645dc54378e26124a8bcc70f0eb645e2a1ac5f70a9d50ce06980eea8630eb41f3542f841207a2a16c0d3022e03eaa15c1a3038950a614d822b05f5509e08f80eea84b15dc948856ea847155c108854ea84304e4981541f824645ea9eac67527a9507631e8346a83702dc94252158baa08ac90a84bea3ab19b48ea54198baa08ac1169124a5fb4bf440954178d3246da0e6c20f03994c063519300a82b178c2be9286a82714d4351864b8832192aa08c11901f5449e33684b10976449c1815191a32212b2941d19b25061aaaa07c55d0d560d94243847aa81b0dd498593f7090a15dc8cf820b2817005c0f25409a7ce186aa03c0f51f4d50161b283ed07c1500e08d80fca8031dc440053ff90121ebc30d53fd80be03e29fdc6a109e247ce30991f2a3ab131c1d991d4a7f3108423d53f786ea4fd6351847aa4731a5c91c53f3897644a29f8c5f704a14fbe2c486aaa7db01c417f53eb899644ba9c3c22504524e1a9f4c6ad27cf1e7c3f047c58a7e0ee43c4c7890f891c561478714a7cb0e6c1b153e38c02177c1f8861aa7c315e4136861ca7bf180434684dd0da54f76300868d0b124f148db53db83864afe12682530502023a95ac66d277a4ad418043358bba4afc19a5145865a4512943c81510261f0c3cf85410d5a06b49434335866a1774187919b0ce629ca9e9c661056d4f269e48814866b17748cd83170ce219cc19a93d29563070c2fb824c866b0a544d68ab1044e17dc19a53d98f721f7a9bdd37b10254f5e2c4854127a21ab29eac5890a7d4f4e339867b14954f463dc87f2a64f1f0c99353cf902e1c243ec53cd887e0ad29e5c25504a206ec114801ca7931ebc30e53c7a3861b4a988c5f726214c063619300a78b470c30d53c392e632129e0c40b01760faa06fc0df01ba19ba9dfc06f016a02729dec29b04560c020eec55b03b94eee2fb8550a773)))) (q (q (ReplayFast.packedGroup 6 0xeb4915556187660072aafc427076212fa970c3a525c24b023d1c4e30f4555762f9955b844e0932aacd54f2779555e2c49555a6f650f23a4c1d90e92551a9e4c6010bb650f42c493c8aaa715f491455518cfa1624aa047b78be60eb43db554f8026005c09e53e9a7d21872aa6c013044a4afa9f6c09100e64fb2aa5c5892a9152ce2ed857b2966551aaa4c32b2a8210269b4943c880f101c20455478af648a2aa0c2db0d261ab2173c11505cd0fce29a83f2a6531b0c994522b8d8648aa8aec53122b944ce35b9132aa5b1774aa05215845a4852844c5bd21114dfe089937ea61f1adc987525b8d86496a92ec04124b944f635d913caa0f0e34a96543b89ca541aa1cd43b287152de2de94b6a28b13948a2531581a64c529d9c3a127654fce25893f2a273180c89c54178c02505a24cc38d0931471e01e91c6a98b0e1ca62550187625402a20c029288107760fb81dc83a313440e8554589ba4d6a93ec68f24f9110e1088442aa5f0844a97454d872e15322a4c2110a914de607593788557083c155539384224e4aa70c20b29c14f562ed93d4a90f16f4a43409b8142026a98bc20d262d4dce0539372a6e302cc9b849f58bba27d29a1c5dd26851fde34a87f68fdf1a543f747db8d761f6a3e3c02b0f8d4ed634f93b4a5771a1c95d5181805a4602899c53122664792aa1c16502d23be2aa0d29b282d546e14c951aaa7f04cc255553d895654ee8ab86da8283084c0a04495841a0712248c49100921252a9cc38901661c0aa9bc0c101255396342855488870e6ca7244338866110c3375535806a04243885331838a4cc40e3553383ee14f40d9c19f036554c6306863f0b820f9aa97c54b039154b610181150e2154ae2f9863e893304543548498aa5302fca7e552781724a12a92c0c127194a5e94b859aaa4716ec2e5824ca2c308548b0552180fe01f42eb551f818e085431d828aaa3b0314205551b852e00722a6c54d06c5499600d81c68347068c9325519a24a545e09b801caa2b17a41d283b8a38f04648e352c78d864b1aa89c297053247aaa88c447088a1a248bd53ad80c64eb2a87c60304cd543629885ff23bd50fe2fa943e8d074624341950b8b861b3aa84c33d2649541e8a2872d1032458aa82c4e52a09451e40487c30a85142690e91470a1154169ad91450e56205aa81c6530cc20ae2a80c0150032109c09d84c4a9ff02f4a7ec071011902061148080a9f708843ff54f9a8aa1652a7bd4c906ed4e660719398a9eb09042eb54f380220272a78c19f03b553be0138383244953b61c9806aa8db51b49e154cf816e533aa75c77f009907862ad81e084ab0e7c2fb862d0b49092e12585c304a953a602f82eca6f300440068005002e4de2a63c39b298d539e0938088a9cb152c2d054e382520bb2a70c56b03d10d9e1a58366a9bf0e541bb54dd838a50d40e454db817a023aa6cc6a109ea4c92a6bc37d06cd535620d84c4a9a70e1c38654d188361302a67c005001a01aaa66c003001601aa1a8c35106c50aae15581c8a997085c2d054c98c2215c2911c07300ea175a173c49924460b9aa63c54b06c550ae102942aa98b0d2c2ad8368811300a405e806a80db0e0c05383b700da02241fe54c3878e0f4c2eb539d873a4e72a60c37b06960d9c1ad87350ef50f561ea83dd0bad4e4e1cd9392a97f14440ce475b8e1e1d6c17254bd83d2004c04e41b583e2067c0da54bb842e083c2a85161818e45826fec155029637f2a5cc1570296331aa5bc5cf0a6614e4a43808f00c202fc0e4824ca96b115c69e54b38a821ee43e454b18296353aa57cde109fa37a2a56c0772395353e6a985011a9d528e0a58d5aa883522ca2054878b9e521aa4bd4971afa0a9c68954a1814633e2a43c2532702094291bc6191ad5350e2bd8c1699d314cc29a8b171636160458c475da90e48dc6c442798c72166a045c75d19d252b413c8d430bf2173c126944d294206fc2fc85cf295203b4075948b0115528629985390392018403294a09a8752b4a514279a95a52443ae82790bf2195436785cf1a860942a56c5cf0bf252b4a578253041a0942a57d4ad00c24e329dcc711277152b6a56804f271a003400585f90caa1b3c2e7866b04a2132c9718142a95b14dc29985f90caa1b3c674836329221d7413c85cf0cd614e484494ad017202fc12981c9053e0ae421c94ab29370444a4d54ad8bf233a42e794a900d64e3408085f904f214dc299865519d20d8ca48875d0b9e52a4335853904a6072414f82b901aa048c8e580772956526e0ab8ce319aa336c660838d0406526aa55c15719a152a6016802904a533a6a48875d04f217e432a86cf00aa0174031806906f233a42e785330a72055c9c68253127e338c66881c901aa080c088829f239610fc21c807719aa336c660949b804e1aa401980a3231542262e7866b0a6614e432a8251049a510ca4d4ce986f201a403194910eba09e42fc86550d9e173c2998539289a527408894a304a2093484481c9053e052c6ad8d451a96080c0578027011e01bc6748439006652946a954a7806a46f2a52d2250d521d6417354a38eba524413c85f90caa350c36754a1a8d603ba6a1d49d289a19ac299865502ae052c6638d5b048610fc15b8d431a9610e4150853d1aa61aa458d549d8296351a6a6c14b1a991d7613c85f90caa1d7436794a10b9e) (ReplayFast.packedGroup 6 0xc84aab943d10222e1c18588150f5e1e1c3408c150bea50fcaef83072d1e27b457488d3270d5a3e30083210526177c1f8861b0af2153c1ab83c1077216dc0a882f2ab63247c1909557287a205c38488150f5e180460a8bf90bbe0fc430d85790b023184b478503091256c2b47c4d92b634c2c615491f8642555ca1e830b102a1f0c30086f7182a1aec5058bf70bf2177c48f8c570a5e4f74ad893d4923f17e48978c150dee247c490830716024e1e95d968f06be10fc1a093870d0d5a3ea1f93cd83864f3495d5557aaae45461908693052604cc2719150ad1b08a45585557982a04b437a94fb15354dae9b595fa843b1aec10e85e10f810d36190943d102a1f0c409869305261aec29786752792555c9ee93d50fd602cc16f82dd07ee0d343b75505826613548a8d1510b65305637b86930dea1a0420d84cb287e44bc2e085f90b3a305426284d1043a1f3440a8813102e1f0c3cf87092a0a5a2c50b89f10e0f0644383568ba7aa4fbc1ab8487088954160958a1b032254142778a02ab630ed4ad89326a7df19d49f7565f8cea597aa9ec399089916ce17985b30b6e54f2b44c29305e61f6c10e89aead0f03d45035685875e0f9ab41c35708995a0627184aaacff19d42f28540acfb0b6c154567ba3b612aa4ddc30b060e26eab3cc4890a0559de2728c308e3b1c74074567589aa48fab38c4192ce159ce26594d0acdf106cb37567189364fdab37c3ad182959b61f893dcacd7193425656698266563aa74c3071499091603094e8847b08f412285d6ac63182c2b95387a70e2ac2a7dc60929f54fc611393f0a3fb17fc8fe532d85b64cb289cc58103b244e29fcd63127f1599e10d826f0475385e0ab8e16a61f04bc98756659022484c9605663825618449de95f98d4657e2b30c0dd01fd597e2c49568acbb0894a97565b86525722b2cc4f32769595e17481c6acab0ca4556565380be0a2ab28c32d2879593e27184a8a61f138c98784a8ac9b0dbc1aa564b853a04dc17e4125824a0672b24ce7702b23daab23c32b2bd95916141955cac871a8c1b954eba9d6535ab20c2210c1258fe09687fe982b0c8414984bf098a13440958c150dad58f600b813aa63b50f4271881123b64c72b1dc42109de58cc8955639863a2ab2b1bc0df01fd54b6300952cac6b0b1c358527781ea1384097922124ee12a260acc1505e558ce351837527ee58c69d38484ac5f07642af562d8b021572b15c68d243958a63f291572471589ea908142a65f1ae43698813265e2042b12c26f1b45588e03894daac430cbc8db561faa4204eab0ec26f2791586e8ab84a8ac3317842ef89eeac2f1fac3d284a6ac2b172c128561389ca2a32ab0d55f2ac212fa3fbc57d0fed58462f98250ac1f18142b0518da31a46dab06c58918f945e60ff9178ac17092c2fb81c8a3fb1604ae191fd0c3958262ed87c0a6874d0c8cd5607834e19bab02c0912ada01d426256038d4219bab00c4d1231d57fe016802b057957f62799324abf70dd43518611284957e61ba9424a267181489955f7a0aa3ee40b28eeeabeb198437453298d464ca2af9c599261557c62728c28abdf07642b0532f8fd6476c99755ed8c1246daaded5212b7957ae33f8556abd3166431f55e79e023f440b29076a67f548499f55e582b238a21b9c37328491c8626b87208e2b1a4c38a456f8c1e15baaf1c67f2bc317d42ab55df805e00b42ab55dd8d4211eaaedc0b700f557663018934a69714c49a555d784860ad2aead2230121574e2e6866ea3b30a5c8ec55d1829a3922ae7c03f008215daacac5ff2b2957361d283bcab97284c63595c983b21f8a2afc5ff0b021a3c2af53f98d424fe2ae3c5b1077957162db8223077e00848b255c38b021a3c3564a6f94ce4c2c53755c193d64c2c4f9546b80be51aaadfc3ad09d6130aaded399027556eea91863eab73108433755b780e2050aadac06700ca16929ecd3d90c3555ae2b8956b0aed24d62ed8589126a5542ad9c60f0d3e15c2ad8c2190f8156be8518ee502fe3ea2ad6c5c10baa094aad5c02d0052092aad4c015003204ea0a2c01902894cfe9cc81448d0f1a1c99f53598d264d62ad3c6a3234d569682e8ef302ca3efa7adcf5b201a05347314edf9f4605fc76f55a39dc23e940bf909eaa87550c8358f9902fe3b5aaa1d5431f9205b475655a1ab3a0564acfcf211e9205fc74c559d9c9637bc0bf8e14ab37053c7fb5599844e4c4aacbc16d1d5555ce0ec9572ab2b160430e5419a83247541804ca39972328c2be8caeab27162465953d78bb64f5aac8c15502ae3842ac7c3a509595636911808eab1705540ab8e06ab134afc0388252ab0f4f6430e5585817e024aa85d50b0601560e301861ca3a700548e955819fea054471f54f9871653e21b9c04106e600728d2d1a5095955fe06094fcaafb1dc43ee528b8b96173c2ea928aaaf7160464f5579a30e467c2425577a846168c2a75575aade01a41cd81c50aa155ce34785ff0b02157c94486aca28715448a18556aae350648ea8302aadf155ca1181c4a51f48e420784df251e2042ab6c07101214c9e2c486750bb64f24a1e826d102a4c9c126556b872a16923aac2210526076416682650e961d529e9c65327a54ac611292b0aad31f0c3d7854104661872ab3d40301fa045c15c55658bc619e42a051d98cda0a648ec84c6aac7)) (q (ReplayFast.packedGroup 6 0x4d4c55456ed8d2a1a5cb75cc87282630e2b74c4ab074a3022adcc6c12b715b9e3278649064a1da48d153018d120a54aff93008aef15dc96c8570adcb0cc4a6c41b1806e06c2653cca72b3148d60d69234a3631a448d856e38c0e1572b70c1a5045d503e347940e994f329c95c56df86820ad2b6ec6f117455b6e3788b3aadb3064495456d7865a294ab6ac32f064e29d2204c68d08115b4e1b287ef8afa1fba93ec809100e13a43cf87f7058649f2204c40927dd5b4689886d4ad9f2f040988b6cad9b0e9494756cb97be04c45c74b5182622d42b64c36f07c15b1e18589d4a6d31a34b15936927dd442e885816b1e315b169858184ad8713749a856c1864a47a2b5fc13f271a089c12856bd94be0c8453956b9817e4e32b57c4d720055ab61978abcad530cb4a96569f8c0247a2b10c26f2a1d1ca607a8728aad715ec9b5553b86e2509289ec4f326f51d7e8e6875f2279503634694018c1258829bdc3ad098d4b661ca82110b494b0e308940ca507068c0df956a994f0be491595890376475a5edc68f0bba16049414bd98bba157ca00919a97af137ca9d87e497ab1a349bd962a978f16042bd8ca6977758ac1f8915a975f184c1f04ba180ee49b2385c6010e152ce61c98376830b5aa45e3969f1776106c0c88b3917aa0eb45d083f117ae200440587270e12141c28584d109b6137424384c7175e2f6caee812b0d425364309836d08fe0c6c07880db030a025496c943097af2e84b5c96ad17b12ce6b5c8bd92d3e2eec5d085e92d522f1c0c8841b0c1a4b0c5d784ef22561bc45ed84dd2d5e1414283848707da50c403b813b01b611fc3458bd7167219cc196918ea5872e84b548bc72d722f640c884db17ae4bcc24492c2ad7701dc09d56afad522f1cb5c8bd909ba1ecc909926b0c825abab5cc6f517422f54b5c969f1776132cb548bc703220fc428387b122625a7c5dd841b2d522f1c1d69141097e2ebc27996b117b55ae6b4f8bbb2d6f134495656a585065842b4fd6a9178e135cb4f8bdb17ae1a34b528bd9255719cc95556a5ad3e2f6c5eb868d2d522f1c5d083a50dea2f5430096a4a4c317a4324864124c248fab4fcbd717420e94b548bc709ae4bfc3d4880b25e65a7ab54c6f717b21be45ea85dd17ae19cc3798bdb2d524a6cb1556a98de62f6c27196a8ad6b04bc80156adad5a49aab59c601251d5ac626c869724395abe95296ad8ce62f5ab55c41b099212fab54d15f17755a9e3428550ad4b177c26a83f10da6205440888170f0e476c38496a3877a12ac0a48506ad430e5c9e0569f8dde2f62b4ec013002e050ab4dc4ab06364b12b4cc207035207920d8c1f103615a5e3379399096e050ab4ac11f22f51c7614e8302819f043c067871ca017053c8055693812255b41168300ad23004402f80ee8ca31ae4376840f0ca15a3e1b886a4ab8f571c30d568d80ea0242b44c6a5258d48d6ab29235258159c61c283892a291076223841d06c559be1d287c0ac8f13b4b38460b8bde182ab07c6952c1d4d762f3935c8557069c15542698c0609a2a0ac67928294a1e33a9286ac8301842d24a4d8afa293493e55e98bf244baad8c57d1949555e00b822e8adf1a7c2b75505860a28f2969c4f325a552ee0d481eca86b07942b84b198b0215f458c42f3863e0bca9e8c5f52bbd4f3e0438e76a6d717fc30d524f863a293a8aed2c12802554a8a8c6bf0d4219bc2429187023a037c07c4ab986ae15e49374ab38b3a2a1e2e0912e949b4f44b3f4919844a07923e6c34f06c51ace5c391db22a116ce34294348a7f18341f2434d8c9a48fa098c131061e0d34349853f2c8e0c2c4d7453f86420c3c1a6813110222e1c0969688882f0fc42ef861e86b3180430d4131861e16cc1a683210d260a4c48c830f0b660d3419086930d8204c4a1e91b70f9a591c2fe924f09b22afc1d68535152617cc9b54131a9760a0c2f982930d260c84409875327c220445c3879f102a1f0c25186b3061e16cc1a686bb0836293429786750fd62acc35686ab05be0b742468489150e19d4b3f85e5035a009429f824d04960d6410c822905e6023c098809f082d2a1eb208a86956716cc2bc8293297617cc1418811170e0c841d6860d2a56101455984d1098e04ac9c682f304320942559c5792a560fb49e74a4dac822aca359c30f0b660d34190869305261acc48cd6412a0a2a7a359c5f72aae0c1c4088b8710261e7c40a87af0f0e0c3c2d9834d0d261a14aef8a4d2622070c95d857906be0eb455c822129f659bc095843f22561a1c15a82d505d61accad8848912312ae62bc85f706422a1cb478abf0c1a16643f68ab9277e18dc8ae55b1a5764c441cd951b24365a32526d6411499555e18785b3069a0c84349943d236e1f34b238abf249e13642cc930b1525182e30595e8aa8313748c754bb8b6613e41a69202a67304a41a3491f8c1a4ce22d9c34d0da2247c30a85b30df54f8601b803505a54e1e98893e1156116ce9c3891f064216ca9c3c321123e4d5c096834d29f6457c54f53578ce654b248fc30f123d45469ab84ae923f0d3448f8c8f069a457c8a88c72982b52ec176491f869a1be4b208aaa91a719dcaa048d1837655321a6c34d0642555c2d9d43d10222e1c34982930266138c2d9434d8642555ca1e88150f86305448f88d32b624f749ea83f1004e23441a648d3923e) (q (ReplayFast.packedGroup 6 0x4b24a10964b0cb2064462e8b2503a241e4a6d9427190f39e40ac8f6c964b2f2c5ee92b9164a0c5465c8c818bf21b3a62ecbcb17ba4b24330855918e20cb4afe8cba987330e42ac938718e130e65c6831b18122f2c5ee8227197217a41988cbb2632463c33c867b19422c942fb959903865622604cbcb17ba0eec26e84db19765b946254bcb861e32e42ac8c7127d617e41858a3296ef13cc588c3ad14391ca6149872895531a8421093f8943b106c26345598ab21bbc2ac8cb9143a0cc41878bdc943b32e41878bdd062a0c5c59292b9146515664a483bb197613542ac881123b64d024a5c11b26990eee1dd8b8c928f1bdc04b43bb92961a6404b894718e2138c55e93531022476c1dd8097128e31c44a584e309560e9460e494b9296025a1ddc097128e0eea4a6c213051524b62fc8227125a1b3a4a3c4c9128d252e3798cba92935ab465d494789d656fc37b8cb9128e0c5459249478d12557c4c28983061e2f7409c8137242a0a5400e918906720adc0dd831714651dd637980968e8f027494293028e0b057c78145978c260faa2acc7d717191046106828a877704bc6384097812e32342ac8410812f0eec64a8601012e2f2c2cb963f16ed165e04b8bcb04422aa21ddc559077516561c883768ab3025c1878bca8a871b04ae984c688231bd464943c18a5e58221ddc6ef19250b9e1e085a90775099e29a85330b41074e2f495cc81975b4440040978e8e025c64a83310dde0bf464982952dd5025e6538a1d0e8e2aa410d8b7723aa25344a486d10c12025c64381d901961a2414a83010b96173c2ea9301102a1d2c274826b0fc6583c04a8c8d06ca0fac37a84d1192630248dd8c5d22564fccb4440cb96ee2c445548097190e07643048ca7143a475498088150e961f8ca7c8c8c8133085c17640978e8e4ef404c80cb012e2c4414a83010b96074c16c82670ae50b6634481a303ca082415b42678e8e0a543448ca7277a075c19c82b683af08440e341d38e8e2ddc04b8b11052a25244a68689265230e407a84e52ace2aa4304930110261b643a9869923aa0d9422e845f0c9e103c3b082cf18ba074c16a941922520b9c96a83c9070a0e2421f8fd8812f1d1c5548609260220543e18813194e287404c8c810a5e2ddc34c86b7051e19f49ae87eb0af2025ca6486610d460c0461c85c3081e31749f583151925025e04c8c810cfa329c50e85e70e8e2aa43049301102a1f0c0d7854326ba0e1c5bb828f10261d4c3a585590d324ef48ea894b128e073c0f2918d0fc60b4c16681ef012e165c083945481971d1c6538a1d05fa0a541888b10813314ec2ac874716ee1a645548609194e287410d93bd23aa25344a4894b128e4c0440a88130e961ebc36c82d916221a2414a9329060230e4ab385cb045a139407a91a7191a178413787e30c3e187413381cf03ae074c1c585790b2a02642b983710eea0d9400e845f0196104438251a78e8e0a54180822d0b96170c4a4894d0d124ef42cc85510a9e068c8d385730cbe0d3c00e95f981d6039216ccca7143a0b64a7cc6f50626324a16cc74716ee0a3c55486092602204c3a988150f5e1d2c29d85590d32329c50e821b277a47544a58947191a178413787e304ce074c04b86112bf230e407a82cf05b2187ca7c861ca84b4ef417e82ff0cb2198414e85c30b9608b4ab79425069e00728c6cb770d322aa43048ca7143a086c8ea81cf23194f3e14d822b06054c063a38b7722c613942718c39225631723a3cca7143a4c04554821b066232545bb86992dd206b49e78c5d23aa0c5c6498c090dea17b40438c8d04de08ec39f91310e8e5bbc3f184e503b230e4b1d8c86add34c0417b8ca7143a0c445888689056e0ce4980d4292dd22ddc8ea8ca7143a2534604956d010e0c4458893011552321c0f696ecadd32ddcb748c95279e31748ea8c39240e139407a8fd3096a3f42b74cca7143a1bbc18b8c929f5708d47d553cf98125ba464a86ef0662128c9e756ed83b239729e7d1d5194e2874ab684cf279d5ba627196e8add7329c50e831316215ba68ea96eb1022476c09596e8add71f5c5bb5601a39a1e8a8ead1d516ed329eb768c93194e2ddc377832d1929329eb768c93194e320437a8c8d0dde32545bb8699237220448ed85f727d6317427196f2a3ab0ca45544ca7adea317465393871925329eb7a8c5d16ee5bc464a832d194e2c4433e894d1292475409b813923965baa8ead6f518ba2ddcb788c95065a1a6460485e5194e2c4433e8227129a2524180960123a95bd65bb96f1192a1a642718aa926a620448ed96f3825e5ba2b78c6ef19265bb6653831516215baea9687b71919329e6048ca72dd631749c3c5f927d5329e6538c8d0bbe4ae418d822719260cc45548b77192a1824a9686d50cf2205464087af270d5bae6538c8d25720c6cacc812b0d120e94b7585bd0bf217dc6498c810cf24b0440091cd095a103420792c718721a845bb952d19295bae6538c8d2b3204ac14a82270d865bb46499589035a070c64092c1101220043e191cd2aca563c2bd840f2dd55bb634484a32b324ae414a8227129a25248a481bb06720cec96a914f23a603acb4dc0710039329e95c96f10c1a25342f98949194e317427182950d8618344a685f31292329c62e8c092b3204acb7683a52d364ae2962d2c509555bc61988c94addf) (ReplayFast.packedGroup 6 0x720dfc1bf0afe26046af4ae597ce2cbc1878ae497cf0c541838be69abf2b1c18a8a4e9a7b48bc5f39505165d21c6178887093030bc429985350a72022c37a81cb0b3656c4438cdb906764af20dfc57f10e206fc29c85330caa0bc433582b7038e0194030806903ae51544d88317158e1bdc37a8aad033a102c5608191227d06fe32a82f10cd60adc0d685cf011606fc4c0908906022b1c1878a769303022c299853504da0a0c55a8ac7158258cc2f191f5130132eea278d5e9303561cab2496d861e06122c7cd6302aa52aca218d128aff15fc29a853903da14cc2c7896d03b2363c19d833d1abe26045e98be722ba2f924c0cd8b0b9e19ac1808cbb1302055c666498185e2363433585330a7219544c08d150572072c4e082331af13456a21804f29f932ee33585cf060216f412881551a1a4c54a218d2b007605946774981853e51cca4a496d8b1e15fc29a82f10b9e19ac2de8981030a32dc4b4830112da093484481bf19570c54591496d8a6a0c5c51849698b9e19ac971458f8a6a14e40f6853301161bd4ad8859b1b2a36e40ec833b14625894658457f85e219ac29985350caa15fc2c7896d01161bd451889691962166c15b826f28aa368a2c7c2ef0a6a14e40f681d90b1d25b629a8cba92d314d451883051645163e1998d8e8aff14d429c81ed05e214ccad8918d0dea34546c68d8f04060cec19e8d8b1abe02bc088858f12d2264c6548997197e15fc69e49698afa161c4b4896d1a7a32aa2c7d18d0a6614d44be897f193e32d465b858f1a7b0c348de4d158a6a076465dc30f196d0bc629985352af60ce4178963f246e4fe418e8d8f1a7a0bac0909445197634541538d7ea7f30bc4299853515762ad42be8ac4a46f0bc433585cf06720bec299853517a606142be8be49a7b0bc4ad883390a6a17141a085cf0cd60becb07963f03b234f445d93f90b7a18fc37a8cb7061a0c245188b23284e100c91b563f85e214cc29a8b85171615f45ca560f85e214cc29a8abb156a15f4b074d3d830a076453b42f18cd6173c19c82fb068255ec1a193f90a6a36546d18d771b7222ec12d8a7714c621bc17882cb1ab634f406d91cb00e255c2b19c5330a6a2aec560857b1569583e65a8b9503b22b12ae9d5d31ad156c68c685330a6a0eccad88cb0a6df4dbc1c6838b1b9d4dbe9b78de0ac1314cc29b9450aba7357c2ad8d76a28f178c33c9147258156fe1c3838d1b7d55ee29a8539285d55e629a853709de0dda142c5bd0b9e52a42e2806b050a54ac91b824c917722ec4c081d910e155c60ab8ce29b0714f46c154f9a42a35da927d24f15c952b65cb8ad706122d029fcc535042e173c33585330b3616849fc806707420bb437a833905f652b437a86690a6614d432a844b0562509c51e8a3b145628c44d8915d13ad53b6a568a3d061e27a2a56c30b062e2f9aa34c3a128d14d069a08d0782a605246835469842a099aa2ac5330a7245129ffc2331ac148be9ff922ea84f173c2de828304994ffe189830d15c94fe62998535042e0e6c2d053919992358411a8d5ca68348f468453298742099a0f3c20703cd4af62de85cf049a4af46d1530380c601841334d859b3e361411a8cdca6030d5c22552bd8caa19ac15b8db11b120a8411989c0a46f00b42e785bd04a206fc060806a88db14d429b846d06ed4856a348d5ca3eb180c2ff8abaa3bb018c030859ea3ab0fc4510518d8a6a46328d3c4d318cd46368c685890af632d28c6c5330a6a55ec6545145841a071a89fcd77246e3582896cd850a7a3702893c0db29593f662998535272132ee5968b1d0afa2c8a65cc39d225932b6820905d046a3922653c3111121328620c9200992b135c2554c93881e44fa646c5e90ce616049ff926a98e304fc09d841b002655825edc67317b5165e1d685968c1f183c34f95ce98bb0e4c1ce83e09897428c2ad908c9813302426c84df18b5302661b84d5185922364468c0918965adc65e4c4ba2be13441d6859d09ba323a622c1a3049506f62fb81bd2a9930e605d8746983b00f40208484981322348af92bc95531984abc488d89a222343798bc909b62ec4210912b2c66061455483650dde2f7c59d8a71076632b4339860703b215843e4921324d62e8a554caa922552236198888c97bb472c3608689083619ba446cbdd29b2223437984d1264a0eb432f84c7240e2cec26893b509b606446048c1d02fe311459d8a8f03b230e40f5806116b64a1476c4c39a092506c7734c1da76a311459d8f9b16b607ac8fa8a8e98130ca4547488d8de61344992888d0cc2132c64792c9062e286a5eecbdd29b22ec25eec4db17971bcc5e44b8d8cbe4c92592c3a7095d2af604780930be6488a519c04129d9261605b8983848a0d1a4a4c32d065e297a1ddc4d709ba31e21d9cc1d17962f742ac8c7107760ecc6048949066232ec55e8b8d0c1207448b188170e5606441d684ef1896451409594d492932c945198983010e25224c1cb2517962f742ac8c71130a260cab69418929330241d983bb03220cf472543b3964a28cc1d98949062e32e24a4c6ef12910ece5e58bdd1306156463889851872449c5928c5d2ada02441d981d1098931765928a33010e2f2c5ee8c3903a239da61ccb2514662f2c5ee855918e226144c19571181255b48ee4b2597962f742ac8c710776302461c92b9171a))))) (q (q (q (ReplayFast.packedGroup 6 0x342468f8d790d5218fca1347919a963464299853500661264354809712ca25dc37c88708933336c9df8cfa809b0ae4063804d0f22126468f8cdb028e45e46a94d4b8b9e14cc2de85350a7207bc6a5820303fa07dc6be8d8d20fe071a6a5c1ef0a6a14e46d881f503d2365268cc7991a320ae40638153087e349268cc7990572031c68c8153087e344a68cd46f0572372c06387992c124dbca3b8d19087e347a68cc2b90152008406385330a6e1aa46a5843f22b200e468c546f8572031cb04946f02a651f2a3bc153057151be063843f0f31509e4ba887112c5362610081f903fe3624a448db08f330ae43cc815719b94fe6665948919a11e663cc8d21857205546904799818e58242e285cd0f320de4a21932180820f9291ec14b1aa91e6691e8d5487f70e241fd8799092548f60a582b8a47702bc0548cce9b2300e401b8d909b97044c6b3c1111b55342e05894a09a13008c0128d0a99d33784a5a8dcc8573031c68482b91b9602dc2e285cd0a6614dc0ce852b0a36352c1f04b219aa6356c3548d46963f14d46748b2110e2162458f42b9a47634246b380c7247a33f421a960919f6339468185c50cd616f432a834506860ae431f8cf3054651da91ec43f19f948ee69880c69b0314cc29a8d809a13031c6b38ceb1a1234c629b853327c93426b048d09087e35ba684cd09277e33246989527247934c66b593bf199202b46848d77071634c46ae81fd004a00ec01785c50b9e16f46b0913f0c7e4e44127883f2476449c6948103237948ee9a08cc89a6335bc6bb8d311ac658242998539086a35b4354923b1af24c5c1bc92a7a93e332291dc5c50b7a44fc31f83b29a63522468493bf1a6148de10b9182964314d45908ce899ab335404b51f58a3215fa8e5c5330a6a18ec91d518d8df206726e5c5330a6e019c1b14d358a6614dc6a54d33867a1ba222acdcb08a734d422984551a6534d66e384591a6945e629985371fb301c4953808e9b8700f406d918c9acf031cb048d668a27144c0628dc1824e06726d2c5cf0cd6363e19e82fa9b1717142e683e49acf025406385c50b9a14cc29b83e51a970e3c1b14d3182b2332268bd315090133d62e283e68ab30e4c23640c79b82031c8fa85591a96031c2878d311b851566063850f1b1d0e0601d9320818f362c68b83811ace047c06385590b8a17346d243819b16345c67a83809b8b18f49d74dbf824636f61ce84a09b4b06746db80c5016e55e41f24cf59b16345c0ae81651a960de467a45598ab2370468ac6ef099d3356299853528dd15662ac8cd50df614d4299859b1b8a37049fc8d151b7e359c35483431b49365e9df83e48ab3156466ac6f5099e37022acccd50a6614d42ac859b1b8a1bec6e08d151ace3f641a280c51b2e18646de4cd59b8233542674d818c6e166a66ac08b1b82171429985bd0a7245e468a8d67124e33547ec806300c2031406181c71b7a365c6c0823513da0fc450882670c7d3f666c58d17023e52fc0634d158116362c68b815719aa34547ec51798116282c8bc8cd5010e2fda8bcc08b22f2249c6b351799242362c68b94431fb3052c6a54dbb8caa1b3a063cdc11b86362c68b9237018e10e46df84fd1ace15fe08f925486db0b148bc40c79b8648dc9fc8d8b1a2e1974334866b0caa031c2a1837919ea509c1b64379807615fa1b6c0951b86362c68b802b0b8a17341f58391289e517c8e3816d1acd031e9fc8dbf246e370c6c58d170056197433485330a7236ec228847f183a11ec08b80d3079a0db48e58cf50066133c045953719aa0084050948f238e071ca668d671b02031c7ec81131b2e37140fc8379286d523e03086f50815509e0b68b5b1acd36ee6df944f1b76114ca1384cea8e7173c2de8252a84f022ca9b942719a9513e29a85370b29509e4fe808717d54fe66c584391a2d48de6c58d170b8a173491b8d67023e067405b83e6a5c702dc0ce52bd81a600ac01e91cb0b8a173403783e6a46f370c69881631a9534c66c58d17005605a40b68d3119ea00f48934d8b9b1648dc2928dc0a46f056466a80bd01ce19a432a819d245f049c22551f58a4a359a8c6c5390a6e00a4b4d4d8f82c6370a6c5c1551acd0e0698a8d3086f30de4adf838108da36ea6bcc66b0caa0ae49c04d5f8a6614d413c4be79b620a846c44981814602bc67848718afa15ec1d942f197ce05740af8ce6837f06fc1788871063e0ca453b4871837e0c6c2e7866b05f50bc6178866b0caa21c44c0808b13ae51544b482b716820c1456b4981972e21c44b48b4113022e44141830d13ad260643889690a6a2e2c53186070a662e145cb85e304da0bc433586550af618743f087772aca06b415b94ac90e314d45c58533170a26045cb8b950afa357c4388da3037e365412d8a629abf459c6af498190e2022c37a89d7172256c46d1826f14c521c6299853510e2523c5cb48718af235e20dfc533037e2e144c08b970a6a2e2c5ca857d10e209e46bccd791abf0bc42e7866b0b7a19546af4d798a6648d45c248718a6a06fc5c58533170a15f44c08b97246a21c24c0c1bf05e219ac29985bd0a6a14e432a808b0dea1bdc4eb95b10b362dec6dc833b067a21c436789811b4635dc0e382b9046e01a421c8ce3292651826afc24d056e275c1898ad6997732ec6b14be79a5205c4675457f805614e429b807701aa) (ReplayFast.packedGroup 6 0x3ae401b8fb7041615142a38fdf1f5a0edc41682351f8202e4145440187d20e04713883f010e23a21eac3e90702389c01b8fb71fc246042008fad1fe2079c4b088e90a7a0f543e68fde87d30e0471380b5006e3edc7f085f30bee10047f883e907220f547f281e711d10fa605a85f700663ae47f087cd1fbe06a47f080371f6e02d42f985f708023fc41c08e2703ce0edc4744381816a00cc75c80371f6e3f841e68fe507d209242f985f71f5a10047f881e707022582200c20b072a15ac2cf43e980664d9475c43d587220e3c7f283b71fbd0e0629e833f9fbe0bc61c787cc83530f347f240b580663ae417880bb1fca02d471380b91f82018401b8fb71fc207940f581a3035215b42b58fad049e3fc431f8235107e079e0f386191f810bc67f08d3b00663ae469c83dd00f5079e01b8fb700663ae469c8d3b1fc2079cb4c83d483cf185401b8fb700663ae410380b90516091c7138157068a3e9a0efc25d04ed06de30c838b04f50666030806528c6023208ec42d087a19ba08bc5bd1b75011608b80450a5604720a0c04d06ae19a432a8444823b045c04f8dc1008a19543348117009a0d5c2bf844a808b01141a28116808b011404f947f28f233c40538d9a822f0114021811d008a549402280430282045c1788d3e828305040228011270505060218045023b027c6b580a728fe33aa08bc0290a7214dc1c04045808a02ac08b814128be513c0cc8d991a5a02ac6ce8457023a01320ccc141022e517ca2780450142010c04f804d06ae14cc29a87910332079c19f8d2919d635b46bb95d31ad2115c61f9215250a52249a0419982821e4408b945f289e010c0f38199068a358c29a8d6d1aee574c3548b888333079c1a28cba828305040224117808a045c0a0c0ad008635ac05583451b35045e0268117008a02ac0508cf1079a366469683d11b42116408ec0852981045e1a28045015602840218ceb1ac20f441e680430f22079cae98d771ad200ec694839d013e01341ab865d0cd214cc29a8d73090a116461f890b242a05041068d79024632e2022c04519ae010c664811d1982029408b411d808633241e6811c808b33140228199036e05fc66041b78086506c664419982ea331a022c0450086332467081b70332144466e41b7809a0d5c3348655245d06660218cc9013e067208eccd90166045e1a28cce808b011466c80b3199e010c1a28cc881a7047ca5f404580863324069804506ca17142e684d107d5034e0218cc9198a0de46638175008b47d467040438152028c0218d1b1982011466283d102d23382022c0a900861d7468d879119c6028c66081e7199a0f3466b855b01a600ec893804481a701342998535005a256c29e8cca808b02a402180a31982346c66383d102c63382021c0431302342a021c04d014626040218cf706961d743c88d030a7214cc98b8ced0a7a00a4023809f008a00f4069839d023a01ac1ae82070ee633bc3bc94c481a700a44c085390eba14cc98b80a319da010c022803d19ee01343c88d03008e027c1ab86690caa034c0cc8cef040e01ac08b83e919c90666026834b0a7a53143bd873506b9034e2008403014626043ae87911a06066466a4045814633dc026875d0f22340c29e865d0cd214cc6738045073a100467d848108ae066461a40458146339c026875d0f22340c29e85330a6a011467d945f08ae30fc2ad81e719dd01160518ce7009a14f43ae8045013e14cc29a81e719de53142ad877d12ba1cec0a081df19e5010e3ae80a313021974334944f07220f2467e804308fe147431e944a8087028c3ae8981009a1e4468185390a664c5c676853d289e0e441e48d0108a2010c023804506ae19a432a846d19f613f42258493022e034c077879d2a6e0a7c3998231036d2606037809f01391e461cf91ca8ebb02bc05889812476366c24cc06f27050ae667e815f1aa9031e2e685c526410136063804d086a10ec690404d818e34c424c804d0eba126466181f70f22013415c957b1a1a054c6664cc38f220ae43ccc1551a491d763ae85330a724c5cabd94848f23126402694890ebb55ec3ae4499818e1e6421f84991a3e0ae406381471aa61e448bc8cda8f23126415c81531a3d126615c84990a02031cb0485330a6e1e441b18063028e353c0a9938d19b11e4615c8499018e1e64b04843f28f9126602680c70f3258249b7849919a20ae408982d50a6614dc1b1843f0f2233e4661943708a2341ca018d049a0f334408982d5198650dc033814708a2341c0a98cd708ae4d346624d079a0e331a67cc0c72c121264674c5c50b9a365a661c023004a00849fc8cc299a355ec6c84791818e582415c809f1a1651fc68d44999a6a031a026c0c70f3258249b782b90a6614dc6e58d4b1a3201346f08ddb19c65184058843f1a4a0d8c011838f1b9a00e4a1b8ce91b86051c6ad404d818e1e646a58d190572372cb04936f0a6614dc21f804d1b5636a46688d130a0202c40118363071e369c01c943708ae34bc0a38dc31a8d013606387992c1210fc6848d4b1a320ae46e5936f009a00cc3c884990a0233649df8cf8809b1e64063843f2c120ae46be8dcf1a3e336c0589179009a051c6a74d7d8f32031c21f96090572063c6be850128fa33648bc947a9afb1e64063843f2c120ae402680b11a164efc66c4d098b8a14cc2de85350046)) (q (ReplayFast.packedGroup 6 0x154c0f3801f0fd2222c2fc94a9044e0c1c46241e78fd2007c445801f0622210200fc7e90aa606a412c81e700b2015c014802d00b61004176801f05160cfc4af883510fe09bc16d90a90472398219fc25903ce19d419f845904de552c410445980b601641768029005a221c41e81af05b608dc727433f80ae096402d828b03ce1b54409879f00b20bb4195868d2792221c41e82db067d007e200813103ce0cac3f48553003e17e4ad594a904da089c40e93c908b110062a987ef080217e466b44018aa6007c0f386090fd21a3402d825900ba06a42d2882b00ae0a2c4178401005200b433a85db0b1242bc9f48e6b054211b2417c259116520ae12c88b304da56ac0f3826f10491fbe02d825900ba154c0d485a50d1a1fa40f3801f005600b440e87ef04da09bcad58cc11052208433a8589064a555415082a31ea9207612c88c3060e221a3f7c55303521fa400f87ef08b20c1c43f47ef8d1a079c30486750bb616249e4861d27d20c943f088730eee0a842a047e984b2079c304801f005600b41868ccd056a0b543f4868d0fde22cc20088250cea176c2c4826f27d11fbe12c81e7003e0cac09888c31052587422c47e9999a0c34420830b1189154e00f8553199a1fa22a9c01f1122154c65388428aa7007c4c7867704b2261c0f3802d005e1fbc4b385f7103a154a40fc26d0ce120762bc9549116d1fbe33b801f2a9622da338c26f2b56210a12cc01f0dea0964015802d131e19c44488689229a30fa338c01f0ce11fa645b88c70262263a338c29f194d0cfe33a802d192642a429e86ac84b3007c014802d0dea1fb442141438972050a0f3c25903cd0c36015802d2dbe56aa12cc689005600b48a6884d10a204c443441e7803e21ac0f386f510c5079e425801f10d606a442e81e7035e207c2fc83072952089c42841e78fd2185400f886b00ae00ac014802d005e017442a81e71c023d3c1db8f511ea6148420541e78352217433e82a327ae21a200fc01f061a18543629202803f079c47b8981003e0c342ee8601119e0cfc8cb8133062a22f4666887483cf007c34281e7086e23bc46588d883cf457c00f830d005600bc22381e7090e0cfc477868526d2236200fc30d003e0964338919c84b3007c186860111ee0964b66919d0ce624ba12cc98124d619cc489401f861a2004898801f0ce2190433d898111ee46e43f78325103a22fc6668878803f200489888090f5e0c342ee8601005a00bc00f94e50d0a577c2bc898111ee17dc30e87ef04de2074417401f803e20048988259130223dc3f786d51136207618686d50c02228a3f7c30d0c02215cb66885884b3200489888090f5e1f0c18685dd0c021adc344884b10fe222c2c493d5287a187430d83b504b20f0200fc4f910561a143f7915f100e1e7c40487af061a17743008615003e2164497881d11d2236c34684510c3a186c35586ad04e209cc1f78115286d1fbe41586850fde200489888070f3e0c3436a885d2aa221a23f7c30d0c025b3441586850cae194c40484e91136126cb2384ed08f60d9445a88ab0fde22c2415c80122620c343008981105523a64009131061a1804474482b91ee20ac474c85912021b54451482b900244c418686012d9a215c36a889a861b20ac47488870cf60c3493588012262218c36a88b291d320ac4318609061a1a24474898111ee243cb66892891d320ac1d986730d1a1a244318609061a1b44016802f128249ac49188010af244c4a7286d312be136447448e78626207a415c82b11ce0c5c18a882091cf0c5c662482b805200b43f647e98d1a21a2186c30d19a2239c43a882b005200b418487e91179335e11394a899a30c346688cc5805200b43f68cc5104933461868cc511650c366688ccd061a22f2668c31310e93336015802d198f1a248a64cc58d1200ac014802d198a04c48a688290fda230a662c029005a0ecc3f68840998720543d783589983210c0d488349977180430e48a38d2e1b4c91c84d9113e457c4514cb98d1257fa649c029005a00bc8588e6f046a436a61fc8c7026222da4c0c02b005e106424d844a91ef00ac017841b0992113246fc6012d99232e33a802b005e111c26484cd119e23dc64985e32336232c404841909d2112cb2384ed0ca6237cb69847a92c3112c20d84ce92bb00d407b495b8c924872491c68d005600bc33992f3100e20043cf91cd0d5646c4243844b081a106c20c96751201242e26a962a91d315e42c4857d121e4c2c9e148db9252162449142a7854e3d9a2abc5ef0aad20fe297922c906f08dc85647cd80b200ac017805d0ca61f32416c57929c91f3632f86a10942112a3cec17902e23e9a3c8cee302ea3a9a3aec66d08991cee329865f08991cce336844a8c5f3fe49b18f9a8c5b136ca03459f9e8e5744800456da49a42822b5c6a126f911b611c882088b323040d488c6880322ac0d488b687d3227c43d82db125d0f5645b889105b6263a1c0c4f326cd0cfe46584df119d079e015802f0936111a0d4c67f27a102d605a8fe1035217bc19f81e71fca00dc7db83e9016a06a42f791811f5a0e0471383b7105a236c11a853d1f8218bc7f841e7806e3edc1f480b5035217bc8c08fad0702389c7f083910c6a18b43e68fc11fe23f7c11a853d106d06a60198eb91fc206a41ea8ff103ce10021eac3d507d20e0471380b50066) (q (ReplayFast.packedGroup 6 0x4b0a38ac6770e291fa633b93588e9319d49eb4457848654a2065c0cb24d5003e01d804107c613443e687ef001e13dc1d683e50c1a184422b886512224f0c19787f5102620443a992130e924fac4c44749865e1d24323933b16751d2693588ea88af1fbc007804100760f8c27b83ad07ca184422b87491206216c49e87fd1022484c3f4919d12a11fa648187fd102a13a43f4943f126d1fa6aa388a68e9300ec02087cd0fde0f8c22b87e909a246a44089213233a205c384912f0e9223ea3f4c7ef008200ec1f1800f09ee0eb41f28611121a5ac440b870909a21fa222bc7ef001e010401d83e309ee0eb41f2861109a2190422b893d243a205c38487e98e92238a22bc6470fde003c22b890310b61ff419788130ea64cec45344578c821fbc007804100760f8c268921d102e1c2422b88cd0e930fc43a444578c82010401d83e309a21fbc90e88170e121344028804f033a010401e819121163e9422b8504801f003c8a087e8901f057c75b400fa2821fbc01d804107c6134449088d7001e2514306880f127a0e9442d832f0fea20448ed92fe801f00ec02083e309a2003a407c6a32b9d003e001914112420034005800f10b6203c49e86112c85203e19785df0c020e9435b85310fea205440787c112a2086caf488328f7b58ac3de93d48fdf255c3f781910c220144027803f033a22ec82647ef807601041f283ad12ae1fa6028804f007600f40ce9243032249123e6c5bb0b820f923d8c16b02fa3e823aac1f324ea077a3a4c03b007a3f8c78681650a0d1ac672490930ce30edc841465182d6059c75c4555800608aca8b455381b64ff494243d787be0f5c2eb42bb8d120aea236c11b01f203f423c80de88b336dc25044018bb617745c1435d86960dec1ae43e98042028438143d5aa6e023c1239222861b01c425a813c856f1b0c14a9412854f018c03085a2851b1a3434a8c6a84b30e746e241e78d2212249f741a98b02157cae186ab0c3a0d640a2c1f307120454059943681f7097c12e90ce80bb3bcc775825b1e01016e1f886ed09a647343d8967880b300540a2402f8d120ada016c109020e43ea015c68905320af2014c3392591007e76b904704ba414a002c003007a48ca001c003000a0a3465c400580b20012003c5bb0b96094a002c007000a4b0402e4007800600a444a88c50d26214400f88c9005a0b5402d800703ca001402e86790a5e1ad4344802b005e202440384e90f3e1facaa9840d030a56cc2bc86b1090e112a016c003005600b415a405d80520164462802900b22144017800311824aec414802d276e17bc461826f0c061a242aa8579000a19cc8e24059861e001202bc673076500a6666800280133b541319044800b000c66681a9118e0014014802d04960c2c4214005800600240d4802f257600141418986801306a40018843199a0c2c4634005835221ac40f81a912ce185402d805d0b4a06a44358603003e2674001800700b6333446381e5116e088418e95b30e9225ea001c01f0006001446481a9133a0c2412c4005803e079c001898b000a007c437826d04de56ac4224005803e079c001898b10de180c12c805900ae016c02e8995000a007c0d4899d04b20c4c4224005844e52a445c85f7126a25ba001c005000621a2002c00300120014136826f2b562102001c009000a000c13681a90ce221aa001c259000a09b400195ab11cd000e004800300ae027407d800504da09bc19895ab04b20164003805b03ca0bb441282db06520a9a07dc009000a09b40d48029005a03ec435826f0496210a07dc00904b20014186826d005200b41378309049620a2004c00903ce0ecc0d4898710c6001412c805900ae000c003805b013a079445982ed05b603ec153cef704ba4322004c1e710c60ca4459400584b2079c1538005001203ee198830911850026153800504b2002407d8331061b0c2442840fb8bba19ec1848603000e016c19881e5112a0b6c349957327d206142bc95b280130c2419888c4800b1bcc3e686130006015c04e932509a257f4a6c8259054e19ec0f3802d005e0014487891310ae226c3018935238a20b4482400580b2001407d805b000e079412c867b07aa103c004825903ce0ecc43188b305b60c32004c00900ba17748ce880910021ebc8e684a7074616c48e2861f0af20fb4a7b83e487ab21641f4830d113d0cfe0b5817d1f2d0a9e0d483d50352079c4c381a910d6016400282a709ea245c07d86e7116e0c3619480f51f720d047e142a78352000c02b809d10d6180c3098059000a0a9c18d8331116e03e4463830d12f61a7ca8483392a850c3634d8754854f1ba437987cc84b309640d48891003e224c19d83312b5647244394259803e224c379887d035222444458059000a0174a6c8879094203ec24484db04b21a7cafe887b24d221d212cc00300ae027444581e7110e016c02e88830b4616048848f1702fa3faa0f3c029005a1fb400f81e70de221140d4801f062626720f3c01f0de2224a0d4c6ef035106be3488650835306a400f896b132a19d437a898b0b12176c437860300b601742d2802b03ce224c0d788452b5609b41a0861d0fc21ddc2a082a1054d06be02b802d00b608c413781af051642ba0f3c1a9003e25ac4ca86750dea262c2c485db10de180c015802d061a0ad442282d5117209bc34993e8803f) (ReplayFast.packedGroup 6 0x2b149c686030e92257c30f82c304c21f7468891de92bf3d0c0ab8e088e933cf40ab8e028e2b0b6c34986ae8ddb056472046218bbe0fc4310467d853e239c37787150cfa319c6548b850cee0b6c60986f70fe6320c37a82bf194a2ad402d95731886478c64f467d8e2a0a7c33e87490dda1bd41d946ed8dde309456287f3035a1bdc04b85e5172a239c63c822707e2180ca598cb50dda1e1c3d795cd0c3e2566041826d229d1bb615f8097184a1e9c37691e318a51d2638a86ef0e92256437a8b9092b31fcc0d686ef0cfa176c2c485410eee1f8437b8b7b16a6298c1f886030c351d2638a8749035a1fce8e885f9044e257a3a4c69305b61d2438a87f305b60a3c33e85f9044e0a7c4ac91d112bf562419d915292b30afc29786ef0dee1bd46108c91035e293462791e319611fce34982db12b206b447386ef0dea1fca4acc8e70dde59148e88c7504da576455047f38e9231d238ac3110e291e263c483bc8e2b1bbc51d87150dee288238ac6ef13ae239c3778a1514561c5409586f5146e55443f991db13f20e9464a471591ce1bbc50a93bd0e2a1bd451b471593620b6c35c867d0a5e162438a9573081e28c4afd8a0892af1ae48d249518bc21ae410d860304de187c3ef91db2cd61f52473c8e70dde132ca1f86f50dee4e1c9f585d9062228dc5158a3b144227e44eb89b10b120fc4aa88603281125068f081e4927b089c1888a3a926f05a416748e7926e1bbc20d86f7270e1bd426593eb287e1704262956d127a2c544e08b29163a2cb404383f10b1206447488e831c920314473493da87e1bbc0df8295105a1a0c3458339067a0cec417802f262a06b48c089399272320c5568097144232445bd826f0e92021c72c82c71c3124e60c890691f4a392482682c7010e275a49bc6ef037e24dc20d86f7270e1bd426593eb181627e46108af5287e1a0c2ec882d1826460419c833d06762a243458c2516a620bc0c8860304de19d42c493e9262a41141638f96926f1bbc2658af50d060a5449ac339005d24be8c984aa9253132c9d0492580ce4b5a491c211042e0aea490c5df07e24daa41fc291107d247ea9e8448922f18143008ab69227493c190832b14812446109820f0495243e017829703c92426060958c920b1a3426a86d292030c049de866b053a23222d6c5b10b5a585a47dc57509aa4a8a0dbc201036d1f5e234942c8b4f0eb42779525290115d626a88170dae135440b969f0aea1bd42d34641852620122d3c4d5102e4d5440586d723d21f5c32085a723362e4a47bc1150eb523be1d2919124d523ae911808c91d31a0422548e7873e102a471c26f2b05237635c966e91b70d7c075801c91b303bc00b81c491af00840138e7f1cde1aa473e48af9d02397c2ad8e908f170084013878a8e8717a43a148818c0a48e242fc07102751d1627280f523da1d1241cc0bf05151eee02f938c8e8b13948b147438042009c9b047258e4a24e43a286f712f11c963a189250e8a25e44ba83ad0996167441c914109a21c9448481910f764aa241cc743124a0eb43a289790042008c26594d5025606440ad478b87e20b9a3a1c78b030a1d144bc80270dde1bdc37a897d12ea24e44b884d52c56205440987c30e861d449ea8959110220e42f088d710bd22064ba8025004622bc3c088810cee0a3cb3e478b8e8a25e4377897d12ea04c445747818bee4c6a3a2c745124a008401388dd0bd20e941df8781239a0c5c18a830f107222040c292b92b320cc4095968112f91d163a28971004e013418b88390f6e25b23a2c78b11ba1d144928025004e0c3c0c28227062a22048a3829512b2452c2fb93da91af008401296668f170c5c41c4745861e06142ee8021004a009c1d283bf0f021e2c3c391cd0e8a202493586450cf612b4440812b052a56641808839043208ec137885e8007000ca1248cf80062f72466c0031465232e0018c709193000c48f437380060dca463c0032831231600195609187000c8ec48c18006558a203c003080d22fe00191c6917b000ca8948bb8006546a45cc0032a3122de0019160916b000c9e548b380064ada458c003256922ae00193f287e7000c1f948a780064962451c0032455227e001925a9137000c92b48958006486a406c0031019113e001844e9127000c8944891800647aa445c00323ad221e00191f89107000c892487f800645ca43ec00322910076001801c80d7000c035487b8d861b0409f4879800617cc9e5484d8c12213243ac3b71c4921ce11b91bc90df08dc1198e5490d709441148227027521a6b5e832b064a2cf23f8c6692d06013238ac8d30e2a1fc2432c5e30cea4b0493e91e690c71afcb01485d8006199c14e829b044e247a42dd3ad27392166334865f0cca195cb1b48579f92481c80c4729863e1ca242ac0b91309179e2f3965e88b3049c22c41df814a077a428c66d155106c601281b0909b1a5c5eb481f8d3a207a40ec5d31039155603e8554909704640ce48458c125b9a421c4e125dd21063398bd886cf0dec1b3483d852a00ba41ac1f129e115ae278856a9067104c5924423884659322cbc4f30b2d20be34492d4905b1a2496342bd8d120af205ac0350169152634485488b5716acae2482b8d125052414c689250d20962ed9568904354848bb481f881e49da40ec5c325151ff633b95488feb1a24ab347ef8d46)))) (q (q (ReplayFast.packedGroup 6 0x25f64be8bcf2c722dea4bec97d14d60cac59a497d864a0c8452c497b86460cbc5a0497994ee0cb452842cd8d320b324bac1f9237925b683d853d20dd25ae7c781651d9d255656d828f1665254619789a2927b0cbc520493993ae0c744d8492f864a0c844d048e78d120a54a8548578c1a50c240fc4dd2d3d1ee61d285df07e25a8a22dc81f14521bdc50b89cd08b628ac37a8a2509ba06443dc9544903f273422d8a2b103e285c37c8a27144a19ccb54481f88b628ac4e68699144e19cc19684dd231e17a44f847e7852e071a22dc45b0de6285a22dc6ef1452116c18789e088b70cc422d94d913fd116e22d8a0d06621bbc5148a270de228942448bdb2cb2288a22dc3310dde28a451386730de24d0c403880110161b648e6870909ae53644ff840f0d22122422d47c5874a12ba3dcc8170e12141c1f889f08e5b19bc2228357009916e60e791e2877b0ef437a85b911ce1bbc35e8b6f1722298c37b8b7b16a625c45ca85df074a180c35c8295037e016c5b0864b056e1a2c5c585310b02186c3f087df0ac61f545c2821b0f02275a1dec5b9077a1bbc56b45b98dee1bbc2dc83bd15ea2a2437a8c210fce302c612832909ae0a540df812f03221cb425584a90b521034322840f105a2fd43518c1b2ae658bc2c0913905aa1f244fc802f0f721e040d6854118251cb619487a70f5613a4396962f030e306c07a82b717e916e63f386f50dde0e943e285b92632324456081d10652135c097819112ea12ac1f687a70f5613a43968189030e025407a83e3189e0d941ba8cb10f43181caf745b98dde239c37a87e70f4224bc40f87850d2655642ef8295074a1ae4641895512a62ab429786750b12180c09785630f4a1f842dc958f11c6186c30e8223043e104c20a8a2107de0fd413886fd00521c0c16f8856925f177c14a83a50f02207cb498785155a28843018329043604bc043913919160adc27b8c3d081e138466f89568f8b1f9c1d286f5077a1bbca1f892f162a2cb458e8b2907e2016c26b86930cea17942c486810f8a2bfc1ab8419088a121c9f792db0a0524bea1f87e70dea1bbc14a8683273e4e8419d8339067a170c2ec882f005e4c540d681a3125e4c64b498938925f0a54180812b074a24f4497896c927b0a541d286b90d261e1449e47e78dea0ef447386ef18f2300462f8b0b18ea1a4c14a85df15421f9ca1f93a118ce254450a47e791ce1bbc1de8b0b15421bd463a85df07e20a5435e86cd0fce172c8d5830106760ce419e882f01aa04f40c88071108e285413780871c7d1f9e14a81bf0fce17548c4830106725484417896781aa04f23f3caa10c060ca40df85d722fa08ac50a913904de31bc30f87e70e1257ec61984db2cf125462c485630fc2238a49ecc83155a28842c4852f0c06086c2b185b8903f31e404b8c25125e25e23d0c8e70dde0ef45858b15074a25d41f886f516511e161d283f112e919f6244881e8ac719d43bb879f0a821ab40d682d5005d0ef633e8563067a0ce419d86f50dee239c377893d0f0a0ef45b78b5312f22dea3c2c6ef11ce19f437b86f50ac60cec19c833d127a31e404b8c2507760e943d043bd8dde239c37b86f50ac60ce419e867705b60ef46008c2118162a2426b957318365564afd896a877b0b6c33b828f0dde239c33e86f70cfe1bd42b1833b06720cf449e85f512ce317c6488aad074a177caac8941025e2544510822723a2453c0d68083277e0ef400f87850ea20554154496785b619dc2fa867f0d7a55644a0896712f30e944bac4d70f4304bc0c887a1095525ae27b933492cf06fc63a8aa1032255cc00f906518de02ec308807a927b50fc2fa867f0d7a25c4497867705b625c40df9559128224f442b8c0118162a2426b812f03223fdc00f906b05f20f5a49ecc751922074426b933490af0fc462f8aad2ae604bc64595fb187a13dc07a84e110ad24be04b83b307e23092423c227229d158e33e867f0dea1bdc2fa88e70dde50a449e892f04da0d041a2856322a60a040958941271a211c4b3896b12e32e445a983f116f525ae14f82db12d625c47368e410596055470d94331c0d25c60ac81571e82418ca1982cb1f3125ae72d8157208d259e45b82db16de2e445a98a630d720e942ef86030c3e1f7c8ed87832b1e573432681570faa41cc130904a916f39c40ab9064908f4ebc02a88b68ac71bbc42394290cfa17d433f829f2aea24bc37a84950aa245acab7835f287e10bc37781bf0d7a158c337829d003a08b41f94563a85219f42fa867f053e55d449786f5092a15448b582150dee4ebc33085630ace0bec14585d510aa0f92497c67d0bea50a433f86f50dee0a7c47386ef12d6089c116956f06be24bc17e829d12cd25ae33e86f50dee0a7c47386ef05fe25ac8a7892f925e0c444b7ca3723aa27e24b3c01d108f0c44423492f8cfe0a7ca1485f52ade0d5c0958311142a28dc4fc8a210bbe0e941dc84d7125d24f637a86f7053e239c3778c79012e0ecc61283f1074a24f417f812b12ce25ac8a7896d94762544562496ba71a588c4c149678dde19f461286f7012e19fc37a83b307e217d449e82ff05f60a744738c79074a4dd44cc9429287e0a7c35e8341068a22dc4b58967087e45ec2a7806707e645aa4b5c2a302aa419245bc925116e4ebc1b0926e92cf09b45ca8c250bbe0c4451d82811282) (q (ReplayFast.packedGroup 6 0x2fa2078c01f287e132c37a86f70dde0ef45828c5b07662da433b828f0d1a0b6c54d832b0daa204c40c87570f3e075416788d30d5e4f0c0788579090e12249378c2d085e1a8c0e8847e803f1bd437b86ef077a03cc00f80f7278604bc302826104ee0e941668b7506562a9a166c4d52666241213bcb4d06562a0a130d1e5102620443a991db04c2135447d84ab0c9e0e945778b4d03aa2a0a130cb0f16ea2a9c14781d585b6076416640f7803e50fc26595590dea1bdc1de812f01ee2dd455395fb0656213461b40f7a87e132caac83bd0dea007c09786ef130e135447d8575081e1ea425583a52bf62fba00fc0f3287e132caac86f7003e03dc322840f03aa09845758beb05b609dcafd8c0484ef55cc53e426183aa0ef430080f3074a09841dc827684c30ef407981d504c209de40a965084c30fd41f783bd287e03cc34685df03aa03dc20a8413081e193c3268645003e180426595590dee14ec3c387af11ba098413b82d72bf62a3216bc3f507de177c346832b0daa204c3a9879f27c209a416b859304e232ea16bc21f044616ac013916484d30b7c13442778d1a2c34392893b05b62a9419586d50ffa088c10f88130b261bf43a9879f0e0609a616781090d5d09863d784e90f0e0fd42ef962f0b02157c2ae959503e6535c3bd877d0e6a1d3c1ae8277010e4d820eac0f7081e1934322801f077a1804079868d287e132caac86f7159e22944508b4716ae0e942ef8a592bf62dcc0ea83ef07ea09843fc84e90f5e23742af82572b2909862c095c30d560b84171943683ab16042ef86010d6e0ee41ac88150fc21f7ca1e87cb0faa09842af40f7803e0ef4079943f0996556437b80f7159e2d1c0ea8601074a4a3c5ab86b704d257ec5b942698bbe0e9433b82690256454c18889ca84d314c425689570f4a086497a934a83ab0c6c98e40f7803e0ef430080f30d1a1bdc07b8aeb074a4a3c57c8a47065657b440a881109d2476cb17958f2cc62c3207bc3bd01e619dc147930e803f0ef426a80f30c02241440b87090fb2007c1de80f30c022414409879f0ea22054274874b287e2ae434684cb0cfe17d41fb83f901ee0ea41d382d728521254322864f081e10540ea88d305b615e42c085930d5e46d424781ad05520c4401195c12592250433094c9150223841958d6504d112561de943f099603cc55c801f01ee16d416b8601120a20448ed881509d2204c26a86b709521fa4095887722a6290c001962f15d90b5e300890510261e7c40a84e90d1a0c6c19e83390676556416b812f11f50b5e322840f03aa234c16d86190d5e140482941d595ce290cb1795fb15d903de1de80f30c02241440891db09aa4bfa00fc3bd01e61804482881123b6135497f83bd287e03cc55c85f509aa180448288150f5e204c3cf88170e122b2c3ec83f907ee225c44c872b09d2132c33f83a714a6075418d833d06720cecaac812f0322250442688fb030e062428284150212025407b82e1003d075652983f907ee225c44c83bd0c021a34a1482d70a0a12242478b432bf62d2c2c0855f0aba0754a7542d7a8520e8c2d48acb0cee0ef4346818f0a0247f435586af169615e416a8611236a0d1c8d7849481e71bd437b83bd012e0ecc26a860101e62d3c1d283f107721e9c40a895b247d03ce1de86f7012e135433f86f5076650fc26585f5240a205440888170f0e476c384872b0f722bc447688f1150a0cac479833d06720cecaac8941025e064442685070a0a06240c383f707f20254079801f092e0b5c38948f3877a1bdc04b84d50dea0ecc90288170e1220543c3881123b61ee497f8a85065616dc3a58601285223cc095884d17e257ec60b81d9163a064413286190a0d23ce1de8a85065623cc37a83b322a6000c4fb95c9182d2ae61d2860115722412660c14f02a237fa65ccf851ff205947624ca7994e05dc0b081731d4d329e317815f02ba3aba3cec7910f3a05740b18eb88f23329c3ce8790994f3af47be817f200532561db8f0a992707cc0ff8fae9917184c27a96c898e307644204c6b872e102a61fc2ad22e9253605f894c97bb1604a074ab987e220541dcc5df0f5e1e1c1dc8ab90c352f6620784e109512f5e29985f70bad2c9620d84cb25a52c768e786d4869b03549a740e98d720fc41d2861f0fbe476c1a687d4819b041c06682a301d12bde0d281c4956f171c2e883e495530e3408984fd286d29462a59265298d293606f94108f3b057c3ce4a3380ca594a518cec11fea05947c04a2b9e663fe40a98e2e92a341dc7b58147204124be4978950835706ac0f44a29939603d44fe4a2781e249140ae81651d99137e3688a2309bd2896034840a89bf137c5054a239446135426c89fa944728542698a08942f005c07749e9863a0c945a9495192a227a2506c14d02923d0a4ffc12d025e2ee24cac985132a30f42708c5e93e33a3c819814d1eed082e01f820b00d527863c391db0e121ee24eed15b2d3d069e0d381ca939b05640ab8f4889bf137c4fe499d933a135426c8af6933b2c0426f8af893332c5458584d315fd265627195f0906f20dc11982391cd120de41b8e5692bf257c9c78e4292bf05544af498f847214f422d498b80c601a41454989825e27724c3cb3b065a0c7c1de8be0930b137426d84d7186524e6196832f147d24be49789389303009c01280211ca5) (ReplayFast.packedGroup 6 0x91c99c858a87331b7c3738d310d7e34ec21e81230fd20e642c5856f1a5e048c2c587e90c2a216c9d6881d1a7e549c6a3d42d1a3a16340c88fa520ee05cc8004d3f9a721f3469082529a7734c468640fb81f6017269cd4531b1534d612d825f1da534c629484589a5f092c6918d209a5b04448c545b39c8a05447fe43998fd212841cc85b29a5308fc12385d69a4716f42e782509a43048c06c93950239347e005813a9a3b42840ab8e909a3742840aa8f789a3345fc64e4d138b824bc2688c5bb2c2934366888d0d1e8d34460ab81551c1934360ac8e489a173d2c0ac8e4c821716242c08c0c8207042c0814d0983221632683c12324e10db6083836c9633294c1f88a5884930924a7a4b178c2a2c642c48b169a0b28e418489e4889b1a042264d03803a221c1aa4c9da9ba1a140e44bc7978e564c64e4a49949209bc22d85891379292652485891495340601c803700663ba2586d4dd272e2c32673c52710b523ce4798ce699f7059c0b28efc8e2700e43894cf986fa0e0c7eb4cf383fe07e47a6410382063c840838f40945f16245174cf183de07ac1704cef8c2a14d42cd913e99db00dc01a8f9491e702bc4794ce791e602cc0558e4499cb415482f81811f2d337e30c88ec99b333640ae81631fe133667c88169206d2fee30c8bfa999f0f8c1c98376993753e49c8845a95db01341258ccf1b46263c6bd459180ee0f9a2c5c39324a1160e2c585910b06326a575caeb15d9335e32a87f099a3059c0b08f88999b2df45ed8b80920b0b1416590ca8c5f2414317475d8cb21d72476c8ed1db9331680e815d1f992fee5fd815d02c63f9257cc03515f132e60b68ea4994f168c2cd82112bc11ec675987b11f990dde30983e707c60eac1bb4bfba05a05a47c44b01806a2c0244bc0af112d18be3178ca71d7a05f47be471b8e363d123bdc77b112d2dce7c081631f8122660ae816702d2408a085c10b11312d3675986191d752d2e0fc81ff20791dee059877a834f069c0e58b0d8a7219ba581c1fb040642ba38dcf3f0c323d2a1f4d0530c3241b204dc3e90e36026a580c039006e3eca57cc03700663aa2576d0b303fa43fa575c1fb040642f2574d381041a581ca6e4a43806a290a4b6c96d207d2b2e0198eb69573403c7de817321bd291e523900d02fa3e02523c17702e23ee2490c4ff0a0243ba3bec9210ef9290e0198ea6933b080c2ae49999f16059c80f458d90ee025a086ce311cea05dc6fb4103821a042c0818f988b0b164c2c68585193524ee0fa9044924324840af815d1d29248679081711d3124166538cb902d6059c75248fb863e298a479c8f3015202c473248f39c7e02b482c481990323b540508e3e91e323c447d88f291c3238476e48fb815a029c6f748f39c8a028476e48f1815202c40518df691db3e840bf909491c31ec483948a582ca05a477a4899822204147914897a6e64dc477848778b025832421ced51f2e05fc82f48198152028c6f947e9874212823eecf5704c63a722fdc5450bf51df674b8f2d02ca3c7a2d5c5ab1e4d1dee0528edc871f01041c7806a8edf05947c441ab8356459c15e4751a23a140489047458b1215ec517471380663ac2357c0a5015637ba33fc16d02ca3fc22e8c16d02ca3caa2e3c1651c4d16d605d8c6a8b573cd40b98f688abb0e34a52449584b6097c74d43f987f212546ba84d707f212546ba84dd0d821afc36186bd17860c3c63d4495892a157427f887b028e35422aec4950d821b0c0a3813f1ab1125624a8dd91a4614046ef84391bc9125627e84ff092a374421c8d1c895b26744cc449589fe3752247c333068d0fe61fc848f023e21ec24a4497804e1dba24acd59029e348a247c5d10b8e123a1fcc6c10d7e199432d85d10b8e26141fc847f024e123e1f384f925c50fe627c811925c617442e383e6877f1afc36084f68753391c0a88ffe874f1a24157866e85c700dc0198ed285c30b84171820103e64332171c2e1218207dc86e42e183ea080c0ff90c685af081c0f242cf8d2e1d12166c48910850aa619796d684ef2dac1d995cb153909860ab8dfc83ab252449c867717a903de351848081e75a7cb15894881e34f041f0401f81e2007ca1f84cb0dee0ef436180f3012e2c045fb8b63152e19dc2ef82db051e1b543fe9573102a204c2bc8c590f0e1d448da926f062206b41ab8a0b0552089c0ac83bf0c220e8c5eb40f3877a03c4300801f287e132c0798b07159a2ba452286d50bbe0fc440a84e90f5e0ee4b17861f07462c0c1378611235e26da079c3bd01e2180400f943f099603cc5b58bff153a1b542ef83f1102a1e1c3d7831127c6187c509857904da49bc423835701060b9a079c0f1003e50fc26583bd01e603dc2c081d514f6295c49093e711a507562c086770d1a180458e8b4512421f843ee87cb0f3e44c42ae91b10d560c44a1e962b06ca2d5424389c9063613448c392c881ef19dc5fd8a9916ce0fc416d828f0ffa1b542bc8815102646d493787870ea206b41ab82a902b20b9a079c0f1003e50fc2659559077a03dc937857901e629ec0ea91c327c503de1de80f10c02007ca1f84cb2ab20d5c07b8a7b0bbe0fc40ea88150f0e1ebc173861f0106021c136884713510756b5895fb151503de1de943f0996556400f80f101e718040c896c309ba0cbc86c881707e21c2428295fb0912))) (q (ReplayFast.packedGroup 6 0x2f841918ac09bef127424f94cc9b3b177490f4cb9ab4637dc7f681651e31291e0bc8ed892d7291c700479d9d4e09747ca436b8ef20daa3c8c7911db63e7c0b88ffa8f231e4476381651f0d1e460af815d1d610afe3ce879112d605a465c41fd83fa080c17082bf2151334606d934e998b3344662485d8cd62172645d2e91b391e76095879c828701fc0a145a78b4e44aa471c5e111c5077e0f981de960707fc5814a518756322a0f8c21114a106ce0f881b284b3149c12c44238756108a702c1c325051d5601b87549c07177cae340cf8046033a415c68f105506de05981b6991b17fc64643738d460dca700ceef1d5605cc760433fabee0cfc75581671da937fe7d58e1c9bfb0cbc19389789bef05a40b68eb69be7442c84f4deb82c605b47664de58532214267ac5cd19e908d67218235207d378616282c31f69377e12e8e5c9bb713dc1d694d496974f642a044df89be288c51041fb969640ec0fd9052863b21a46ed8be5063a2e526edc8691589376603081c69a3f46fc9bb91a71905042e0858d1e9bab46e48e18cba9ba304440828fc89b37366c8154dcb93da09bc53d4dc5a146417c30c90949b873fd480286191ff90fa61f490649b773d7430c8f78814702c40518f0e9b6340cc0a5909e9a7734ec7a3814b1e6d34ee0aa8d3a9b573d7c7bd86191ee936a608881051f8d369e6b28d590c3234726d1c233046e38ea6d0c14b1aad36760d181ed052e00ba189c313060a2e9a6cdd0110c3240d26ccd5291a1919c63388e489b2f4f1c30f4d7b8bb6178422d4d55a2a64acc17f4d399aaa34e40b181691f1935568008fa502ea427a6a1c0bb2509347e6a18c109a0b0c4c68248cb9a3e232a6a3ce3f2076415c4c7906099f328742674cd9979a0c1c589467f8cfe56ba3a2c74508b5229666c8cf890873eec874817f1de1206645288428d5f1abc40c4d21ab42055c0aa85d11bd5229645295971f812c36416813e839b0ac40e64a3185e20d441f24a27815a02cc0538df2919b0a6c00e4897a50a0f92357c0af0d5d216e0ac8e308ef73cec0ac8e388edf225c3bd442d885a216c0af876e90b73b240ae8eb281f703ec7c48ec902fa407207dc85b01f63aca42dc17702e23f32407cee5200a05c47d447f1a1ea0a8c7b747e98b0230122cfc05500a2128221eca31087a057c0ae8eaa887b3b540b88f96885b3e8476e81711ff910ae215859e8733216c513880f248903ee0b98efc80bb03ec02e8d5521c1047630a86f3275a04741bbc39d081504766988377085a10e41cc811d161a1cea08ec6f3085a048c250929900aa10e49d68d4b119a1fa41cc843d1a62184c1bb86bf0dce1b7c690811d26ca351a216c615085a35ec3f886f3275a184c94294308fe31bcc9d686ef027e133c1988cd7276a1fc26bdc3771a6210b458682609a7340cc0ae8fec885b34c437986ef06ee10b49d694fd18bb354c6864b3982963b32216c6f3275a34c41bb809304c10e6621c8d7b085a10f4091861301aa45ec62e92432a9e474c09e8295112201dc8b68b3907c9047669c83e507320472667c5ff030931766bd813e8b23553c921813d112216423f8c6130d7e333c03d809d0b82005462e8b390fe136568498f7302a63a0a6c8cfa502fa3b826c6d0731f4205cc7fe4d599ab241726becd7d02aa055c7024d7d9c7e056479f4d7b88364b4a586d3650c265a341f3467f8cfe2c3475d4d79aabe474a5d7c2952d251cee39d814b175d2ba66a88ae90e35348621d85331a4253926b9cd4b29c5342eac88d0a8fcf45fc3f382b49acb424c0ab8e829ab3055c7334d5584c6430a6a9c4b5099d34fe11288829a77053c8004d2f917645fa67ccfa9214605d48024bfba74a0f9a5b9c37d19f253bc0b28f068e2700d43894b0d82d23c7215dc2970575216e5138f8c8dbb33645fd8b7302d20574809442ba4923cdc0a48e0c86ef0ddc28f86dd275a4e341bb851f0c2a10dc21586dd086a1afc58685350a66197404593b3099e13cc42d4b0d8dba0ddc28f93ad011e01d42158b0d098e3452586c6dd06ee147c9d6808f00ea08a435f86e30bae17e469d485ba916133c26385430b82175403a88c3257e023c0308b0c8dbb0ddc28f86150dba216c34f85351a5d339e21c826090b70ddc36e851f0d3e1bbc373885a99833d14574c1591c8909861308cc12bca3cb236ec3771a7e354c19d834108721b748bf866126491b761bb851f0dde133c30a8ce71a7e4eb421586dd000e56b4263928507cd1b76a4383770a3e1bbc2678615086a4ecc6a9842b086e1afc57486dd075a08f26a9c61506ee147c69f8d311aa61b846918d2e9aa734446898347025231742504d5182aa055c7054d4f860e0c5459f4d3f86ee1bbc69f4d4b80d24ec269fc51f1a7713cc26748bd80f618ba42dd5fd099d0e6645e8d06872717dcabb43778de61854309837707324efc9d6885b2d0a023a1bbc3990c261afc1bb8123275a36fc250839318ba0f8c2e085cd00f52ebe0ab8e348e7739240a8900086ef4eb466b83990c2a216c69786530cbe1a7c39d891f22d20ddc5d783af013934be42d93ad0c261afc992833b0496344c0d18c5d0fe20f9c250807b013a01942fb80150b4a53da3f8c61327822eba1ccc6130c2a0e6469786550b9a514c3f88dbf1b2d34be3738d310c261afc9df93ad10b6023c1d7922307ca) (q (ReplayFast.packedGroup 6 0x58ac40a881310221f0c3d7879f23b6393c5a3852f0cea16249ea968b0c3610341da87eb094e0a444aa4b0f97922c3c1828a1a8d77162441444bf862612fc27b44af987a2f3c62f8b151816320c348840f074a1aec3d284ae8f8b103c3e24313979a0c4c9df873a8853224c27b4313979a13dc189842901fe0e6261dc1571c492f36903806d1a7a30ec18b8a29179930ee61d8b7901ea2f367d281572ada3892589cb13062a0c5c4dc49df979a0c5c18789de979b287c1858bcc9a7b3b7427b8e711a793b769038ee91db9396633c96a89b2339646c895e69dd339c427b4edd80da25f419995e69db719e48c74cd999b20c3c18a8adc9d932ee40988b629d8709bc6ac4b47973a302c0988b469d8328cc1a34eb38c660d1a74dc341005d39c61138e9d0df524461a3891105d92c4e50f8311162536867ed81651e1126ee08489ba9a0b4da422d49bb822a3e624c2c111020a3f12036c9bb1a0a01b46d08985285a40cc0a78f76950f2a1c7894da19a0a26ec69c4d4f9b4235c2478d00302e63e9a31ac635050623c24ddc06d1a9e34141a689bb02ae261484f4403880610148c14d4f9a1a3414a928eb29a0b01b427b4c3f8c2a1bea543cf0d0a023b824ddce8f1d1213f472449798cbe1112036c06d1d36167654394d480db01b474d859d067225e434191752ada34324bcc9bb2afe343406a8c3f225e353c2e18339002a0bec09d4427a13e05547bb406d80da3a6c213859d12f20d1c68286831b3228cc8bd4d059d36109c4ddc4bf1d6525e675984bb097a0ccc17b86c9a87e1b04897868124024a7c39689790b760bc435292851ce2017c700801b22f60b642b944c59376278c1888ade897f12eca1f912f0d024804262929e884f12fc74d834700da0eb43648139026e50a400e84271a0a4eba364d5a91a9d16769c38e9a897f01b41d68e9b066612fc1d6859d05ee0eb425d83cf11461b246ecc925287e480494f8d4f22f631ac00d8dd9005d12fe64085f90cae45f419d83cf097d353ea1f868128a24a7a69ed3bf00ee34f2564d4ad1a9e2b241928a3e9593353c5644cc399865a7a74dc06d0df5380603196409bbf5a1c4ea4a2587e20aa24cecddf1c0125e68978681253e0bc43e649758a02368a3a8c751214123ee47d8978915f24e44898ad68e4b00844578724918304544ce478f820e3e8a338c91723d118e64928245144a0bb2104c98b275d07368508f1b02ca3fba036c06d1126082475987b7097a04acab68d0d1aca50b474d850111823434a168fa5021200d46b28e49015a00841c4860d112604dc09c86152852007476081cd068218e4a9390691a3a19c4a83878e839b39240108d0d068e35640e6823712ea4102460c8932ada3594306812b0c2a230419c833b0c5623cc6ac8d1d04020e2c0168e9b0a0239247d28021046e529a74dce9b02ae4262104c06d08361edc44981372ada4b743068403080a0f246868209283a18c44604d05872e0e441aa49b38bae488cb70497b865225ea41fd0991fce059478944c1862e26ca036c4c1107e3acc25e8ec30d82183403686331a0901b6761883f00d934f609d80d51a1901b63068eb3097a1b0403685ef1a0b54842eb95572c3d01b6ad4860d1d6612f4268841b2c0a1bd430a86c11ce24a7c22395110d12035402f81212c3e4a141a3831b00da341469e406d832201b47704e7186c60bc40318896907f18f42608ec3107e4b725a8cba716a2308a41fc41b1d921a2494f8449072e03b425e86c10c1a1014738883e9d9312f420d86c10c1a100cad4883f22ea4b9a41fc3470c6239a441f95212aad34162ec8eb11a0a078a758c67324c51ab633a86ac897f1b0425f8eb30b923ac2761c2830be6106c360860d098256a4b0f80d5088e11243428ec29d8f53a453a4ec3a7ca514431f4ec18d0a0d7c94f4ebba96e01c4a4348df9436282c4fe88df13dd20fe30688208d771aec41f4da98c0258a2262c0d505e2540409d945100ee1f32189c3ad098900b66d4802d1f4901b684190931c921ac4036831315e53ace75d8eb309fa13fc88a4ebba132427c27d9092841349cc8c19237105a0824b1886a4844b089400e4eb3a236140488f44c18836376c2604eb19212344a755c0d52c3d3a76360921891e303044754671a1260e2447883e506e245a433883fc9d373a24ab6902e992f325c5e64e919dc605f47d34e698c4a39a2740c5f323dd39fe8118f6d029a39e273ed365012254dc03a83e69ce30ba40354e6f973604c45a24e4f99062f140988b70992f393c64b4e6d99222f240988b749cb7396c098830b139539ae56e831113bd38e67358f491c9605348014ddf864e38e224ac4951bbd37c610081f903e6429a6efcddf04b6097c6f84ddf9bbe37d224ac495029a39b412d825f1d7d39b6762825d2011125624a8f5904ba3a7a4f4ca8913d22ea2735ce6b1e7205247074e6b82a6051c71b4e698c62175a732c17702fa3e32730cf831d8605947fb4e5f87420e7431f4e5b979e2c541828a209cb339640b381651e0139667e8816b1d6d02be05780a91cd12bae575942b05c1395e63b96cf18f5395679e825b1e853736026838706f63732729c68d0cee551416d92fc9c9f04c45bc4e3f807601041f14acd9e32057c8194235846a4152148c29305222b3271dc0132c7938e61978a709c172ef41908b689c03) (ReplayFast.packedGroup 6 0x287c4328a189efb1af40458f5f817e5632739c4191ebd384683481571ce51dee3bd814f02a23842709cf7d02ae052c7094f7d9c2a05447be4de19a1a45d41a34905920a37847e34f639ec605548344f779eee05647474cad868634322b6ccad0ada116a785cf0b158d3e062f995ba9ef70cf439d4e41876e0fea703c0230042381a376d58b0dd92e263468699171138b67168f7b1c8138b60a581571c593cc679881552b353dee0a88ff69593106424049138d1e2e2a18ec31d15920b6c4894ec7862a3b1a6ddc1f903fe07cc8524099824202626cdc5011ead17262e685c887870f0c23e40e5884a0a740724b27964e366c0a78dbb1ee53de6329865708fd3dd67b1814f202d3dc64cc838b22412e2634a8b889ed357a479e4f678bf255b27a0ccd72309118e23584628e370f3423e43e987d20a8c38d4b1589f6416a4f4c9e9162a44641c3910e9dcb083caac81c927e20712718ce311fe92fee17893f50b3527a61c48f4093cf42443549096937f548c5fd44c1937e279c26049bb822626ea4b8d01d02a239d2380c9e912fa25c41f887009dab3b5430c8ee49e830e0c1c591129b570dfc1c2910c962b0e141c69110959f36ac0aa8dc490b7025c58a8acf02622b722d5c5ab029e216a559cab310de24ba6a8d38d130655b2660cd5119811bb63768f409e633cc40a58f409e7f0a8c8054e31829e3cfa2d9c5b30296055c7184f458422071279acf450296055479a4f459ffa053c7a24f5fa8663d7621c847e9eaf0e24a1b4f55a8525a723aac0a50ea93d4e20d84489ea351d41d94f4f823e49c264cd07b12da41c4824855b19313d361c8951c9e97089c480471589121c527a1c6770e293c5e78b8bbc9e47465459544c1861e1302785cf0b14e92b8e4f0962a947b3b1c18a830f148126d64da8f22937f279c4df8ae293cf0c44183831513cd278640a881113c2205a4e0ca3d062e0c544e04b4b8bb62d2a79ec0912d22024a715d5810296055c7154a459532295c54d8a451dfa2a7277fc5811dfd39f63068e7c8c0f14c430388dc9e77314416d8b5e9e1b1a5c7864f2798663c9c5454f2b8ce646724dac315062e26d2793c6d516a928f65978311147926de18b8315136d3c8e57e8311140d3c7e3398f1c93070a044c14f1d965a19ec65f4f1b815a4ee278cc9f70262271278bc13116d13c4e32696689e1f4a24ae14f0d8d1a1a645ae4ca3978e328a4dfc307061626fa785ca6102622b0a784c81124260cd2783c30f15b5316662c8b6324522a5a780d57d2b293bfeb17957d11c53bf62c088d291674624459882c9de755f430d4ef18b124d72343d2bb087e1a1a396c65d0e5939ae2bc8b1c9cb7396c7354eef8246397c25047f3a5921fcc95c801f272d3826704814b029e3d2a704cf3b02aa4012515c7cd0b17048c2c54a0d9456283472181471c113a167428f7502a64252775d5d704c1383e4e68e4b02aa383a774d0f31dd23f4a03ad38d011e01d450e409b8066026a774c2c721a1097e12f826321893b762e2944f07d52c0e7b781591cf51676265859c83fb2c0c0fe90b503f24372765c0970b1a51b2478c4951eb5172636085c10b9256323e2c8f10f8a41e275cc6351ff206047be4e299c2a05d47144eb7834a1522738c2370ea9399634496369bb319543349301009907f610081fc883b10749004db19a460e9c125472d8caa19ac334872c9b1b083c0e24d3f93ca12244ed4cc5998a363269ecd3d1e023f440b890209a7b399476681731d6d10a62148fff20ea05cc7d14059905e01646974c35986a34f47e781711dfd34f60b981771d692f365e68b0f02e63ae2694c6bd1a22022c03d487383fe21ca641d029029e3dc261ed3bd05ea08b4072801c986b3b2c80f817d1f152f360bb8b0e96eb05ac0bb900091e31f144784b0f9e06408c0b88fd29567441485b8e75131e440a087c109021e04547914999871a0e2488e4705806e00cc7764161933205843824999a04605ac76747c58f8a22647c7816f1f0925562ee932a91bf3444a9548c38b86172c31f463582ea05ec7cd46298c5218d23e2c16102ba3f4a25fc6c1075a34fc74044af817e34a44754429a5f62662148c5d11d4505060a0806d852210a40368ab3132901b60368429052212bc5598db1287e1bd404b83bd2bd2237c095956d1a1a50b47f687c52c56180440a88110bce476c25f47c5986e03d45ba44af956612bc6d844bf986a315c3e28c02885312fc2148994897f0a446d884bf0522427c4aa8427161e0d344614b0f81aa04e4aaf801d161e55b44614b0f8376591437d4955a13e109c8bd805f271a230e0ab8e8e8fd7089cb5245c79c96171c6fd46c99e063f4c0b29078897f0a4425f86c929a22652364c06d097e0a4466c90331a7227fca169403118645fa25fc429027d12be84f842702ae0354adb8e8e88530a4496e431381aa232a148c313052210a427b86f5097a12ecaf484af0d120a5434183391bb21b22257c13909761bd4a1f912f0d024a7c90082f122f6017c492809d0f990a460368313012e1bd4a1f84d12bd212fc2ce912f0d020a442ec84af179e0c2c51044af8d1a237c257962b1022476c35b8c57186a490460146b790261e7c40a87c30b1220a4336968a895f0c2c5e44291abd2025c37a943f225e1a042ec8291179e317c09984ae85231adc3468b0f0c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50fc9494217800a0264360810d01aa507c92f872d2596189c319961e821b00141a2809909e602640028073021a3e5c10b410d800a026403986c1097a12d4a948243047e0a0c1a082ed09e21b8c0868bd70a6a525c13c8b1f1a350bb614193870df501ce13084b51a19001603984b1021e3eb42588073048a024c04c84f30e02026400282178b3a1bea002c0990e0201cc19c82ed048a12c42f993bf0eba085c7c0820f0009085e9df82ed048a085c002c0050c5d1d7636086250eba13bc6b942ed80ce01a417643cf81820f3cac6475d9bb22422380c073067212c442f80db013212d49df8d90896301cc258917506861cec04c84cb02420ce448884c089630d0c656925f04c10c965728325147901ce04c84f300e50ace373834681af0dec1c28dc680e7026406b859d00e507ee30c877a80e701cc37d40d7813201cc24780d7096a1beca1f8db72b521b041b181fb096a56a425d92e683f736dc9d4875d03f501ce04c87010566123c05e84b1096601cc36093bf1b6e183429f9579157901ce05e819d00a22d6c3609537270617cc009801100e623241268533039112c636091990c1a2af2159c6f509821c042478db701ae026468985f31a22092cb52884911be0acc75b880d0962112c27793a8901b003c4064849891e063c26883ed15ca336451e860921b20c9619296d5062a24f2380c48f2c461c043f8c6f509811e3e5a88c268e03123c04c8b5b283617cc25a80d70dea21ac19e940b2c9222bc02e8ec683f71a047a08ca083f338c40a581551e5d051e0fd81ff19e607e40a3900681af035c04c86c1283e12d4396917b00a25a5423bc4ef00d911864dd89850f1e419a06bc0990b3a1bec2308099091e2d6c08f80ef24aa130400b86c10496035c46f81c90b3211da2d5c637079258c2262c8c30ace14fa23bc4ef0d4911a606a885e88c35264247443382160fc47654429818651c21d4c3a902ae052c719431d8b36329caf5942300ce2362159c24b2cba0942087c0bd02490266087831d01320efc27b86ef0de21b7c1a282b309821164267824b1b6e04fc22393932a3a2c9a159c11f01de2d6c26080d781ae005ca43824b08660acc64e431d821e04fc04c80bd10964efc27b86e71a7a026468a84f6821f026427b86ef027e3ebc04c84f70dde04fc7c593bf013213dc3738fba821b091c05f83bf2b19033e35483b2813313d404c80cf1b8202dc06280bd009e11a4232846708c20cf41a28b5b027e362c3e681e9156e043c37d8681225e3d3c44d8435098a4a74af5935f261604343bd410f827e1bd431c40cf89ea02646db8b5b063a033c08c884b08f211dc45f80b71b16043a086cecb02161d141f88087021907a66888d1307c9043e35e80f90d02037a067c099068a0cf41a1831d0dea033c6db8b5b2a3a043c05b819d023e07a420c837483d304fc2d186bd1bb232843668d2907ae131457b91b50ef63b2c08583f10b55043e04c831d0dea36dc1a2833d068654740678b5b027e1fc437a841906ea168c08784c501f625ac38086191605043e118914f123233c457c81e9186a03ec4b5810f0712289c21494491632381c43382db10911fc66db951d16b604fc20c811f06ea1a0407785a301ae1fc407d896b098a1c0430c8e7b02a240923f8c6bd01163444689933c8fbb218413d41e9892a3d6c3ee8f3f115d033e35e8db716b604fca4c93bf017a212c0ce80510202249c492808f046217e4009801100e60fcc0f485a315f20b8461a80fb12d60e2405984290e0218643f89025019e3dba214c3b3133a2cec8de8f6105b6221218ec09906860cf41a28db716b61bec214831d109611dc45f80b70a7e344c260431d931204fc2678f75063a59221bac37501ed262609f811f033a02dc31cc4cf1a7910a637d8099068a02f442594991b6e2d6c71e8419154a12041ba85a10d0a133c9724099827e3e7c37a86ef1bee0984a1984191f6a0d0419c927302421cec340843f002e1b3467386390b663ee41ed80f7013224441768c15285e36340f78b01130210a464c89891cb6025a4c4c13f07e2064408590611b86393411b812d131132664ce937f19313ee619c8fb89f7704fc7d94fb59f3e37dc09f873b19ce1b34130841928661af47da8fbb01720f6c1ef807b0cba12027ddcfb5067637dc09f8fb984c23ecea19862e9efb52e464d4f69866618ba6fbcf9f027e37dc7b48d3a9bef3e7c3408419277e1bd435e813f0d9a522c7d98df706723df4049809100c6018400a8013002201cc6c683f322860d8c47484690c5d3df634093bf0d7a04fc045846d0c5d37de09f8f9f0dea1a047d986cd08324efc7da833b017e56140478f7d04fe090c00a80110c2237dc8a1844b06c6019c07c862e9f6b3e7c377848e9f673eb4a1993bf0dde123c512c33b0c5d1c064be8a250e013e7e7cf813f1f5f133c39d4f9f9f3e04fc2678d3b1f5b49cc0088fab848a023a7cfc4f50df6123c7cbc0bf0506024a7c6c60d2a56133c79e8d3a9f17133c69d4e3d8c1a196c32e8abc954b522c3068093011e17cca958013002201cca2f83c91192196c24047498e92056471e486594b22aac5528aad10ca2a8a7b0d015029e3d82489c69312253d9683581551ec93de620c8f7925ee11f27c4ca1304de2a7250bc1eb03da019450b4f878aca0a9a7c1c05f00e9287e22d89cb1442) (ReplayFast.packedGroup 6 0x50cc36182270be60c041eb86610cda1204020885c820702f419e8d54819b017400293bd00061b0c9df85a52d2654dc49380930122561414e876f1e6a07e4030805f048a07140f280f91e62051c08186fb0c2a183c704838b15f21df401181b7244a1c7c1ff8191019a1e72307c6230c56488a2d2c6fb000a089c24a84cf09661b0c740449580ba000c002857106620cec24a4571a2a64fb224ac00500ba000ca4588930d861bec3068abd018202f47c68d3b0c563d2c79e431d866218ba02ec0032c46000cab6805d000a1bbc00f80030d86089c2fc831d096a0c3436591d32a9e0d3427b829d01c64614964833b049a0724034836311d10c76af4805d8006001402e86fb0662354202ec0032ada354c0018d51000a1b0c00182270de217cc1eb938d00be45ec02e84672755017600180050d86591414195250c1a17cca958821002e15249cc4003800619ac02e80050b9e0c020a4c5011cea052480e42d5888249c2001c00300ba001416a811f01de0a7419e82fc85ab000ca19805d000a0b5431788550e8d0b5602e80030e7610e41d482d5000a07449de94330d86134419886fb06760ce400f83bd0d961b344238e2d1376072c6bd80f3102a205c3d78709092a15c41f68389063a23cc1ef83db00f62c0402f8e0124e20b842b9843f0d4a260422887191eae1aa40c883f1210e5304847431d800a01749de81cb0e7610e41d481d128661abc21e81ff0c3250cc57c805d099610fc27b898108a2478c7ab831d0322203a2b8c3590d521f6404b4495942e0794032927109961a8c27b400385aa017400286c3092a36dc5ad93bd03ca15c4377833122a60bf417f81c50c661b8c32c829d0b864b34aed896b146a000cad985510ef62f1c18a8a48800716942d1860f000515c624a8b5b00ba00149de81e51b6e0b54361833d22a60bf417f8661053a170c2e592cd2bb618cc4b586fb003e12942d281d10ae21dec3a28311149118ce061828a8adb34441258d13235e072224ac05d04c10b56378800500ba1b0c3f586f5092a0cf41a282fd05fe1964330829d0b86172c7a795db259a001402e93bd16b607940e282d5225618e216acdb727521e5461a82d512d615b458989b51382122407a832d1bfe26b22b6ca5f14aa122452c44958dea017439d84950a2744ac267449580ba098439d8439075250cc37a80050fd6384c58989b5091203d4791831517251076163904c87af485c27b43819f3638740a48f84846b08d48de42d5892a25aa0eace6103aa3b5c0b88f9883ab057c0ae8eac82b724fc687410180fe12f409e405d800a017433585cf05f601740028da5000a017432a865d0a6619a43619487034e14d40268357020212d411f859b248625a419c8c9b0b1e24fca0f8379293607446848be68203001402e86c3067a250c396405d80ba12d4002815b0dde04045ad8db703aa08fc00f85a509ee4c2c8e98363077a13443658381102e1c2425a8b5b1b6e169427b930b2d2a063c09584d10832112c24385051d960b521c0c67101e6261a16ac4f72616001426881d101e62054408881709d2476c3848b030a0a0aa48e08c5883ab0cf4080c05d096a553c00284d1047e04040ea815b0dde13dc1a095fb077a1bbc00f82d522f601943f98a3285ab166c4af86ed1a16261c4a482a90b1a1aa45dd41fda12e055c74341d58202001402e823f096a553c26883471dca0b548ba824b12be056c00f86ef077a13dc4c389392bf60754188874482b7354c02e410186760174002833105f208fc36186fb02021b341eb410186721344002805d047e0cc437d83bd063612d4aa784f72bf6245c20c82f70d861a04337868b0db6204439188150f5e07b42388d01230a211c00f81cb0b3611448e9812b03fa0e04073917b087e0404492898113d207446bd841d02b637546848d4682b71abc30c851302b63b5473890508a27055c6cd8e8c883b35ec1ac861f1a12368c3a243818d0235f4685924b28a23304176c61903a108fe37a8d5280bb08fc17683452836001402e801f2d2a36dc20e8db70a264ea423287cd225d0176a0d8b5b000a0cf437d86e30ada1b7c1c08b5b000a50a4b4a86fb025647ec22382fb00fa45bc224868503ca36dc5ad85a52b6601745188b1316b636dc0c784d107da22fc1e48507090213cc3da87b3136a1e7c8ed9457148915b6964824b1a2646bc9cb43818df60cf46db94d927510bb611f834505da08fca0d80050de250a437a87eb16b65a540f289c12c92017449c8311062a26ba176c33d047f34348bd82ed0ada378411f95e9146508fe68682ed0ada035437d8381047e34322b6c0051a1a0bb48bd805f00a2019ca0f92850dce1bec036801f225e1a0449285bb14624a52176cd0d286600141768de10963549c6c842ed9a1a507c8bd80510de201b43f580d50d860cec13c82ed1ac90f166ac8d1d04020e2c3578725237a0c4411b8e1111823a221bac6230c562082176c0d504f245ec02f92850d5e106430a810100ca019ca0f91752866183427783751042474caa78a170bde18ac0e28aeb1ee22be41b189810ada06441ff42798c4a18c4410423fa866364210bc3c51cd1043604e84ef27590266009800b002208a44644005813204342ce8099000a1fc49654005800a0a0c04c810d0b3a4b2a086c10d013245eca0f95a924be12ec03382170d02)) (q (ReplayFast.packedGroup 6 0xdd62e785bd049a01341ab8533079d0a16a5194b119a900e62478d8106ea0e2c14281130a6a14cc2cd8615009a009c3358539000600bc0eb821104621684844839504f2144c01c91bd03fe52746b145139a9a35a2142c48f050a12566a981c4850b173c13394890a6614d4a6583950b7a09346c093651b15099e133848f01161bd429985350b360efc29f42679bb20a14247865d0b8a19a42de85131cbe4ea413384950c7d099e5ad82668a273764142848f0a6614d42cd853f077e348c05e8dc0877f19ac29985390a26072a142cdd9091e19ac2998539050a45fc29f81c91a9613bc2674285891e37642ab85c50b7a04a42b48e5f0a7e0efca22820f050915a637d86e70cd6173c17d925f039914fe335853e8aaf3764247866b0742099c491800285670acc37d453f857a000a247c521091d144e1df917e891f149424744ada8aa3a6a247c48f0a1e12b426fc477038912b60ad848f8a1e520a23bc37919e911ce2919254860b12b426f83052871115e02685331bd233844c78d86849f173c29985bd049e361422d44499b3e364c12e8cfc888708cc11b8cca879f3574a7c93ff08b508fea39804d0a6608fa1e2c0431ac202ac66443bf809a0d5c2de8539041e4cc21c5c0431ad602cc6b040d781ae0132089c1131ace35b2019c039006633da1bac04d07060e146e7430d96b6071a176c0a519d50b566f18dd309fe35ba156c0d5288109e66a2814b1ac108fe6ae8cc9131e35da11ad2bd0cba17142e686690a6a14dc23f94df07c107860f08d6c822704540898d62845f00dc01a8d2a83c3055c66d41cda89a42720e2d4b9254d015602a804f0815052612489b281973d9c36740c9812e39b4727897d0b12032202ec003005a052402e80cb08e6481a02ec003029200b402e80cb8d121bac35f931508da34ec8bf86611cca13c4267405d80ba032a0a4c02d00061a240a486c3262a11b44174149805a05240db81c50d7a1b042678d4e838b00b40a480030d124c5423682b522fe0a6407c805f0126090c01680030d1211b424741b781b6217a0a4c0cb02034c5413040cba4be4c54686402d8de200b202ec0710d7e1a24176813a80a707fc49d402d805a014c001805d011f0a54acc969280bb014c9df8f69005b014c038802d017e023a016c053038a017401691712aba55b2016c00300a6071402e834d0d12040415b86f501aa0c3403886c3052a46149c1847108a212ec41693bf0c2a0d1c9e9837519160b843b78713052a5a4c11881c3005a43b43a8827d0e9a1ce454381911f4a4134845906904ba0b1c0f0402d812e0b843b7802d10ca073441f8999286e1a9c45088d512a6032c4a7410180ba0354080830d277e522ca92853f028101760018cc708ae20bc36193bf052a01c4344916f036e549425a84f70c1a017415b84710f9a05220e2c05300e2000c92f813b2b524efc234800d1a5e0ce46c841b78892247c094838a8293110c31f4121821246f2086ce9902b237ba036c13f27164622029c05306821bd4086873b0a26043403680530c4e3acc14483bf1179043637a8d5300a612c4036c33b00a701b439d86f50a26000c3198053068e0ab403686890e7610c41df866f00a61bc40018347021a01b439d863308720ea434482b1087e155c3f693091c561bd44ef8121156614046d1845b125e25b2090c61500061bd4036805326120d1c378863305621fb439d8439075204344ef86a5087e260471585670ad207145808e1302120484497897510dd04864798149207208d2086c06d0e761bd4289806d0e761bd41e78053000618cc1a386f1055a4e8c03686890e7610c4337823f007e100a029c0030dea18cc036873b0862014c3788339021a0a54acc882d277a0c0401788c303ae182c28986a480a701b439d8633087e000c07586890862043436182952b320cc441693bd06020b642e185d5045a0ce431b823f005e11c499880531a050436378833280db1bd46a9806c819339ec0ab907a80db000c036822f23121a243198347055a06dc3788121274603549c5929f04f2003c461810d0192489a13cc3d11b2108fe2d586a4845f18cc03680d5045d01b631980d500061a2430a823f10f60404378833904f20dd46b2800f05aa0a5401781a3021a14fc03684712b4e0f12086c07726ce043423b43c595f200b41e2453f8b1614fa16ac23f0c66035443d82790de204fc27780d5027601dc007814114560b52319c6f518ba09822d2c05500a6099a2b8c2c716e1128609f809713fe2c8224ac0c510960f246e0848085ab051c16a447388f211cc41643d7874a4b121e7c6c1099d0e2e8c284a085db1b7c9cc42d5877e0f5a15dd2eb167508be09d80771b2107161c48daa836f174c8c285cb0b863bba0a3c5cb0ba6170c7554103adc20aec117405da30a492a002c66701c2589a001c00500060174335969300ba173c33580051d760c0202ec003028e3cf4002800300ba03340a3810305aa1bd400f81b72a6e071479a8e0905da07e216ac0bf067635520e2ce01012506de69d833d0949051e002805d019a1b0c4969153044e0c04330801f0676051c8e882d500ca4e5a0a3c00500ba089c18080cd125a454c19e85f900061b0c37a801f06760f3c8e881f91e6a4e5c10882ed1c11033602e8003000a03341988570819b017400284950006033437d8f3d0872) (q (ReplayFast.packedGroup 6 0x233a064c69304d1031e2ef80e880df1b444c34045808a4cba026c6c3120101162d785ac8087366469d4033808601bc09380c7006617142de80c91bce0d1402292550c7d01160218345009a00cc6cf804519ad01360198116808b01341c380430066009c32e85c50a6614d437d8ca306860cf46d68db30dd2514c3eb8315008a34dca33836c8193031c037804326063702063c06f0a52010e0198d6f0086031c33180330e5a167c22885a50082373401e8045007e00c4019804d004e34dc6c98dc91bce04140fb834b0ab60dac3814043806601bc6b780cf04b2056c0198cdd019e01340378cd7024603246f383871ade010c06380271b3e044ca448dad022206fc030820506ee364c30a803710e506fe0198cd70a6616f429c85370392071c07588b482b700cca9293bf0571044e019804d06ae44b412740cf806601bc66b80331ba6048c0648d6f018e013406782d528a6372408983b719d23372089c04d069600cc6e98de7070e010c299853502160d6c39a878d07f9033e0198dd31bce013406783b719ba0ab491e40cf812e14cc29a8c030afa3012064c0331ade010c299853528d2166c98183a126521854a65820b03de08446d68111019200cc026837b070637246e99453079a156465c40c98066364c01b8d9f009a009c8de827b046236149b28448818f01bc293803300de35bc28a8de3288e15640b48d3680df198c3968033891e01bc019808b80a2013c0ce406f8066123c03785a5008200fc01e865d0cd214cc29a8c1d0b3e115448a8903120e24342be94af2ba501be019800b00de4e0c01981c500eb12d4921406f806600ec063403380de0d14064806f0066033c045945500ea54dc22b9455047e0cec0b7815a80eb01bc067808b28aa032408980750066123c3358dd7037e00bc79e823f0dea3354ab841bf868201ba0adc04d0a6636e4669898f1afd033e0378033091e19742e280cf0c7a0782067c11300de00cc2478dd704ce25a414189de8193357c037c06f011603242de80cf091e01341ab853902b62d6c998415b8cd6173c064806f091e00cc0458075019e249c19e82fb0dde06fc1a184cb0cba115c0178e730609032603786f500de022c0ad95370226033c019848f009a0d5c2de8539039a0324998806900c2102a064c04d06ae14cc64d8aed019252ba0e6ccd52ae235da0adc113019e01d4019848f0b8a16f431f8dd719aa35dc14281572886338a089c43900e9033ea48806f80ea033c0378033091e1734334866b0a6614e426784c716b65a5469181c7068600ba067c06f078a01d4019804d004e0d5c32e85cd0cd2173c33586630a6616f429a85390caa033c128815b29124cc40e5918100d207bc14f843902264c5423f822f24ba07346e684530e061de426f8edd06ce0de428941cd809a009c6f48daf0aba37720adc06f0b9e16f412880cf00ea00cc247865d0b8a14cc1ba8aed08ae110c22d81cd0dd20cc44ef843902b5073603785cf0b7a09442998aed0886116c019845700ea123c29a843902b6287c04b415b809a52bc27e8d82819f01d4019848f0b9a19a46c084cf08ee131a037c48f00ea526424780750cd6195433480330cba510c2a1843900de17142de8dd7019e18fc37d86e906620ce425040cf806608d403ac0cf068a033c019848f0a6601d4045815b039a0efc576844308ae19ac04583bf057a0d0c3779497037e13744dc41cda92201d20adc5bd0116171433585330a7254dca7f834322fe072ca4b94910c7e2c7c692814f1ab501d606785cf0b7a01d4128815b0cd60efc15e85cf1b1e13020add303019e123c6e08dd880eb033c019848f0cba17142de806f00ea18fc69986fa80eb033c01985cf0cd614cc2de85350b360d0c8bf945d00e9033e0ad80cf04f254a40e64279891e00cc067808b0506099e32e85c503c34b4437d40cf82b6033c0f083bf011600cc037948283c3033c0f0866b22fe0dd4a4b85cf0b7a09342e295370c7e2c7c3cc41e1819e00cc247865d0b8a16f40f083bf011601bc31f86fb06721ba20f0c66b057a073406bc0711f5501be060806e819f056c6c080330a6614d406782110b420e54a2340cf8a6a14cc2cd80330b9e16f403ac24d1cf901be019848f00ea133a019c033068a00cc247866b000601bc04584ac80df123c00180330cd614cc29c838b038a4c5c74d4033891e000c019808b091e01bc1a1866b0a6614e4186802e8193110c06b406f8066123c133806f011654dc37781c5079210e432e8669096a345c27b406f891e099c019806f087216f42e2863f011601341ab86ef0192033c14280030b1e510c1bc829f2935033e2de85c50c7e14cc6bb8d631ada33bc06740c98b7a171431f804d06ae173c335853329120ce41ba82fb050a510c57681e115661404064406fa92200ce0378033091e0d0c13c85bd009a0d5c2e7866b0a7209445ad9331007109e6019848f2932099a06bc5330a6a116c4388a2f145901be1338033091e14cc1a185cf0cd616f429c949904a2075c01cc02f000500ce13384390b7a171401c848f079e0acc31f83c901ae18540898267006654dc24a4033809a009c1188d232706510c0378279006636248de946505d90f3e01c8267091e173c2de9489049a0dd41e795370b9e16f41268533009a0d5c6a98f7c879f123c2e285bd0c7e0a141c5c48f1aa5) (ReplayFast.packedGroup 6 0x637c8000809b17cc113804c86ef31542708c7a86eb2f8c1858a3886db0cb452b435b9e2e31d2105c673233a201c3cf88090f5e17745ed8841191a5654ae1803703e60fd41054001899200041ad8c73183e0e941b586f319790dae09784e311c90d6e00084c906b62ff416086f318e90b062f483b30ce649ac400913106d60b042728c2d08324fdc634920923cd0dae26881d11c163ac21adc6f300020ecc339850f06b6308427192de86b704bc1d9867324d623bc400840d081e47343d18c4f27ee32c459d835b07650a160b7816905090d6e18b8315146e2ca456092bb060b4574652428585a60764560422f81ea481c7d3421f8d1e160478096e2810b3c3c34782b28003132427c850f0de600040428c7b1cae31dc10f841904472db4196943d102a13a411193f718d9088e2c09229153d087e63b82b92c56204c3a98c3105de1a34499893116da03d4196932d16124de414a830501fe556454f833906763e9c7f48fc105b209bc1398c931ba20c64245948c810b021420c812f037e087c0d4c4510c02138c346962b102a204c40884e90f5e1e7c8ed964f095619142d483a511f223d49fb81a91831087e9298419172e0326563899f184e266c097832901924fdc65b40c98c060e942ef85310b0258bc3e487cf0f9613a48ed87d50eae1f843fc958f043e088caca861b0c8a193c20a84130dfe09c413983ef01921c320dfccbf1846138c1d284ab0f52205c9ad8b92810b04bc1ad821118aa309c04284e1027e409c81683b7037e38da108c4e31b5258ac5f981d390220e94b3d4085825e31545ec87a50ea61e9c2748b97010a32dc5638c55172e03d43488329265a08445974085ac5e2b1a000c00103a61bcc28784c9045e19cc0428285061e5aa4599435d97ba0612142c6f305090216339919d100244c440484e909920d74a1e831b060a021496489b686cf4fdc5b3435d96de09e415b8aa12c5e31ba117cc79045e0c3c5df422f96d61a64b54832d0cf619e48dc8b0718ca205415b92bb0e9609da0e9c6f30992074c339919d100244c4117870b06975aa45aa422f8de6143c264822f050b0c3c5e1422f8ce646744038753101213a41178aa084f30c54585422f98662dbc07a8691065258bc637932d1616084601986110d864de414a830501fe556419c8891105e00bc1f083e708620e9c1b88567003a01dc14241d3985e31e42728315061e2c1c1a58bbe800313242878000810b19643308e732495000627c86f3010a106409782f303a619cc8ce880909d2051447780010c921bcc1088ae50d124c549254211a41e11f43518365061e0acc0c241458ce64674403879f10121ebc22885dd11fe23f49fb8c1b0bfe16045ed88412b2a570c0a2861a841704547ab40018de6494c27c8085025e0bcc0e98001060a1bcc09782f308324fdc339919d100e1e7c40487af0ce617748fe8caa800300cc097867311de104c20a864f0c9a4674404878705e6106437984f906360ce419d8001056e20b441793d306ba4c54076847d045e084410540018832114427c93f70ce6467440487870e860e94403879f0ea61ebc40085dd04f200045c58a631082565412b950c800313a406483670c0658bc46e8b23043e088c4698f4300020e343cd849286cf293c77e8aba86bb474caac874308a24de415b882f003a09e498a834d00ee23cc1569543103259c44dd81ff286d0bce2718d9c83a702140e9830f17c9074e612812f08320e942ee9559158a180c0e986450c863c7433c89571952086c95d8a3a83a72b143018b95132e264c22885dd233a23bc40486490c9a105420984e911ba087c11180010dfa4fdc3cd877303da32d424881d92a8e15841ae90d2810b04bc1798673233a20048e687a317b22fd4042830f176d021633988ef08261054327864d0c924674403879f0ea620240428305062a2bfa042c91d12361ebc3c386730bba0c6c54a8b610c06032446e821f0446000437f879b06ce54540e9861b010a164ca69436787de0fd4249870d0b261aaa179c12f05e6138c2708c5285e736746298c2524ce0bcc78e435b98a236a465f434b8bba0c14786831b062e3ac48c78a130cf24aec632430d81aa4d9a182d37900da4c22179c3a509564b843d4880b233a0c5c3398a3b257632a2176c0330d8620b493842d59c2a3e841db8f9c85230a44acf42b989c659da117c2bf114a4efc117833907521aa471642b38bfe58b2156c2ad1dbe05b40b48eb4855b4b3c84d4285857e4efc117833b0dba370c6e281511c5109ee40091310e1508161028e0e84f300dc420897e84d31b446fe4267867635f4685861915d108d678681ef046a0c6c19c833b09ca46e45af8afd1e76204c14783e90ea624da127c295198e45fc107833900524624a1485c32661091e0df8e38847f06040b78fa0846b383cb5c8ace82271f140898eb911323e12117c7c51d7222640b7838084170a9c43f420582de060c08641f784c24efc0b041efa40e3544707895f030205bc79081591c29078668883e6839b05bc75c4161839a05840bd816f03063af20b0c1cd02c2400c0bb8ee2839b07340f08a471ff107860b1816d1d8907360b09078838b091cac241bfa77e0afc07e946b01fd056e0958bcc822f59843fa411382c618d2088c29305e50416346891281d346ec930921c8097012c5b940cf852a)))) (q (q (ReplayFast.packedGroup 6 0x173c37793eb0be217642dd80030996025c736809719221a344a2943f18fe13443418295154e0ce419e802f26a220bc0d188290af23b2c15b85730b1605022e7c6ef27d617642ce84cb09a2025c2e7962b0bad173e2e785d794420ef41858bce8b9f55b4a1f80030d02025c34686b708b60c2c5e2868315460cf419d8ec286271a0426583132ce5173625b813c8b8b04642ded31501f20a648bf45b78ca625e20fac1f5058e25722dac389022a1c3a2d7c0db259916b606a807722be04f2209c4132d290c3625a830c8b53140487e40a989fe13f487b40a18152028477145a58c061604779962e86430c8434c85750f5254fc2db85b10ed219020e7c1cf03b2478c659453989c214e22cfc4e3030d164e0b2817f209d163e6478489076515a635987928ac3037c8cf4477838a11da2aed3af073e0e442b740ff81be03fa2adc3eb0b6a0f822acc781003d155ea1f8c8108b5151629c8bf30dee14d2266c53917e6133429a45398a722fd437985348a870a5441445398a6a14e437c8bee8a732d0c29a82851022476c3d1915f17d114de000852c8a6b12845f98535062a2b9a29ac4a117e614d44f5853917ea14dc1878b9925721e0418d8b4317da1a642f18eda8a7312845f992af061e2e6229ac4a1062e2fca250cbf10dde2fd434686f517de14d44f58537243a20543d78a7911c612842c493eb0bea2fb2250c6f517de14d44f58bf10dde2fd4346853706162e645f5921d102a1f0c29c8a7904de064440b87090e9613dc28383ed09420cf429fc33b20bd14e65f88ae7003e3bc45f644a1a31229e4154826f094114de26e8bea8a6b17e429b86ef17ea1bd45f78bf10d1a2fac26e921d27d620445f491db170e08143278a79268e0cbc5cc82270f0214d229bc5f90dea2fbc5f886ef17ea2b9c1838b99003e089c1548535a64e2fb2299c52f0b121b1a294c7a90e121e5ca2b850502ba4882189c3131ea512fe29284be895b0a5c25643758cda10c48bf4145828a0dd2293c1a3121d144ea16862e8a1b3c24142422584520892004cd350011058e0b18f491d3205e4796416382c63a8c0af8f3882c705b40b18e9689bf04b40978bc28993143400044c78c1a0f9a0fbc1f709c6139461644bf8a3e00020e6c5e90bc6303a089c7c5039a044a257c8912d9200721b6c32f06d912b60dd802e894308642e585d523e2543a24ac5790b025b12249cf1913b1124627196b480031bdc000448f8832577200ad5a900290006290800081331f6c3b2876711ba1ea478940338066026210bc033042d033601980cc891700cc30740058066001223ec0332bb5051e0198146805b00cc016405d80660172231c03308c511de0198f5e88e300cc459446d806612ba22bc033097d0e9e01983a688ab00cc3144453806639a2224c0331d3905260198148888700ccb0f442f80665632209c0331619103601995bc849300cc12443fd8066341a1fac03314990fbe01988ea87d300cc23643d580660f5211ec03304790f5e0198862879f00ccadc43c580664cfa1dfc0332d2d0ec60199150874300cc464438b806654821bdc0330f6d0dde019882c86d700cc91143678066530a1adc03327310bce019864a81bf00cc06f407b806601ea06cc03301b10b060198470857300cc8c2427980662082123c0330bad08d6019866e84470d6c1d94205825e593a0fcc379076606fe09782f2835318043028cae80031bcc0004145861e0c5c4f2410586be071a000c6f90001005600a801b0762220a064c20512bd023e4bd88fa8003000408284c9087e023c1c3850f037e0324346878f1cae5b541bd40c9827e09e465e408f8a1e0514217843f099206a40fc81bf0192023c2718222811f00cc3618e39277e058419d9559159e023ca978bfb0a8a556cb4980932baa3e1c8c340c9819207e60f78246828b143c26484f9028a06a66398c1f197a0e941b54145837e04ac217814503f206a411141f9837e03269298b97019231ea0f7c2b906ed051621f81f92a9e07bc1df8145105e4ae4108d657198d07e60df812b067220bc0fc8235042215e45b68b090ffa2a7a0fccb97165e0ddc16d8f6483ef31d42708c4e820b0004082850f087e13241b381f707660de41608bfc83ef04fc0fb83390676098479a81f9277e18647049393056a26fc260436786ce0c3c5f04367827e09e60fb833906763cd40fc86191c124e4c15a8ae4820b000426484f9087e10bc287810504f22ff46008bff0ce65aa45a24279885e10fc13c82c118e909e61c58801226209e4385828516d622745aa820b06cd0a16196941684f30e2c40487c306ae31e49ea8c67050a0efc13c428584f2051614a87812d26383a082c4f9020a05141d983791841051609782f3184a19cc8ce814510022fd48e68bd8820b04bc1ab85e9074213841e284e30766313c33993f724d623bc59d8cb1020a2024403864f0f0e1d4c9b082850106556456083c983da07643a443c586ae04bc1d084e105e60efc78f84f9025e0bcc8ce88090f0e1d0c18a8b2d15fe082c9fb8b22877f0a54663882f27260d0419c802905d64c249f6895f2416342c6be816f030218647d043a1874a17a425587a70f0e27349b0438b862a4b0493583170ce6284c6328781160d0e1e097812d17810e0677b8ee7058e3aba1bdc4e307ad06fe63b812f037d0de6271868d2555) (ReplayFast.packedGroup 6 0x134c62743b9874a0fc41dc455b865a5502057c0af20be02ac725407b8b96170c05d807a8a431824b60450f8a1e1484292851f0a6d0f0634486b68017002c1e0435f80160d7a10ec00b0439036600580d88067002c01940cd801603322aac00b0be114de0058536844b002c11244af801612ba00ac00b002900060058000809b002c0264471801611c2298c00b1879016600580588807002c201414180160502288c00b1a5d142e0058d0289ff002c46d44c98016155225ec00b10f111e600594e6819f002c06743a180160e82227c00b118d10f600588c4880f002c203442d801622ea1f9c00b1171022600580888753002c4584393801622aa1bec00b07e50c7600588a684af002c45141db8016227a0eac00b11290686005844e8153002c449407580162242035c00b11150156005888680a3002c441401d80160072027c00b00d5010649090e4807f2484874403d815216a487c403b8d7e1a8417940319b424202016c4f928ae12ac1d28534801f19cc2ee919b100e1e7c40487af09d214c42ff858110822f6c34795952b86003c101861b022a0e8ca9c87c10e2e095c0d081da801f17fc2c082b3280a186a006d05f07264162005c051009e0104006800b007600f4264819d005a003c2cb813d0639003e028804f0992067401d803d006201540078075144900c6a458051009e13240ce800d007600f43578055001e01d423c862f087a10b41be8339007e09840ea81f301de10e414f83a900620b1c709407580ea12f202ac4c900a900b627f8051009e13240ce803b007a0034005813b0c5e12f401686e70df6132c0b8c26909ed00fe028804f099206740b8814b007d13fe028804f0992067401d803d001a002c09d8398899312f428784c9001a002c01d803d09fe04f41cc44ff89d612f2264c51b097b12f471f8055805a015225ed15f001638fc006803b007a04f429582be811705f47c7402d8df2022c0169243097a010401d860d075a0faa25fc6a506ed12f637c86c1005a12d425e802d0de20034005803b007a364409d800f05f2114a253c1691db100b601d803d057e1be4016403f807e00ec01e81711efe059475f4171807e00ec01e8170892718046cb448384d2376a0b8cf951da605c47f941f5820e07d2018c031103623da23fc33d057d11e6020803b007a1e4222bc69b0f410f0607088cd0275030620c87ee811b03040464395a2d2156a081c82f02050e4e27f8b1486bf120c95d421d8d1222ec11a40d98d1208a411280d91a5d07e61f88c8c806717cc360803308ad078e26e91a8837b135c3af40cd8a221322063c0cd160e031c271812f111220448ed91c115e1031e59686f3037a2b841988ad514960ca40de8ae1018e26f4964829d22a60334583809709ae089c0f1813d000606440389079068a0942063c0c7076646cc3788b2c818f292c1378603043607e404b80cd160e135c0638af0843304bc5ec41f98c2a1bdc0668b07165607e490841bd861e2cac4a380cd160e2bc41d2830f16561bbc37a8b2d07660fc430081c1077206f458d41c189aa1e9c40a895b094d06f6297830f16561bbc59686f5076618041f885df019a2c1c1d286b90f0e1ebc1e0821d2b9a187c10c8959137903360f1841b03822cb40de8801019a4fac59541c1838220041af41c18382202c1afc0cd164a2caa0e0c7090d82078c44781c1012e000c0c88af10de20ecc1f887d90a16136c2438afb0ad60eb4588861329b2036c1c588a30275070620d9211037b11e48d640cda2be4b0458d86850d8a078c44780cd061e3c8c57081bd118e089c09c81372b12222c00e81c1235e0d7c64e8d030c4615941ca839288f3223c26e8097097e44ea1dbc3b71e350ff64708cfb0f610b7e98a83fd08fd080e0ff82030c390b7637b826984d21bbc37a803909a244ac4ff897d012e39b45a3860f16f62f3c62f829323821eac2df9347155909a689586ef0dea00e4268819105ba09a419982de87bf1e145e142df8322023c16f8601103e436440a83f10e96124c1858ba514ca2cc477f87e30b72061216fc19109be3fe46db89272a3a25c41f8896f06162ea2134c6ef00720b7c047c269011d0b7e35e80030bf20b7c37786f508321a041ef8479068a0d0477593150c5d11e695895fb08f22d6c9d143df8d7a4efc31a83df08f918d67fc81511c8511e623c82990c6a0d1c1f4862e8c6b36dca8e92cd0b4603ec98884330c6740942c3cfd502e23c1223cc235058211e43178db7068654748bf949903d10b7e377803906650b7689586ef00061bd401c899d044604bc31985f906660ecc59d8ff91b6e0d141a18b5b2a3a4ac4806901503ca4074afd80b305ba0b7c80485a3278600dc812858703b21f72319c3b3167626741998ff91b6e0d14493951d201a38bc4b8823713c604c44b7448386be089215cc7d309050a9e05b9470807300e414a8002807318cc20c86810d7a08d415c82c10d460c049de82fd0b861754113822d0dea0ce401c881d00aa31ac2258d0301d6000a01cc6f500c20a9c2a781c70071153e340854f003e10fc417463391ce000a314d0151f8605c477b45f18d7a17c41d04163857e4c540b145d7a00605540ab8f391c6e4c542eb460fa87a20448ed8ec909c647022ebd3bf057d15865fb80871415037e96687950d42037a237c56108de4bb22e7d387255a)) (q (ReplayFast.packedGroup 6 0x7c4643836d23820aa20f8c2ed22ea104c76041d385fa0bfc330829d045a0eac00e41538dea1bdc1de86ef025613dc9c580d5190e0db4154806f2382455c07941038d161984aac86cd003e1bd437b83bd0dde0c6c19d8339132a1b5c40891db008a089c43e88470bfe0c02022c6ef0dee13dc4ca9559003e0ef40e59693106e040c2f8402d8d021af4022802d0409011614a801f0d021bdc377868319020cf419c8141005e352caac81c6805b1a2c37a86f7077a1bbc0168995008a040c3d488170dae03cc0374103825e1f948e084cc808b1bdc04b8295003e1bd41de8c5b18ae0de42b286ba805b1a2c14a801f0dea1bdc1de86ef005a011426984d91a3e159461786bb1e4d0116022801f2ab2183c0e980d5175e1b3408191890baa08b40a941d3852a08448bf4153803a10fc1b8850a8207556437b86ef0d7a0cf417c84f71c1e03541be4045803e183c5d79559052a1bdc37793090602265427b833d1c1e1754116843f01d6054c285402d852a556416c868b09aa0114016812b2b324c2418083390b9608b4017810303ae03ac2b9815386e20072022c4d50f4a1ea436c88170aea1b4c90e860907662abc52e8a8f0cea122420780450592488200fc6810dea0ef435e943f003e556411d81d309aa054c102868b04ea07c4095802d0f52205c2ba921d00dd07c635e8681287e007c1028493052a15642fa930906020ce42ea822d0a9e040c0f8856701d6142a13ac6ef0d49081614a823508e20ce41ba415384760ef40e984d52ab2007c14a943f0ab217d434086f50d7a114417982b712821a2c48b86d3102a204440b874b09d21ebc8ed87090e56054c1dc82a9040a09d44f9826f11c606442bc87d10a9d09d613a89f72b922d3a13ac5812c5e238c4e2420589aa26945408a8510a617840c8812f040a1604159855f2b2a167c2828645082a2f541bf827503e9054e1de84d50dea245c369881123b61bbc59d897300de054c173d1ff1505054ea1f801f092615645d785f5077a076458e85790a9e0d0c19c82b1209239740a98f5883a708ec00f85590dea1bdc1de81d3180e286c55383a50bda086c30482e7056e3214037913283a71bdc04b823b003e15641de860105ce0adc271812f065658ac0e98a7c8657138cb0c868d065e0cac96283a513dd0cae137868d09c60cbc89b87e91ba90b9e1de86f7012e1a3411d855909c604bcb148a8d0a6a27f41979136847750fc00f8493035a156437a86f7077a14241738a9718b610342b0821b0bc208ec39f91310daa2d8a173c6f5077a0b9c1d9861d102e1c2426e832b2db230b2195c61d102a13a437a82e717fa1424043801f153655642ac8baf287e17d434083bd0dde0adc4a08b6912e60cac0ec92291cba15e419c854e8c3b0ef437a82e707661a3454d86090c3a46da249d5e3087e331a173c5090ab217d434083bd0c0217842498a9d1f122ffc10d841707e2021c3ef87830e820b9c986823a8927142400f83bd0d1a18e4249863514f518e626e83bc8c6b14242ac801f175e50fc2fa868104de18d42bc854f0aa20d0c1a082b11af918d6284826f0bc20ef46ea861d86da0ef2249c3f10bc258ac5dd8493102a122413787af15164f8c15b8581153114262ac83bd0be226a419585088be31bd437b86d10c3a007c2ac8a13141627b4508943d0be2205451187af056e4f8c2c08a0e8c3b1bd437b860f1426282c22d89ed2cda2842307c6f50dee17e4113827f2ab20cec19e83392ab6211c9df85ff2b320c0400181c9053a019407c82be8bff0bdc8e996bf069a3f640308e011a3109fe2fc87f322a6018413f96be8be31bd400f8559142627b45088bbb0bbe0fc42448cc313f6160415b8a0e8a1315644e4440d952e09bc50543b5a87a20543e1868d0a5e176c33a858927924f749ea854104da06b48e886f71b960fc41da8a97226a282a1bcd62b26b62daa0edc2f503b50d7689591410d961b3420641e386f2078c5338a730bfe29ac244835d14ea1bd4538850914ee2eec532450986f20d742f843798bfe29ac0f184db14cd0d762ff8a6b14e60d740f196d914cd0d762ff8a6b14e619cc1ae81e314ce1ed43d9879f242646c4960931f0af20de4536435d94820d7418a8a7486bb0d742ff8a6b03c6299c26c8a73148219dc244869103224a8453a86f514e214241f88a648bff17fc37c8a708bff078c37b8a7514ce17fc2dfcf090e150d763778a7683c70d7453b81e30be10d761ae81e30dea29d21aec35d03c61bdc53a435d94e216fc5358a7306ba20549ef435d94e616041ae8a6a8b7f29ac5398a7108a20614537963b0af229a4485881506bb1ebc9f18a64818313d406041e38c1e29ac0f18a710bba29cc33984190b7e29a48cd8809100e2004274879f2262242c53b84f506ba1fbc667435d8d4213d43f7835c8b7f29943078a6b14e6078c53883f1191a16fa307c4f914e6078c5388451109e29941059647030917fe3798a7683c7078c37c8a6a86f34c444d141e383c61bc453b41e394e6078c1bc8a6883c729cc0f1881124264bcc53241e3ac76078c0c245f18dde29d22dfd63b030904e609c83f28b730d6c42f4225875608941be43ab8c2254ea18ec61309ea0c7410e8a510756108c1b796a08b532c5c06345658bbe176c5fc45338c060884299403d807a419c83284fb20d5134e27c8c0918ea) (q (ReplayFast.packedGroup 6 0x277c1878d130102092c0e18d11179e2f1415781bb06e64d54415818481a3000c20c810301a2069c05b8125109637048bf866107b61202068c10301a2069e02e82690df506560ca832d2ca9065652c832f16f5034604b800304d20344330834322fd0346984810312fa1a2420c80d1079e08d40c9c9ff1a9103460819309192e25f45ad829705324b34068830f03c607941a288f081a31a246db8b5b021e11e415a80d11592249c0e182f08207536419886e7020604fc37786a12a12133c0a9cd3b262a34e2081c10329b20cf427886130b4e44acb1d86bf0d42042c2518419012e1bbc36884511c1e139c3d6874f0de20ce4198833b0dda38ec6be81ff19b2277c344831d056a070c11883b100ee4b643578d0b10ee09f2085c419262a3d72081c41925a503fe198847081e31484422961a81b31e7c3bb86892d1619b42b140d192c2111a067d14b019d02ce2e980d88073148c000402d87060eda00fc0f1077a1bdc3008039005a007c06880b3012e03fc2ed810307e22fc40978da8820718040818bf10216305c9e28880820718041d2928f0382311c3d7956a81ff3104b668c10816703441de86f70c0200e43778995005a007cb1588151022205c3c387af23b61c2405980ff1af6186c081858c81ff00e437786f7132a0ef4b1588150f5e1e1c016801f0dea09fc18d833b27ba211c0a980831d96380c60140b381a255641de86f700721bbc27b89950dea007c016859b0d021b1435e8433016617e4113827f0d4a07b418d833901fe435c99391011fe2054c2b840b3ac56204c3cf88150f5e1a3430082ef1af632ec059819308b608cc11b90bf1d262ebc0e541938f5e13a43e18675251a1ab49f785e70a82009c1c18203022a0a8418c81b10ed6157c41d871081a30ef437b860100721bbc4ca801f005a0bbc362860f051a159436988151026205c3e187af0f3e1c240c980d10cea162494686ad27de150465d861b004e080c41282a1063202cc418876d0b69064e04b870717fd00e601683bd1712114400f86f50dee1bbc07886010072025c1dd86d3102a205c3c387af0e1206540c9809727c62d3c60b8b1d1509064e04b8585021610cc2c1857b0f16141c2818977032506565c486010da6205c38488150f5e2e044b1896518220cb420b83f127c6277410085070b06064e0c981950e3100e61de86f701e218040168b89003e00e402286d3102a13a43d780d102a631f45b8962f1545054e1de8b890c021b4c40b87091022476c40a87af0f0e040c9f18b49181a2c7453f41038f72042a068cbf918ae31842c093e2808b138c081403981e20ef401c84e302a500e607885db0b1219d41de86f70c0201140168b8908a21bd400f859b0d024da436987bd17aa045440a881106ae009c1c287af23b6492c30d8cbb04064c54059955903da054c01c8543034d00e62288039206e3fc486b80d103e9069e1c2812b01aa5a5441991c1027a0fec24b80770a020b8a0a9c3bd06da0ed2078c02d077a1bd437b86ef07664f0c59d80f10afa054c58e8a9a82a700b41de8b890dea2cec07886f702a61bbc9e186f507660ef43028b3b00de1b6c40a881109d2476caa982e681e30ef437b86f502a6007c6318c0f18fe0cb42ba83a50f524bfa022c02d077a2e2437a801f0b361a0437b86ef0d7a121c237804508ce245c07883b327862cec03781530db620544098811102e13a43a9879f23b61c240d381d3155e303c63f81d9074a59d432784ab0a0a057416941d38afa19d43fb96351fe1069e63195531535054e27184dd18b503c637a83bd005a245c2438b89003e1bdc07884e30c1e0db48db88150e9609dc204810389ba315a078c3bd0dea00b40228661122e2e2436980f110220c6c1b682a923b60bf41d2812b095503c635e868108de0114233866108d6127c24e84190dea1bdc0818439225e16ec2e080f082071a0408181532a160c0421a85d506aa14c20a9c10302a6007c37a85f910fa00a40ea95590bfe211a0a9d56d067a383a081c27f05f608b40488c86808b1af434084190dee08d41bb829d008a000c42840458d7a1a0420c837708ca0b7c00f804505e21064226868103b61af411a82f7053a0a6c03a81030d9a091a081c4650d7a1a0423783dd08fd01161b7802d0d7a1a0420c823505360ddc00f827f034e119414e84870dea0ef400e822d05fe01c4a0f8077008a040c271836d0be2166c58183110b522c12081c8370206321a022c345019100b601686bd0d02106435180450469040e0378d051291011614d95fa805b1a0400f86f50dee1bbc0168045225e16ec081950b277a1294330833d0282352c9af9434820704ac37786f709ee26543408c81077a3c3400f86f5019655640e581030c021b4c40891db02a6074c78686010da6205c384881123b6204c3cf88150f0e07c46d48b6316ca079c5b541f196ae14d43dc8b5483a71804196943b0a6a47046148c2f2cda30aa0a9c18f248e507c0a04103967642ec7478f770472055cb4a822f14050116aac804503a601141d4802d2ab21b3434086bd020608d417a829d06f9011637786f7005a265436683bd0d023c3435e815306360cec08182f70dae08d41ad88110f7e21ac8ed804482a70ef478691d302561bbc37b84f704fe4fb44ca86cd0d021bd435e815305f61984336800b071617f4369881123b6) (ReplayFast.packedGroup 6 0x3e401781a30de201a41c985ab097d03e6378806b0df201a40a086310c6e1bd414a802906720ba48c493092852133c264810508060af2046c2eb05d2013a034c6f1052a01a4180812900d61b0c905812280d318f4046833d0df2089c14a81290b8608ac04680690272018409080f88273089c14a85c3045606e4034c069073e0e5c9988934824304a402782e901d620ba07cc07b011a1bd417c812901f244ac2678398811b04a41ab84072612482c03d829504560b64113822d0b861144035925506c21bd431b808d049e0e5c0dc408d811a1a2415885510d5e2be430a833f1be2364421f81cd130219fc156838d05be06540c881391b46048216fc2df0d92052c4c78aa9207d0d8692a941c86af04a4030918d2745097e12f8eed04b63bd2082c1052661085e1e8871a82530bac094420f845a0072094c0ed105d048e2298217078501ae1ce829500d645fc09482bd041e06e2035c39d024601ac0dcc405009d01ae14a81230d121b0c03585d5045a08ac0dc80eb0876142a0dcc39d08c64e6a035c2950602035436182e9005e114c0dc807f00d604f2190c41907ad0876265848329a1069e1bb8015043905ee0d38181030605ec75242918a324952128c22704a2588c0d04251867a0bfa108c0610ad906861258211052220bc0d082270642198417d83011a22344c0dd80d504a25844423833d06ad094603b8d4304a20074b4783e086af1bec28793151971094603b8d432d920072108c22706420684125961104a2211c10886fb05560d5a173c2e70a7230021abc66106025a54a0f8d790b6e153429b434b9e9a0faa195c88d03ed0c8619082110342089cb0888471a264fc4125832b22f6019437d856d2d565562195d3bd06020ea40e4865900ca0bb2190c3210422089cb088d131a224fc412586c3257256640dd837706964c54702859b0d120d6c09e8077067a19fa190c2272c2234449f8824b0642068c2bb4321a7e2089cb088321051256641bb86c30d120d6c10881a1108e1bec6899599049606ec1a5832b25710d2e8aa83f3096e557a195c13d00ee4c54287833d19710c86113961127e2211c18a8ca284233444113961106420684423833d22a64b2437d82ab1af2038429582110b210c8611396110342211c68682ab8a1e1bea148c22727e2092c155833905f50a262d48f508343344419881a0850f04f403b8cb88507567c2e88e9502d20a420d0d5f5259104e670a8f9d1f52263c7c94079a85238ea021c07905060d1419d86f90c4e1bc431e804300ba04e418e81a12866044c06a859083430d14144828300f20cec37c86f100ba04e418e81410832010c1a082870d1203b494a81a12b0a0e3c1b0873b08f63d548a293d2863b45040a041398df20d1402e828300f2010c19d8123063a50b408980d522f635e4465806d285204e218ec49f093a068203cc34505e601e418e84b92a4e189c31e83e6863b01e4287813f003e133a03cc34505e601e419d816085eb175c0a7816280f3143c1a282f3051202740098011075e01e42aa8cf885e7033402e41a5834a5b8400e851101aa4c22178c0d508d221aa173c4e50a890b8e01a8aca85bf3f2c77d816520dd0b2616f82c903dd0b7e37b8994859330cc16481f7185e19cc1a542c98df22652159c2b309c613944fd42b3942a138450442af8d1a0f04b1542a98d22122429440d192fa034214dd0d121c60974781428d89ba458a13fc87b088509de0e08b38817f02fc1ea413980d604e213ac4d50641037e35f80de839b03346a9407b8ba601ea058c5dd039900e628e8038809702c402540ab815621ca134c5d5098908ee1978a61062a24e211ac235061e5b1a11ac9c3062e2cfa0fac5af03e9074e48281d284234b248a994210015081619783291729080e32c8732840353fc6aa41f585fa0a74966414d829a05640f8ce791bea05fc70e41dd825e04b45df40dd81f203f421280dd07ad057e0e08d5719fe07740af8d7083bb33fc19e81771b69072e21682f283834efc39d833d0382072c39d80b728e2408407786f3011d07060e0873a83b714b423183e083830cf40e5931502a207020e9d0cf120a3f4416390f081df02dc08f930929e603ba0e5c1cb029e054470641cb9e6e056471a41c19c4a38d40b98e76832754cc39781dc82eb1854492410580360412069c0b701a505367b68f2502fe3a7a0a5c14b029a05a40b68e1d277e3aba0a6c6c9277e39e20a5d0791f36390c0bf93bf1db1042698a94990c5d03460a6800301a24c2408b8109025a2eb459a80f502a2053c0a58e1d1e4a52647cd410982124efc717815702b23fe41538f328213053400180d1022e1a2404b81930c5e116461a81092932043c314917f056a1aa4336902508964e4c24594da8213053400180d1022e3e143178459186a04247628e2f004205647998d3d01da10a421f9255201a406c07d823707061d545148c45201105360e0817503a605845ad8db70232022473f814d03963cca0a6c1791d3e05346fa41938d861b040c941d383824efc5068b5b1b6e0464a6792cc82eb06c40e98175277e39fa0e9cf33277e072e0ac8e2e82eb05d4792814d277e38720e0d315022651c405b81b1961e069e0d3817902ea3aba0d3cec502fe3e12068c09702061344001826901a203ac0d3805d0df5069e0819309192e10a4a4c9471016e))))) (q (q (q (ReplayFast.packedGroup 6 0x16e01285cf000a1b440658b4702621a340398b62804b0014065868d00b600945ce8bb900e70e9436889ff12fa138c962405b8d12001436884cb27d6167495685bb0b823d9c0dc950100b6050403993ad1b7e162c44b405b899650fc6db845906c64a7a012c0050dea032c012805b00aa04bc5d183a509aa1a3490492c480b7001437a802500aa032c48581291662106400280cb00b606143f7813f05b9016e485881509d258bc0f14055800a1b441118b9b166618041f88055102a0a3202ac5df000a032c3d7849506b1009600286f50da2032c02a805b004a088a02dc0cb0dea0154244840f0e410156002943901962eac5d88ae3094100960908b9a800b1bdc1de80050b9e04fc377833301a1001e2e7813f02e1001637a86ef077a0014003830b17c1001e0d28005010e08c427c86ef01960fc400382bd004a0154492953700b636f47448489287e310a02dc0050462069404383f1000e009402a9537077a450409f91410dde0ef426f8e3480ab3a0c85c809301220184009943f038d009626581a5000a1bbc1de830b07bd001e0d283f1000a021c11884f90dde001c01284cb00aa3a0c7338259068a0c7202ad5372b0a439a012c2330009001e0d681a5000a1bbc1de80cb000e08cc1f880870bda18843ef87832b9a0c2c5e140078af216242c091b5193e4c2c02d4005834a13e437783bd01961af40d783f104ae03642fc93a111a24e1c127809900b616240f381ad004a00149df80072a4609341b5842f270a536c03093ad1c02425c88c8f1121d607940cb848d0eaa4352003d3bf068a0cec1a096b90a260ad2002c5f9270e4e8434486bd000e56b4129824b04520d141a08055000a4f4c05980ed087e0f141aa81d5072216ca0f3c5890cea0fc45a5967f0c061f0c3fc81e71529016e633805b18850af62ef82bc81334e8412793870bf2069437783bd0132032a15ec6750b122d2cb3f85b10f1102662ef82bd18ce2f4c0428ab5026608843018098857b0fc42ef82bd16822dbc16c8a62857b23441f885df2bf60af42d28c6f030a0b6635c83a50a650af63c28aa081b30ef43778257034a06bc06586890bbe1af43c28a1509964ab49f5855709a216ec2c487070f6a1e7c06c81e70d160d745044257834a06bc27c86ef0006095c3c292ad1429095e2fc86ef034a0ef49f583df0f0a0c1c58541af8dde0ef45f08a37035e0c1c59441af834a1bbc06583bd0bf257a41278ca50bca19d429788d117c24fac63a813317220a4c0d78c4f17222b0411087db0eca181cafd8cb0849f1a1c9e6829906820d7c558421da86216542cb41a58dde069460985f5049e4e7c12b8341043a1a1c558829906bd095e0d28c130bea093c9cf93cd043b087412b424f849e095e1de8ba8834b0ef40d286ef1751069637786f50349093e1838af4834b06946009387043b0c2c4fc41a58dee04cc2518c21077a032c60581a50a8a2d4c09f831f0322135c16e9023067a400a0d2d45924f2079a0a4c1912d5d04a626a89e0800b1af415a917f0292001413040cb8dde093c199824f06760ce419e831b043a04ac09480c7034a1bdc04b81910d121bd41d983bd052a20bc26e969f005e4c5440b81a30e121cac0c3818904ae12d49d080cb1ab21c1c542826f13ed095e04a906b1032413c163825d14bd093e10e8129018e069437b809703221bd41d986ef0d7a093c1de82950d06180426e894923561b3425a90d920f20fb423e9430849f5adc095824f17ca0c2c4948a3a849f0ecc04b8191049e2e9454294fb169d093e30083f110d2436210ec6ef0dee08740d2421fa04a407430c900c834b1bbc37b80970776007c09f81dd0dea05c41d980970bae0cf46db951d204640b41f88c25064e2e92094c6f507661bdc04b8129003e06941838785174904a637b829f025106e62659140834b0c1c00f8bbe832b39bc5ff4151a012054472e4123a042054473b4085808a048c5c14045808a0c3c59b4045810a2dfc0d28b65032a2e1437c804516e204bc8d096c314b506960428b7f062e0dec22d4195810a1bc45bf4123810a1bd45bf408582462e14042811d018202140918b850dde2e0c2438ccc810b296c0428123170a1b9c2688b810dde2e0c3398401032a2dc4a6c84f316b22d94348848923360576294880a810b048c5c286ef17061ad45c0819516e222a4456808509ae136c5b28b592c76184c0078b7c810b048c5c28b810dde2e0c3398401032a2dc430a88a9115a05740d2848d091e0d94a6c80c106620cec19c8b7d0b362cdc042821f19e20c2413988f6834b05740918b8501822e0430a81a482bb048c5c28b81032a2dc430a8b590912057459b8331276a06965be859b0b02448a0aec123170a2e040ca8b7116b212243778b83115222b41918309220e2b4419d8339067a045c877846121fa426c1568fe904e609c40ae875b20620fdc6a19116832b048c3798b84824706545c181230ce62e020cacb810dee2dc426e962b102e1c243838b488273007c094c0032559048e8ce88012262296ca068b80824313642448bba820b188c315824681f30554141406b9e52059475040698de201a414a86250c6e01ac19e834325724624017822d034a11c40d186a506e215ca035c6f90dea1bc4034806b0282133c07c941d0de201ac37c8069028218c43128105089e12e412b4105852a) (ReplayFast.packedGroup 6 0x33a002c00500e507be00281ee8557001415542c9800a0c9215ec00529d908d60028234855f00141c3423b800a08ea154c00519f10a96002858e839f00140e74145800a0512150c0052d9506a600281a88537001451e428d800a3c2a145c00515c90a2600284c084f700144e04263800a377a12fc00513bd09660028b12839b00140e64257800a336212ac0050bf5094e0028a34849f00144c6424d800a2642121c00516bd08f60028a9e846700145494215800a28e2109c0051845083e0028c50841b00145f14209800a323a103c0051769079e0028c7683b300145e041d5800a30c20e5c00516f107160028c88837b001453041b9800a2e5a0dac005196506ce0028b92835f001456141ad800a32fa0d2c0051555067e0028ac6833300146244197800a31320cac005171d064e0028abe82e3001465e4161800a2f7a0afc00518e505760028cae82b700145844141800a307a09cc00515e504ce0028ba6825300145034121800a133a08dcd3b0b723432080c161277e040408940f1823e52649a4961081db058442f80c881d3001461f40d9a40e21649bd40d1aa86230415640cb8a1e40ca05fc165187502be43d815e814307041cc404193a6001405089d70082271c05789d113aa19cc13d919c8083003c4e580af13a201bc02040af801e1be44e540a1801e1bcc4e5400f801e274437880a0801f00144ea80a1015e1ad441188270c2613d4020963b139e003c4e9404180822722050c9d709ba02844089213138a00144ea92f313a5028605089c7017e27244eb91a92c76273a05fc00513aa275c05f88012582116c26a80a1138e271407491bb13a246a4af989ce817f0014b0089d48143114405040b389b619cc348848902ba4672057c005138e1bc44e889d509b6274c33996d910064672050c00513aa028433989d2814300144ea89d7138e136434b92a52db2274a020c00513aa274c33985dd253601044eb89d30d1a50044d04041800a26844ea86f31396274c05080410662270a020c00513aa19cc8ce880b09ae536415489c6803f007c73182331ca1007e11c82372155001637b8004801b003400f84fd0081029e0ec8184814b006c00981ca81474f3c1078302814304d426b81bd100246743228647268a12a204cc12f0291024e1cd929680a3139427182c8802f005c008835b00a102461a2825081173f040668fbe80e75b2c65e406f8a1e450202ac9e720c9013e4f8851b0855011e12f829a807f056c0d8808b1d9d00e698a920b0f763432012c039004a011c01f904f007235d403785bb0b960d9c77180a520be090caa682d6808f01cc01f904f0072011c77180a520be081c41c4047a6ca00e201fc0551dc6029482f863d008e35d401f803900aa3b8c052905f0122410c0cf90a3013e024c83c8263009e0e441cb898b211a421411881928127015477180a50a7d011e02a8ee3014a417c0238263067641e2048c243041a115441c404780aa3b8c052905f0072027c039804704861042023c07300aa3b8c052905f007200fc851809f208620d439b8731008e421429e9533036a08c414f828b129a06641524047a08620d439e877f0e6e1cc402a8ee3014a417c01c81c5013e00e41cb904300aa3b8c052905f007e011c6ba809107964234625836906925a9c1b1409187de11b411883510a7606ca039c0551dc6029431e905e80df015477180a520be00e46ba80be809f0b0c037906b0426013a02ad3bf0073392c0569095007201540398085800a1bea039c03f1c960284056909500e6015404280af2b66428c6ba83c707a608f4048865327760d04821906b27a60a84144409186764c92042ce4b014202b484a8055079a02bc01f809f000a1bec103856f297901ce72580ad212a02bc1048055815e392c056863d212900fe01f805500e6547c057407380aa00fca8f805520be02949b28ee280df0b2c1618fa7023641aa02ac03f00aa02847718e4b014a417c03780398072427a037c63b073e512a02ac03f00aa126405740559aea00fc03d821504aa0d9a01fd095015a392c012d3bf014642540538ee2803f00fc82f400786b617341bb4005804a0014368800701962d1c0c884dd003e000c0378055255a04fa02ac0052ce601540ca406f800a016c95693230329016e19683271661015619e8490800f009400f80050da2001c02a805b060e216a02dc005064e032c26e9355102e1c2418387070dea2b4a02ac025000e2cd400f80030196001437a92ad167601cc5994007804a007c00286d1019604c402a8add05b6173c4ff8007177204fc27180d120320cdc2eb4055800a1374aa288170e121c1c01280cb000a04c4aa2881123b61bd400f8adf1ca6121c2448bb1000a1374012801f000647fc1898054804b04e400fc0050dea009402d806f003e173c37a82ef111a00140659355102e1c240c88505090e132c00f80050da21a0c19e831c80b7009400f85cf01960014344801f052a1a3426593eb270e4ab4341943f0bb25a4c268833d067648741578d59102e155c13787090e0e29fa012c00501960094098805b010a024418589c48123032c0028131270e2d1426a813301e2294a042c0cb000a04c437a8b3b0196001409885df00e6024404984cb255a50fc26882af0109024e18589c88123032c002813127424e1c1278b65064e59b2039c1291215)) (q (ReplayFast.packedGroup 6 0x6d619683291361045e00e84af06e20d4c25f40d9801e4c92031c0d9277e04046a19527250a0d1c0318117035b39e40ab9078822f023c37893b5057649ec6e2816702ae389a06ccba1020102d605a80d9016e53cc96640d981b202d49df93151c71036606c81170169036605a80d9016a154c895418d8c5e497c6c8418bad3e4d541d940a7814e078a0c2c4dd2c25041e47983d10d5d02ae01a8021020e02aa0bcc1152379045e03b920c822341a420e8fa481e703cc8008ee102f2427a079cdeb1599031e279824281170ae440240458552130a015c08b04da03cc0158045065204440c280e9022e505c40988170ea61cac18a80c7031a062c32396a8822f06140f8808b00560444022818501d209b43c092b9195206342768199022e03d40d68619067248d441e41ad819a145c7f1418dab3218540d0818d107a20bc0dd80d50f7e0d34155843c831b0a540144185822203cc0228329035a505c40b8709030a025c26e8214830b00ac04581cf2b3204ac14f804501e60ca408881ad282e205c39588130db21d4c34c824d049e09cc138860304da06140da81dd09da062c0cc864f01ea50ec22f82cf031a0dfc12e8d2d05a1077630a81a1277e0aac0df41cf808a03cc1948111035a505c40b872b10261d4c045802b04da031c14780e9030a062c0d093bf036a143c0dfc2f5007232e20dac4e309ca079c037819883170ca426884ed019a066407a876104ba06340c5812b04ed061628d8250822300ac088808a808b00ac079808b008a044637992af014b0cc400782c2808b06cc1028b95037e2dac18a80c72b321e0409b804500e61a2cb3295ec805703cc01580a502220c3c0d94111825a088430187ff061e06b2052c20d17ca06fc5df80a522be025a052c61509f20212015c08b04da02941878111030a2004960802a830b02943798097032203cc1878b3d06521c9c0c28199030e04ac5bb81dc830b044407980a5061e1dc459e80c109ea061422b803b06ca3792088c1f1014b1afc0798603041a06cc1108323025a0a4c08887650ec61d9c3a587530e56086c37980970322061c0cc86a1014a073c06084f52a1207b413581b50b261a6c169418781ea136c0c3421b841a0c1c06342158e0e084a079c1af0116085407992af03e108560d7820f861e078a015cbd10bee2ac495d81c311a208a41af84ff0055022e30a820f010a083c04583310589022e0458215061e2792107c6f3011628ec0458215037e457c7c4420592920814562408b841e022c11982050436180c13785e1062e06cc0d686d5102a1d2c3d7965b2c42099430f81b5012a073c1f68611286206641f381e707465aca16cc615055508ce10780f3958a06bc2868a5e8117083c30a808b09da0212045c20f01160c5c0d6408b841e18540cc82330436134411880f3129220543a5962101160d1451980fd012a0214287833b1b21022e13781990c2a13440428317062206cc06380f5022e022a119cac50b7e06ba107c30b04661bcc10782c5801e0b1216bc6f3058b11c4161c003264908ce198830b041f0c5c10641cb8d1211ba0e2c4f3171a44f20ccc1cb0766066404b8233041e06fc1878c2f038a2eca0e5c1990df2025a0ccca91041e0664400830f176644c4b618c53001e03fc00784f9000647ca0ccc1cb03322eca0e5c20f039607c618a80c68397072c10741c5841e0b140e2854522be025c0c88a91044e11241d983f10c062d7419482c309ba43620e2c20f22be025c00184f303e20712162c31714090b0e6298243801e47ca119c6f318a507160e28c5283e3204490981cba5820c5c620878114090716aa28b5c83330c3c107417d92a255fc6864133a5021c7493f400f8de60cc40e286610332003c0be81330d3e0beca5d8317139628648fb89aa838b1a8497c417d801e1a8434f81330cc20cc40e581c505f64be411981a4801f003c121817c801f07c4161800f0266122418b81b282fb04cc26d86610d421b7c370910705fa4be47f4816702fa426ca0d8f14858719840cc42438d420474b6d81f18dbe0cc4330819902661a8417e92f9045e0d141a18b5b29fe506c26d81f0845f136c0c8822e846752ec8fb419986624b22099c1330d3e1a84330833125921bc40cc8041140a28045018c71134d066618b81338d42198419892c902521a7c0cc8243041e08cc3788eff032d02ce598805b81662ea409982c300b639645cf42c3974a2e8c16180b317520cb4099805b173e178c26e8eb080b72e941628ba301662ea4099805b26ad0b1637c8b9d02660b144ec85eb01662ea433986990ab50b1616b931105b202cc5d481330ce60b140c285992a5a2e8a16cc0b300b62ea216bcad9062a04ca165c2992bf10b169888e6b03c50b0e37c8b9c81670b0c0998ba5058a15141658b9b0de202cc5d142cb974a0b142a2848909b613e427983ad166203d450e920703223fa422c862c858b2e94b6e81330bba19cc8cd880909d2078c06081852c5e2cc2161c6f31739087e7f188751fb907be17381ee82ff05fc25341f1a852079410f90e31dd207c411b8040843f087c1628fc11f6e3f2411b82c300810b160be8ef51df208dc1628040843f389c0be8dfa82ef04fc03680d5105d05ce98a8d90819f03ec4b58619019e05dc7688173169905de0be81771f21033e4b580fb0c32161c10f4073852a) (q (ReplayFast.packedGroup 6 0x64e73e80048317215c002418991be00120c3c8c3000906163f580048303114c002417f889200120b8d6a5000905ae30a825482cf18548ee4161ac8a00120afc4bd0009057630a92d8829f182c0024149874200120a0d531000904d6a958004825718549c940ff8fda0012063c6150b4502ee31b8004816b183400240b18be60012056c5ef000902ae30a840a81531bc400240a58df2001204ac63f000901060da8040810b003c042404b800a025402580a509ba0692052c335100244c426e828514b1012e002804b012a138c037823d066a2004898828514ad02560258451001e00140cf886d158a025427c96471512082c55d4095955a135c550963b0129012e007804b014a067a025c04b22be0612052c005001e029405480ab0ce602b454a84db22be2ab2056c4e52d522952055cac509ca0662054c04b1541029627184e1152902560cf8ac5155a2aec0fc8a88808b13cc1d6804480b71bcc001400f8662003a004c00902ce05ac12d8ea8801f003c16b4057830205fa028c41f0595012e3688050809302d438240178092012a00ac33d04cd0016002830f002e005402b84d700b62f2c5f0405b800a005427084d7062e005c251805b03ee02a451b82b70f0232c41d98b3b060a2b0202dc6f30129015e02b8005062e0c5400b805b146e03fc129405b802e016c59486f30149016e00a812f002e00149578781194a4b846104057802a04bc00b84a3027e2f8402b8801239a08645d886f30d4213d40558bc880af0014059805724d5005e59d8699065a00542719305000900560568015000a016c1d986730162466c4058709002e0c3c44696d9176102c609a80ad000a0c3c5e440ad802e0bbc44680ad0162001402d83b30ce6466c4058709100244c400a8b3b2a8a5b6462740b1818e005a056c017026a02b40638c90815b005c177888d00b60ecc59d80bb0009016e00285e9167602b4187805a815b00142f48135025600542a284db016227d41d9867316761e045778715015a1fea00bc135002e021207fc00f01fd005e0028017266e2ef209ad15f026a1bcc1114135800a457c5fe85e90de631d4177801516760ecc19580bb865a3ac2056c7092db100560028015015a005409a8419000a0ddc15b82950d161a846348a9b18ea0ecca00882b18c61e0405d4135802a2ef400bc30f0009005600a806f010900568a0806f09e20eb48958613002a15ac9058553124a0f9a00ad3fb00de0ecc8958613075a001408184f1002a19cc35086c1090e10dc1908017001609fc03b85d907ce466c1f6880b0e12140c187888c8257255400240c189b65b6205dc317142102b618a8b0481534c1c0024095820630da002c095015205c4a6c800481531b440548084812b02a404a81610662021204ac0a9041202540af812f032a00141778275027e05c435084f5015754240a440a98de605c4054832d032902a637981710152062c40891db012a057c8ff8140815302540af84e309ae05c43798208812b00140548095000a13740558170812b00142778193000a44ac09580ad02e210843f7815d0d2a4d4c40b872b102a13a419781a9167601bc22b820906ca06440c4809507c60fb486c40ad800a02ae05594d8815301bc1044005832a065c05481710de6082426d80ad02c200141d940ad815205c43798209032e02b4279815f081e0a9439040ad8152090c0b840a9832e0ecc0c982a10152064c196815f032e04bc42640a9815a04ac05481d1089d02b6304943b0322457c104400596760a4c1778197091202b4002815f025a0a4c07a869d017611741b2819304421ca404a859681770c7c3c98b872346064a056c31f09b6103c16681350ad102ae18d86e50de61b9c370833d04120cc40ca819302c2106c055812d0fb61d9c58892d30e5638ec0c381970182169c08583c902b902ae3798191041101e6309821c80ab01e4a17403daa860a8c14140379f6209747574035838234f2017cf6b029e4082013d3bf04c2001e0568007001b143c09083ad0551001e6a180ad006e001ca93807900ee259c25c84390002035409d80d9068e45d40429189087e142c4618623022d001e056807712ce12e401b843901aa04ec0139315277e549c17b82f9013a017c8bd843f0882001c007829f00020ce4230802f034623cc01a80850c2a041417089e9001a025c46b83ff03fa22dc02a88c102ae05a4745400d93d2003401e80ab0322392c72284fb1c8d02b601b93bf0e7601dc06a92dd0279009e0138037854e16b429281c0804f4c549df8e13037601dc06a813b027a02b470a8e25087212dc0008e2309fa05bc70e95270342386412c81a701b24a1405d8e21087e387c01383391c364f4c0ff81a3006e03a49bf40ada77e4c54709807701aa04ec0dd81571f4a10e40008fa3015a1f1c7c9843f0472350c7d082d509f627bca9381a0815b4c549df8e131a86384c0ab8fa5087211847d1800103763e8405684fb087e3e7416a8e4109ca036460541bb9c4e055c7d34037806e00d470b8cec81734efc68680770a1e02e41558043037645bc02c82590342095a0ddd3bf1a1a0aac021834700ee143c05c8e0f066620bc3f581ad89ba09ea06cc07701aa0c34121813a80b30164a8181a68173000c25a805880c7018c3a380b9068e03649df81a1285206b441b8d8d0562383a0d6c041035a) (ReplayFast.packedGroup 6 0x17c07e80b71a6230d406280fb068618a408a8d3d00460e2405e8151016e18a400480c312d603140c78051004a12b402393cd000a007406781e906e2059a012c1ff046a0b1c1c0892b006e026a011c05f016e34c406293cf05fa0bfc32c86610cda0a742e585d5045a0bb400e83e5069e080a00dc0cb0d91004e00984d1001e008c00d833b03424efc0128029014a00e46688121197100e600d801309a2003c011833b03420094113817f00534efc074850f1972481c0378cd0804b006c00984d1067606849df8023001e058c073804d039e03a200dc01b0047004c26880908037006c007801300520d1c021804b01d2143c0128329004500968a980130052260c942805700723f4200dd153002613440148227048a0d040998343250a068404c8082802700a400d800309da0334009833b05020d143a392f91b21008e022823b062a06e200dc013001e010c19d834500c60b646f94013805208c4009800304a206849df82f5010a05840d1801b22f63e0c1a6401b8006012417a801b1dc63d24012905f209e008c12e81f303be1d3ca929095007a4a049d3906b0b6a426a01ec0cb0d923e9c19c9543007a0b1c51f401b81f2482c7c18cd0802700a4009825103424efc00d8001037d006e17a941f0a1e109a009c0a5005213b4039920700aa033428d85170a2a004c68680d700525694015876f001e08c41a3831b05de0b8c7b181ff0036185c0358f4721323e9401182a3071254d447b876b01ea0c647588afe80373dcc0aa90928027145c28d8073019a00a48bd805f00261a140ca938d1b4d004e039802922f6017c0328013271a15b2009c0730052004c28a80cd088a45ec02f806700364e349f88362802700a48bd80650f7e45bc009856c80e713b406682270602598428d80a080ab03349df80551ef6454a02ac07700aa13acaac405580524efc108809c808f344c0404029ab32011c09b8227052a1b0c01484ad00aa02c40a44055808e566409b80730cbe003c0864047844e462419d800f052a1e04acc8029067a20bc41e80d5069a04f40c28d130342344403b81cd01d2145c6ac8d6507ca18640ae8d1c808b24e456b8329149d006609880a6800b002402180b12562001400c810f056a45fc12086670532052200cc0050012010c05892b116b607946db81711a22174c114847d0032031404685112b5202a4019c333011e23c4107828c803302c400480431a2205c42e980ff038608a40028b5b1b6e4ac409a83430b4214448bf80190cc20892002c009008602c45ad8db7054e047c002949905e249542e980ff031202a40e1833d011e16840918431032e0e9a004c009067a002402280090066506c0048345006656a471d813f053601545ad825700b60a2c26e81e5008d016e9da94d900f101560198015a2be04fa004c015006656a409f805b015653649da80092a4e01e2004c033002a016c05586f304ae06449da94d9068e45d44a58ce50536015472a800902b2052a004c25b00124efc3a440ab80660054055813f01920d1c8ba812f021b03a416c913a819300cc00a805b051604fca9382c9075a0324a1986c92d56137412b40c981da032406d80838106052a02dc01500b600cc09f84b5021a0b24918410d802a00cc09f84b501aa5aec0b940ab816a02e40548015006621ec144828b0162010c1c582f124da029412b819109ba41e470793bf1d210056055801481730294001406b82aa01aa055c033027e12ec25a913b0005005619d8033027e21ec00a80ab036e4efc1448cb9097254944df82410492041437282d88157005419d80332b5238ec09f887b017202ac0868d0d017612e4287815b1e8a152409c807d00160efc37080e882b70cec0ad40b9802a0cec0198e3b10f65aec06a833901721b841ad854902b7092c144410d867600cc09f80ab1a1a12e408641399a22092c5eb945a821b078414440ab806638ec8bd80650512582c1784015867600cc71d887b02720a240ad80ab021a34441258d13002a45ec0a3806517ae0722086c469036e2064141867f02aa337a055c0332a4a056c09c810d006650cc8bd941f1972019c02f80010155043619d82890496056c6868d7d0a1e095c0c8810d03460a6c12e874882b704e4019887b277e001c6a18014827302a4199412f827e21ec32b865f096e046a065c6511d21026602b816f03063a9a019c0990066011628d800280670a2402280a50066095c097815b09ae04848194099808a02a402280a504ae0a2c26e8003162204bc2eb4045808a07440ad80cb0de6095c001809881970ccc02281d1025e056c14584e30bae032c12b80cd0e7634ec9df8fb2819706441648ff8808b063c065825703ba04e41f88b11008a13441458601059243620eec0cb04ae056c3c2813881971bcc0cd83450512146c06581e30b9207720f1cd1303b9032e145812f02b6138c065415b83c63c1c0ad41e3862a0c1c0ec412f825a04bc157831515b5077628784c283a32c442758002827302cc18783070271073e2878d3a837709bc18581e281e301a4021814f083612fa042c6150109012e30a804a800b03c400240938c2a024a034c069000904160828004836b18541a541a985e600120d3c615072900ce0198004834b18542ae4043808600120ccc4c7000901360268004832f09a400241958c2a56d202ec05d0009)))) (q (q (ReplayFast.packedGroup 6 0xce42308107002a03549b38d6510f604ac0eb8f450a8e0a7c13c83d9009a00840ab8016809b000401d80250092143c014801501aa4d9c90380468093457c00040479c9202fc6fc402b8056000201dc015262a000401484ed093614dc28782171971005600080150053146c19e804d00ad005601d8001002a00ec01480010a1e004ca7e8d0c8077073c00040298002066c000850f00523432015c04d002900a6000850f017a34ec012c025006e004c17b9692804b0054000c025067a0002012c0e9001e0024344800101be009400080e90052003c1a2804700120d0c01d86610dbe45fc153857f0056210a01dc02501d257f4014402581d2003c00486890076000402494d900a20d1406f8459001a0d0c0128489186a2ae41e883db054e4efc8bf82b50406320c0e1809303f500960748001001e01440e294d9007600943c28544809303a4000804900a3003cad4813f001613cc02d4049801a03a4007803b00920c3c18b8f2b10161c2406084f513b50126074804909e603a4007823500760764a6c867d040d01260748001001e002434480df046a04b418f830b1f0a13d4131400b807e002403b80b7054e002c092917e800303a400080030d12018435f800f24be1b8c373804904c24efc23b805307d20d1a024d25f262a014c1e88cc5008e0482000c085001a018403580e900920144a9286bf001200ec00084b700d20ce4370833b02ea16f440c8055037610e46d8810b046a0ab41178d3f061e04a2035c0e9008e04fa028c04900a200ea034c0e900920004ad4805a80a306444769315036e3302024c0e900c2350c5d080770d7e002400080d9096e011c028804880c301a40308d0d01aa4c54074800f027e5aec2798cb880c301a443d93bf01d2003c23481b700c21b7c65c4069801a03a439d8d3b0dce4efc0844053831a006a00bd0690222014c00b406383ca074c11a406180121a2408d4057802a003201ec6a902890076004829f01d200ec021805d03220d1c006804b10f656a471d846901aa5aec98a801d004e290c3578cb900fe008421c810500ad005e38982e50eb61d6400b907c80770024030803d0072018401d80e900ba010c00680011c76036c9368ba1083610f40a1807d020a06040a04061807200ec004806100c6003409f95a908360cf407483390086015423480eb02be097a031c061007603a419e805c80c300ec03080e9000a097a030c03b00c2003400d96bb277e03544be895e80c303a402e4049998a0ff4024813f277e5aec06a8d95096a3a1201dc0610075012611f8048807700340818009027e106c90380a92b521afc309803b075a50c403c805b2a4a06d434f81a5067201546d8825e80c3040c35f80090d1213cc09089ff027e070476686e70dbe408469e83f516e900e6360803880af034433f405580b201c403b8d2080a30ce402c404f86861442023c3ed0c2613cca18803b875a13cc30980a9001e106c58880092d761a24070803b22da04740d39378808b06b412c403f867a00de023800f006e03a40214037808e00fc026804f008a0d1c94080370083017400d403780824efc01b80d512bd00de8c4822d00d208ac2e5800f00ba045c01b4045807e011442a9284808b013c023803f068e4a04022404fa8520d0c01f801329fe0134023800f16b6013c8c4806902ee20f40c384c9038e152c21180f0809f00fc2d780412d2a02e4a0d814c809b0214023c0470a1e00fc2769207009a0d14258404d807e011c27692070a1e0134942851b1b210136020819b068e48c48ba80d522be01b2023c50f007e011c026801b262a4e9c29b8013008205f2026c04722be143c01f8041001e1b0c03b8013187214b49d3809d10aa018c34482952312172c2ea81db03de0acc043814a808f00fca0d819b007e16bc8af80410686004c100814d02ee5a5201fc047007e011c026800d00a2013c07780a0809f13449df804e809b011c026931500821e544a84051808e01040d8851b0c5d011e9848046808b000c00d4041801e0104022404780060032022c047062a0112020c00f008e0c6c95c83170081011e023819f065206e2026c4ed0019012e17c814680933f340b49072808f0cbc19681bc800304fc00040298052003c3798097008e1e1418780b2808f003c5df830f005100fe066800c8053084c0f381b3001e0834149831f035e08840458774804f56742e3816902da37b200dc029003500960ea830f17550036006803f004e009428781c0807f0004006803f03ea002201fc001007b0d0c2e2400d867a0006013800d0002054a006c00d004e147c079400d801a4c54013850f1a71003600693bf0855009e5888121004e00f498a842b277e03ca01ec027007a0cf40fa403d9622009c01e811916b636dc0048047007e022498a8049011e39fa024c3370b89011e01f8689262a26540e5812125c900fe34480dc807b2c4401cc121015d009e013803900122c4419e8343004a02dc1538dc122fe04848fd4027804e0afc588865b0cca1afc01e83f9079a12144ca81911ae900f601c8b1113fe175c69381691a8100e6361802700720cf40898025016e0a9c6e080e51ef24db405140398d8600e4013c027057d00e6007833d020200940118746806f172c2ea807b07c100a604c80571d5e05b47cd402582f600fa011c02306860024030808f0a4e) (q (ReplayFast.packedGroup 4 0x249c0114029801a000405c401f807e002200cc02f057a0cb411a400380520034001801700460d0c41780010152007c00c804316b61f9c016819d052202dc0a781ab005500b60118343002e00a40068003003e00045ad87e722fe0ad441780a90032010c2e585c3024e080c2a5809527120f44019402b802e00ca014c029004700040528024803f00042ea80170026007c0528d3b00ba0aa200fc001014a00040024019817a4aca00bc0170a1e005c000800d0352005c19e9471000202a40119315001a034c21c8c35068600fc04f8b5b023e11cc1a294990072001400c808f0c5200f43194019802e10fc004931501f630d41c4896b0d1200342188001003211d416083a7052e2604a708dbb15f2023c314801f02f1006607b81eb011e05440a2823500320af2014c51b00190096000805d0019005e98a80a1067a00d200ac0a5000300040148017002a000428793150141005e00a80010a1e035401d92070052005c8af8286802f000401484f9007621ec903801501aa143c28b8515004a3594015804900960cec19c954f027e4d9c0838d591b4e1184009929115f2005c41e8dbb22f6019c03280c706fa05ac4c08047005a00c41c493b90d62087c0b28c94802f000401d80250092553c28b850f005200ac19d8da7027e4a440098515240e) (ReplayFast.packedGroup 3 0x1600180150002004c01b833900ba001498a920b105e017ca7e80451c1d00160018037002a000402e8339008621ec0068017000a10e400380012a86206401386af055a07fc11b802102ae09f4521874d0e9e541c2da867f017623b2002c0150002017401b8339002620bc0024017802655b4001400d8006004cab6801500020174001887b1a1a001c65c4005802a000412c81ad0326383a001c001014a00940008003003e56640024003802e008c130833d000202a400680010006033401680ad005612cc0904003800600a49898017003100b600b802304c200a45ad83430fcd00ae0008003002a00e405a82468047))) (q (ReplayFast.packedGroup 2 0xd0c5ad8062801f000cad4800902760354027400d8006002409d80e301aa0d0c02c4007801e001600a8005000e003419c801c801b0014001800701aa5aec98a801500020102003c01500020174002800d000e0024001887b025e0ce402a400d800e006c9df895f000a023a003c003000a2e8406d833301d9) (q (ReplayFast.packedGroup 1 0x56a443d813f0012457c006801100fa01fc00581810002000c0cc818b1eaa01d2004c0032b5238ec92f85af0002010c004800f002201c40af80a5067a) (ReplayFast.packedGroup 0 0x4003803f0003000400180a90009000e19e80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34780 : (runProg 6 (evenMask 217) (s34780,get4 s34780 0) p34780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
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
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h30 h46 h64 h78 h79 h87 h91 h94 h96 h102 h103 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34780 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R Z7303 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z5160,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2061 103),(R Z5686 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2808 53),Z6734,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z225,Z4293,Z7463,Z225⟩,⟨(R u96 Z1222 96),(R (R Z5253 u87 87) u102 102),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,(R Z5840 u124 124),Z2239,Z2239⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6865 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z546,Z4590,Z7730,Z546⟩,⟨(R Z1498 u94 94),Z5390,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2472,Z6090,Z2472,Z2472⟩,⟨Z3321,(R Z7005 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z724 15),Z4708,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1828 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6370,Z2671,Z2671⟩,⟨Z3671,Z7176,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4126,(R Z7366 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),Z5177,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2121 121),(R Z5704 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2885 u64 64),Z6758,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4341 u91 91),(R Z7484 u46 46),(R u4 Z335 4)⟩,⟨(R u30 Z1299 30),(R Z5291 u87 87),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2293 u124 124),(R Z5857 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3037 121),(R Z6897 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4624,(R Z7844 u46 46),(R u68 Z586 68)⟩,⟨Z1566,(R Z5409 u124 124),Z1566,Z1566⟩,⟨(R u128 Z2494 128),(R Z6154 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3422,Z7038,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5058 u87 87) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1864 68),(R Z5527 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2716 u124 124),Z6482,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3733,Z7196,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4178 u124 124),(R Z7407 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5194 u87 87),Z1108,Z1108⟩,⟨(R u106 Z2181 106),(R Z5804 u124 124),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2914 57),Z6782,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4398,Z7567,(R u68 Z373 68)⟩,⟨Z1344,(R Z5309 u87 87),Z1344,Z1344⟩,⟨Z2344,Z5954,Z2344,Z2344⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6920,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4658,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5430 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2582,Z6236,Z2582,Z2582⟩,⟨Z3528,Z7071,Z3528,Z3528⟩⟩,⟨⟨Z903,Z5087,Z903,Z903⟩,⟨(R Z1950 u46 46),Z5564,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6614 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3778,Z7235,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4237 u87 87),Z7432,(R u68 Z169 68)⟩,⟨Z1140,(R (R Z5220 u87 87) u91 91),Z1140,Z1140⟩,⟨Z2216,Z5823,Z2216,Z2216⟩,⟨(R u121 Z2938 121),Z6818,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4495 u102 102),(R Z7656 u46 46),(R u65 Z430 65)⟩,⟨Z1409,(R Z5337 u124 124),Z1409,Z1409⟩,⟨(R u15 Z2414 15),Z6018,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3244 128),(R Z6942 u46 46),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4679,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u106 Z1752 106),(R Z5480 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,Z6302,Z2639,Z2639⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩,⟨⟨Z942,Z5109,Z942,Z942⟩,⟨(R u103 Z2024 103),Z5583,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2757 53),Z6682,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3828,Z7275,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,Z7323,(R u65 Z23 65)⟩,⟨(R u68 Z1004 68),Z5164,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2076,(R (R Z5690 u102 102) u124 124),Z2076,Z2076⟩,⟨(R u53 Z2821 53),Z6739,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z251,(R Z4301 u124 124),Z7468,Z251⟩,⟨(R u96 Z1228 96),(R (R Z5257 u87 87) u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6874 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4601,Z7789,(R u4 Z555 4)⟩,⟨(R u30 Z1507 30),Z5395,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2479 u64 64),Z6110,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3337,Z7011,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z729 15),Z4716,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u4 Z1836 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,Z6394,Z2677,Z2677⟩,⟨Z3677,Z7182,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4134,Z7383,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),Z5181,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2128 121),Z5789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,Z6764,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z345 4),(R Z4345 u91 91),Z7501,(R u4 Z345 4)⟩,⟨Z1312,(R (R Z5295 u87 87) u124 124),Z1312,Z1312⟩,⟨(R Z2318 u46 46),(R Z5861 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3072,Z6904,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z592 68),Z4634,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u15 Z1570 15),Z5414,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u128 Z2499 128),Z6174,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3462,(R Z7049 u46 46),Z3462,Z3462⟩⟩,⟨⟨(R u65 Z849 65),(R Z5065 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),(R Z5531 u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z6510,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3739,Z7200,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4189 u87 87),Z7414,(R u4 Z156 4)⟩,⟨Z1121,(R Z5202 u87 87),Z1121,Z1121⟩,⟨(R u106 Z2185 106),Z5809,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2921 57),(R Z6789 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,Z4418,Z7579,Z384⟩,⟨Z1353,(R Z5313 u91 91),Z1353,Z1353⟩,⟨(R u106 Z2375 106),Z5970,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u128 Z3195 128),Z6926,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4662 u124 124),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1659,(R (R Z5448 u91 91) u102 102),Z1659,Z1659⟩,⟨Z2601,Z6260,Z2601,Z2601⟩,⟨Z3539,Z7079,Z3539,Z3539⟩⟩,⟨⟨Z914,(R Z5094 u91 91),Z914,Z914⟩,⟨(R u103 Z2008 103),Z5568,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2744 117),(R Z6638 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3786,Z7245,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4242 u87 87) u124 124),(R Z7440 u46 46),(R u68 Z173 68)⟩,⟨Z1154,(R Z5227 u87 87),Z1154,Z1154⟩,⟨Z2222,Z5828,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z6826,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4499 u102 102),Z7675,(R Z464 u42 42)⟩,⟨(R u96 Z1431 96),(R Z5355 u102 102),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2428,Z6038,Z2428,Z2428⟩,⟨Z3263,Z6964,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z712 15),Z4689,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1788 u39 39),(R Z5484 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2648,Z6322,Z2648,Z2648⟩,⟨Z3596,Z7139,Z3596,Z3596⟩⟩,⟨⟨(R Z967 u91 91),Z5114,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2028 103),(R Z5672 u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2761 53),Z6702,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3833,Z7284,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R Z7339 u46 46),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z5168,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2097 57),(R (R Z5695 u102 102) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6746,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z4306,Z7474,(R (R Z279 u78 78) u102 102)⟩,⟨(R u57 Z1242 57),(R (R Z5282 u87 87) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2263 u42 42),Z5849,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u57 Z3002 57),(R Z6879 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4608,Z7806,(R u4 Z563 4)⟩,⟨(R u30 (R u14 Z1517 14) 30),(R Z5400 u124 124),(R u30 (R u14 Z1517 14) 30),(R u30 (R u14 Z1517 14) 30)⟩,⟨Z2484,Z6125,Z2484,Z2484⟩,⟨Z3353,Z7025,Z3353,Z3353⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z4723 u124 124),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u68 Z1851 68),(R Z5505 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2683,Z6422,Z2683,Z2683⟩,⟨Z3697,Z7186,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z88,Z4159,Z7389,Z88⟩,⟨Z1076,Z5186,Z1076,Z1076⟩,⟨(R u106 Z2169 106),Z5794,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u128 Z2899 128),Z6773,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4350 u91 91),Z7514,(R u4 Z352 4)⟩,⟨Z1328,(R (R Z5300 u87 87) u124 124),Z1328,Z1328⟩,⟨Z2322,Z5865,Z2322,Z2322⟩,⟨Z3076,Z6910,Z3076,Z3076⟩⟩,⟨⟨(R u14 Z605 14),Z4641,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1583 96),(R (R Z5419 u91 91) u102 102),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6202,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3489,Z7057,Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z5072 u87 87),Z885,Z885⟩,⟨(R u117 Z1914 117),Z5555,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),Z6526,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3758,Z7218,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4198 u87 87),Z7421,(R u68 Z161 68)⟩,⟨(R Z1126 u94 94),(R (R Z5208 u87 87) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,(R Z5814 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2929 57),Z6797,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u102 102),Z7602,(R u1 Z398 1)⟩,⟨Z1366,(R Z5321 u91 91),Z1366,Z1366⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3211,Z6930,Z3211,Z3211⟩⟩,⟨⟨(R u30 (R u14 Z660 14) 30),Z4668,(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨(R u65 Z1692 65),(R (R Z5452 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6272,Z2608,Z2608⟩,⟨Z3566,Z7089,Z3566,Z3566⟩⟩,⟨⟨Z919,(R Z5098 u91 91),Z919,Z919⟩,⟨(R u103 Z2012 103),(R Z5574 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2749 117),Z6656,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3799,(R Z7261 u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4252 u87 87),Z7454,(R u65 Z206 65)⟩,⟨Z1189,(R Z5231 u87 87),Z1189,Z1189⟩,⟨Z2226,(R Z5832 u124 124),Z2226,Z2226⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨Z493,(R (R Z4503 u102 102) u124 124),(R Z7701 u46 46),Z493⟩,⟨(R u30 Z1450 30),(R (R Z5360 u102 102) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2439,Z6054,Z2439,Z2439⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6976,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4693,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1803 103),(R Z5488 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2661,(R Z6336 u46 46),Z2661,Z2661⟩,⟨Z3620,Z7158,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z973 4),(R Z5132 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2044,(R (R Z5677 u102 102) u124 124),Z2044,Z2044⟩,⟨(R u117 Z2781 117),Z6718,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3858,Z7290,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,Z7350,(R u65 Z32 65)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5700 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2878,Z6752,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4323 u91 91) u102 102),(R Z7479 u46 46),(R u15 Z295 15)⟩,⟨(R u121 Z1271 121),(R Z5287 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),Z5853,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3012 57),Z6886,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4616,Z7835,(R u68 Z577 68)⟩,⟨(R (R u30 Z1522 30) u32 32),Z5404,(R (R u30 Z1522 30) u32 32),(R (R u30 Z1522 30) u32 32)⟩,⟨Z2489,Z6142,Z2489,Z2489⟩,⟨Z3373,(R Z7031 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z773 14),(R Z4728 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u68 Z1859 68),(R Z5523 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z6466,Z2693,Z2693⟩,⟨Z3727,Z7191,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4169,Z7398,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u30 Z1093 30),(R Z5190 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u106 Z2175 106),(R Z5799 u124 124),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2903 128),Z6777,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4366 u91 91),(R Z7553 u46 46),(R u68 Z366 68)⟩,⟨(R Z1337 u94 94),(R Z5305 u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2330,(R Z5869 u124 124),Z2330,Z2330⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6914,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z645,Z4653,Z645,Z645⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5426 u91 91),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6222,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,Z7065,Z3501,Z3501⟩⟩,⟨⟨Z892,Z5081,Z892,Z892⟩,⟨(R Z1945 u46 46),Z5559,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2736 53),Z6594,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3763,Z7229,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4222 u87 87),Z7428,(R u68 Z165 68)⟩,⟨Z1131,(R (R Z5215 u87 87) u91 91),Z1131,Z1131⟩,⟨Z2207,Z5818,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6806,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4490 u102 102),Z7634,(R u65 Z422 65)⟩,⟨Z1397,(R Z5328 u102 102),Z1397,Z1397⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨(R Z3235 u64 64),Z6937,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z669 14) 30),Z4673,(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨Z1718,(R Z5475 u91 91),Z1718,Z1718⟩,⟨Z2613,Z6284,Z2613,Z2613⟩,⟨Z3585,Z7098,Z3585,Z3585⟩⟩,⟨⟨Z935,(R Z5103 u102 102),Z935,Z935⟩,⟨(R u103 Z2020 103),Z5579,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2753,Z6664,Z2753,Z2753⟩,⟨Z3806,Z7266,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4278,Z7458,(R u65 Z213 65)⟩,⟨Z1205,(R (R Z5249 u87 87) u102 102),Z1205,Z1205⟩,⟨Z2234,(R Z5836 u124 124),Z2234,Z2234⟩,⟨(R u57 Z2951 57),Z6853,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4507 u102 102),Z7720,(R (R Z540 u79 79) u91 91)⟩,⟨Z1487,Z5383,Z1487,Z1487⟩,⟨Z2454,Z6078,Z2454,Z2454⟩,⟨(R u128 (R u96 Z3310 96) 128),Z6989,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u15 Z720 15),Z4701,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1818,(R Z5492 u91 91),Z1818,Z1818⟩,⟨Z2666,Z6350,Z2666,Z2666⟩,⟨Z3642,(R Z7168 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z982 4),(R Z5137 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2050,(R Z5681 u102 102),Z2050,Z2050⟩,⟨(R u117 Z2788 117),(R Z6727 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3862,Z7298,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7304,(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z5161,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2062 103),(R Z5687 u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2810 53),Z6735,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4294,(R Z7464 u46 46),Z228⟩,⟨(R u96 Z1223 96),(R (R Z5254 u87 87) u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2240,Z5842,Z2240,Z2240⟩,⟨(R u121 Z2979 121),(R Z6870 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4596,Z7770,(R u4 Z548 4)⟩,⟨Z1499,Z5392,Z1499,Z1499⟩,⟨(R (R Z2475 u46 46) u64 64),Z6094,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3323,Z7006,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z725 15),(R Z4710 u124 124),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1831 4),(R Z5497 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6382,Z2672,Z2672⟩,⟨Z3672,Z7177,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4129 u91 91),Z7367,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1039 53),Z5178,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2123 121),(R (R Z5705 u102 102) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z2890 128),Z6759,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4342 u91 91),Z7486,(R u4 Z339 4)⟩,⟨(R u30 Z1300 30),(R Z5292 u87 87),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2295,Z5858,Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z6898,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4626,Z7846,(R u68 Z587 68)⟩,⟨(R u15 Z1567 15),Z5411,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2495,Z6160,Z2495,Z2495⟩,⟨Z3452,Z7042,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z840 65),(R Z5059 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5528 u102 102),Z1871,Z1871⟩,⟨(R Z2717 u124 124),Z6486,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3735,Z7197,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4182,Z7408,(R u4 Z152 4)⟩,⟨Z1114,(R (R Z5196 u87 87) u102 102),Z1114,Z1114⟩,⟨(R u106 Z2182 106),Z5806,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2916 57),Z6784,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4406,(R Z7574 u46 46),(R u68 Z377 68)⟩,⟨Z1346,(R (R Z5310 u87 87) u124 124),Z1346,Z1346⟩,⟨Z2345,Z5958,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6921,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4659,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5445 u91 91) u102 102),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2585,Z6238,Z2585,Z2585⟩,⟨Z3531,Z7073,Z3531,Z3531⟩⟩,⟨⟨Z908,(R Z5088 u91 91),Z908,Z908⟩,⟨(R u103 Z2004 103),Z5565,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2741 117),Z6618,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3780,Z7239,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4238 u87 87),Z7435,(R u68 Z170 68)⟩,⟨Z1146,(R (R Z5221 u87 87) u91 91),Z1146,Z1146⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨(R u121 Z2939 121),Z6820,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4496 u102 102),Z7657,(R u65 Z431 65)⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨(R u15 Z2417 15),Z6022,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u128 Z3245 128),Z6943,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4681 u124 124),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1761 u102 102),(R Z5481 u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2644,Z6306,Z2644,Z2644⟩,⟨Z3593,(R Z7124 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z947,Z5111,Z947,Z947⟩,⟨(R u103 Z2025 103),(R Z5584 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2758 53),(R Z6690 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3829,(R Z7279 u46 46),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,Z7332,(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),Z5165,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u102 102),(R Z5692 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u117 Z2833 117),Z6742,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z257,(R Z4302 u124 124),(R Z7470 u46 46),Z257⟩,⟨(R Z1231 u87 87),(R Z5277 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2250,Z5846,Z2250,Z2250⟩,⟨Z2999,Z6875,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4602,(R Z7791 u46 46),(R u4 Z557 4)⟩,⟨(R u30 (R u14 Z1508 14) 30),Z5396,(R u30 (R u14 Z1508 14) 30),(R u30 (R u14 Z1508 14) 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6114,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3341,(R Z7012 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),Z4718,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u4 Z1837 4),(R Z5502 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z6402,Z2678,Z2678⟩,⟨Z3679,Z7183,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4142 u102 102),(R Z7384 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2163 106),Z5790,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u128 Z2896 128),Z6767,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4346 u91 91),Z7503,(R u4 Z346 4)⟩,⟨Z1316,(R Z5296 u87 87),Z1316,Z1316⟩,⟨(R Z2319 u46 46),Z5862,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3073 u64 64),Z6905,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4635,Z599,Z599⟩,⟨Z1571,(R Z5415 u124 124),Z1571,Z1571⟩,⟨(R u128 Z2500 128),Z6182,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3465,Z7050,Z3465,Z3465⟩⟩,⟨⟨(R u65 Z851 65),(R Z5066 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5551,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),Z6514,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3741,Z7206,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4190 u87 87),Z7417,(R u4 Z157 4)⟩,⟨(R Z1123 u94 94),(R (R Z5205 u87 87) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2186 106),(R Z5811 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2922 57),Z6790,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z387,(R Z4478 u102 102),(R Z7584 u46 46),Z387⟩,⟨Z1358,(R (R Z5315 u91 91) u102 102),Z1358,Z1358⟩,⟨(R u106 Z2380 106),Z5974,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u128 Z3196 128),Z6927,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u30 (R u14 Z655 14) 30),(R Z4663 u124 124),(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,⟨(R u1 Z1663 1),(R (R Z5449 u91 91) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6262,Z2602,Z2602⟩,⟨Z3540,Z7080,Z3540,Z3540⟩⟩,⟨⟨Z915,(R Z5095 u91 91),Z915,Z915⟩,⟨(R u103 Z2009 103),(R Z5569 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2745 117),Z6642,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3787,Z7257,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4246 u87 87),Z7441,(R u68 Z174 68)⟩,⟨Z1155,(R Z5228 u87 87),Z1155,Z1155⟩,⟨Z2223,(R Z5829 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2943 121),Z6827,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4500 u102 102),Z7676,(R u106 Z476 106)⟩,⟨(R u96 Z1432 96),(R Z5356 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2429 103),Z6042,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u128 Z3292 128),(R Z6967 u46 46),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u15 Z713 15),Z4690,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1789,(R (R Z5485 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2649,Z6326,Z2649,Z2649⟩,⟨Z3601,(R Z7141 u46 46),Z3601,Z3601⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5129 u102 102),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u103 Z2029 103),(R Z5673 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2762 53),Z6713,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3837,Z7285,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,Z7340,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z5169 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2100 57),(R Z5697 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6748,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z4310,(R Z7475 u46 46),(R (R Z280 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),(R Z5283 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u42 42),(R Z5850 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3003 57),Z6881,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4610 u124 124),Z7810,(R u4 Z564 4)⟩,⟨(R u30 Z1518 30),Z5401,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2485,Z6126,Z2485,Z2485⟩,⟨Z3355,(R Z7027 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z765 15),(R Z4725 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u68 Z1853 68),(R (R Z5506 u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2684,(R Z6434 u46 46),Z2684,Z2684⟩,⟨Z3718,Z7188,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4164,(R Z7392 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1087 30),(R Z5187 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u106 Z2171 106),Z5795,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u128 Z2900 128),Z6774,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4354 u91 91),(R Z7518 u46 46),(R u4 Z353 4)⟩,⟨Z1334,(R Z5301 u87 87),Z1334,Z1334⟩,⟨Z2323,(R Z5866 u124 124),Z2323,Z2323⟩,⟨(R Z3077 u64 64),Z6911,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4643,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R Z5423 u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6206,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7059,Z3495,Z3495⟩⟩,⟨⟨Z887,Z5074,Z887,Z887⟩,⟨(R u117 Z1917 117),(R Z5556 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2729 53),(R Z6586 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3759,Z7220,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4205 u87 87) u102 102),Z7423,(R u68 Z162 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5210 u87 87) u91 91) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,(R Z5815 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4484 u102 102),Z7607,(R u65 Z415 65)⟩,⟨Z1367,(R Z5323 u91 91),Z1367,Z1367⟩,⟨Z2402,Z5994,Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z6933,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4669,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1700 65),(R (R Z5453 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6274,Z2609,Z2609⟩,⟨Z3575,(R Z7091 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R Z5099 u91 91) u124 124),Z922,Z922⟩,⟨(R u103 Z2013 103),Z5576,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2750 117),(R Z6658 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3801,Z7262,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4258,Z7455,(R u65 Z207 65)⟩,⟨Z1192,(R (R Z5232 u87 87) u124 124),Z1192,Z1192⟩,⟨Z2228,Z5833,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R Z6835 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4504 u102 102) u124 124),Z7702,(R u15 Z499 15)⟩,⟨Z1473,(R Z5361 u102 102),Z1473,Z1473⟩,⟨(R u103 Z2441 103),Z6058,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6978 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4694,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1805,(R Z5489 u91 91),Z1805,Z1805⟩,⟨Z2662,Z6338,Z2662,Z2662⟩,⟨Z3632,(R Z7159 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z976 4),(R Z5133 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2045,(R Z5678 u102 102),Z2045,Z2045⟩,⟨(R u117 Z2783 117),Z6719,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3859,Z7294,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3914 u91 91),Z7362,(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),Z5174,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5701 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z2880 u64 64),Z6753,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4334 u91 91),Z7480,(R Z304 u39 39)⟩,⟨(R u121 Z1279 121),(R Z5288 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2269 106),(R Z5854 u124 124),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3014 57),Z6888,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4617,(R Z7837 u46 46),(R u68 Z580 68)⟩,⟨Z1553,(R Z5405 u124 124),Z1553,Z1553⟩,⟨(R u128 Z2490 128),Z6146,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3382,(R Z7032 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u96 Z804 96),Z4729,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1860 68),(R Z5524 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2713 u124 124),Z6470,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3729,Z7193,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4171,Z7399,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R Z5191 u124 124),Z1099,Z1099⟩,⟨(R u106 Z2177 106),Z5800,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2904,Z6779,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),(R Z4368 u91 91),(R Z7561 u46 46),(R u68 Z367 68)⟩,⟨Z1338,(R Z5306 u87 87),Z1338,Z1338⟩,⟨Z2334,(R Z5870 u124 124),Z2334,Z2334⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6915,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4655,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5427 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3505,Z7066,Z3505,Z3505⟩⟩,⟨⟨Z895,Z5084,Z895,Z895⟩,⟨(R Z1946 u46 46),Z5561,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2737 117),Z6602,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3764,Z7232,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4228 u87 87),Z7429,(R u68 Z166 68)⟩,⟨Z1134,(R (R Z5216 u87 87) u91 91),Z1134,Z1134⟩,⟨Z2212,Z5819,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z6807,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4491 u102 102),Z7635,(R u65 Z424 65)⟩,⟨Z1398,Z5332,Z1398,Z1398⟩,⟨(R u15 Z2408 15),Z6010,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3237,Z6939,Z3237,Z3237⟩⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z4674,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1734 u42 42),(R Z5477 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,Z6286,Z2623,Z2623⟩,⟨Z3586,Z7109,Z3586,Z3586⟩⟩,⟨⟨Z938,Z5106,Z938,Z938⟩,⟨(R u103 Z2021 103),Z5580,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2754 53),Z6666,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3823,Z7267,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4282,Z7459,(R u65 Z214 65)⟩,⟨(R Z1207 u32 32),(R (R Z5250 u87 87) u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨(R u57 Z2953 57),Z6854,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4508 u102 102),(R Z7723 u46 46),(R Z543 u91 91)⟩,⟨(R Z1495 u94 94),(R Z5387 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2459,Z6082,Z2459,Z2459⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7001,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u15 Z721 15),Z4702,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1822 4),(R Z5493 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z6354,Z2667,Z2667⟩,⟨Z3644,Z7170,Z3644,Z3644⟩⟩,⟨⟨(R u4 Z984 4),Z5157,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2052 u39 39),(R Z5682 u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2805 u102 102),Z6728,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3863,Z7300,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7305,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z5162 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2066 103),(R Z5688 u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2817 53),Z6736,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z243 14),Z4297,Z7465,(R u14 Z243 14)⟩,⟨Z1224,(R (R (R Z5255 u87 87) u102 102) u124 124),Z1224,Z1224⟩,⟨Z2241,Z5843,Z2241,Z2241⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6871,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4598,Z7785,(R u4 Z551 4)⟩,⟨(R u30 Z1505 30),Z5393,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6102,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3325,Z7007,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4712 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u4 Z1833 4),(R Z5498 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R Z6386 u46 46),Z2673,Z2673⟩,⟨Z3674,Z7179,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4130 u91 91),Z7368,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5179,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2125 121),(R (R Z5706 u102 102) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2893 128),(R Z6760 u46 46),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4343 u91 91),Z7490,(R u4 Z340 4)⟩,⟨Z1302,(R Z5293 u87 87),Z1302,Z1302⟩,⟨Z2313,Z5859,Z2313,Z2313⟩,⟨(R (R Z3050 u91 91) u124 124),Z6901,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4629,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1568,(R Z5412 u124 124),Z1568,Z1568⟩,⟨(R u128 Z2496 128),Z6162,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3458,Z7044,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5061 u87 87) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R (R Z5529 u102 102) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2718 u124 124),Z6502,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3737,(R Z7198 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4186,Z7411,(R u4 Z153 4)⟩,⟨Z1115,(R Z5200 u87 87),Z1115,Z1115⟩,⟨(R u106 Z2183 106),Z5807,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2917 57),Z6787,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4410 u124 124),Z7575,(R u68 Z378 68)⟩,⟨Z1347,(R (R Z5311 u87 87) u124 124),Z1347,Z1347⟩,⟨Z2346,Z5962,Z2346,Z2346⟩,⟨Z3158,Z6923,Z3158,Z3158⟩⟩,⟨⟨(R Z651 u79 79),Z4660,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5446 u91 91) u102 102),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2598,Z6246,Z2598,Z2598⟩,⟨Z3534,Z7076,Z3534,Z3534⟩⟩,⟨⟨Z911,(R (R Z5090 u91 91) u102 102),Z911,Z911⟩,⟨(R u103 Z2005 103),Z5566,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2742 117),Z6622,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3782,Z7243,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4240 u87 87),Z7438,(R u68 Z171 68)⟩,⟨Z1151,(R (R Z5223 u87 87) u102 102),Z1151,Z1151⟩,⟨Z2220,(R Z5825 u124 124),Z2220,Z2220⟩,⟨(R u121 Z2940 121),Z6823,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,(R Z4497 u102 102),Z7673,Z436⟩,⟨(R Z1415 u32 32),Z5339,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2420 15),Z6030,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u128 Z3246 128),Z6944,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4683 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1765,(R Z5482 u91 91),Z1765,Z1765⟩,⟨Z2645,Z6314,Z2645,Z2645⟩,⟨Z3594,Z7125,Z3594,Z3594⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5112 u124 124),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u103 Z2026 103),(R Z5585 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2759 53),(R Z6692 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3830,Z7280,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,Z7334,(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),Z5166,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,(R Z5693 u102 102),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6744 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4303 u124 124),Z7471,(R Z275 u78 78)⟩,⟨Z1235,(R Z5278 u87 87),Z1235,Z1235⟩,⟨Z2259,(R Z5847 u124 124),Z2259,Z2259⟩,⟨(R u57 Z3000 57),Z6876,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4604,Z7797,(R u4 Z560 4)⟩,⟨(R u30 Z1509 30),Z5398,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2481,Z6118,Z2481,Z2481⟩,⟨Z3351,(R Z7023 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z4721 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u4 Z1838 4),(R (R Z5503 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,Z6406,Z2679,Z2679⟩,⟨Z3690,(R Z7184 u46 46),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4143 u102 102),Z7385,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5183,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2166 106),Z5792,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2897,Z6768,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z347 4),(R Z4347 u91 91),Z7509,(R u4 Z347 4)⟩,⟨Z1317,(R Z5297 u87 87),Z1317,Z1317⟩,⟨(R Z2320 u46 46),(R Z5863 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3074 u64 64),Z6906,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4636,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u15 Z1572 15),(R Z5416 u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2502,Z6186,Z2502,Z2502⟩,⟨Z3467,Z7053,Z3467,Z3467⟩⟩,⟨⟨Z864,(R (R Z5070 u87 87) u124 124),Z864,Z864⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5552,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),(R Z6518 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3755,Z7212,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4194 u87 87) u91 91),(R Z7419 u46 46),(R u4 Z158 4)⟩,⟨(R Z1124 u94 94),(R Z5206 u87 87),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2187 106),Z5812,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2926 57),Z6791,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4480 u102 102),Z7586,(R u1 Z389 1)⟩,⟨Z1363,(R Z5319 u91 91),Z1363,Z1363⟩,⟨(R u106 Z2386 106),Z5978,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u128 Z3198 128),(R Z6928 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4664 u124 124),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1668 1),(R (R Z5450 u91 91) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2605,Z6266,Z2605,Z2605⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨Z916,(R Z5096 u91 91),Z916,Z916⟩,⟨(R u103 Z2010 103),Z5570,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2747 117),Z6646,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3789,Z7259,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4249 u87 87),Z7442,(R u1 Z176 1)⟩,⟨Z1182,(R Z5229 u87 87),Z1182,Z1182⟩,⟨Z2224,Z5830,Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z6830,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4501 u102 102) u124 124),(R Z7678 u46 46),(R u106 Z482 106)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5358 u102 102),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u103 Z2432 103),Z6046,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u128 Z3293 128),Z6968,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4691,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z1796 103),(R Z5486 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2658,Z6330,Z2658,Z2658⟩,⟨Z3603,Z7142,Z3603,Z3603⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5130 u102 102),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2030,(R Z5674 u102 102),Z2030,Z2030⟩,⟨(R u53 Z2763 53),Z6714,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3840,(R Z7287 u46 46),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,Z7344,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),Z5171,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2102 57),(R Z5698 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,Z6749,Z2859,Z2859⟩⟩,⟨⟨Z281,(R Z4314 u91 91),Z7476,Z281⟩,⟨(R u121 Z1268 121),(R Z5284 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2265 u42 42),(R Z5851 u124 124),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z3010 57),Z6884,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4612 u124 124),(R Z7833 u46 46),(R u4 Z566 4)⟩,⟨(R u30 (R u14 Z1519 14) 30),Z5402,(R u30 (R u14 Z1519 14) 30),(R u30 (R u14 Z1519 14) 30)⟩,⟨(R u128 Z2486 128),Z6134,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3357,Z7028,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),(R Z4726 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1854 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,Z6442,Z2690,Z2690⟩,⟨Z3719,Z7189,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R Z7393 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5188,Z1088,Z1088⟩,⟨(R u106 Z2173 106),Z5796,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2901,(R Z6775 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4358 u91 91) u124 124),Z7520,(R u68 Z361 68)⟩,⟨(R Z1335 u94 94),(R Z5302 u87 87),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2325,(R Z5867 u124 124),Z2325,Z2325⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6912,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4651,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u96 Z1637 96),(R Z5424 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6214,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z888,Z5079,Z888,Z888⟩,⟨Z1925,Z5557,Z1925,Z1925⟩,⟨(R u53 Z2731 53),(R Z6588 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3760,(R Z7223 u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4206 u87 87) u102 102),Z7425,(R u68 Z163 68)⟩,⟨(R Z1128 u94 94),(R (R Z5213 u87 87) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2196,Z5816,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z6800,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4485 u102 102),Z7621,(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5324 u91 91) u124 124),Z1394,Z1394⟩,⟨Z2404,Z5998,Z2404,Z2404⟩,⟨(R Z3233 u64 64),Z6934,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z664 14) 30),Z4671,(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,⟨Z1706,(R Z5473 u91 91),Z1706,Z1706⟩,⟨Z2610,(R Z6278 u46 46),Z2610,Z2610⟩,⟨Z3577,Z7093,Z3577,Z3577⟩⟩,⟨⟨Z924,(R Z5100 u91 91),Z924,Z924⟩,⟨(R u103 Z2016 103),Z5577,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2751 117),(R Z6660 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3803,Z7263,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4266 u102 102),Z7456,(R u65 Z208 65)⟩,⟨Z1198,(R Z5233 u87 87),Z1198,Z1198⟩,⟨Z2232,Z5834,Z2232,Z2232⟩,⟨(R u57 Z2948 57),Z6850,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4505 u102 102),Z7703,(R u15 Z512 15)⟩,⟨Z1484,(R Z5362 u102 102),Z1484,Z1484⟩,⟨(R u103 Z2444 103),Z6070,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6979,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4697 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1808 103),(R Z5490 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2663,Z6340,Z2663,Z2663⟩,⟨Z3633,Z7160,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z978 4),(R Z5134 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2046,(R Z5679 u102 102),Z2046,Z2046⟩,⟨(R u117 Z2784 117),Z6722,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3860,Z7295,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3943,Z7364,(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R Z5175 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5702 u102 102) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2881 u64 64),Z6755,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4337 u91 91),Z7481,(R (R Z328 u79 79) u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5289 u87 87) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2270 106),Z5855,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3015 57),Z6889,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4619,(R Z7838 u46 46),(R u68 Z581 68)⟩,⟨Z1564,Z5407,Z1564,Z1564⟩,⟨Z2491,Z6148,Z2491,Z2491⟩,⟨Z3413,Z7034,Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4730,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),(R Z5525 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2714 u124 124),Z6474,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3730,Z7194,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4174,Z7400,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z5192,Z1103,Z1103⟩,⟨(R u106 Z2178 106),Z5801,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2905 128),Z6780,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4374 u102 102),(R Z7562 u46 46),(R u68 Z371 68)⟩,⟨(R Z1339 u94 94),(R (R Z5307 u87 87) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,Z5871,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6917,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4656,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5428 u91 91) u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3506,Z7069,Z3506,Z3506⟩⟩,⟨⟨Z897,(R Z5085 u124 124),Z897,Z897⟩,⟨(R Z1948 u46 46),Z5562,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z6606,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3775,Z7233,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4230 u87 87),(R Z7430 u46 46),(R u68 Z167 68)⟩,⟨Z1135,(R (R Z5218 u87 87) u91 91),Z1135,Z1135⟩,⟨Z2214,(R Z5820 u124 124),Z2214,Z2214⟩,⟨(R u121 Z2936 121),Z6809,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4493 u102 102),Z7641,(R u65 Z427 65)⟩,⟨Z1403,Z5333,Z1403,Z1403⟩,⟨(R u15 Z2411 15),(R Z6014 u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3242 128),Z6940,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4676,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1736 u42 42),(R (R Z5478 u91 91) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,Z6294,Z2634,Z2634⟩,⟨Z3587,(R Z7114 u46 46),Z3587,Z3587⟩⟩,⟨⟨Z940,Z5107,Z940,Z940⟩,⟨(R u103 Z2022 103),(R Z5581 u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2755 53),Z6678,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3826,(R Z7268 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4286,Z7461,(R u65 Z218 65)⟩,⟨(R Z1208 u32 32),(R (R Z5251 u87 87) u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,⟨(R u57 Z2955 57),Z6858,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4509 u102 102),Z7724,(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1496 u94 94),Z5388,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2461,(R Z6086 u46 46),Z2461,Z2461⟩,⟨Z3317,Z7003,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z722 15),Z4705,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),(R Z5494 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6358,Z2668,Z2668⟩,⟨Z3649,Z7173,Z3649,Z3649⟩⟩,⟨⟨(R u4 Z986 4),Z5158,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2053 u39 39),(R Z5683 u102 102),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2806,Z6732,Z2806,Z2806⟩,⟨Z3866,Z7301,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7309,(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),Z5163,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2073,(R Z5689 u102 102),Z2073,Z2073⟩,⟨(R u53 Z2819 53),Z6737,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4298,Z7466,(R u14 Z248 14)⟩,⟨(R u96 Z1226 96),(R (R Z5256 u87 87) u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2242,(R Z5844 u124 124),Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z6872,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4600,Z7788,(R u4 Z554 4)⟩,⟨(R u30 (R u14 Z1506 14) 30),(R Z5394 u124 124),(R u30 (R u14 Z1506 14) 30),(R u30 (R u14 Z1506 14) 30)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6106,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3331,Z7009,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z728 15),Z4714,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u4 Z1834 4),(R Z5499 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,Z6390,Z2674,Z2674⟩,⟨Z3675,Z7181,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4131 u91 91),Z7374,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5180 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2126 121),(R Z5707 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2894 128),Z6761,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4344 u91 91),Z7499,(R u4 Z341 4)⟩,⟨(R u30 Z1305 30),(R Z5294 u87 87),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2316 u46 46),(R Z5860 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3066,Z6902,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z590 68),Z4633,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1569 15),Z5413,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2497 128),Z6172,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3460,Z7047,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z845 65),(R Z5064 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1888 53),(R Z5530 u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3738,Z7199,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4188,Z7412,(R u4 Z154 4)⟩,⟨Z1118,(R Z5201 u87 87),Z1118,Z1118⟩,⟨(R u106 Z2184 106),(R Z5808 u124 124),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2918 57),Z6788,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4414,Z7576,(R u68 Z379 68)⟩,⟨Z1349,(R Z5312 u87 87),Z1349,Z1349⟩,⟨Z2347,Z5966,Z2347,Z2347⟩,⟨(R (R Z3179 u46 46) u64 64),Z6925,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4661 u124 124),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z5447 u91 91) u102 102),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2599,Z6250,Z2599,Z2599⟩,⟨Z3536,(R Z7078 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z913,(R Z5093 u91 91),Z913,Z913⟩,⟨(R u103 Z2007 103),Z5567,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2743 117),Z6634,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3784,(R Z7244 u46 46),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4241 u87 87) u124 124),Z7439,(R u68 Z172 68)⟩,⟨Z1153,(R Z5226 u87 87),Z1153,Z1153⟩,⟨Z2221,Z5827,Z2221,Z2221⟩,⟨(R u121 Z2941 121),(R Z6825 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z440,(R Z4498 u102 102),(R Z7674 u46 46),Z440⟩,⟨(R Z1420 u32 32),(R Z5354 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2422 u39 39),Z6034,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨(R u128 Z3247 128),Z6962,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u15 Z711 15),Z4686,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1787 u39 39),(R Z5483 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2647,Z6318,Z2647,Z2647⟩,⟨Z3595,Z7126,Z3595,Z3595⟩⟩,⟨⟨(R Z966 u87 87),Z5113,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u103 Z2027 103),Z5586,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2760 53),(R Z6694 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3831,(R Z7283 u46 46),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,Z7338,(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),Z5167,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),(R Z5694 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2843 117),Z6745,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4304 u124 124),Z7472,(R (R Z276 u78 78) u102 102)⟩,⟨(R u57 Z1239 57),(R Z5281 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z5848,Z2261,Z2261⟩,⟨(R u57 Z3001 57),(R Z6878 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4606,Z7803,(R u4 Z561 4)⟩,⟨(R u30 (R u14 Z1510 14) 30),Z5399,(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,⟨(R u128 Z2483 128),Z6122,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3352,Z7024,Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4722 u124 124),Z758,Z758⟩,⟨(R u68 Z1848 68),(R Z5504 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z6414,Z2680,Z2680⟩,⟨Z3691,Z7185,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4154,(R Z7388 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u87 87),(R Z5184 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u106 Z2167 106),(R Z5793 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2898,Z6770,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z351 4),(R Z4349 u91 91),Z7510,(R u4 Z351 4)⟩,⟨Z1322,(R Z5299 u87 87),Z1322,Z1322⟩,⟨Z2321,Z5864,Z2321,Z2321⟩,⟨(R Z3075 u64 64),Z6908,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z4638 u124 124),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u15 Z1573 15),Z5417,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6190,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3488,Z7056,Z3488,Z3488⟩⟩,⟨⟨Z882,(R Z5071 u87 87),Z882,Z882⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5554,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2727 53),Z6522,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3756,Z7216,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4197 u87 87),Z7420,(R u68 Z160 68)⟩,⟨Z1125,(R Z5207 u87 87),Z1125,Z1125⟩,⟨(R u106 Z2188 106),Z5813,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2928 57),Z6795,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4482 u102 102),(R Z7601 u46 46),(R u1 Z392 1)⟩,⟨Z1364,(R Z5320 u91 91),Z1364,Z1364⟩,⟨(R (R Z2398 u78 78) u102 102),Z5982,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R Z3209 u94 94),Z6929,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u30 (R u14 Z658 14) 30),Z4665,(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨(R u65 Z1689 65),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6270,Z2607,Z2607⟩,⟨Z3550,Z7087,Z3550,Z3550⟩⟩,⟨⟨Z917,(R Z5097 u91 91),Z917,Z917⟩,⟨(R u103 Z2011 103),Z5571,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2748 117),Z6654,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3792,Z7260,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4250 u87 87),Z7453,(R u65 Z202 65)⟩,⟨Z1186,(R Z5230 u87 87),Z1186,Z1186⟩,⟨Z2225,Z5831,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z6831,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4502 u102 102) u124 124),Z7679,(R Z487 u78 78)⟩,⟨Z1447,(R Z5359 u102 102),Z1447,Z1447⟩,⟨(R u103 Z2438 103),Z6050,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6973,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4692,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u103 Z1802 103),(R Z5487 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2660,(R Z6334 u46 46),Z2660,Z2660⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩,⟨⟨Z970,(R Z5131 u102 102),Z970,Z970⟩,⟨Z2042,(R Z5676 u102 102),Z2042,Z2042⟩,⟨(R u117 Z2780 117),Z6716,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3854,(R Z7288 u46 46),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7349 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z5172,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2105 u42 42),(R (R Z5699 u102 102) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2875,Z6751,Z2875,Z2875⟩⟩,⟨⟨(R u15 Z289 15),(R (R Z4321 u91 91) u102 102),Z7477,(R u15 Z289 15)⟩,⟨(R u121 Z1270 121),(R Z5285 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2266 u42 42),Z5852,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3011 57),Z6885,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4614,Z7834,(R u68 Z574 68)⟩,⟨(R u30 (R u14 Z1520 14) 30),Z5403,(R u30 (R u14 Z1520 14) 30),(R u30 (R u14 Z1520 14) 30)⟩,⟨(R u128 Z2488 128),Z6138,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩,⟨⟨(R u14 Z771 14),(R Z4727 u124 124),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u68 Z1857 68),(R Z5508 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2691,Z6462,Z2691,Z2691⟩,⟨Z3722,Z7190,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4167,Z7395,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u30 Z1090 30),Z5189,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u106 Z2174 106),Z5798,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2902 128),Z6776,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4362 u91 91),Z7533,(R u68 Z365 68)⟩,⟨(R Z1336 u94 94),(R Z5303 u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2328,Z5868,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6913 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z644,Z4652,Z644,Z644⟩,⟨(R u96 Z1638 96),(R Z5425 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6218 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,(R Z7064 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z890,Z5080,Z890,Z890⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6589,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3762,Z7224,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4218 u87 87),Z7426,(R u68 Z164 68)⟩,⟨Z1130,(R (R Z5214 u87 87) u91 91),Z1130,Z1130⟩,⟨Z2198,Z5817,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6803,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4488 u102 102),Z7630,(R u65 Z421 65)⟩,⟨Z1396,(R Z5326 u91 91),Z1396,Z1396⟩,⟨(R u15 Z2405 15),Z6002,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3234 u64 64),Z6935,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z666 14) 30),Z4672,(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,⟨Z1712,(R Z5474 u91 91),Z1712,Z1712⟩,⟨Z2611,(R Z6280 u46 46),Z2611,Z2611⟩,⟨Z3579,Z7095,Z3579,Z3579⟩⟩,⟨⟨Z928,(R Z5101 u91 91),Z928,Z928⟩,⟨(R u103 Z2018 103),(R Z5578 u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2752 117),Z6662,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3805,Z7265,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4268 u102 102),(R Z7457 u46 46),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R Z5234 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2233,(R Z5835 u124 124),Z2233,Z2233⟩,⟨(R u57 Z2950 57),(R Z6852 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z517,(R Z4506 u102 102),Z7718,Z517⟩,⟨Z1485,Z5382,Z1485,Z1485⟩,⟨(R Z2450 u79 79),Z6074,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6983,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4699 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1815,(R (R Z5491 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3641,(R Z7167 u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5135 u102 102) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2047,(R Z5680 u102 102),Z2047,Z2047⟩,⟨(R u117 Z2786 117),Z6725,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3861,Z7296,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4122 u87 87),Z7365,Z35⟩,⟨(R u53 Z1036 53),Z5176,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5703 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2883 u64 64),Z6756,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,(R Z4338 u91 91),(R Z7483 u46 46),Z334⟩,⟨Z1288,(R Z5290 u87 87),Z1288,Z1288⟩,⟨(R u106 Z2272 106),Z5856,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3036 121),Z6892,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4622,(R Z7843 u46 46),(R u68 Z583 68)⟩,⟨(R u15 Z1565 15),Z5408,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u128 Z2492 128),Z6150,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3417,Z7037,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z4731,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1863 68),(R Z5526 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R Z6478 u46 46),Z2715,Z2715⟩,⟨Z3732,Z7195,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4175,Z7402,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z5193 u87 87) u91 91),Z1105,Z1105⟩,⟨(R u106 Z2180 106),Z5802,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2908,Z6781,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z372 68),Z4386,Z7564,(R u68 Z372 68)⟩,⟨(R Z1340 u94 94),(R Z5308 u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2342,(R Z5872 u124 124),Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6919,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4657,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),(R Z5429 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,Z6234,Z2581,Z2581⟩,⟨Z3527,Z7070,Z3527,Z3527⟩⟩,⟨⟨Z901,Z5086,Z901,Z901⟩,⟨(R Z1949 u46 46),(R Z5563 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2739 117),Z6610,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3776,(R Z7234 u46 46),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4233 u87 87),Z7431,(R u68 Z168 68)⟩,⟨Z1137,(R (R (R Z5219 u87 87) u91 91) u124 124),Z1137,Z1137⟩,⟨Z2215,Z5822,Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R Z6814 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4494 u102 102),Z7655,(R u65 Z428 65)⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨Z2413,Z6017,Z2413,Z2413⟩,⟨(R u128 Z3243 128),Z6941,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4678,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u106 Z1746 106),(R Z5479 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,Z6298,Z2635,Z2635⟩,⟨Z3589,Z7115,Z3589,Z3589⟩⟩,⟨⟨Z941,Z5108,Z941,Z941⟩,⟨(R u103 Z2023 103),Z5582,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2756 53),Z6680,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3827,Z7269,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4290,Z7462,(R u65 Z219 65)⟩,⟨(R u96 Z1219 96),(R (R Z5252 u87 87) u102 102),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,⟨(R u121 Z2977 121),Z6861,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4511 u102 102),(R Z7728 u46 46),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z5389,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2463,(R Z6088 u46 46),Z2463,Z2463⟩,⟨Z3319,Z7004,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z723 15),Z4707,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1827 4),(R Z5495 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6366,Z2669,Z2669⟩,⟨Z3651,Z7175,Z3651,Z3651⟩⟩,⟨⟨(R u4 Z987 4),Z5159,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2055 u39 39),(R (R Z5684 u102 102) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2807 53),Z6733,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3868,Z7302,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34780 ok34780)
