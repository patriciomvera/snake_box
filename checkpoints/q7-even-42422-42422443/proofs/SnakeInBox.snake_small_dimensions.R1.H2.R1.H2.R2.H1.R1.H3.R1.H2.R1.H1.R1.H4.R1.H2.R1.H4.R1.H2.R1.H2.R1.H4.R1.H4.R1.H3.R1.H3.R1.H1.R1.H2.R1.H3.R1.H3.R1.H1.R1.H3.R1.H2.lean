import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s39238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 69826438225983) (lf 6789194529629104635916) (lf 90117)) (node (lf 56628540153895) (lf 14228168788) (lf 990900780410650656) (lf 56628540153895)) (node (lf 1548449) (lf 14362001462) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675162) (lf 1144052852273938532) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1646737) (lf 3490077) (lf 990895281644470286) (lf 1646737)) (node (lf 103915728511147) (lf 963869282075574277) (lf 8191327243009885143088) (lf 103915728511147)) (node (lf 6107537483) (lf 783720896786710572) (lf 6107537483) (lf 6107537483)) (node (lf 827491) (lf 1022405086409916438) (lf 827491) (lf 827491))) (node (node (lf 11879456911) (lf 3260743) (lf 972880879511109652) (lf 11879456911)) (node (lf 12148170899) (lf 1117019160351539302) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 9150566940944269787182) (lf 6510223433) (lf 6510223433)) (node (lf 893005) (lf 1022420480646676518) (lf 893005) (lf 893005))) (node (node (lf 50029725442059) (lf 3449251) (lf 999920073622405142) (lf 50029725442059)) (node (lf 94905178124557991190806554) (lf 981902372551442460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 9298113878533520130106) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 138003609256030) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1138823) (lf 2089209) (lf 8191201122429109239820) (lf 1138823)) (node (lf 3288670247) (lf 15435874311) (lf 7674692301558441803812) (lf 3288670247)) (node (lf 46734412128323) (lf 138550948364346) (lf 46734412128323) (lf 46734412128323)) (node (lf 1135028616763703500) (lf 828739303894351884) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 11476770955) (lf 3309863) (lf 120956345565204) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 136348368306230) (lf 8191327247407931654200) (lf 8707709976289488486564)) (node (lf 12248998395249496195084) (lf 9371783753541599313964) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1108016365720846502) (lf 1022405086678351898) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10403111059) (lf 3424599) (lf 122060555403284) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 17046683676) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 9371783757939645825076) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 1022435874480783408) (lf 8523735143) (lf 8523735143))) (node (node (lf 15944730714125) (lf 3539327) (lf 990888685379911706) (lf 15944730714125)) (node (lf 68723570860085) (lf 138546787418140) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 9150548943038434689100) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 792710503452540940) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155205) (lf 3211529) (lf 936826793187508238) (lf 1155205)) (node (lf 1400875) (lf 94561624227845) (lf 7674674288259443916838) (lf 1400875)) (node (lf 12027664485213765386246) (lf 136353669906516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1144037465621479638) (lf 1022408384407977998) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 81000834017453136196747268) (lf 3522869) (lf 855771894291628052) (lf 81000834017453136196747268)) (node (lf 105015240155279) (lf 1035940073407561804) (lf 999920076172542012) (lf 105015240155279)) (node (lf 121509793800333) (lf 9298167914032467279916) (lf 121509793800333) (lf 121509793800333)) (node (lf 8120999977) (lf 1022413883174158368) (lf 8120999977) (lf 8120999977))) (node (node (lf 83418980840616371656237060) (lf 3375457) (lf 6936723451720333836310) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 98959670804508) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308436063486623764) (lf 1144013269855141940) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974931) (lf 120958896332860) (lf 974931) (lf 974931))) (node (node (lf 15100813457) (lf 8925921308) (lf 6936714450018637217824) (lf 15100813457)) (node (lf 12685058221) (lf 11543543852) (lf 12685058221) (lf 12685058221)) (node (lf 119311441764505) (lf 1008922871475208276) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130777) (lf 8191029985643268849676) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 335889) (lf 3408145) (lf 7969714093854136991758) (lf 335889)) (node (lf 12550758539) (lf 918829990555516974) (lf 8191183127821809025072) (lf 12550758539)) (node (lf 598087) (lf 15033204832) (lf 598087) (lf 598087)) (node (lf 123710025179297) (lf 124805710135316) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 11745222795) (lf 3211583) (lf 828759092217905172) (lf 11745222795)) (node (lf 11879702701) (lf 119855693725786) (lf 999920077514719312) (lf 11879702701)) (node (lf 16040730767) (lf 1116988373153005614) (lf 16040730767) (lf 16040730767)) (node (lf 1941731) (lf 1022439171941974048) (lf 1941731) (lf 1941731))) (node (node (lf 2214797333) (lf 3457387) (lf 7305757412386998288406) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 1008908577555300380) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1761367) (lf 1144031961552699446) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1130517868967493702) (lf 2056403) (lf 2056403))) (node (node (lf 55528894308389) (lf 11543814188) (lf 7969822190140798730272) (lf 55528894308389)) (node (lf 17114325167) (lf 138550143057966) (lf 17114325167) (lf 17114325167)) (node (lf 9150593986187708924056) (lf 9298276023513268551766) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 2072701) (lf 7674566187574735667212) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286727) (lf 14093884496544365527102) (lf 7674638245168773726220) (lf 286727)) (node (lf 88859811084653856798556166) (lf 14630469637) (lf 8191327234213792120864) (lf 88859811084653856798556166)) (node (lf 1450145) (lf 15435874358) (lf 1450145) (lf 1450145)) (node (lf 123709890978005) (lf 138003205611608) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 7379454317793767374980) (lf 3277089) (lf 8191210130727875624974) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 98964972798004) (lf 7969840217733447778360) (lf 103915460059277)) (node (lf 1679563) (lf 7896017206044386557996) (lf 1679563) (lf 1679563)) (node (lf 1892579) (lf 1022418280549646358) (lf 1892579) (lf 1892579))) (node (node (lf 14026940557) (lf 3440973) (lf 972881979022753812) (lf 14026940557)) (node (lf 1482805) (lf 12080021532) (lf 1482805) (lf 1482805)) (node (lf 15101206733) (lf 9150620984139798331438) (lf 15101206733) (lf 15101206733)) (node (lf 7315693613) (lf 1022431475763118118) (lf 7315693613) (lf 7315693613))) (node (node (lf 10404224881745549475850) (lf 3391869) (lf 6936696432321592819738) (lf 10404224881745549475850)) (node (lf 105015911276715) (lf 1117010363385823260) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 9371909862027747311674) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 6493893502061884063756) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 2040033) (lf 7674728317161321299980) (lf 1204363)) (node (lf 3825541157) (lf 16643981319) (lf 7969849213937586257956) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 119860458373196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701915) (lf 1022424876948422668) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 13624270987) (lf 3457325) (lf 792718200033984532) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 954865384510095418) (lf 990896384243122236) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 954857685714108460) (lf 121510062301387) (lf 121510062301387)) (node (lf 843877) (lf 1130506870898262042) (lf 843877) (lf 843877))) (node (node (lf 14161240211) (lf 3227993) (lf 6125039690877872898070) (lf 14161240211)) (node (lf 134702591025317) (lf 918828887084204060) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 9298113875234985246772) (lf 14295916691) (lf 14295916691)) (node (lf 1958119) (lf 1022420481854636088) (lf 1958119) (lf 1958119))) (node (node (lf 33537319477269) (lf 1089564) (lf 7674692296060883664922) (lf 33537319477269)) (node (lf 33538661785629) (lf 1144040757645852700) (lf 33538661785629) (lf 33538661785629)) (node (lf 66526963769431) (lf 1117004865827799116) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 882782497342128140) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 122887) (lf 3326217) (lf 6124994650483552600078) (lf 122887)) (node (lf 3020251147) (lf 963864884028997637) (lf 990895283255083046) (lf 3020251147)) (node (lf 13490512067) (lf 123159664394326) (lf 13490512067) (lf 13490512067)) (node (lf 53332689952801) (lf 1022424877082640398) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 3211577) (lf 999887084514967572) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 1144026463994478599) (lf 8191291221909447508030) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 9371981911925203976236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 1022421579755667488) (lf 909421) (lf 909421))) (node (node (lf 10256777027746147745798) (lf 3514795) (lf 990883187553255446) (lf 10256777027746147745798)) (node (lf 65425170161703) (lf 98962757812252) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530437) (lf 981886979388424246) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 1022425979815510078) (lf 679987) (lf 679987))) (node (node (lf 3422855203) (lf 112159112134684) (lf 6936723457217891975200) (lf 3422855203)) (node (lf 1135011022429913260) (lf 139649520484396) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 136903762043081) (lf 9150621005030519259220) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114361) (lf 6789095450437302304780) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 598057) (lf 3277077) (lf 6936723447322287325198) (lf 598057)) (node (lf 24741897609229) (lf 1008901982968873006) (lf 7674692308155511570480) (lf 24741897609229)) (node (lf 5973352521) (lf 139653010145376) (lf 5973352521) (lf 5973352521)) (node (lf 123709890961617) (lf 103360737280020) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2214731791) (lf 3350935) (lf 936845484885409812) (lf 2214731791)) (node (lf 11879686289) (lf 123154228609120) (lf 11879686289) (lf 11879686289)) (node (lf 14966907023) (lf 7896044228741662457902) (lf 14966907023) (lf 14966907023)) (node (lf 2056431) (lf 1022418281489170468) (lf 2056431) (lf 2056431))) (node (node (lf 5972959257) (lf 3457393) (lf 7674701301061115166742) (lf 5972959257)) (node (lf 16711622837) (lf 1144016568389681180) (lf 16711622837) (lf 16711622837)) (node (lf 65427317923927) (lf 1035951066443415606) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 972891875365814352) (lf 1728691) (lf 1728691))) (node (node (lf 88255274414891845003001860) (lf 11677319175) (lf 7305757417884556427296) (lf 88255274414891845003001860)) (node (lf 12819341473) (lf 116560312827956) (lf 12819341473) (lf 12819341473)) (node (lf 12765696389844703002698) (lf 1035947767908565082) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065690684) (lf 6493992581253686394892) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 548875) (lf 17114783935) (lf 6936804511016068513804) (lf 548875)) (node (lf 127005338427555) (lf 15033171973) (lf 7010555471708161441828) (lf 127005338427555)) (node (lf 5570601027) (lf 112162668904506) (lf 5570601027) (lf 5570601027)) (node (lf 139103053766861) (lf 675616916563476492) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 2885787659) (lf 3178789) (lf 720658405899026452) (lf 2885787659)) (node (lf 103915728511117) (lf 102263507337270) (lf 7674728341350577111096) (lf 103915728511117)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1022425977131155478) (lf 6778560549) (lf 6778560549))) (node (node (lf 7674638256168252850316) (lf 3260753) (lf 120959432949780) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 14227767324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 837768490630168628) (lf 1728595) (lf 1728595)) (node (lf 16980484301) (lf 1022418282294476848) (lf 16980484301) (lf 16980484301))) (node (node (lf 119857170497674) (lf 3506557) (lf 990879889286758426) (lf 119857170497674)) (node (lf 9224227824150620029098) (lf 1144034160575987740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804653068487) (lf 9298167921729048674362) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 7969633027961332547596) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597587) (lf 3227907) (lf 7969930265536739541004) (lf 1597587)) (node (lf 466985) (lf 16912449543) (lf 990906278237306916) (lf 466985)) (node (lf 117111478853827) (lf 136353133035596) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195735) (lf 1022435872064864268) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1155085) (lf 3211569) (lf 936833390257324052) (lf 1155085)) (node (lf 34637904994319) (lf 1116994971095728186) (lf 7969885255928744820796) (lf 34637904994319)) (node (lf 121509793849485) (lf 8265105209906579554348) (lf 121509793849485) (lf 121509793849485)) (node (lf 991335) (lf 1130517866014703642) (lf 991335) (lf 991335))) (node (node (lf 46732801122323) (lf 3391835) (lf 7674566193072293806102) (lf 46732801122323)) (node (lf 1098979476296319140) (lf 94564711235612) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569923) (lf 9298122882434240004148) (lf 14698569923) (lf 14698569923)) (node (lf 1958063) (lf 1022431476971077688) (lf 1958063) (lf 1958063))) (node (node (lf 10478020867438799962124) (lf 94566925828124) (lf 990896381961420826) (lf 10478020867438799962124)) (node (lf 11658617006051033448476) (lf 95669054717996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 66526963769369) (lf 9298194953222417596492) (lf 66526963769369) (lf 66526963769369)) (node (lf 1144050661371723990) (lf 999876089398591500) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1171591) (lf 3260685) (lf 8191029986742780477454) (lf 1171591)) (node (lf 11745468587) (lf 1035922481221517356) (lf 990896382766727206) (lf 11745468587)) (node (lf 15503777987) (lf 138552827412566) (lf 15503777987) (lf 15503777987)) (node (lf 1585320401457250336) (lf 124809334865934) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 918828891447050372) (lf 3359035) (lf 855774093314916372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1144030862041055239) (lf 7969930296323065118788) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 7527082325669036064814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 1022431475360464928) (lf 909411) (lf 909411))) (node (node (lf 963853893275631750) (lf 3506533) (lf 990888685111476246) (lf 963853893275631750)) (node (lf 1515577) (lf 1144013269854748700) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 1144026463994478646) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007267) (lf 124809335259198) (lf 2007267) (lf 2007267))) (node (node (lf 11208532131) (lf 6711115781) (lf 6936768493214165762080) (lf 11208532131)) (node (lf 69823216705583) (lf 112161863598126) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622493337) (lf 9372081013107238862932) (lf 123709622493337) (lf 123709622493337)) (node (lf 1024123) (lf 7969687071156861091852) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3211543) (lf 7969786151448175050766) (lf 1384583)) (node (lf 33538124849165) (lf 1135002772535476270) (lf 7969849220534656024624) (lf 33538124849165)) (node (lf 14027399367) (lf 17046683748) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 124808529051668) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473613) (lf 3195205) (lf 846777889042399252) (lf 3288473613)) (node (lf 3959857203) (lf 126452763508836) (lf 3959857203) (lf 3959857203)) (node (lf 999913480043151502) (lf 9297996778346138517550) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1859755) (lf 1022425978070679588) (lf 1859755) (lf 1859755))) (node (node (lf 14563877015) (lf 3391859) (lf 8191237156723686408214) (lf 14563877015)) (node (lf 1531963) (lf 1117004865827602460) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1135033558256894006) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 124809335406672) (lf 8121131109) (lf 8121131109))) (node (node (lf 99517413531813) (lf 12080021511) (lf 8191201133424225517600) (lf 99517413531813)) (node (lf 1564857) (lf 12080414772) (lf 1564857) (lf 1564857)) (node (lf 104576584825607806998102042) (lf 9298276025712291807322) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549853) (lf 7305649320498383061004) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114833145) (lf 7010609501709550452748) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 1089636) (lf 7674674287159932289060) (lf 1035923583082487942)) (node (lf 14161584323) (lf 123157785346106) (lf 14161584323) (lf 14161584323)) (node (lf 139103053717709) (lf 1022405085738827788) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 2885902347) (lf 3309861) (lf 846759197344448532) (lf 2885902347)) (node (lf 130304812884133) (lf 119855693643830) (lf 7969930289725995352120) (lf 130304812884133)) (node (lf 14698504331) (lf 1144008871808253996) (lf 14698504331) (lf 14698504331)) (node (lf 6912794663) (lf 120956346195990) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422724115) (lf 3424597) (lf 120960238354452) (lf 3422724115)) (node (lf 64325255864341) (lf 819228) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933395) (lf 1144013269854765108) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 1130506872374657072) (lf 1957999) (lf 1957999))) (node (node (lf 981886983751221386) (lf 3408255) (lf 6936768489915630878746) (lf 981886983751221386)) (node (lf 9224227823600260169882) (lf 1135030259721961500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002144061571222) (lf 7896161338824648720460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 693631310173995020) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 106501) (lf 3449251) (lf 999920072951316492) (lf 106501)) (node (lf 11879653541) (lf 17046683655) (lf 6936768496512700645414) (lf 11879653541)) (node (lf 954873085387358340) (lf 119860995244116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 14967070935) (lf 1022399588314824718) (lf 14967070935) (lf 14967070935))) (node (node (lf 42334217805837) (lf 3375413) (lf 747685501624123412) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 981896877879017548) (lf 990906279847919676) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 9371909854331165917228) (lf 130306960662733) (lf 130306960662733)) (node (lf 991333) (lf 138003474497562) (lf 991333) (lf 991333))) (node (node (lf 46732801187861) (lf 3539291) (lf 6789140491931134230550) (lf 46732801187861)) (node (lf 31339772796951) (lf 1144008871808172060) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369429) (lf 9298167918430513791028) (lf 48933972369429) (lf 48933972369429)) (node (lf 974965) (lf 1022424880169648188) (lf 974965) (lf 974965))) (node (node (lf 1297054836503805968) (lf 98959536390149) (lf 990910675612794906) (lf 1297054836503805968)) (node (lf 16980091067) (lf 112161729380396) (lf 16980091067) (lf 16980091067)) (node (lf 103972048137830297449857048) (lf 963886875201421396) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66528440164409) (lf 7010438364923710062604) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 139271) (lf 3244303) (lf 8191048001141289992206) (lf 139271)) (node (lf 11745452195) (lf 810743599364210734) (lf 8191327237512327004198) (lf 11745452195)) (node (lf 1646665) (lf 126458467762266) (lf 1646665) (lf 1646665)) (node (lf 15101321437) (lf 137999044263956) (lf 15101321437) (lf 15101321437))) (node (node (lf 9961448974183116652550) (lf 3506491) (lf 828753594659684372) (lf 9961448974183116652550)) (node (lf 3288719401) (lf 117654455762951) (lf 990906280519008326) (lf 3288719401)) (node (lf 16040730823) (lf 837765192095285294) (lf 16040730823) (lf 16040730823)) (node (lf 811051) (lf 1130522264463933472) (lf 811051) (lf 811051))) (node (node (lf 1677910037) (lf 3309929) (lf 7969822184643240591382) (lf 1677910037)) (node (lf 66524279136297) (lf 139646432886812) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269854716114) (lf 981902372551442486) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023651) (lf 1022435875822960708) (lf 2023651) (lf 2023651))) (node (node (lf 12013854883) (lf 136347495137287) (lf 990888685782564896) (lf 12013854883)) (node (lf 1432213954964701230) (lf 123156980039726) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 8265118743802991411352) (lf 1035945568885309526) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2072827) (lf 6493974566855176880140) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3326231) (lf 990893082621181966) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 837768490630152197) (lf 8191237171017337569328) (lf 90673421238059478307651596)) (node (lf 14564335817) (lf 138555109113976) (lf 14564335817) (lf 14564335817)) (node (lf 15101272225) (lf 15235514388) (lf 15101272225) (lf 15101272225))) (node (node (lf 5436219409) (lf 3342661) (lf 120958627545108) (lf 5436219409)) (node (lf 3959840803) (lf 136347495727111) (lf 3959840803) (lf 3959840803)) (node (lf 1071978770662473870) (lf 9150539919346505515054) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9224444023323630321834) (lf 124809335046180) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 972878685320454294) (lf 3252619) (lf 990906277297782806) (lf 972878685320454294)) (node (lf 94905178124558541550665770) (lf 116554944118812) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151126) (lf 918836585276473402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 120960775381080) (lf 8389566549) (lf 8389566549))) (node (node (lf 810742502000967812) (lf 1105974) (lf 8191210140623480274976) (lf 810742502000967812)) (node (lf 12685090993) (lf 139650057355316) (lf 12685090993) (lf 12685090993)) (node (lf 121510733373595) (lf 9372081019704308629600) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980353213) (lf 6936723446222775697420) (lf 16980353213) (lf 16980353213)))))) (node (node (node (node (node (lf 548869) (lf 14093884496544902529118) (lf 6936768482219049484300) (lf 548869)) (node (lf 30239724199971) (lf 14228185172) (lf 7969930276531855818784) (lf 30239724199971)) (node (lf 12416589985) (lf 14630469686) (lf 12416589985) (lf 12416589985)) (node (lf 9224371956933029609626) (lf 9298276032309361573990) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1384601) (lf 3178785) (lf 8191201123528620867598) (lf 1384601)) (node (lf 97318390292621) (lf 963869285229969460) (lf 999920075367235632) (lf 97318390292621)) (node (lf 5167996939) (lf 9371729710346070769708) (lf 5167996939) (lf 5167996939)) (node (lf 843875) (lf 1130491477466808342) (lf 843875) (lf 843875))) (node (node (lf 14026940559) (lf 3293511) (lf 120958896013332) (lf 14026940559)) (node (lf 12550824099) (lf 1117019159478976519) (lf 12550824099) (lf 12550824099)) (node (lf 6510223377) (lf 1116988373153382446) (lf 6510223377) (lf 6510223377)) (node (lf 892973) (lf 1022421580158320678) (lf 892973) (lf 892973))) (node (node (lf 50031738724379) (lf 3187075) (lf 6125039693076896153626) (lf 50031738724379)) (node (lf 105016045559963) (lf 1008923970718318620) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110881991) (lf 9371900854828492554298) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 5903597691702104670220) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204359) (lf 2089185) (lf 7674701295563557027852) (lf 1204359)) (node (lf 3825541159) (lf 15436144742) (lf 990895283120865316) (lf 3825541159)) (node (lf 55531042021443) (lf 139650460008506) (lf 55531042021443) (lf 55531042021443)) (node (lf 1135030266232471756) (lf 1022418279878557708) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624254603) (lf 3326247) (lf 720660604922314772) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 136347495350279) (lf 999920075904106552) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 9150503889449974857772) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1071983720075411622) (lf 1022413882771505178) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 3490135) (lf 6125012669280108625942) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 810742494416699420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430150867) (lf 7896161325630509187124) (lf 14430150867) (lf 14430150867)) (node (lf 7449927727) (lf 124809335144496) (lf 7449927727) (lf 7449927727))) (node (node (lf 33537051025429) (lf 9060515845) (lf 8191147086930162090010) (lf 33537051025429)) (node (lf 33539064438813) (lf 139646433263644) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287348821) (lf 981896875664425036) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 828739301008375820) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1351813) (lf 3227913) (lf 120955808677902) (lf 1351813)) (node (lf 3154485291) (lf 94566925910060) (lf 990893084231794726) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 138552693194836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1843297) (lf 1022413881966198798) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136398098436) (lf 3424567) (lf 936836688792256532) (lf 81000834017453136398098436)) (node (lf 105015105904807) (lf 1117004866700378188) (lf 7674728344649111994430) (lf 105015105904807)) (node (lf 130305886822541) (lf 9371954890327439704108) (lf 130305886822541) (lf 130305886822541)) (node (lf 991305) (lf 1022418281220735008) (lf 991305) (lf 991305))) (node (node (lf 1237015) (lf 3408225) (lf 7305658333195195957270) (lf 1237015)) (node (lf 65424767508519) (lf 837768490630152220) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308434414017740820) (lf 9150620987438333214772) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974899) (lf 124809335242812) (lf 974899) (lf 974899))) (node (node (lf 123156108083344) (lf 102258473926661) (lf 7674584212968361459744) (lf 123156108083344)) (node (lf 16980091061) (lf 126455380754476) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509769) (lf 1035944469373681748) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130745) (lf 5903651734897633214476) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 598033) (lf 3178773) (lf 990879888481452046) (lf 598033)) (node (lf 6862972516324592599178) (lf 954858787440328750) (lf 7010609521500759752752) (lf 6862972516324592599178)) (node (lf 5436416069) (lf 126458870415456) (lf 5436416069) (lf 5436416069)) (node (lf 15101321425) (lf 96763667415060) (lf 15101321425) (lf 15101321425))) (node (node (lf 783705509597364358) (lf 3244351) (lf 846773490995822612) (lf 783705509597364358)) (node (lf 11879702697) (lf 1035947769988956250) (lf 999920078051590232) (lf 11879702697)) (node (lf 14966939847) (lf 1135002771930923054) (lf 14966939847) (lf 14966939847)) (node (lf 1941707) (lf 1130525562998865952) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 3285391) (lf 7969840199041750106134) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 102261292744732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232775721043) (lf 119853479051318) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056371) (lf 1022435875957178438) (lf 2056371) (lf 2056371))) (node (node (lf 55528894341157) (lf 11543830572) (lf 990893083829141536) (lf 55528894341157)) (node (lf 140200551866543) (lf 139649654702126) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794139) (lf 9372081014206750490710) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 7969714092754625363980) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548871) (lf 115457101795695841518534718) (lf 7969786150348663422988) (lf 548871)) (node (lf 88859811120682653817520134) (lf 14630821978) (lf 999920074293493792) (lf 88859811120682653817520134)) (node (lf 855787295642878112) (lf 16643981366) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123709890977997) (lf 1022395190134030348) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 1138699) (lf 3326241) (lf 990906276760911886) (lf 1138699)) (node (lf 103915728511141) (lf 98962757812231) (lf 990895284463042616) (lf 103915728511141)) (node (lf 13758980291) (lf 8043591158634331406380) (lf 13758980291) (lf 13758980291)) (node (lf 1859779) (lf 1022420479572934678) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3457357) (lf 120959030247444) (lf 11879587985)) (node (lf 33538930286643) (lf 442396) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027432081) (lf 9298276001523035996206) (lf 14027432081) (lf 14027432081)) (node (lf 8389501005) (lf 1022435873809694758) (lf 8389501005) (lf 8389501005))) (node (node (lf 120409073868947) (lf 3416479) (lf 7010483408616565243930) (lf 120409073868947)) (node (lf 105015911276699) (lf 1144031961552699420) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 8265123232001670463546) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 6936615359831718608908) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 139654890193120) (lf 8191237151226128269324) (lf 1335435)) (node (lf 335909) (lf 16644104312) (lf 990896382632509476) (lf 335909)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701911) (lf 1022425976460066828) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 11476885643) (lf 3522861) (lf 828746997589819412) (lf 11476885643)) (node (lf 1433647) (lf 963872580610506757) (lf 8191210156016643063868) (lf 1433647)) (node (lf 114912724082829) (lf 9150539918246993887276) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121016421) (lf 1022424877887946778) (lf 8121016421) (lf 8121016421))) (node (node (lf 945853788618670227) (lf 3277145) (lf 6789122477532624715798) (lf 945853788618670227)) (node (lf 846777897163571364) (lf 954857684640038940) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 9371900851529957670964) (lf 14698602707) (lf 14698602707)) (node (lf 16040911023) (lf 1022421581366280248) (lf 16040911023) (lf 16040911023))) (node (node (lf 33537319477261) (lf 229383) (lf 7969840201240773361690) (lf 33537319477261)) (node (lf 68723570810925) (lf 1135043453861691420) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526963769429) (lf 1135019264605716556) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 936825693675880460) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 188423) (lf 3490059) (lf 7231799294908138962958) (lf 188423)) (node (lf 3959808043) (lf 963864887183458348) (lf 8191201136722760400934) (lf 3959808043)) (node (lf 14430052551) (lf 14362116182) (lf 14430052551) (lf 14430052551)) (node (lf 53332287299617) (lf 1022425976594284558) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 774698310208405636) (lf 3227961) (lf 792723697592205332) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 116554944118789) (lf 990910678028714046) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 9372062976718496792620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 1130507970812559392) (lf 893027) (lf 893027))) (node (node (lf 84023517546404981246148614) (lf 3375461) (lf 8191102048734865047574) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 1035926877187244060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 1116994970222805046) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 1022431477373730878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2886000675) (lf 116557158711324) (lf 7010510433512864399392) (lf 2886000675)) (node (lf 1564735) (lf 98967723868206) (lf 1564735) (lf 1564735)) (node (lf 136903762043033) (lf 9298194957620464107604) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641107641) (lf 6936669403027247153164) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 79791760605869320014184452) (lf 3293461) (lf 990883187016384526) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 95666437914670) (lf 7969840213335401267248) (lf 33538393350181)) (node (lf 663625) (lf 15435874404) (lf 663625) (lf 663625)) (node (lf 15101305049) (lf 124807186710548) (lf 15101305049) (lf 15101305049))) (node (node (lf 3288473615) (lf 3547567) (lf 972874282441244692) (lf 3288473615)) (node (lf 797232803100295312) (lf 123152013983751) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16040648847) (lf 8043618181331607306286) (lf 16040648847) (lf 16040648847)) (node (lf 1958091) (lf 1022420480512458788) (lf 1958091) (lf 1958091))) (node (node (lf 5973155865) (lf 3482023) (lf 7969849206241004863510) (lf 5973155865)) (node (lf 16711622825) (lf 1008918473160097820) (lf 16711622825) (lf 16711622825)) (node (lf 52232775720983) (lf 126450683117622) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1022435876628267088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88255274414894044227608580) (lf 11678048302) (lf 7674692299359418548256) (lf 88255274414894044227608580)) (node (lf 1564861) (lf 117659824472116) (lf 1564861) (lf 1564861)) (node (lf 12765696389844703002650) (lf 1117012562409193562) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 6936714439023520940044) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286739) (lf 17114718431) (lf 7674674273965792755724) (lf 286739)) (node (lf 783718705347707014) (lf 15033475168) (lf 7969786163542802956324) (lf 783718705347707014)) (node (lf 97322144410151951708749891) (lf 116560715481146) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709890928845) (lf 1022399588180606988) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 5033271307) (lf 3195173) (lf 738672804676943892) (lf 5033271307)) (node (lf 130304812916909) (lf 112159112134710) (lf 990899682509619256) (lf 130304812916909)) (node (lf 1794251) (lf 9371756731943835041836) (lf 1794251) (lf 1794251)) (node (lf 107598678076771388835266596) (lf 1022431474689376278) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1204243) (lf 3342673) (lf 999906875724562452) (lf 1204243)) (node (lf 33538930286629) (lf 14362001436) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839167571) (lf 954862082686631988) (lf 5839167571) (lf 5839167571)) (node (lf 16980484269) (lf 846773493613166640) (lf 16980484269) (lf 16980484269))) (node (node (lf 119859250946194) (lf 3539325) (lf 8191075029336124031002) (lf 119859250946194)) (node (lf 9224227824150620029082) (lf 123152013983772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 1135009369001066554) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 990869992742436876) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597603) (lf 3293443) (lf 990906276626694156) (lf 1597603)) (node (lf 11342766245) (lf 16912539772) (lf 990910676283883556) (lf 11342766245)) (node (lf 117111747289283) (lf 138552156323916) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321435) (lf 124809334849548) (lf 15101321435) (lf 15101321435))) (node (node (lf 24740957921293) (lf 3244337) (lf 972862187813158932) (lf 24740957921293)) (node (lf 34637770711055) (lf 1144016568860000314) (lf 990900782289698876) (lf 34637770711055)) (node (lf 121510062301381) (lf 963864884968865836) (lf 121510062301381) (lf 121510062301381)) (node (lf 843849) (lf 1022435873004388378) (lf 843849) (lf 843849))) (node (node (lf 29139004497941) (lf 3440987) (lf 7969714098252183502870) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 1035922479140667420) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569875) (lf 981883681524891700) (lf 14698569875) (lf 14698569875)) (node (lf 909393) (lf 1022435875017654328) (lf 909393) (lf 909393))) (node (node (lf 10478020865789331144716) (lf 94567060045852) (lf 8191210137324945391642) (lf 10478020865789331144716)) (node (lf 11658900734476825231388) (lf 98967589650476) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 103971162662587912732344344) (lf 9298276018015710412876) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 6051207673089068548108) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1237127) (lf 3326221) (lf 6125012664882062114830) (lf 1237127)) (node (lf 11611234467) (lf 1116987274514333740) (lf 8191210143922015158310) (lf 11611234467)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738332016672) (lf 1022439170734014478) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 918828891648401540) (lf 3391803) (lf 882795691481792532) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 981902375437156438) (lf 990906280384790596) (lf 8781505959233624260750)) (node (lf 14966989003) (lf 7822230230848925761582) (lf 14966989003) (lf 14966989003)) (node (lf 909387) (lf 1130517866417356832) (lf 909387) (lf 909387))) (node (node (lf 117657945956486) (lf 3457383) (lf 8191147084731138834454) (lf 117657945956486)) (node (lf 31339772813353) (lf 112155286749212) (lf 31339772813353) (lf 31339772813353)) (node (lf 134705007206597) (lf 1117009263874179126) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 1022425980218163268) (lf 2007251) (lf 2007251))) (node (node (lf 11476967587) (lf 8926298140) (lf 7231916398394055458848) (lf 11476967587)) (node (lf 69823216672815) (lf 116559910174766) (lf 69823216672815) (lf 69823216672815)) (node (lf 136903762026697) (lf 981902373222563926) (lf 136903762026697) (lf 136903762026697)) (node (lf 1040507) (lf 990876589812301836) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3227927) (lf 990888684574605326) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 1144009971790233646) (lf 990896383437815856) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 136354877866086) (lf 14564270279) (lf 14564270279)) (node (lf 15101304993) (lf 138002668584980) (lf 15101304993) (lf 15101304993))) (node (node (lf 5435957261) (lf 3227973) (lf 855785088431357972) (lf 5435957261)) (node (lf 3557187619) (lf 126452897726564) (lf 3557187619) (lf 3557187619)) (node (lf 1071971074081079438) (lf 9371783754641110941742) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056395) (lf 1022431475628900388) (lf 2056395) (lf 2056395))) (node (node (lf 12416458905) (lf 3424627) (lf 7674737329858134196246) (lf 12416458905)) (node (lf 34638710399003) (lf 1144026463994478620) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641372183) (lf 1144050653250650166) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 138003474939984) (lf 8121131093) (lf 8121131093))) (node (node (lf 6641602578041397330052) (lf 12080701492) (lf 7674701306558673305632) (lf 6641602578041397330052)) (node (lf 12819243169) (lf 126455917625396) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350227) (lf 9372081016405773746266) (lf 122610379350227) (lf 122610379350227)) (node (lf 16980549821) (lf 7674584201973245181964) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1138821) (lf 17114833121) (lf 7674692288364302270476) (lf 1138821)) (node (lf 1035923583015338118) (lf 1106020) (lf 7969822192339821985828) (lf 1035923583015338118)) (node (lf 14161600707) (lf 12483067962) (lf 14161600707) (lf 14161600707)) (node (lf 1008927827197329612) (lf 1022407284762116108) (lf 1008927827197329612) (lf 1008927827197329612))) (node (node (lf 80396297311661228071944203) (lf 3326245) (lf 855766396733407252) (lf 80396297311661228071944203)) (node (lf 130303739076749) (lf 123154228576310) (lf 990906279579484216) (lf 130303739076749)) (node (lf 1679437) (lf 7822257251347178405932) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 124809334931478) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5570207763) (lf 3473749) (lf 999913472794427412) (lf 5570207763)) (node (lf 33538661720085) (lf 15435874332) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107619411) (lf 7896044232040197341236) (lf 6107619411) (lf 6107619411)) (node (lf 909415) (lf 1022424879364341808) (lf 909415) (lf 909415))) (node (node (lf 18143888236565) (lf 3441023) (lf 7010555466210603302938) (lf 18143888236565)) (node (lf 1548349) (lf 1144037459110920220) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 9150539935839179931724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 720652908340871180) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 172037) (lf 3514795) (lf 747675606019375118) (lf 172037)) (node (lf 12416524453) (lf 17046757502) (lf 990888686185218086) (lf 12416524453)) (node (lf 954875284410613892) (lf 123159530176596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699612375) (lf 1022401787338113038) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 792721498568917012) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 1008918475643289676) (lf 8191291220809935880252) (lf 97318524510375)) (node (lf 121510062301325) (lf 981879283478380588) (lf 121510062301325) (lf 121510062301325)) (node (lf 827465) (lf 1130525562596212762) (lf 827465) (lf 827465))) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 6936714444521079078934) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 95664222879772) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 9371954894725486215220) (lf 46734814781461) (lf 46734814781461)) (node (lf 958547) (lf 1022431477239513148) (lf 958547) (lf 958547))) (node (node (lf 10625756950164750401552) (lf 98964972404764) (lf 999920073890840602) (lf 10625756950164750401552)) (node (lf 103916399665325) (lf 117659287601196) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709622509781) (lf 8486466160781729382484) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121131065) (lf 7674521151578461880332) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 204807) (lf 3260687) (lf 6493974567954688507918) (lf 204807)) (node (lf 12550791339) (lf 95666437537838) (lf 999920074696146982) (lf 12550791339)) (node (lf 4899528773) (lf 136354072559706) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212065) (lf 124805307432980) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1215997189231337478) (lf 3522875) (lf 846767993437601812) (lf 1215997189231337478)) (node (lf 3288702993) (lf 1035945570965700694) (lf 990910678565584966) (lf 3288702993)) (node (lf 14027382927) (lf 954858784151748654) (lf 14027382927) (lf 14027382927)) (node (lf 614443) (lf 120957017284640) (lf 614443) (lf 614443))) (node (node (lf 2214797335) (lf 3342697) (lf 990893083158052886) (lf 2214797335)) (node (lf 66524279136281) (lf 918836583665713180) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098997070630109380) (lf 1035945568885194806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023635) (lf 124809335308356) (lf 2023635) (lf 2023635))) (node (node (lf 1351717) (lf 138547525812252) (lf 6936804522011184791584) (lf 1351717)) (node (lf 1432213954964668462) (lf 11677761582) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9150593986187843240088) (lf 1117010363385938006) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2089211) (lf 6789122472035066576908) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3162395) (lf 7010609502809062080526) (lf 1646725)) (node (lf 90673421238057828838834188) (lf 837768495663366196) (lf 7969930285327948841008) (lf 90673421238057828838834188)) (node (lf 972891882211819716) (lf 139654620758136) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15101206689) (lf 16846127124) (lf 15101206689) (lf 15101206689))) (node (node (lf 82209907429036952849072140) (lf 3162439) (lf 855787287454646292) (lf 82209907429036952849072140)) (node (lf 3959840787) (lf 139646903238756) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9150548926545760272430) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1022439172210409508) (lf 1941613) (lf 1941613))) (node (node (lf 1269787) (lf 3375481) (lf 8191291199919214952470) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1035944469373550620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511405016791359471638) (lf 9371864826031473524794) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 124809335472216) (lf 8389566517) (lf 8389566517))) (node (node (lf 810742502202318980) (lf 12483338298) (lf 7674728328156437577760) (lf 810742502202318980)) (node (lf 12685090977) (lf 12482723894) (lf 12685090977) (lf 12685090977)) (node (lf 122610245066907) (lf 1117019159478976612) (lf 122610245066907) (lf 122610245066907)) (node (lf 139104664395965) (lf 7010510422517748121612) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902529086) (lf 7010555458514021908492) (lf 90119)) (node (lf 56628540203047) (lf 14362386518) (lf 990906277968871456) (lf 56628540203047)) (node (lf 1515697) (lf 15033172022) (lf 1515697) (lf 1515697)) (node (lf 9224362949183415074970) (lf 9372081023002843512934) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1646745) (lf 3211553) (lf 7674701296663068655630) (lf 1646745)) (node (lf 103915460059301) (lf 1008905279020367879) (lf 7010609525898806263864) (lf 103915460059301)) (node (lf 6107521091) (lf 6862999537914772619308) (lf 6107521091) (lf 6107521091)) (node (lf 811075) (lf 1022408384944848918) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3342663) (lf 999902477677985812) (lf 10805715085)) (node (lf 12550824083) (lf 11543085084) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 1135002771931299886) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 50031738707987) (lf 3219847) (lf 6493974574551758274586) (lf 50031738707987)) (node (lf 103916399648923) (lf 117654455762972) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653084887) (lf 963872581550260282) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114389) (lf 6051171644292049518604) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335431) (lf 2072825) (lf 990896381021896716) (lf 1335431)) (node (lf 335911) (lf 16643981317) (lf 8191201135623248773156) (lf 335911)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 1022420478901846028) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3375405) (lf 738675003700232212) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 139646903238710) (lf 7674701321951836094524) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 9371864818334892130348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1108012517094375590) (lf 1022418280818081818) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 3178841) (lf 7010456384819777716246) (lf 14161207443)) (node (lf 101716973740197) (lf 94561624227868) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698586323) (lf 954862083760619572) (lf 14698586323) (lf 14698586323)) (node (lf 8523735087) (lf 1022439173015715888) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537051025421) (lf 126452897726469) (lf 6936804518712649908250) (lf 33537051025421)) (node (lf 68723570860077) (lf 1117019159478976540) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882133) (lf 9150566957436944203852) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114800375) (lf 846753699786293260) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1613957) (lf 3260681) (lf 999877188910219278) (lf 1613957)) (node (lf 3020251171) (lf 837764092583575557) (lf 7010609516003201613862) (lf 3020251171)) (node (lf 98531217821732469624815622) (lf 139652204838996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018385) (lf 1022418280012775438) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112709673787531) (lf 3473719) (lf 972865486348091412) (lf 112709673787531)) (node (lf 96218744414351) (lf 1135019265209892940) (lf 7969930293024530235454) (lf 96218744414351)) (node (lf 130306960629901) (lf 1144008871808630828) (lf 130306960629901) (lf 130306960629901)) (node (lf 991273) (lf 1130504672277626912) (lf 991273) (lf 991273))) (node (node (lf 47832446984211) (lf 3440993) (lf 7674593214670058078230) (lf 47832446984211)) (node (lf 34638307680295) (lf 963869282075574300) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308436063486509076) (lf 9372080995515052818484) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 811091) (lf 138003474776124) (lf 811091) (lf 811091))) (node (node (lf 2617548835) (lf 102263507337244) (lf 990882088712699936) (lf 2617548835)) (node (lf 16980091053) (lf 136350985551916) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930391) (lf 1117009263874310228) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 6125012663782550487052) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335897) (lf 3195157) (lf 6936714440123032567822) (lf 335897)) (node (lf 1417261) (lf 963865986695086126) (lf 7231970450385677025328) (lf 1417261)) (node (lf 5973286981) (lf 136354475212896) (lf 5973286981) (lf 5973286981)) (node (lf 123710025113761) (lf 124806381305876) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187857) (lf 3277119) (lf 855780690384781332) (lf 1187857)) (node (lf 11879702673) (lf 1117012563281772634) (lf 11879702673) (lf 11879702673)) (node (lf 13624729743) (lf 1144009971319881774) (lf 13624729743) (lf 13624729743)) (node (lf 1941675) (lf 1022408385884373028) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 3375473) (lf 990895282181341206) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1116994970222805020) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587159) (lf 1035947767908483126) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859795) (lf 124809335324742) (lf 1859795) (lf 1859795))) (node (node (lf 88253503491431971867082756) (lf 11677319173) (lf 8191183119025716002848) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 12080037940) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909905995) (lf 1008926170010091610) (lf 52232909905995) (lf 52232909905995)) (node (lf 14020088513050675347516) (lf 990879888347234316) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155659) (lf 17114783983) (lf 990888684440387596) (lf 155659)) (node (lf 88859811120685952419553286) (lf 14630469639) (lf 6789194542823244169252) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 16912449590) (lf 4765294659) (lf 4765294659)) (node (lf 121510733455565) (lf 76972457885708) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 1006739467) (lf 3359011) (lf 8191327224318187470862) (lf 1006739467)) (node (lf 97318390243469) (lf 1116991672560844852) (lf 7674701319752812838968) (lf 97318390243469)) (node (lf 14698520779) (lf 8264952087519248678956) (lf 14698520779) (lf 14698520779)) (node (lf 1859747) (lf 1022421579084578838) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3490125) (lf 999903577189629972) (lf 14027071633)) (node (lf 31339638579221) (lf 12482723868) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206729) (lf 9372062977818008420398) (lf 15101206729) (lf 15101206729)) (node (lf 8389500973) (lf 124809335062566) (lf 8389500973) (lf 8389500973))) (node (node (lf 120409073868939) (lf 3441021) (lf 7674566195271317061658) (lf 120409073868939)) (node (lf 105015911211163) (lf 1008926169741606940) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 981886980059775034) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 7010402336126691033100) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3162371) (lf 7674737324360576057356) (lf 1597579)) (node (lf 3825606697) (lf 16912449541) (lf 8191210142822503530532) (lf 3825606697)) (node (lf 97926681115943860034904068) (lf 13691027532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451415) (lf 1022431474018287628) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624369291) (lf 3440943) (lf 846761396367736852) (lf 13624369291)) (node (lf 34637904994343) (lf 102261292744709) (lf 7674728343549600366652) (lf 34637904994343)) (node (lf 121509793849541) (lf 9371900847131911159852) (lf 121509793849541) (lf 121509793849541)) (node (lf 6913040457) (lf 1022425977399590938) (lf 6913040457) (lf 6913040457))) (node (node (lf 29139004465171) (lf 3342681) (lf 6936696430122569564182) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 963864884028997660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 963869283015376948) (lf 14430134467) (lf 14430134467)) (node (lf 2089199) (lf 1022424879901212728) (lf 2089199) (lf 2089199))) (node (node (lf 33537050976269) (lf 1105948) (lf 990895282449776666) (lf 33537050976269)) (node (lf 68723570810909) (lf 1144050653250650140) (lf 68723570810909) (lf 68723570810909)) (node (lf 66526426865689) (lf 1144026463994675276) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 972854491231715340) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 319495) (lf 3195149) (lf 7305586271203111387150) (lf 319495)) (node (lf 3959775267) (lf 94564711235589) (lf 7674701309857208188966) (lf 3959775267)) (node (lf 15503794375) (lf 126458199326806) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315920) (lf 1022431474152505358) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918813498284261508) (lf 3277113) (lf 828752495148040212) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 116557158842452) (lf 8191327250706466537534) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 9372080991117006307372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 1022424878290599968) (lf 893003) (lf 893003))) (node (node (lf 118207768879251) (lf 3424613) (lf 6789194535126662774806) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 1116991671687872540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510599237829) (lf 1144016568389681206) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023669) (lf 972881979761164350) (lf 2023669) (lf 2023669))) (node (node (lf 3422871587) (lf 123151744991239) (lf 7969741125347505913888) (lf 3422871587)) (node (lf 34638576148527) (lf 11677384750) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709622493385) (lf 9298276022413756923988) (lf 123709622493385) (lf 123709622493385)) (node (lf 16711884985) (lf 7010456379322219577356) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1187975) (lf 3326229) (lf 8191102044336818536462) (lf 1187975)) (node (lf 26941055082509) (lf 1035923580733145134) (lf 990895283926171696) (lf 26941055082509)) (node (lf 729161) (lf 16643981412) (lf 729161) (lf 729161)) (node (lf 123709890961569) (lf 124807723646996) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 5435957263) (lf 3359043) (lf 120958090608660) (lf 5435957263)) (node (lf 1466419) (lf 1035951068523839584) (lf 1466419) (lf 1466419)) (node (lf 16040845455) (lf 837765194913890350) (lf 16040845455) (lf 16040845455)) (node (lf 1958059) (lf 1022421580024102948) (lf 1958059) (lf 1958059))) (node (node (lf 10805780631) (lf 3539313) (lf 990896381692985366) (lf 10805780631)) (node (lf 16711622809) (lf 112156897542172) (lf 16711622809) (lf 16711622809)) (node (lf 48934106488855) (lf 136347495727158) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1130522267685158992) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552483) (lf 12080021509) (lf 7969840204539308245024) (lf 95119098552483)) (node (lf 12819308721) (lf 119858847760436) (lf 12819308721) (lf 12819308721)) (node (lf 12765696389844702937114) (lf 1144034160576069722) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436585663037500) (lf 7010501415318493364236) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 548883) (lf 17114587327) (lf 7969822179145682452492) (lf 548883)) (node (lf 8486285992611741450374) (lf 15033171975) (lf 990888686051000356) (lf 8486285992611741450374)) (node (lf 13356277955) (lf 117660227125306) (lf 13356277955) (lf 13356277955)) (node (lf 139103322218709) (lf 1022401787203895308) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 1812062219) (lf 3227941) (lf 747680004065902612) (lf 1812062219)) (node (lf 130304007577741) (lf 116557158711350) (lf 8191237175415384080440) (lf 130304007577741)) (node (lf 1663115) (lf 954857684640120876) (lf 1663115) (lf 1663115)) (node (lf 1892455) (lf 1130517865746268182) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3375445) (lf 120959567183892) (lf 1543675923)) (node (lf 33538930286613) (lf 14630469660) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107603027) (lf 1008905279020384308) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 1022420481317765168) (lf 15906480301) (lf 15906480301))) (node (node (lf 119859250946186) (lf 3359103) (lf 6936714446720102334490) (lf 119859250946186)) (node (lf 9224227824150619963546) (lf 1035951066443415580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076798002144061571270) (lf 9372062984415078187066) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 8190993956846249820172) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 8191291194421656813580) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 17046683653) (lf 999920074561929252) (lf 11879653543)) (node (lf 7822338331541218279556) (lf 139651667968076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 1022439170599796748) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143965709) (lf 3260721) (lf 120956614033428) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 954875280114745420) (lf 8191246184813662093372) (lf 91277957943850287122169894)) (node (lf 130306155323589) (lf 9150548925446248644652) (lf 130306155323589) (lf 130306155323589)) (node (lf 843817) (lf 1130522264061280282) (lf 843817) (lf 843817))) (node (node (lf 46731190542357) (lf 3473755) (lf 990879889018322966) (lf 46731190542357)) (node (lf 1098981675520925860) (lf 1116987273641295900) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8043744303020015894674) (lf 9298140896832749518900) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 663601) (lf 124809335210040) (lf 663601) (lf 663601))) (node (node (lf 1318945) (lf 95666437472284) (lf 7969930273233320935450) (lf 1318945)) (node (lf 12685107381) (lf 11543167020) (lf 12685107381) (lf 12685107381)) (node (lf 103972048106303450790821912) (lf 9372062994310682837068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147481) (lf 6124994649384040972300) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1368199) (lf 3162383) (lf 7010456380421731205134) (lf 1368199)) (node (lf 12550774955) (lf 1144008871808172037) (lf 990906278371524646) (lf 12550774955)) (node (lf 15503909063) (lf 123159932829786) (lf 15503909063) (lf 15503909063)) (node (lf 1585320401054597152) (lf 124804636262420) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1171471) (lf 3440955) (lf 936838887815544852) (lf 1171471)) (node (lf 1450033) (lf 1008923973201428566) (lf 999920076709412932) (lf 1450033)) (node (lf 14027415695) (lf 810743597149618222) (lf 14027415695) (lf 14027415695)) (node (lf 909355) (lf 972865487086747680) (lf 909355) (lf 909355))) (node (node (lf 117657878806662) (lf 3211625) (lf 6936804516513626652694) (lf 117657878806662)) (node (lf 31339772813337) (lf 126450682740764) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834406084) (lf 1135023662652096566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007219) (lf 1022431477776384068) (lf 2007219) (lf 2007219))) (node (node (lf 12013838499) (lf 6711115783) (lf 7674638256163890004000) (lf 12013838499)) (node (lf 1432179320012849198) (lf 117659421818926) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 136903762026649) (lf 9150566962934502342742) (lf 136903762026649) (lf 136903762026649)) (node (lf 1007707) (lf 6051252709085342334988) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3277079) (lf 8191147080333092323342) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 98959670804485) (lf 8191210149419573297200) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 138553901154406) (lf 14027399365) (lf 14027399365)) (node (lf 15101272273) (lf 124809065988116) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288604689) (lf 3260741) (lf 936849882931986452) (lf 3288604689)) (node (lf 3557187603) (lf 136347495727109) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159822) (lf 7822338317239982850094) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056363) (lf 972867686110003236) (lf 2056363) (lf 2056363))) (node (node (lf 14563942553) (lf 3506547) (lf 990900779739562006) (lf 14563942553)) (node (lf 34638576115755) (lf 963886874261880860) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426780905495) (lf 1144052852273938486) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121131061) (lf 1022439175163199568) (lf 8121131061) (lf 8121131061))) (node (node (lf 774711505958748292) (lf 1089590) (lf 7969849211738563002400) (lf 774711505958748292)) (node (lf 1564849) (lf 136351522422836) (lf 1564849) (lf 1564849)) (node (lf 122610379350171) (lf 1035951066443448416) (lf 122610379350171) (lf 122610379350171)) (node (lf 16980484317) (lf 7969732107153134878732) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204357) (lf 2089213) (lf 7969840193544191967244) (lf 1204357)) (node (lf 1384489) (lf 15435874309) (lf 990893084097576996) (lf 1384489)) (node (lf 8338874188302428700867) (lf 126456320278586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1135030266232520916) (lf 1022408384273760268) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 9597722763) (lf 3162407) (lf 936831191234035732) (lf 9597722763)) (node (lf 130304812884109) (lf 8926298166) (lf 8191291218610912624696) (lf 130304812884109)) (node (lf 44535388872717) (lf 7896044227642150830124) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 1022439171270885398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 3490133) (lf 120960775290900) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 16643981340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151171) (lf 8264979113515059462196) (lf 5839151171) (lf 5839151171)) (node (lf 1040495) (lf 1022425978875985968) (lf 1040495) (lf 1040495))) (node (node (lf 18143888236557) (lf 3473791) (lf 7674638252865355120666) (lf 18143888236557)) (node (lf 33539064504365) (lf 126450683117596) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061472918) (lf 9371900864724097204300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 738667307118788620) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 303109) (lf 3383707) (lf 855761998686879758) (lf 303109)) (node (lf 12416589993) (lf 783720902088310828) (lf 8191147093527231856678) (lf 12416589993)) (node (lf 954875284611965060) (lf 14227898452) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 17114587355) (lf 1022405085873045518) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000833945388945089052676) (lf 3473717) (lf 828750296124751892) (lf 81000833945388945089052676)) (node (lf 105015240155303) (lf 112156897542149) (lf 990910677894496316) (lf 105015240155303)) (node (lf 130306155323533) (lf 9298140892434703007788) (lf 130306155323533) (lf 130306155323533)) (node (lf 827433) (lf 1022407286104293408) (lf 827433) (lf 827433))) (node (node (lf 83418980732527781374738436) (lf 3244383) (lf 7674584207470803320854) (lf 83418980732527781374738436)) (node (lf 34638441930775) (lf 1035923578652311580) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 1035926877187637300) (lf 48933972254741) (lf 48933972254741)) (node (lf 958515) (lf 972880880249536572) (lf 958515) (lf 958515))) (node (node (lf 1297089471455625232) (lf 98959536390151) (lf 6493992592248802672672) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 119858310889516) (lf 139100906021045) (lf 139100906021045)) (node (lf 119311441764553) (lf 9150548947436481200212) (lf 119311441764553) (lf 119311441764553)) (node (lf 8120901689) (lf 7969669056758351577100) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335879) (lf 3293455) (lf 6936696425724523053070) (lf 335879)) (node (lf 11745452171) (lf 837765197128482862) (lf 6936804530807277813808) (lf 11745452171)) (node (lf 5436416071) (lf 138553095848026) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179345) (lf 137999446966292) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 96216999387275) (lf 3244349) (lf 855775192826560532) (lf 96216999387275)) (node (lf 11215841098488869093392) (lf 1117010364258517078) (lf 999920076843630662) (lf 11215841098488869093392)) (node (lf 16040845521) (lf 981880382318624814) (lf 16040845521) (lf 16040845521)) (node (lf 109412288176133264657432618) (lf 124809335013408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410071) (lf 3359083) (lf 8191183113528157863958) (lf 3825410071)) (node (lf 66524279119897) (lf 954865381221548060) (lf 66524279119897) (lf 66524279119897)) (node (lf 1098999269653364932) (lf 1117010363385823286) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 1022439174357893188) (lf 2023603) (lf 2023603))) (node (node (lf 29140078338083) (lf 139646432673797) (lf 7010591498306157215776) (lf 29140078338083)) (node (lf 12819325103) (lf 126455514972206) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 1144031961552814166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2056411) (lf 6936696424625011425292) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3195163) (lf 7674692289463813898254) (lf 1253521)) (node (lf 90673421238059478307602444) (lf 918833288956182580) (lf 990906279042613296) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 139654889193596) (lf 1663051) (lf 1663051)) (node (lf 8302034753247350751392) (lf 124809468690452) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 9731956877) (lf 3211591) (lf 882808885621522452) (lf 9731956877)) (node (lf 12550840499) (lf 139647037456484) (lf 12550840499) (lf 12550840499)) (node (lf 6510223437) (lf 981880382990008366) (lf 6510223437) (lf 6510223437)) (node (lf 893029) (lf 1022413883576811558) (lf 893029) (lf 893029))) (node (node (lf 50029725442067) (lf 3408249) (lf 990910675344359446) (lf 50029725442067)) (node (lf 94905178124558541550600218) (lf 1117009263874179100) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110882003) (lf 954865382295502906) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564565) (lf 1022439175700070488) (lf 7852564565) (lf 7852564565))) (node (node (lf 1368103) (lf 12483354682) (lf 990899680899006496) (lf 1368103)) (node (lf 1548473) (lf 13690830902) (lf 1548473) (lf 1548473)) (node (lf 122610245001371) (lf 1135033558256894052) (lf 122610245001371) (lf 122610245001371)) (node (lf 9335178535360133824700) (lf 7969741114352389636108) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155655) (lf 14093884496544902398014) (lf 7231916387398939181068) (lf 155655)) (node (lf 88858040197222780681601030) (lf 14362402902) (lf 990910676015448096) (lf 88858040197222780681601030)) (node (lf 1515681) (lf 819254) (lf 1515681) (lf 1515681)) (node (lf 9224371956382669815962) (lf 124805308178464) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1646761) (lf 3244321) (lf 990896381156114446) (lf 1646761)) (node (lf 95119232770189) (lf 98962757812229) (lf 7674692312553558081592) (lf 95119232770189)) (node (lf 6107521035) (lf 7822230229749414133804) (lf 6107521035) (lf 6107521035)) (node (lf 811043) (lf 1022413882503069718) (lf 811043) (lf 811043))) (node (node (lf 11879456909) (lf 3375437) (lf 936853181466918932) (lf 11879456909)) (node (lf 837768498751226002) (lf 11677319196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027432137) (lf 1144009971320258606) (lf 14027432137) (lf 14027432137)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 50031738707979) (lf 3375485) (lf 6789122479731647971354) (lf 50031738707979)) (node (lf 103916399583387) (lf 1035945568885194780) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610110881943) (lf 9298122885732774887482) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114357) (lf 6124958620587021942796) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597575) (lf 2072801) (lf 8191210129628363997196) (lf 1597575)) (node (lf 3288670245) (lf 16644087928) (lf 7674701308757696561188) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 117661435084876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 1022421578413490188) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11476787339) (lf 3440941) (lf 747682203089190932) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 918836587491065914) (lf 7969849227131725791292) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 7896161321232462676012) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870067985174806694) (lf 1022420479841370138) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 3211609) (lf 7674539171474529533974) (lf 12013756563)) (node (lf 103916265447589) (lf 837764092583575580) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916739) (lf 9150539922645040398388) (lf 14295916739) (lf 14295916739)) (node (lf 17114718439) (lf 1130525564072607792) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888187405) (lf 229381) (lf 7010609509406131847194) (lf 18143888187405)) (node (lf 68723570860061) (lf 1135033558256893980) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287348809) (lf 1035940071327170636) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 855760899175251980) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1105927) (lf 3293449) (lf 5903633721598635327502) (lf 1105927)) (node (lf 3959791659) (lf 954857687928700972) (lf 7969840207837843128358) (lf 3959791659)) (node (lf 12027736550504451858438) (lf 119861129461846) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 53332690018337) (lf 1022420479036063758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 112711552835723) (lf 3178809) (lf 120957016735764) (lf 112711552835723)) (node (lf 105015105872015) (lf 1144026463994478597) (lf 990906279982137406) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 9150620983040286703660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282196221107966115880) (lf 1022420480244023328) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 10256632912558071889926) (lf 3490145) (lf 7969741119849947774998) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 1008905279020367900) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237843) (lf 954865381221548086) (lf 121510599237843) (lf 121510599237843)) (node (lf 811059) (lf 1022424880303865918) (lf 811059) (lf 811059))) (node (node (lf 2885984291) (lf 102263641554972) (lf 6789149504627947126816) (lf 2885984291)) (node (lf 139100905971885) (lf 138550008840236) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622509721) (lf 1144030862041186388) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114393) (lf 6493947545257412608012) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 598041) (lf 3227925) (lf 7674584203072756809742) (lf 598041)) (node (lf 26941055131685) (lf 981880385204600878) (lf 7305757426680649449520) (lf 26941055131685)) (node (lf 598085) (lf 138553498501216) (lf 598085) (lf 598085)) (node (lf 15101321377) (lf 124806918242324) (lf 15101321377) (lf 15101321377))) (node (node (lf 1140973581) (lf 3309887) (lf 882802288551657492) (lf 1140973581)) (node (lf 11879686313) (lf 123152013983749) (lf 11879686313) (lf 11879686313)) (node (lf 14966939791) (lf 7822257252446690033710) (lf 14966939791) (lf 14966939791)) (node (lf 1958115) (lf 1022413883442593828) (lf 1958115) (lf 1958115))) (node (node (lf 3825475609) (lf 3408241) (lf 8191201127926667378710) (lf 3825475609)) (node (lf 12416622761) (lf 1135009369000722460) (lf 12416622761) (lf 12416622761)) (node (lf 52232775721031) (lf 1117012562409111606) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1022439174492110918) (lf 1859763) (lf 1859763))) (node (node (lf 88255274378863047984037892) (lf 11678031918) (lf 7010609512704666730528) (lf 88255274378863047984037892)) (node (lf 12819341497) (lf 102266661453876) (lf 12819341497) (lf 12819341497)) (node (lf 52232909905947) (lf 9150593986731289870426) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711436586065756220) (lf 8191075021639542636556) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 286731) (lf 17114783967) (lf 8191147079233580695564) (lf 286731)) (node (lf 127005338443943) (lf 14630838362) (lf 6936768495413189017636) (lf 127005338443943)) (node (lf 5033730115) (lf 17046683702) (lf 5033730115) (lf 5033730115)) (node (lf 139103053766869) (lf 124803965157388) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1812045835) (lf 3522851) (lf 999920073085534222) (lf 1812045835)) (node (lf 130304007577765) (lf 102258474139653) (lf 990896383974686776) (lf 130304007577765)) (node (lf 13758980235) (lf 9150395803058917769260) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 1022424877619511318) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202705) (lf 3244369) (lf 936856480001851412) (lf 14027202705)) (node (lf 33538661834773) (lf 13690830876) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008921229187940496) (lf 9372080992216517935150) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315497005) (lf 1022439172344627238) (lf 7315497005) (lf 7315497005))) (node (node (lf 102264984453258) (lf 3473789) (lf 7969714100451206758426) (lf 102264984453258)) (node (lf 102816351084699) (lf 119853479051292) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 9150566947541339553850) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135043461982617780) (lf 7674485122781442850828) (lf 1135043461982617780) (lf 1135043461982617780)))) (node (node (node (lf 1335443) (lf 3195139) (lf 990900779068473356) (lf 1335443)) (node (lf 401449) (lf 16912523388) (lf 7674728330355460833316) (lf 401449)) (node (lf 112713432342723) (lf 126457528238156) (lf 112713432342723) (lf 112713432342723)) (node (lf 1576312652513886294) (lf 972854491970469900) (lf 1576312652513886294) (lf 1576312652513886294))) (node (node (lf 7453250302387237781643) (lf 3457327) (lf 855768595756695572) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 102263507681338) (lf 990899682778054716) (lf 26941189316623)) (node (lf 112713566560397) (lf 8043744281021662281772) (lf 112713566560397) (lf 112713566560397)) (node (lf 6913040425) (lf 1022431474957811738) (lf 6913040425) (lf 6913040425))) (node (node (lf 46731190509587) (lf 3359067) (lf 7010483406417541988374) (lf 46731190509587)) (node (lf 1098981675520925874) (lf 1008900880973791260) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134419) (lf 9150548929844295155764) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 1022425979412856888) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478020867438799962132) (lf 94560953008133) (lf 8191201130125690634266) (lf 10478020867438799962132)) (node (lf 68723570745373) (lf 1144052852273938460) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769417) (lf 9150621000632472748108) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 120955674460172) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 581639) (lf 3244301) (lf 7674521152677973508110) (lf 581639)) (node (lf 3959775243) (lf 94566926286892) (lf 7969849215037097885734) (lf 3959775243)) (node (lf 14430036163) (lf 136353804124246) (lf 14430036163) (lf 14430036163)) (node (lf 1585320401457315872) (lf 1022435872199081998) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7527046280383705464964) (lf 3309881) (lf 846766893925957652) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 1135023663256404052) (lf 999920076306759742) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 6862999539014284247086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971))) (node (node (lf 83573018345606) (lf 3457381) (lf 6936768487716607623190) (lf 83573018345606)) (node (lf 93696104730988573316399126) (lf 1135006070465789980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007239381) (lf 1117004865827602486) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056437) (lf 1022435875420307518) (lf 2056437) (lf 2056437))) (node (node (lf 87650737709102135901454371) (lf 123154362794012) (lf 6789194540624220913696) (lf 87650737709102135901454371)) (node (lf 69823216705591) (lf 102266258800686) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904298930389) (lf 9372062998708729348180) (lf 136904298930389) (lf 136904298930389)) (node (lf 1121531563521802424) (lf 7674539165976971395084) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1253511) (lf 3162391) (lf 6936768483318561112078) (lf 1253511)) (node (lf 33538393350157) (lf 1116988374025961518) (lf 8191201142220318539824) (lf 33538393350157)) (node (lf 13490512069) (lf 16912449636) (lf 13490512069) (lf 13490512069)) (node (lf 15101305041) (lf 124807857881108) (lf 15101305041) (lf 15101305041))) (node (node (lf 2214731789) (lf 3178821) (lf 999895880608120852) (lf 2214731789)) (node (lf 3691421747) (lf 1035951066443415559) (lf 3691421747) (lf 3691421747)) (node (lf 1071978771065159878) (lf 9150422825756193669166) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1859787) (lf 1022424878559035428) (lf 1859787) (lf 1859787))) (node (node (lf 12416393367) (lf 3359091) (lf 990899680227917846) (lf 12416393367)) (node (lf 1116994424494424216) (lf 1035940071326973980) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232641470487) (lf 1117019159478976566) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389599349) (lf 120960238510160) (lf 8389599349) (lf 8389599349))) (node (node (lf 99517413499043) (lf 12080685108) (lf 990895282852429856) (lf 99517413499043)) (node (lf 12819308705) (lf 123157382692916) (lf 12819308705) (lf 12819308705)) (node (lf 12765696388194831515674) (lf 9150621008329054142554) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980549869) (lf 7231862344203410636812) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 548899) (lf 9408965512754617893054) (lf 990893082486964236) (lf 548899)) (node (lf 1035920284480454790) (lf 15033491552) (lf 8191147092427720228900) (lf 1035920284480454790)) (node (lf 13624713411) (lf 119859250413626) (lf 13624713411) (lf 13624713411)) (node (lf 139103322218701) (lf 1130488178260787212) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 5033287691) (lf 3260709) (lf 828744798566531092) (lf 5033287691)) (node (lf 103915460010125) (lf 117656670355510) (lf 990900782021263416) (lf 103915460010125)) (node (lf 14698504387) (lf 1116987273641377836) (lf 14698504387) (lf 14698504387)) (node (lf 7986798631) (lf 1022435872735952918) (lf 7986798631) (lf 7986798631))) (node (node (lf 1812111379) (lf 3391829) (lf 972891874627551252) (lf 1812111379)) (node (lf 31339638464533) (lf 15033171996) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933443) (lf 1035926877187260468) (lf 5704933443) (lf 5704933443)) (node (lf 138554371571884) (lf 846773495223779376) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 981886983751221386) (lf 3383707) (lf 7010510430214329516058) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 1117015860944044060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8191327264458147414166) (lf 9372080998813587701818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 675616911396077580) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1089541) (lf 3416479) (lf 990910674673270796) (lf 1089541)) (node (lf 12416524455) (lf 17046741118) (lf 6789194543922755797030) (lf 12416524455)) (node (lf 918844288368394372) (lf 117661971955796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114603743) (lf 124804099375118) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217707533) (lf 3309873) (lf 738678302235164692) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 963882479369502796) (lf 7969930291925018607676) (lf 91277957880799342247591950)) (node (lf 114912724033677) (lf 9298122878036193493036) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121016361) (lf 124809334964250) (lf 8121016361) (lf 8121016361))) (node (node (lf 46732801155093) (lf 3490139) (lf 8191075027137100775446) (lf 46732801155093)) (node (lf 34638441930803) (lf 1135001672419213340) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 1008905279289163828) (lf 1744981) (lf 1744981)) (node (lf 1657385143260282928) (lf 1022439173552586808) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 53328528777233) (lf 95666571690012) (lf 990906277566218266) (lf 53328528777233)) (node (lf 12685107373) (lf 102266124582956) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297584074776) (lf 8265105231896812109908) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147449) (lf 6936651388628737638412) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1630343) (lf 3211535) (lf 990876589946519566) (lf 1630343)) (node (lf 11611234443) (lf 1144008871808172039) (lf 8191291208715307974694) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 14630551642) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212121) (lf 124804904730644) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1215980696489771014) (lf 3473723) (lf 120957285203988) (lf 1215980696489771014)) (node (lf 3288719405) (lf 117656670470230) (lf 7969930297422576746566) (lf 3288719405)) (node (lf 14966988999) (lf 9371756733043346669614) (lf 14966988999) (lf 14966988999)) (node (lf 811083) (lf 1022435873407041568) (lf 811083) (lf 811083))) (node (node (lf 1253401) (lf 3228009) (lf 7674674279463350894614) (lf 1253401)) (node (lf 66524279136309) (lf 138546787041308) (lf 66524279136309) (lf 66524279136309)) (node (lf 990910679573217476) (lf 1144030862041055286) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056439) (lf 1130517868833275972) (lf 2056439) (lf 2056439))) (node (node (lf 11476983971) (lf 136348368306204) (lf 7969786161343779700768) (lf 11476983971)) (node (lf 1432213954964701238) (lf 119858445107246) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 9150593986187843240136) (lf 1008923970986836054) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 1007675) (lf 6125039685380314759180) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3293463) (lf 7674674275065304383502) (lf 1253509)) (node (lf 90673421184014633310388236) (lf 98964972421172) (lf 990899681972748336) (lf 90673421184014633310388236)) (node (lf 14564270277) (lf 139653412798566) (lf 14564270277) (lf 14564270277)) (node (lf 123709622460577) (lf 14764761108) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436088337) (lf 3293509) (lf 972878680487821332) (lf 5436088337)) (node (lf 3959873587) (lf 136348368306276) (lf 3959873587) (lf 3959873587)) (node (lf 1071978771065127054) (lf 9371864819434403758126) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1663147) (lf 1022435873675477028) (lf 1663147) (lf 1663147))) (node (node (lf 14564139161) (lf 3539315) (lf 8191246163922941165590) (lf 14564139161)) (node (lf 34638576050203) (lf 1008922871206674460) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151174) (lf 8265060181606887161914) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 1130525566220091472) (lf 8389566565) (lf 8389566565))) (node (node (lf 810740302977712260) (lf 442375) (lf 990896382364074016) (lf 810740302977712260)) (node (lf 1564833) (lf 138550545711156) (lf 1564833) (lf 1564833)) (node (lf 121510733439131) (lf 1144037459110953056) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980484285) (lf 8191093036038052151308) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335429) (lf 17114800353) (lf 990895281510252556) (lf 1335429)) (node (lf 2751782949) (lf 15436128358) (lf 7010609514903689986084) (lf 2751782949)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 1135030266232520908) (lf 1022413881831981068) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 10403029131) (lf 3227943) (lf 972859988789870612) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 126452763508790) (lf 990910677626060856) (lf 6936768500368374268044)) (node (lf 12249124497688531386436) (lf 9297996777246626889772) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1108016365720846534) (lf 1130525562327777302) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 3422773267) (lf 3408215) (lf 999917870841004052) (lf 3422773267)) (node (lf 93091568025198314593337364) (lf 16912449564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 9297996781644673400884) (lf 6107586627) (lf 6107586627)) (node (lf 909359) (lf 1022431476434206768) (lf 909359) (lf 909359))) (node (node (lf 33537319477275) (lf 3506559) (lf 7969786158045244817434) (lf 33537319477275)) (node (lf 33539064504349) (lf 136347495727132) (lf 33539064504349) (lf 33539064504349)) (node (lf 9076798001593970114710) (lf 8486466156383682871372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 747674506507747340) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 565253) (lf 3178761) (lf 882783596853755918) (lf 565253)) (node (lf 828759099802173604) (lf 810742499852582956) (lf 6936804525309719674918) (lf 828759099802173604)) (node (lf 1630279) (lf 126458065109076) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1022407284896333838) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017446539126980612) (lf 3506485) (lf 846764694902669332) (lf 81000834017446539126980612)) (node (lf 97318524477583) (lf 112159112331340) (lf 8191327249606954909756) (lf 97318524477583)) (node (lf 130306960629957) (lf 9371927868729675431980) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121000009) (lf 1022408385615937568) (lf 8121000009) (lf 8121000009))) (node (node (lf 83418980840614172431630340) (lf 3318163) (lf 8191093041535610290198) (lf 83418980840614172431630340)) (node (lf 65425170178103) (lf 1116988373152940060) (lf 65425170178103) (lf 65425170178103)) (node (lf 12544308436063486623812) (lf 1116991671688265780) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974947) (lf 1022435875286089788) (lf 974947) (lf 974947))) (node (node (lf 10625756950164750401552) (lf 98965106622492) (lf 6789140497428692369440) (lf 10625756950164750401552)) (node (lf 139100906021037) (lf 123156845821996) (lf 139100906021037) (lf 139100906021037)) (node (lf 136903762043093) (lf 981901273710936148) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872496543863466033208) (lf 990874390789013516) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 204817) (lf 3326223) (lf 7674566188674247294990) (lf 204817)) (node (lf 12550758563) (lf 918829990421299246) (lf 990893084902883376) (lf 12550758563)) (node (lf 5973286983) (lf 139652607492186) (lf 5973286983) (lf 5973286983)) (node (lf 15101321433) (lf 124805575901204) (lf 15101321433) (lf 15101321433))) (node (node (lf 11745239183) (lf 3162431) (lf 120957419438100) (lf 11745239183)) (node (lf 97318524526761) (lf 1008926172224684122) (lf 990910679236673616) (lf 97318524526761)) (node (lf 14966988943) (lf 1008901980485500974) (lf 14966988943) (lf 14966988943)) (node (lf 1958125) (lf 138003474546720) (lf 1958125) (lf 1958125))) (node (node (lf 5972893719) (lf 3391851) (lf 7010609507207108591638) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 963872580610506780) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1098999269854716100) (lf 1135024762163740726) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056419) (lf 1022431477910601798) (lf 2056419) (lf 2056419))) (node (node (lf 55528894275619) (lf 139646432673799) (lf 7674674284960909033504) (lf 55528894275619)) (node (lf 17114325179) (lf 136351119769646) (lf 17114325179) (lf 17114325179)) (node (lf 9150593986187843141784) (lf 9150621006130030886998) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056379) (lf 7010483400919983849484) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3391773) (lf 7969840194643703595022) (lf 1384593)) (node (lf 97318390292645) (lf 954862085975212084) (lf 990910677089189936) (lf 97318390292645)) (node (lf 5167996995) (lf 6641611587432091074604) (lf 5167996995) (lf 5167996995)) (node (lf 1859683) (lf 138003608223764) (lf 1859683) (lf 1859683))) (node (node (lf 10805715087) (lf 3227975) (lf 936852081955274772) (lf 10805715087)) (node (lf 12148170915) (lf 1117019159478976517) (lf 12148170915) (lf 12148170915)) (node (lf 5436448785) (lf 8486484154289517969454) (lf 5436448785) (lf 5436448785)) (node (lf 1024109) (lf 1022418281623388198) (lf 1024109) (lf 1024109))) (node (node (lf 32437539397643) (lf 3424633) (lf 8191327228716233981974) (lf 32437539397643)) (node (lf 94905178115550791936065562) (lf 1144030862041055260) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 9150539925943575281722) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 124809469722718) (lf 7852564533) (lf 7852564533))) (node (node (lf 30239724216359) (lf 13691314252) (lf 8191237162221244547104) (lf 30239724216359)) (node (lf 1548465) (lf 14227767350) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 1144040757645852772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089087) (lf 990883186882166796) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p39238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x338e1e783d119c550ce1d283a1147d50c60868088a85f18a46e9542d922a1502a15c06b03ce224c42054298b722116035884512552bf64948979121d22564bc889495f72bec57e8088a84f040c044542582ee02220cac5bf0c39064e0ca802903251f8e12383a506f9157e97987790d9a1f8a2abc5570ea6157aa11c3050606122aa10c8db11d624e2a0fc7d7079e4f9a490c98112414b9629292e4a6831f5c0c19340a83b23ac46d541b85c20b2aa0cc2e1059d254e4b58952a7371f5c1e7939a932b115434f4805932a23443e988050e860de2a0bc9430c9d50569978986a827146c31385e8a8234eec37c540f9316250a9dfc7df07c61cbc37c85fd0932125c9df8398a81b1e643908802a77f0c0c9df540b8dde1d9430253bd89261be24a3c9472779502639886f8a80f12242635405891a14943068604a5d71f7c974839725d60c0c18293ca90f7260c43d540391125006422806aa5d31f7c37b825f04c24ba29ffc887119725e446548cf927e233a9fec51b0af14fc62dd93f0a7f71c7449753f9907a200a4b0c71d10051b764b086dca78f1f7c3b48303060a4f1c303539d8fbe18043b4839892631de46934837906e262241ec7d5132a266441e8837130e24c49ce86cd0fd14ec63ea84810e164ec29fbc7df04b60f741ca53f584b61be29f9c7df04b60f8c39788170eba0e62497c7d5128e24bc9de53f18a4616629f7c7550ed215629f6c7df04b60f8c39783910eba205a9c8c5a10ab124be4978803107a1ce49c853eb932e24ba9dec7d50bda17ac36993bca64f1f7c0c68499264e4faa404c7d310114fae3ef8261031a0e5a9f4c081010a070a98dc7df26354f9e3ce8806928f1f444ca8999107a20dc4c3893127cd20ee41d8946a70b01ac9c28364a7cf17b42f586cd0e761f8a9f2c12102a94f8e38e879d10054f863ff882aa7bf1e242ac53d18b4615e22edc70d27a2200a2ebc5d7010a176a2cec5270a5200d22cbc59d0eb6165a9eec7250fa61e741e98804a7b712542488034a7b31f4c3f193a527af1f4c3cc872110091a6e341869aa7ab1a2439484550f5e1a9a9e9c48927691fb638587790fd94f469d287e8a79f1a24346821492bb20f44ae86dc926f20ec49b53cd931624c29e5c499278d4f26056818b278f125c01a448b891e122c01a53c590064ca69948930a78700c40c853c1877e1c4c15053bf860a00d29dec74110054eee345868d00694ee64c7890b92d6242a9dbc9891316259a4b2d2ef12c94ed638a9364a76712043e993b1933220dc4988995107a261c3f1873b0bd14ebe38e93ad8fa620129d5c1d904354ea612d82cea74f035427953a5a71a26529d1c7690b3d4e8612182d705694e7e37686e907720e429cec7d50bd21cec3f3539b85ee0de29ccc24b05ee0e029cbc171029d4e5637f93938fa21f8a401c7d310054e464c387e2a71f24bc9c6c997130d22be4b588aea717084c3958216a7130154109872b26914e1e1b1806b270b2334422c96310890cd6021823303a207da195c32b0eaa0cd2065c0410522032a9c1c865130a22129c0c52b0c014dfe07781b8a6fb0bf41c8537b8eba1da42ca457d8afa16143b551cf845e08c48e7537988da11ac901537783a207d29bac3a526054dce3458436a6e34d9437c87dd03314dbe11a823305414db60eb8262a6d711ac23391faa6d311bc23884c6a6cf08bc11591cf051a46fa9b2c7df04aa1be29b1c72909121be29b0c041053612f4067459180aa16429afc055046e02229aec22d06bd4d6e2fe86f8a6b3094438a848d0df1164610b803308ad16362c8858d0ed54d5e2928190a6ab1a243ed87ab0ed54d4e14b934ca6a34d34066871505414d3e1c1818ea69b01040654893930a224a9a4c23326914d2e1f7840307f6498a9a4c05503a2085a9a3c055046a0862000c011000a00040358441107e23ee4c188faa68b20f43f5c9870fd54d0e3e888d111b220f441d8987126e17ac2f6873b0d9a1faa9a0c37f0e9217ba99fc255054e0a841cb809f020e033241cc1e3075220e299ec36b06da022299dd33b0fd6261c41e88d112de0de436c874aa6771b2c36793398e960de499bc97313022352986c5250c1224263ee8633261920e6212877d01721a04349894d1072229c48493010db6129299ac07d0bb14cce28985a30aed4cc639884f8a65f265c468532d8fa60bdc3ce8381260e2012995d3110c994ca641b8998a64f1da430352e7a5ce181a992c7df04aa0edc1ca48d38fa6234c46c88371076266449b88030da617b2980c70f26014c8e38983c505494bf6340877f0e124bf2990c2fd06654c7e05881db054d4c762d1864ca6370e4c1ca87550dca1ff298cc87312f2216298bc7dd091a181297cc7dd25f14c563ec8711091a1ff43a98604a6270da41975311a5de2502987c7dd0a5618e4986c4930bfd4c2e3ee852b0c72124c30353098ef61c341d587e4a6071f4c981883d130e1f9c39c873d100e0dec983c999260b262c46953038fa623444ca837b0e86201a980c0b904f54bfe1788378a5fb078c34952fb8fa624bc498883d106e261c4cc87e30d92200a97cc4930a56181a4afc6dd1332262c4af52f785ee0dfa97ac303042d4bce3ea85150bd14bc620a846f0f0a10e2977c99713294bb63c487fca5d718143b48396a5d31814973c5310a6600d2972c60f0bfd) (ReplayFast.packedGroup 6 0x186421c53b3845a4e1a9d0c23903f54e6617482e701114e3629f88f912654d9e090814ea6a312042f6534f8e164f629a0c6310a5617fa99fc24b070113c637584f0a677105422b532d8a9a1772979c48125e54bde01c9460a5cf096c9df45db8fa2176a85cc7df267d41663e8933a9f970144a4b4997804251024c5c7d128b5261624093408abf1f442af49838fba4b9a4c0c04126a125fe37f93b292f308c49b34977879e4cb24bac7dd20b125be0d48fca92d71f5c85c49698096510a4b1c7d327191f8e3eb87e292b71f54a0949598e3e4e824abc3cd273125263e993e6927f027c9a7437d8fae0df209dc03b0275079e01e81e683d300f40f441e5807a0792214c03f0851109e01f8426885700fc21540bf807202fa060c039018102ee01c80ba817b00e405e40c38072030a0a5c04b029505260258148828f012c0a3413f807604fa06cc04901b1036e02480da84130134104420b809a082a103c04d040d050601d8140885b00fc21641eb807a07aa106c04d041904f601d813c92771f5c97b4443809e110a222c04f088911060278440888f013c22348078fa6201a43fc98b10fd245e4c589169093265c4244413932e104a423c997108d23d64b188f4912f258c44b485192c6214245ac9631169216e4b1885a9223258c488490192c62402418c979106123fe4bc895691e725e4479489f92f2227a439c97910e5219e4bc886691d725e447f41cf91d6073a460c8eb118122ae47588aa8137252404d49239292248a48ec949123924364a4890c9103252444046dd92d61b72496c96b12d124664c0897e9177260445d48f993022462474c8e911f1244e474895a920b23a449648f191d2244a476c8e91209239e49f895891bf24fc47348b7927e22da450c93f1141226649f8898905f2614417489d930a23c243ec98510f920b64c1882c911f260c49d488d9306237a430c98311391d2e4bb874a909725d43a5484992de1d2a209c8ed0825073e44781ce908f22340e740fb90c203ea04dc84b013501ae424806a9083211c035483f908201aa41ac83f00d5006641a8018906720cc00c483190620062417c82f0031526e21287070efa129405882a703b61a4a46dc8db11d6268440543798fae0de21c0c7d707010dee3eb837a86ff1f5c1bf47e98fa21fa2405c7d3101517b63ea85ec8be31f542f845e98faa17a22f5c7d50bd517be3ea85ee8d271a0434948398e1e20e29cbc053272d517e3c3945ea75701549d5538984664e229c5c0552715032e08380caa5db1f6497653c184aa4f029f2c05327c94e063ee9380a6fb1f7c9be537784664dda9b0c10926c1526604f935284270154109421580aa085210bc055042d086e02a821a88af015c22b48178fb6205a10cc055043107d602181f4a5eb015497a46038fba180a300c7dd0c010e663ef83988c0f1f7430345ff8fba17fa302c7dd0c094b963ee92e4a62b184498a40d180820342066c04101991076345841c8d4f1a24353415180a605420aac05302a9054e029815281c7014407140cf8082033a069c04101a5053e029814e8d4b1a2435246a38d121a8a350c6890d411a7e344869e83e7010c0f941fb808607ea0fbc04303ed07e602181f8886f011421b4435808a10d221dc045087510e60228438887b011421e43918fbe0e421c9c7df07250e563ef8394872f1f7c1cb53098fa24c223fec7d90ff937ce3e88df2a80b1f74a02504580864112a05c7dd28154f3e02a93cea6e701149b952f1808a4bc2416c82d0031525e07180a701521be2a4ac5f50325524e22b868b08361daaa48c76b0256522aa47c6f104c2097c3b5948d8a5a14bc01a548b8de2522aa28c165007e5142a45c6ef015e4eeaa44d23924ba0d048a7548780a2015416654858e12078c13a548398ce18a462e4df38faa1f4c6f949958d122652a40c0570b2d51fe34686f103ee0a8a8fed1fd0d224712a20c02d092a5102a3ec5230ab521563c28854a8f7409488581a723ed51e60cd81a71fa551de24484f4a0b31e14292876aa08b01c401281f69f2b416482281a11f2951d60108023032151ce1b4832a91a31f444684aa587a20f34552540f84960f44a394989a81e2622a39c725268b1f449a2547182c64e1aa35c04528d51fae3bb87050fa21faaa37c7770e0a1f963e887e4a8db22f4454c96b115151ae2e78556a8d30684750546780864bfe3c39320a307461485d81a11fb11f9e3e887e6a173092c97f4fd7a3063f5c0d090b8a71b146c31685eaa68b1f94402d38d1009462631688029fbb3f2c7ee81a123113f2e0cd81a71f9523469a288d0a8a314f4a28545f8086517aa32c3070ed5518e3eb824b079a0de24a6c94d1302229a99bd3370e95511ea23806aa8c301aca2380c2a8bf0da4198545d8b7e16524a7c96b129d516e31485da90ab173c2ad40d78092260c42a80d6a8b3012406b484392f2210c035488b922606ec474888aa8af25344c0898ca8ab2494437c98310dd25c64c589710e95514e0dd9439a87221caa28d44b027a513e4938865930a2192a26cc9307423282a25c4650b71512603580bb288f21344205445910e06fa42ec8b7127e2172a21c1150291510622b84f891872604461543f8efe25ce4c089730e9524a64bc8928a87b220ca1dc98310a950e64bc8886a86f0f346ba484d930a2132a1ac341270d)) (q (ReplayFast.packedGroup 6 0x58c624487312c61217e476885eacd70844b34c72b0595599e0c7955701c55996b288834acc714f408a813eacc31b7c37584ca89a3134437184c8acbf131425886f8911703dc4458504acbb0c0c12f8396acb7233c435562f88b6103409e962f084d596644c88f6acaf03dcb2ac90f0a09594e0b7823706dd228e34c8209088e23b4451565190c2081c15580e2ac9f00e40798834ac9b03bc01c804b022a20fc4329648ac971b9437b84ccac93069c09e5647822e066c09e564591da21e2b21c53d081a109a27bc3170a7a156c1988d2489e313c427b5177809e012c8bb56418e4e205ab1fc04d007a0714a15820910c2224441a86bb03cd58f604185deac77043c287563980fa177ab1bc4bb0a1d58d60a38013040d52a624694a8a8ef1cb4a3b56338e9a1d6c2ac4cb58dbe1bac2664ca7996a16ac2d48ca6996b32ac2d18cb4ac631c54abf562f91d221b2b16c1750bbd50ae01e86b30d5250aab15c86f12d158a60909396ac4f118442156258dc61bdc15056238e2658863c587fcac3f12ac25e86f8ac3b059408a856d029515462ef85d90f0a1e9c3b545498a9215443b5561b8cea143ab0cc127013e0e140cb561786020dbab0ac415086d584e093876aac23045409e55b1827a56c44b4560f83aa07dab06c5090bb1582e1198212ac1304ec00680baac0f15842ec5605896610dab01c117034204f2b00c09f019957fe0558190abfb0d040e2820aabf70234a2c80bd109a215aafcc13b2b620522afbc415087157d604680d88e7f1cfc3a395f3a75a57c69838378abdf028408480ccabdb08e40fb55eba7b656baaf4c23b03e9579e42c8873029157962958598aa2318b4a8847718efa1dfc3b88d26abc74afc95b864923d957863c6859d0ab5577e315862d1bc9577604a9458a1a700ec01f803d21a5576eaa480daabb3226442055d79d2615ac7ba55d5a3b2574e93f864b24f95306a6087e6aba352342cc54df8ef6537a99dc46f2675573e48c899aab9b07140f255cb851a07d2ae4c7f10f1210e4263542f8306525a6eecddd285e375a659c7050e1a32caae3c80926221942ae2c3af2b871c343f455c184aa0e52adfc1750bb256f604081c2ab771d541cb55b9a74a1fa20eec2f303ba0c82adbc5a3027256d62898540ab67041406955b190ca21c2ad7c7290df156b60528190ab5703f406955a98e4a202aad3c8bb063d569609c831eab470bbcaaf55a18ede1f9aacfc3af2b3b1de4a5855798e0e55e2acdc85110d1566612d8398ab2f120425255958272150a29ac1290a6a00b40c85593928a193aac8c70b0fd1563e0908150ab1b1d0436985e8ab171e343b55589827206ca4cac7290f5e2652ac3c3a112d556161db9518ab071de43f3555baab60dfaac0c251059d55fe12886f8aafb078c18e557b8a2a17aaabcc4250d25523e17e948f26f955de1c2876aaaeb22cc4658364922f245c4cc5573a91e0e5aab8c7af0ed555be284950389121ca4a81556d8dae17a2ab5c72d102d55a604e8034aa4f1cbca93555787ba555aa66c77b2999559e177877b2abd55962d2853eaac71c2ca5955618dda53faaafc6830f4225caaaec2fd0725556e36d85ecaab309841ca555784b653faaaac3ad2aa71dec3f3555184a20b84152554f91ba219c09d554d82aa4f940918392aa9721244c347458e8a1b72a01d403037155264218858aa8f021c04185e0a7a3144c9e855458f0e4c4aaa1c6f70549550617b837aaa7f05c40a9553d820a132aa9dc237043154e603f8083038550460c6818b071a5042a9bc081086d54d621b8556a5bb15b496e553380fa143aa98c2fd065d54be1c18192aa5b1cc41ff82caaa57124c2ff429985321be2a94c16d029d549e1f08816a9cf0eb4a7354c78a26531aa92c07d0bc1548e1ef950caa430bc41bf551f8a2614faa8ec79b0b46201c988864eaa370ff43e7551984aa0e42a8bc2fd0ed5545647c891912e6150418687beaa2724dc4cf8806aa231e4c3b792faaa1f1c143bb9392aa1b0954a7f550b84be5426130859caa0f02849a654f18a2a53c29f3c48d27cd54164c888810361540e22a84eeaa031de43cd85a329f2193aa7fc3b526f953ae1ee94b8a5f74bec2f486cd0da653aaa7ec78112e553c63bc855f25f617a44cc94f0a9f723ac48754f99286250441b92ef29ef4e4ca7ac6c9100553ce97785e929e31b4c40154ef887e1a7aa76c9370bd553ae40194e9933220dc9c954e7827206baa72c5250aa9538e9d287e4a9c31cac34f54df82720eb42a187e529bb24744c854db8e2e1be2a21d443132153663f2941506f5535e212853f093e242c48d49239246212aa6ac7270f5611cc34f54d38e4e1eac34f40dd84ba037416754d183b2084aa67d3cd0bd153361d687e4a9971de4a5054c9884e23a403554c78b4a15daa62c4252719530e05280e2a98320dc4be54bf82de053aa0bc5a30abe505aa5ec2cf05a2096410b54bb916e2102a5cc25b072152de178837aa96b0c1c015818ea71b4e3497954b3a71e1f92a58c70d0fc9157e9e688370abd52be284848909dd52b617282e3011152ae240895aa9531834a53c5250bfd529629f94a3923a2542a50c70b2725525e1259496a93f1c2ca20949da71e4e4aa4bc3a70fca50541be5461821a070aa2dc5830bbd510e41d864ca883146ca09c4810bd14f9e30585fea77f) (q (ReplayFast.packedGroup 6 0x5e5c20483f70ab61d9c37883c50e260a84152810f0ea21ff4346832f03ee0cd4043821d2f1e5bf4bcd97992ea65dac7385753862a3ce43de853d2ea55e6e7998f3f062a39d2b7ed7812f363ccc7b58e751e163c847a7846b01f2058c026833b2df95e6eba797999e221cd47985797821e3b0c76b87bd2f2e5d4cb94d7291cb55e5e3a887650ab55e56761974f8d121ef4ba74d438d52350a689c3411a255e4ebc98e6b0626397abc9c315062e3baa780cf01062a3982ba6cec71d861d9c3a88ebd065a0c4cba657919d863b1c18a8e5aaf1f19bcb1b578d9e76192c79f578b89760332b9fc6892e7e2d32bc4c22b044a3b92aecd5d903d55e1e01f803d1ddd5dfe23584671ea95de6bbc81a9033e395abbcce6b03363a9a087c407021d5db60b2944696e32dc441f574381de03dc7164b97ae862e5ab04c8652c112dc6432814096df1a247638e191cb63b4476681ad093a2dc45b786ab16d9043e38983c50de2043cbacc40505415cd6b9a8dbc821f043c3898751078a1ff437386ef0eca1a24346823b2eda19bcbbf84bb2b960424b8a96372c020334042845908f200a4045809d0ab613e430d863902a2085cbb797812ef25ce4bac81692e325e1472381a91c6d5e16074978390862164a2c5781807600fc736577f8de21014152577daeea38940d38e6aaeeb06a4bba5737804201b4066570b8dce1bbc277410f8e261d441e287fd2eda015c37886890d1619bc23884572c6e0a9c15280430476043cb85973701115d9e78097671cc15dee02680491c815de67508ec71cb6068cb8c5777a6de085abb6c4052ed95dd60d58e0eaedb0f14bb65773aec65da432597671e7d4de69bc846b2ed15db6bb697719da21cd4760576daeda5da2bb7c22f044a3bf2bb6d76b2e321cd40d48f14937f11cc4df576b8e6a3992bb4cf3b1ce25d9e0d49718aecb3df476b8ee10c8a3b427becf7d1ed6191c7ba4f7d8c9619247be57639cea192c738576182ee11cc2f0575f90ea0522baececd03363aaabadced103363aba72ace6f0ada3952bacce751d66066cb8c57579ee25d5639a8f22ae331a24b8c410b80ea042aba9c6891b9337143548dc8a8ab0524a2a85b2a9f7159ca7d5719ae325d4635886b917395d3e6a186a91a7d5d363488d3eae9750ec06c574991065d1e4378146ae8b1a34b8257438d122e543558b929beb1ac435c8df4ae834cbc45c573f96961aac5a4573d8d223b32b9dc15b02915ce6027804b1d215cde0b79732ae6b1a246dd86ab1b715cce3ac87650b36135c2cc57318d121a3410b572f9dba5cb67b8864b1ef55cae36d85eeae533b3429e8ed6ae4f060cb92c6270a3617aab91c68b0a9a10e2a3fc07500fe0424087947eae43239c42049bf8d121a2c2c184569377213405d49b7937626fc04449b5936a26dc044571f89665c7623a8436ae370d0474057198d122e7e5cf86a917492de63448b7891d301ac474842c96f32dec3548b78ae2f1a245a586a916915c5623a8109096e143ab89c999260a0deab88cedd15df38cc0d38e7895d71a2457586a915dd58de0849636ae1f52ec16e570b82ee022411e970aae1b0cd4165570b84760a8ab84c47109f15c1e37386ef00a2015c27c5705847607dab81c161044a5932b80cec31d7a0c5c72d410b80fe042c082947eadff1c743c993ac908b21142d954fb88d2191422094fb0a095bf642088cf26b95bee36f86e5059d5be622f840d0a7a11142da890112555bde24984f4adeb08dc10b56f383a207cab78c10726995bbe1599238addb3fe41a38fb6add70c0c12f8390a32b46547f581a1219d5b9630696e4add31c5415356e7831a5562b72c7690eaa10cc2ae56e38f4e1a7a912d021244a09b493756e188165b7e3e187c90ed554f6086953cadbb03fca6153c78ed24f1ab6dc6f704be09844c156d98f3a4eb2b6bc48d0bfd5b5611d81faada71ebca47558b8d121ebcac556d18ab613042ac558b8a46562a4bdc97b0f7d558e3cd851b25f55106ab19440ad9f538c40156cd91d20062b65c16d02a15b263b485f30bf64ba41cc56c7a71e17bab62c2ef0f462122b61c02f042558fe115963ead8318ec40b56bf8f560f7cb2056bd82de054ab5dc39707d60e629e3c60709324f1ab5cc52b0b2907be0f79320ad6f11543d78594a3131e6c8c4544590865112b5ac61925d95ace04f8394ad63183c97653638d124d8ab57d41d13424eb2b56c63127cd5aae42780baad534eb436a83788a7322ec48c8973063e14e43df56a78f5e1a7ab52c95d1149573eae793acad47253c49a56a1921a2542b4fc2ef10915a762cc88c302860d32b4dc93713221fa2b4cc24706f15a5e15082a705d20332a84c7692cba54241cb56958a12501ab49c75d06595a4637f87e8ad1f1d741cb53138dfe4c4c9c9876f0eee340ab46c5230bbd25fe38e862912fe200a4b6c8ab12d95a2e2928558ad130e9c3f456878eb61f3ab41c77b07421f924b2c96510055a0637f877b27254c4eb4096830dfe1fa49c987770ef60e6c9898cd4ad0b13f432653138f0a0bf498956838dfe1fa49c9877716760e9c67656818dfe59f45e94ce799ce59fe1e78cdaa91f1f7ca47567d8ef24e4ab3dc50f2cf3040c27c560dac1a10d2b3bc02f00520534ae85675862e0792b39d36308ad59c60a8966f824a048c3b5566d813a03f49a680cd01c6) (ReplayFast.packedGroup 6 0x5fe618490e302424664089823124ba5fe4bfdc40723a15fe6032806103365fde09d97f590ca22140dc57f389361274bf8c0cd2005080610e886f11f6044c017856d0296111c34a82012fdf085c91c57ed8a6e14f421a9264afd710542378434afd303cc24e80bcafc71ef4bf157e7811e02f2bf2c7ad0c7e55aabf1c40724b95f8622e8440a8a7056ca298148afbf149430257dd893a49b42a69264afb70574118814706c65f664678876afa749a4b7ec4db20dd4ffe04680e728b14cb61639262911706e49ff83628ba322140df45cfacda41ba2e6d7d30cf247442e685cf0b761744321853724da19a4996861321c649a493280f708c6222c80196fd229e563c8cc819b022e4e0ab7ed1d1022a4e0c0cd91992c020454025803b23a201fcbec813f061206f4441888710de210cb7e835306de4972becc865110a06f2bebc09d2fad222e231849d034e222abebc0fd01995f5626d9267081a15cc22057d38cf247440b090e2afa3149430057cf947628dc04457cd813e2602b13c04f2c4d5f2e00e802301110ca600d802101110c9619483250ed558264269608acb7596c0a057c980fa02042ef85230bc15f1e0259402882f105c21b57c58982153421a57c38f521e9c22b57c1809e1034a6457bf864a07dabded33b2f771ca4350564782c2591abdcc0a101461be2bdbc5872f5d5ed623c81710b0e1762bd9c03b037e221444388651086001c09e56f384665bca745c08302a52e8601d8e8a96c72d8c5a483a117415ec6206869908855ebe0b8958eaf5b03f49a644e18082041404444d589aa138437c561b88f2586ab11c45b081a1104213889d11f90ece39883b289d70f1cb1144e589ca13ac37c564388b20204477964309360332bd5c56d0291595608b8317027508560198451042909f6111965484e709cc367827caf53196c0e157a782e2161c0a857a59142082abd1c229067a0d7a99ac08126695e7e10f81c503d15e7629185bf0f0a156abcdc9012802000c220538383764e0c09e4f99812a03624b7c96f1f32067c7d2579796422c341e88b06af2b1e2c0fb410f904a043abc9c6f10d1a3cac066807f020e5e1e0fb82a09e9f3d3c3258f4aaed702949dd54359d66192c7574f2b8de25daa781ce271e563c0c7468231007203bc0b39434af035e4c7748f290636399abbac0e91c995dce22c978f2efd5dae15397a105495da63b28751083e14f42ad8b78aecf396c0b28ed6ae9b23ec2214dc38d62370ab9fc31502c604eab80c1592dfb04540a3565586760d7aae6c6a91b5d553e3448d3d0d6234fa9bcc31b2b994dce0b481611ce93a2ea00886902791eee07e83b3813a038a087d373078a1bc4389810f07660a9c11c82a487671c4c37883c5021e4dbc10e808300fe1a2c3a887fd2a9e4efc3dd81b52c02126c30b861909765e042f083b304725da4bb393792ee603dc026976b02c22a2e42196548767020c03886f12bb24e64150410f8e261d441e287fd021e0ecc0368a8b2c021844a3a4a8b8e261d441e2970087671c4c3a883c5021e1bc43b3868d2cb20ecc08396fc87671c4c1e2810f2cb21a2c3a887fd2a9e4efc3dd81b50de257643f0808902ae5cfc04f96012776185c30c84bb024205e42eb856115165dfc1d94a8bac0212ec146978715163a2c7944a8bac0212ec0d48a8b08d639c2745ce6b1e723a2c79d823108ce012c07b962bac5620d2b9fc713078a043c3a897018de21d9c34696fdaf2a0a9aaecc04300820a9aaa7c7bb021e1c4c3a883c50ffa01cc03d8081010e11649b995d92e310ece3b3875104ca0a3404f832d2776044cb7e8a8b07663ba418d973e87670584bc9954f07655bf63b38751065a3ca4bc9973eabb3596413296fd1e5208c40b3977d051a027cb008eeb2776130425d97812f26048479c8f3b1d161a4407b804b2bb15bf6b2c81a92eea2a2e3b3875104ca0a34b00832d1cbe130425d97811cce39c4736822906261a440b380f715165762b2cc6f10ece1a343a8979ca6e71eec1e28e07aef25c62699d4010f7a23341b24b6f81de25e604780ba8f77043c3898751078a4dcc3fe866b2f3e1bc43b38b6f065e5e84153810708123b0c72d81632e023af434596fd1d9a381c344826512f25e5cba6979b08ce05ec3dd869109361864308973f03d634f46928d332cb2175c2f08891025e14ec207856102e221bc2f78e81029624cc19c955eaf431a34af6579f8e261d441e287fd26e619ac5b78767021e0cbc378868d054a0a840fb807f01061784b5a960103865e5e3b38751065e3b0c7638ea11cb6068c18a973e96df1a2c3898751078a1ff49b996fd021e1bc43b3868d010e5e5c5b7979daf2a0a825b7c479010e020434684092f36572c5b7579b9d8e3b0c37887670ea20a9c1968ebd2c020c4c7508e5b03465cfabcbd37308f211cc22c80870d161c4c3a883c50ffa5bf408786ef0de21d9c346849b09960cbc0fb82a108123b3476797011d7a1034b2cc26512f21a440f5965908515d4e07c80eb1c995bf623b93bea6e71c4c3a883c50ffa5bf408793732ea6102476153bfa77e10daba9c713078a1d443fe810f2dfa4dcc37887670d1a5d4c15382392f2b0cbc0fb57538ece0f1438987510ffa043cb7e9373051a0cb4bc984092f2a3b5a9b9c6f10ece1a343a882a5054213049b9832f010e07dab7ec7510eca)))) (q (q (ReplayFast.packedGroup 6 0x3c5c789804b106a50045d0886f10d204ec3c095bd0292051c28987a30aee0bbc49155bd81ee1924ade581da3a203dc871803b00d213a4937864913565112adec04b28894cb62c5926709b6035c2c592672ff64cb29b0c435093612dcafd9002a65b474483780e9009200c401490e32fba11cc034926d265a119c932854d30654cb601d94028b175fec871803b00d2162c9348479265a453c090817123325f2c07281032c4e41bc42c95dca65b00a487180d723a2162c93497dd08f25fec0898023003a00bc78a8f192b7a0394077932d01d20224801814720de05dc438925d10ca04ec1848317241e4d840f9828709a956f606b91d10b1649a401490e32b7a5f760d3900324da5e2e084978aaf8b1f1c3e0966eab7b013c03484612ff6438c01d80d7280647422c5c04f00d21184bfd90e30076035c8e880f7280221a4b13884f022600c42c5808500fa05dc92e95bd24ca5f145d097dd0a6e60fabe2c1a72f895f7606b91d101ee5fec8718113005e00c409d8309062e483c0f9826501865f1680197c524d956f6871803b009e118403497fb01ee20fc44e80292b79162e871803b009e118403497fb01ae474407b883f113a00a42c597cb08ee4994adec40d2fe610a4027806908c25fec871803b01ee5004434883511f6044c014802f1e2a3c64348920f03ee07d4184813b034e400c93681ff27165ec491c458b80d25fec871803b01ae474407b9627110e0204c18804f00d21184bfd90e301ae474407b81131e2a3c64ade914f30562e8429b85d90bc2162c3e3966eab7b013c03484612ff6438c01d80d723a203dca008869106a21bc08997dd233256f493785732e755f76b2389690a6e581aaded0e32ff6035c8e8846101ee013c01d8069106a21bc09397fb022600bc936949529d6084c0a381430cc348e4a448551868e607206bd7fb00d2008c00e81752fba49a42358551229e012c06b926f0cc260840ba95bc81af61049338551229e012cbee926908d605d4bfd90e3007601a478a8f190ae6035c23b9265081a110447d88352c9e1386076982481af15cc02580690046007427080892006039407f964f0002035c83758418aa2453c02597dd24d211ac0ba97fb00d2008c00e847330431384044900301ca03fcb27906f28760234a2c455182ea00c478a8f19024a048cc20926708e6162422b98210aa1610609091992fba49a423581752ff6438c01d80690226008c00e8031009e511c932847730561384044900301ca023cb138ba1109e14dc05e983f893610d2a23c04f02424664235803b00d260fc80181a1011e03cca2397e8b07f05d4082926d307b19b40e157dd88f25f72c00cf151e3211cc2c4983b30021772c1dc7c50b161772bfdd0e302c649740b097faae8f04ecba38862b07305b40b99488b01f12dc21b45ddb01e1772c1bc54d24d960d643588cf06c960ce2598434b063190c0de582f821212ecaf78980b05b14f4bf684c124c90aa607280f72c0212ec934429f853e1b94154582b804604848cc819b03424744801816d09c160a601d806900523c5478c812123320684801966d019a41bc24d80ed2f8160962e79002afff03dc0cd8161022614f43259382afbb05d408697caafa703a4be955e18052008c00e802f2bc15eae079926884030564017840d040215b443188fb08814cb60a18023003a00bc072808902ee05d492e948923a20cf410980e926595d8625d926cae9b21d44808440adf321bc0a556e182961736b22844484030804b31406980d208c492e4201861207da0ffc2872cbe0332034c22b241e00bc10e81f7043a00bc1129239042e08ac9078023003a00a40ff859d0a6e01a403281131e2a3c641848301064a562c871869d027e499c431886911ea080493581770b9a1544040847708f24994934840d084e126cbee97f084035b848a7806900ca08020ffd7ff061207fc93396e1229e087401780312ec208ac112920f2472085c109938b21c61a543d387af03ea5d3493597ab0e2a5be4c1257ab83fe499cbff8309005e5d84115920f043a089491c82132716438c10b86950f4e1ebc0fa974d24d6094415296e1229e019408980311e2a3c64bd5887124da2194b2f9663304b10ec932574d84a201a403280611e2a3c640bb85dd0bae11dc3219265081a6094152974d037a4744c13c3ef2cda5602ba6d74d11056096321826500ca018414d900330424744c11c1a7037e582444258218cda49b2b7cc0650ada1b14b7c57ff843a00bcbff581f83ee483ac0ec3f124c55d8610e82252472085c9c5869e83ff0874017822b241e07dc0ff83012a8907febfd976124d60194030981b037a220c43781feb037192c323926909ae49ba0ffd6e1229e044c0ff926f0ad65cea0ffd6e1229e0194030821d022600bc27484d720de49a43258147037a220ca1d80db055607fcc0cc2132471605e2fa861caec35b848a7806500c208740898023003a05dc23997610112177432181c10ac24744a1cd73b287206f2c0ac40d0881604e260900330230684bf3580f8b9a177ac06c1a120060414c05c4c101995fe6c039002ae935d240dc56e18246049410e823124ba05bcbfc836f080e5b82c04c023003a11d4a1856e19e2a3c641f896e0b00f126cc02c1050199600e2b08152b0031f2cb3757ff83ee08ac907532da65a41babfec1052699) (q (ReplayFast.packedGroup 6 0x438c01d8069022600a40178f151e3212b4c1581a10102400c93698052cda602c24d906f24ca0124a00883f10d2227443c813e895b0804154816d0586035c935846d2ff6438c03481130052008c00e8ba1027a013c0248005001621a4933906f10a223d407f808908de4994bf497f9084d0aa616182010242466406b926b08da5fec871806923a2066c15492690c9612b4932853d2f6512b632581212332066c08993830c9604848cc819b08da00ec03484ad08de499c270c04f288912b6936864b024246640cd846d00625fb4c16849b2006023c05e885311e21412154d0e3040204848cc91d103360b0c06b926b08da5fec01d8069022600c42569003011e173c23a84e1107e2e8442682a92fd9173e16180d724d611b4bfd90e300d2044c2e744ada1c60804090919923a2066c16180d724d611b4bfd8069022612b42e7d2650a7a2e84270c04f00925bf493344ad82125f8a161c20101ae49ac8718031058614f4932926d095a474407b80ef24d2400c23a982c895b0394014816d3012602c25642c38586499c072820101ae49ac23697fb21c6044c011801d09c20224c15816f02da49748e887bd01ee03a49a5926920de159c26f926e89c3138404282c324ce0804090919901ae49ac23697fb21c600a4017847524ca10342e790032c8623ecb0295bd0889581606b926b0586499c072856724de137c83780e923a256c633281c28b9f039cb01906f10c623ec26f84410ace49ba270cf151e32138493442c381ae49ac87180310586162e29b853d24ca49b423797eb305a12cc256d7ab20050b0e100812123325fec87181131e2a3c64161813d2c0660ac801966d08e2173a216c0ed24d10b0e072820101ae49ac23697fb00460074436890505864994237808902de05b492e91d10f7a606c2dc42c3840204848cc80d724d6438c16191d12ffe5f4a161c86d120a21a447a82010cc249bc07280d724d611b4bfd802902da5f2c238926901e61914801944b300e1ae4216420181ae49ac23697fb21c601a4089914f0096080416192650a7a2e84ad8856b0ada49bc3309266858708048a780d724d611b4bfd90e3022612b416191d12b6211b42c584ad00965d84b02458b809600ec034847524d203dc2c55761a4da11b401d806900625fb4c16849b0966400c93480ef0c96593cb13940111f6213c49580bd0b6e00443588444ac0b49b429b846d009600ec034803124ce11bcbf5982d0966400c93480ef0b17192ca2244ad809600ec0348113006215ac2b6926f24ce11bc33084d710862e84934890f0b465fb424d8504858700a41619003020a12b2161c58b24ce11bc100914f0096035c935846d2ff6438c01d8069022600c4b02925d02e65f2c07280ff107e2e84837884d05855816933846f08da044c01887bd269614dc21c544f896649b29a5c13d289e16d22c5c201229e012c06b926b08da5fec8718069022600a4018858b26965874438886f10ca04f4936980b2006593c934847509665fb29a5d0e32ff6035c935914f009608042c5846d007601a401795bd2c0a400c9a5906f2fc649a40769760afc700a423d534ba29e4d2c87197fb01ae49ac8a7804b0402162c014802f1e2a3c649c58213058e498c19e925d304e4d32b02c02f2b7a453c06b926b2ff6438cb0282132fc603cc073926920de6024163817324c60cf492e57e3809611b401d80692ec320d447d8446ac0b453c9a5d23929120d1c9a555bd8d2a1a64bf7458b88da00ec034811300620204072810501fe589c5d0900320de213c161d7ed011a0aa624d80bc8403453c02580d724d611b4bfd90e3007601a4017858b24ce15b415491d10402499416180e5020a03fcb138835200641bc42c88fb2bea111c15586993031080606b926b0ada11b4bfd90e30a7a1034100920f0d2210ac44e89272fc616d2161c031058649a423a932dac0a49b223dc4b701990b0e06b926b2ff6438c014847b0586248e80184adb01649b2161c0d724d605cc92e87bd010a012c23697fb21c600ec0348113005e00c478a8f1901e6593ca00926d10de24ac0a585b530720cf4bf6938b0426498c25684bf05861be223dc04b08da00ec034802924da602c80180f3280224ac0e186432fc616da154d26b08da00a40d397dd0552400c936847b0102602a2c5d14f0052162c040847108de49a493297f30f8a035c93590e30a7a012c23697fb007601a40179401107e21a444e966310f310b41848691303d1f1678a8f1909c303cc27042a9807601a401480310336069cbee9199200649b493482a9305a192c422458ba29e162c02580d724d611b4bfd90e3007601a40148023003a21d443c9401120a0394044866124de15ac3e2926909b641bc07390032ec203323e2c46d01ee19148e885b702e61ef492e466189ae13a42e7d26901da41ba2c5d14f0096035c935846d2ff6438c01d8069022600bc0a481470ad649bc26b84e924d241bc07688352876036c15582130cc1035ebfd90e3007601a4089802f00623c5478c80d723a2162c9338473265a49a407b846b124660ac0d3914f2006012c41a943b10de05240a3856108ae1ca43e282130556036c2e747c5a9121a840bb87c50bb9248e996926908d6035c8e880f70b16499c2d097fb21c600ec0348923229e04848cc981d20de0124aa495dc924703dc01d80690226) (ReplayFast.packedGroup 6 0x1ca4186926b0246019c161914f21c6044c78a8f190f665f0c9a5966f0d4203ec3c28787046e483c691831724b90c3606092670586453c87180d70106021c0188f151e3260042c4925d0bba115cbe187292cde1a849788787046649949078691062e34b2091c2c3229e048c06b8083010e00c478a8f1908d649a4236846724d649942c4960d0bba5f0c2a440c188c2019c161914f21c604848cc80d700fe00a4060923904660c340cd81a123a249b4801980d305e499493498290a7a511c935430d8586453c871806701ae030491c8233241e08dc92e812123325954871806900ce21a443588cf112e218c47d80d7018248e411b925d0466483c18b84470882005c0f481cd8d560d92060c04f00ce0b0c8a790e30076035c041807f00d2044c014830d20de038c155857124ba030426f926903961a6422388fd120623ec43288a1124a20d409d820d06ae054c28185870b6e49aa0e5c2c3229e438c09091991e2a3c640d0966d20050306937857124ba0c3483780d700fe00a402780e30e620aac0fe80670586453c871803b0242020c0348113005e08fc34c88a3088e003c0e688fd120623ec42688651142239c41a820d0686054c97c81cb01f604ec184831906ae1b1c06081ff84ca07e207dc2c3229e438c0909199034207fc80140c1a3a2019c161914f21c6035c043811300623c5c789813d0a6e10e4932853b0a7a10944b8926b0182511c07d4571861a41bc01480d700fe038c15580690476483c0e288a283970b0c8a7830d20de00a406b807f01c604848cc857121c6066c155806700d2044c78b8f13132a1a644518c09088e316400781cb039a0cec1a188fd0bce219443e813b027a06243c093388ae30b0c8a78e8b01ad0c36027806721c600ec034830d002e110447d883501d203b48e895bd24d10c3618684ad8d32111a186c2c3229e04848cc8095009e019c871803b01ae01fc0348113005223f447d882f106a103407680e724ca49a423d900280cf0b0c8a790e30242466406b808300fe021c03480291e2a3c64033805f02ca058c935925d046e6004c1d823b2472499cb37920f0d3207143e585dd0ac20c34837809528b2217c223430d81c60aac45142c3a7060b0c06b80870ac2020c256926b0bba1f04161856101ae021c256926b00620c34b028233241e15c43489265306e10e22b8c2c30ac212b49359613061a035c01880872c0a08cc2ba80630ae2466490784570d2a497404185dd0f6601fc03480290d8e2554432889321c60c5cb2a81eb034209949a690028aeb035c01880870586158418696050466483c01e84570d2a020c256926b0bba1ecc02580691e2a3c642ba91990aa24bc4932869108ce5c8436345758062035c04382c30ac212b493580830aea11ac233926924ca60dcb06457581ae00c404382c30ac20c34b028233241e00f422b820f009601fc034802910862164aee80e320dd0c36b09925d0586158406b8087010612b493585dd0f6601a408992670ae649bc1868233241e438c32f83170bb214dcc1a813e8ae3035c04380830bba3c5478c87c70aa10c3616192670aea15c4b09925d0ac2035c0438083095a49ac2ee81431e2e3c4c78a8f1924725224352869916aa1544871876d0f0e1e0c68b8d6b1ae20c3442487ea96ab48e434c9613028652245aa4d698eaa04aa5aad199058615cc93785750ae2584c92e856101ae021c04184ad24d6050c0148023003a00bc78b8f1321c6197c2ec859d02560bb41808d6916aa345c0cd83190c9e20ec42556138586158406b8087010612b493587cd0bb95816bdd84568aa304a4b0944ad8586012c06b8069022615b42b5926724de198426b926908d2438c01d940110ea051c25682370aa248e2a27c08d289d12b692e82c30ad649bc2b692670062035c043856109ae49a4234806900961984256919921c600eca00887510d2049c09484570286044c78a8f19028e5224119869d241e0cac3b583170f7a2fd4b3192f124c912b6161856b24de15b493380d709ae49a423484e920de1984025814300d2044caee885910e6210c0a3803d241e08ec119948885870b0c25691d12b7b19eca9c80d6a89f039c05e42c3a4d20b0c9c1c15921c50b0e16190e2a6c30a1c37c47c5802e079a161c03b009601a49b087c5058507fe06b807f00523c5478c934d03fe49b2256c04b00d2056c871803b095a49a407b846b2c554d8643a8968895b438c089973b02b600a4bee811310e2219409e853710ea240401d804b01ae021c0348031095a41bc07493612802119c93244ad89b6499c9c1926508b612b29c1c0d7010e00c4a27843490f3587c06644ad89be5f5493742c388d65002154c473011108060ad97c681af01a4089802900460074871803b2ff6035c935846d040204848cc82c3055205b42569269021a6024044926508e214f4933804f2f822e8424d81a12fe112b610082a902da035c93590e3095a14f49328879009e0124933906f08de03fcbe548798052438c100812123320aa406b926b095a14f4932926d301a0b0c23697fb007601a4018883f109a21e404081052fda400c24d97e690f3438c01482010242466415480d724d612b429e926524da6034bfd846d00d20b0c01d883f109a14dc018980b2006023c429c0bd0b9f126c21d44ad85520b0c10081212332035c935846d2ff6))) (q (ReplayFast.packedGroup 6 0x25b64b68736a84b5094c0e584991aa17bc36b8972b08f060c62f57c784a25f4cbe39389054161160d085428f3f1e7c4b958358286167a15ac8af306a0ad2c21c8991065610639387ab0d4160fe2d28540b0771f5c499893912e6507436c83808a731dcc29c582589126092c1cc4d108de10b2c1bc04300820a7ac1ac1fd0d4160ce0168031031d36ae38086fd1b5560c62848489099906662a88198917f22fc44081b2b05f02e43878278b05b0cac8cdc23903e94396872919b03424012c15d103203e069c8f75829835a47bac13c25505fa0eec1cb58258a1213d2b6dc25b07294f1eb6d93c7072d608663a8c0d040a2f82c0fd0ed2342068480644af895e130c37c559987c65662c00c77d084a6004c0ec5153031606e09c9102a937253c485949ab03312042f75813af720332c06c1a903563e8ac04d697013e0a9ac03c84912956006b518692afff041c06957fb8dbe1bac26357f988ee10e2330c661072d5fce3d386a0afdf5fbc8e853c3805a4f0abf8d185034a3f62bf7d003033a4662bf6c7950b4a1efabf4d1d921da066c8d0491392261b1a229c05708a600d2bf1c10902495f763548e04afab1cc416557d3854a5f5c16457cb8a2a17babe3c2a52fae56029ced39d0dee180a9cbd37b272e167abe0c3032ec20e62bdfd6db278e0e62a67d1890a3618b4a678998af6b027c06857b385fa4c840fa823b065d231612582f7040a0d2c15a88af11895a4e3a69692af631cac35057ad8f261e746a957ab891a180a9e5c76906024f2c30357a38a62125c2ff579b84aa0a82bc9d7612cb95da61219484ad5b14acb5655ed8e2a5ba4af682a4aec300ac0178190ad4b0b5c12196a504f15ace06880a12d655c8e1d5824305ae4c24a4288ab9156264aa71d4e32759561eb4194152b0d5a66178839d2d31370e35c8dc2ae431684bb4542b8d6a50aaaf5c6892bd555ce3ef9572a8231f7ca08495f8fa6257aa74c6ff29d1522637f9488adfb116cbe056598dc25962b6cc04f2f35572638895c8aa3b18aca8e549380ae524aadec79d2b79547e3bc951ea8a70474a2956b582b65e8a091c79302455abe3709792acef01dcb3b564d82b6593239fc6d10e7d505e3139416a71b14549c654c58efa5312a8bc2f72a2d59d638e96d8a4cb11b49324f1782c63c5a451c053114559560b19654acc703b4aee564988ce5ec20e5c49703954de610f9378ac870584b2455fb81ce57eab20c2292ce9104e3428412908f1a1c42341cf8d0e073a3e5c3bd0f9503ee24780faac7308ecbdf562b8cba5ed2085c6e1021551fe370947e9e571b847954b6f833a2dbaafac0e72be9572e11c95ca92d305644b449578fae255a1d9c0fd0765584e04e97acabef11bcafb561188ee5c8ab06c7ab2c81582e38896b4a71307449c4537780864ddaadec3cf2d5e4e6aa8bc247079e0de24afc68312be4f5aa74d4e92db134b61808d2ca913538cb6c5447834e43c2a18c1830bd95096a10837ea76f17b4994880aa7071b2436795f2a69708f4a1253398e561a8a996c46901f220d2988c10901a54be639894c28d4b1ebc35252f180220362934c6e309e9499e39884f2a4cb05ac3de85b8a47300fc47988430016109a8a7c10702493c6608094c29e2f0c5c0a04f13821212ecb004e8b8dbe1bb41504dbd8f52167a6b8c0ad01561be26b5c10d0a1d11ee084847a9a5b0bfc01a4d17806607d25aac1d12c1525564c1818b0069248e3858481093d228e0b6943090fb1f7ca8b486da76e1cda42fd4cd05de552a3f5d43b10de5164006814685a30204b1c42c985a21bb416442b98e3e0ae238dc6830e3625723e5d37d0f16198637287fc8bbb266498295408b171cbc1f0825b08120b3a2bac2fd076a551206bc0d7098d15c629985fe89931ecc415442dabee13221a1d3bb25e210543b5830300690c364c7894f0d250b0e3458438847f25849888652839700b40188531031e181209ec105024b027c9a641238ede5b3a07dc0c704ae02ba06bc715269a1342060c1592c2101a6a00892b0b6d019e06b80670ac20b0c745914e80cf0304933812300ce0b0c8a790e3007604848cc80d7010e01a40898031061a49ac07d9265024a04f411d823324ba48e43de804d2696162cbf6883f093649b44269812827b03ec9328125061a49ac06092670246019c161914f21c600ec090919901ae021c0348031241e04f42c597ed093649b426090033022213c43388432caa013492e8237247104f607d9265024a0c3493580c124ce048c03390e30076035c0438069022600c409e934b10d221b43de890524ba16cc11b9239009a5004330926f0c8a4cb493441258586453c87181212332035c03f80290342248a07dc30d24d6438c20f853d01f6072c90781250d225e7461e41cb8586453c186926b21c614f406092670246019c01d81212332035c0348113047608cc92e92390f7a01340e54125861a49ac87180d7241e1a44092823724ba0cac3de83171a7d072e9a585b50336072c49591d120de5004ade842c824b035c11f920f0d220b0c8a790e30242466420391d103362c6207dc30d24d60b0c8a790e30a7a107c0609267024a035c043803101f60d0cb02874d0ab636f43de925d0476483c3488db886870c3493590e301ae08dc119925d241e0cac18cc7bd062e34ba07dc03101ae021c060926708ae) (q (ReplayFast.packedGroup 6 0x826450889904121aac0f34b31873614e41e283c316621dd46438c8b0a4a5152598c3c3078a0e6c1e78ca919164e44b898999260a550435c8b31030632eab89c3cf2dfd4e461e798d099170f3c17b994519162c8c0c197132dfd321eca28c8699530e6c3cb83cf05ee1d2c28898a3123232a4307878928aa0d5c9c887bea8ab183c1e183c50f2e51541238bb2a8ab124cc734ca987361e5c1e782f70e9614441e183c50a7232a46438493048e1fe4c734ca9878a14e41e798d10d7232a269ac39b0f2e0f3c17b874b3146246446188bb0a720d5c18f87bf069a04540ac846d0aca515265ec183303114e63d987ff0a7232f441545398f2e1dcc1cd83cf05ee1d2c28985150a720f141e196ff13324c14aa0951702f632249858c8a997b0e6c3b998b9079e1e5c17b9849104e34d41e098b1197a651612399449a6b209cc24839b0ee60f3c3cb82f731621dccc5c85391a6962e63cb983ab0931dcc1cd83cf0f2e0bdc413874b0a72144cc1d98491a621c741e095bd048e32dac24c39b079e5bfc4cc930531725502c1dc2f7079e4e0c3f2983b3091651638e95bcb28701fc03e836eb283067c1c0593f84fe0a3c37c593d932a2f72ab7c6352add64ee3589939932a3072c9bc6b118e964d635c8c70b0d71ae463746318c6261aac99c6b9183564c61d4992f84860b5cc17592d8c4617fac95c17b2a8161269c194e2b077261c36a932f27355caec1d98492e5564a62fe9410b21f1dccc8759278e6255faab8c6892ae15a9e39596a6b24b060c62a592386ae5fb2264c7ff099164864cc88372a1d647e09c839f063d2346468837892af05ec4ab54898e3a5222c8ec8bb063960fe3b9983ea8331cbca0c591baada4e52c8cc63d2c19645e36b93eb2f95379635c8de4b22b01f41755913aa72102ac16c40530596446340954b2a1d643e1ab82ef075a5692c86c44f0839642e182818b072564260b981c2b20f011402084ceab4f569c4c659058bc2166ac81c3d3314d6346c6896feaae314acab85901891a1844c5687530bfd14e61ab83cf05ee1e4c3eb98a30e7e14e2c7fc3a32a2d63f635c8c60af8f0b84be358e7879e0bdc2ff86050c4a05ecc738806b1f7091cade58f9805e063ac7bc52b0c721154985556d931a261c4b993eb2ad963d63cb85a52fda0cf42bc58f3b0da24eac77d66f02a94e06295860731de4e02c78c8db070163be2468622b1db1c74a744f4d8ee63d32c75d34905955cae0c1972b070163a6a0f98ab13361b444b94135817260bc0d981b101ea04d40de4f4d8a2616947a68972b1cf4c1c1c044558f5e1154b5b98e5ac52167ac71c79312c1258e4b198e1a6524622c6fc78b077a523ac6ec71d231162ae3ea8803133662ac4cc5805813e6012c6dc2f10641636679e84011da9635e13690e2b15b1c44c56574185e2091c0f1837f2e820c82c6ac2f10f2657ce1e88725049657cac69cd71031d50b63b985130b4a2124a16491192221412499c973126617a2c68c999260a5a62c61c3a53186567299bc3f71da91ee628a81390ee60bc40c1839f0f7217bc36d86d7266e0dfa2d6c6ed05490d763b985ad06ba1efac67c7210d35606e3168c4892730f44c53484b875a606a3dcc2f10ee624cc49c893711f222eca0e8541063e0dfc3dc86d9109563361d387e6a9df1e542d28513124253bc2bb58cb8ee6144c2d287951e7a25cac64c3a52b39631e178954b2d05631619a82cc97270344bda80a30c092dae5b584251725630ea0a87e2b18323e44c694a0b17f188c98758bd80860ccac5dc63d2ad55b063d696c0b17305ec985495f8e42257ac5bc72529c562d61cc98b38eba205a9e2c7af2ae50bee9e292f285f30bec17c882d11220792c58c5150e9562be102869ab15b18443fe58ab92e64f34ab6474b8fa61d2ac54c62d29e1629e39293acb133502cc4c8604b14b2e64a878b92b1472354c51474b8e7e1d2c4b9941d3147266cb54473f8db21cfac2ec08d01ce02fa296c5990b2e1d843b2852f0a5a015cc2e58a18fb61cbc9fa589f831a062c9dd585b9ae2616ac4ec5ff0eb6205ac4dc3870df16266298853330bb617437c58978912132a21ec47508795d1e08a81592e8d06666b881989f8706b47e15895877e5462b4fc7972d3d624e393869eaaff1c4c087957ea98b1454a62589180da00d2c1fc513307d623e24684ccb11b066c8cf588b9216127ac44c7e7118323044c95887af720342c22c98727d6607428a898d11f2263c48598452b2d6216377876aa0b30bdc3bc9058b10711b403458818a1219f29e5c2ff279561fe0c185eeb0fb1de43e885130f3d61ee2498602a0b3144c82c58798f525792c3bc56912e55ec610897b0b0eb0d443e758738d2210a2b43c7532d0d61c60d08fe4b0df1d543ae87cea0b31e8c82c586d83361502c35c52b261e19acb5b586980aa015c35358678dee0a8a29cc7970a71619624084a28a730bbc29c586398e608144ac586189fe03bc39b86d30945617e01d803f0a851e7e341879ea8cb00c40199464b0bb097412c8034b0b715440c754a3a9461a4ac2cc4250d021204380890b0dba1cce399849ead435a84acb58578a561daac2ac6312d71614e9f5981c86fb17bc36d837cafdb1dccbf655658a265592c28c6db06fd4ef639893bcb09f060cc0e449d893a4462c26d2df093a40dac25c73109dd) (ReplayFast.packedGroup 6 0x18d46434dff8fba55c26d6c77d2af136ae3cc98ce9a6b1f64abf4cc58dfe36aa59ec1d52c712b66026966489ef0d4427b497d80925e1244cc7752a29217e3bd885e8687015c1a146cb85c20d3233fc71325d90d661ce8ccc825f33143f0812f0a2219fc29b882306b20d6c311863d091a331409785130a2219fc59e877305ee181c0bd86cb319a0e9c4c3932f06f60f2cb0686b90d623762365c6b917090d6e31e952a86b32cf409785130a2a1ae46e9417f83ae086a097c67f167a1dcc29b87970f660bdc3eb8cc50fc26444097897d31fa175c2d594c11a6a1b6434186cb0d0a1a1c7bc93930c4626344c3849b11f2248448c932f0a7e1efc2338359085223dc44c81e91dea05fc1d398cb31b105fe5a2817f169504be3b987970fae0bdc66299110fc219fc59e85370f660c244be98fd0bae16ac69a86d90d061b2c34286871ef24e4c311898d130e264424d88f912422464997883b30be150429f87bf08ce0d6c1ac842911ee23bc44e889903d23bd409795f902fe20fc5ce81b70a061952097cb8515b204ba69ac7730fae5caa662c67f103a61aa4bec8230cfd251607a986082ff1c9c3d598930d4210fc5aa85770c4a549a097c3a7025e0dfc0bf882c923f189c0c1957a8cff19fc28998a291ab184438896208cff1dcc3cb82f70fae19fc4b99713128919fe76d853731fa16ac3d98b3d0bae3de448f861b10561fe479e87f51c1219fc34186d90d02628c104879705ee1f5c6d68ba31bfe13f41d18f69198a124c39494550df2341caf783cd1c5e23547a681ab266d247e3d98edb31fa16ac59e85370bae20ac7bc86110dae1a04c518209123e37b49e6895a928b0824c248edb31fa16ac3b987970fae0bdc4b8897d0f7e0d5c4b98945314650b43d98b3d0a6e175c1048d350d7236b4a8e8ba309fa0f0c32a864d036a066c0d381a90c4a578c8d5901d1e264af269ac2f70ee61f5c3cb897131463b6cc7e891f8b561dcc3cb897d0f7e0d5c48f820905ee54743c583c3315a1ae45d18ded0c4e63d469a4edb967a082476d851318a53b6e3b982090f2e0bdc3eb9881272a26344c388f9123225cc997985f31461694bf6853f06b60d642338edb0db2190c337866b0ce63da4c688ed49db71b64c2f86431ef219d433c8f6f1db6634607b98cb13be5112c65c3a731e5628e59e820918a5612635c8e00abf3013c025857a967b6124afc98a30c761eb43b99527167a0e9cc668987265e518cc58c6b917b54e063588bdc967b57e4c7b98493162628cafc863b0f5a549c3f085370dfe59f44c3932f0d624e044ab8b3cb0932654c689936aa4b0204a92562187865882afcd5f931461dccc2498d1322e632c62e591787c25f92c74c9430c99639ea0a9462b1a32074c5158cb874e63344c3932f28c62f5ac24d5f91629235646a894507020de40cf8654abf3628c3b9879705ee632cc24881d2bf1632e3cb87730a2a62c4c7e85ab3146158429b87b305ee1f5c40e861d31965304b9586831ef22c6ca6a85e102ae05c473b93bd1d31632ec5198b9903a2c7ac58c8233145335e1e68cd6b1470824c9a58818412209c63e5849830614543eb98cd131a261cc8b8972b08759bc0a7572b92e65c4e4c69394abf31ac44ca8c74a9831e5c1ab83a129821efaa31c2f728c5550631a9880998b1ae4662551d8d7235029dec1152bf14b969728de98dc64bb26f2c867018136fe27e87010e6d2e3e4ca8c4a96db1f74344872b26b12cc6321882a93ab1f749de49d182ee102a469c3cf31d908261e7874b041261aa3a5c76f31d916c60bd9404841308241e78b312c161c74b7f899d133e242c496883b0e96234c5c786290d722db44ea89d10e02120427e87370946193432886c50d8603c42d89402971f209c58b88d38e960f3c3cb82f711a61ae45c74da3920a226a5c7c82718c11d2e35c8b8f079e5bfc4cf883b04122cc4b05874b1b4613f43588de91bca19342d48dbe9bcb18ac6dfc9951ba52e3e413874b1bc92cc64138b8f16622c441e7879705ee234c35c8dc096632e3c3a58dbe91a7060c31488d316612e3e413874b0f2e1dccc7e95410d722e3cc7e87730f2e0f3cb7f899b0d620bdc35c954104121f5cc7e88f90f6637a44ca85d71ba65474c1f81a93195550617b87d72a8134d60c18d34aa8318a428a98e89b7f1ae46df474b84121e5c3a585250c1e4bb4371871331ce091c9c8474b8e961ae461e474b904e63f410485ab079e0bdc35c96ff133e20ec3b98797133624643df835717e21e2cc568999260a2674485874b16320bdc616870109fa550432a86db32811d2e3a5837b0a2605ec9858c4aaa8313f432a81ab094551563ec9926a83f1ae45a453b787462d229c8c6b9178134d63eb87730a2a5caa654c4770ab9322ec2181e696630e0436a86db276d21de24a84f488ab107c2ae434d84a20a82104c45504120e6c6548b31272108261cd83cf05ee1e5c64598a31232230c45d95f306ae1dd418f831d069a0d2c3df82250b52082443b89688a731cc4ac04209838a082222ac39b191632a43218b312a2e50744d0941f290614e45988c8b073632a412395bd0e42545ca0e89a1283e18ac3128493188614943038c5108aa31d2645c39b1952322c5988d3527232f1c1e08bf69a6b0e6cca24cbb8da617c2654c7970ede60ea645c7751a69321e29185bb2d6d))))) (q (q (q (ReplayFast.packedGroup 6 0x131a6f7c795298d379e202832a9bc315ec21f94d29ba708246014dcda5de4f726d9cbd327ba2ffa6d7c20917fd363e13d80f104e935fe0db81ae9aa7354c32880f501de09e26a9c0f901e609e26a7d3eb29e533e62d598fc99df1204a674ba587a62c2a5abc20916ad2d761048c0c96630ebc1d28b5c92af64e460a491fb27a2f523c6cc212aae2f8204cc0990d72374a3c5c1830c52251a3c3c79b17111d3e2d195b48c6349b484082af249113fe0c9960104aa0a921bac6070cb618121adcce1079e33ba1a7c79d18150be628a84250a85071e21296a11b5904661a7843f3069026604c87870f1a046438e81c72f5a1e343c38dd30f163734c9093ac838f02643c687870232354c1e983cf1afe33e208cc119038e02643c382f91a020d6c1e98d6686b7071c3c3811906b6247c6b342f9838e1e1c08c835b01321db417c98ed1acd0be617c95571b1d0be61e78d668233255c312875302324f9c3c38c650132374c4ab87870c56313cc7b81c88233046404c87ff0f0e1e2c59841c98d5231ca08cc9570c4a1e2c3c687530232124cc96413589fe129c07887368233026408c871d0ac2374c1ad87050f0e1db4318950f131e26344c3890b11f24bbc09a93ad27b21d046d78b0315fe2e94212853f0a861af435d816500d213fc05a84a6826b374c1ad81190c62124c04c8787079604d439881c90d5230741e78d6e83931e2c3a8874f04b65434a6d41359ba6543c4c392ef0f0e1aa468493dd1add04663c38d4f189e0d6ca65898725de02643c3811927ba302a08cc75312ae18943c38dd30d0202643e9835b0e0a1c7421294cb131e261c4a786bd1b5a144c4c688f90f361db4c8885430232124c303817b25de4eb44c88881061228a458e8de711521f4c1d383750dba120c23f81c9007a20b417c88830269353e3c38c3092af02643ff87870f1620ac3c581c70f0e255c6f880990e3a374cc9081c701321e1c401879d1acd255e04c871d1ba61e1c3c5878d0eda1d4c3a68d4f1336266447c88370c6624249f3950f1b662eac21286a912ae380c6f087290a261a7c2a195f70ce619bc8ff96f7034e5f5c8154d4f90061e743cd87871a9e18c46ae4d4fa81a1e1c6b741c781321e1c0e3878b27c1255e35489951c05157e3cd98a8838f02643c3878b0f1a1db42af835b038e35fc6a9987319f1071e6e9835b0eda0c243c380990c86255c38e950f130e4bbc8c481c71aba353cab786a91add255e3b6878b0f0e02642af895707a6379e60f8da5aaae2f7a4abc35b123f624c04c455f98f2234c60545038e3a202204ccdd306b61c1404c99450f0e1e343a9874d188212242af8bdf10463194b3e8503130e316c99798bb0c7a0f7c3038c1f12ae302a281c78d0f0e310428a8dd30e0a1f44340876d2cfa263428183df183e302c17b86a912e631cc3d18995189d140e6e987050f1a1e1c620967d132220ec4c393eb131a23e428a83090eda1d34ab597e50c4a313cabd85a3282e4c74c3685030a81157e3c3878d18820d6c04c994506121db43a8874f0e9a58c4aab83e12a4e208c5e28c1f31765f943128c653192316c627855f131a261c28a85a3282e250c47c93eb0c9a1504abd891f0a07140cca04da3978a548c60f4d7faaae35fa04cc09906b71e2c3c38c78813302643c6878718810266ca287870132368c1ad88231bcd0d6eca2882306b5368e04c8dd30e0a65143c3967d131a23e46d18da49bab0f0414f435b8f161e343a9835a9b4b369421286a91bde26546ea85a32a3d368e3c5878d0ea6190c1adc62306b5026628a8dd30e0a1f443c3876d1452289461884251ede368ca87898f131a253c485985911f236b449195970132150c29f86bd0d7613fc134976d0175368e0bd8183308a307cacf98271789071e4c688f9131e242c4a785150e0a1f4421298591b5a565c2a1853f038e1af435d826902ca07946d185b6b28b1e1c63d5941822e5fde0b097f6b24f114434f4dd39ba61e1c636583b8f3a60eac49c76d31d961ce1e998ec9ba71e3461e989317b661cc4c392ef1ba64f74603591d82f663d62498606b0e761ccc79c76d2729624eaab9892ad7f12343034dd3b12661cc6e9898729df1bfcb3e4dd39ba6189463896bf319d374e9f59873319e31c4393876d0eaa1d341da83df072605ec9ca957b131a53bcc5d97e51ba53dbec0e938f29952016392824b07a20e9c4028f6eb1b3013c0268daab1a31bfc9ec58cf8d6231aac66c3df29fe1bb440b58cb876a0e4ac51d42d0c0d624e60d812f180d620660d8209180d61ce3c58c6eb0d72f8416b8bc69b93370c6e45861b1c6612627e932aad474bccb518dacb0531cb427757c189de5e162398456ae571ea43e7549d8e161d0439c949d28255c4e31596778f36258297dc79b25f5527e316949eaccb0f14b5856398c5253c24b8c2ef0f0225c2b1ac169045e500ab10c5230b7e166215dc23503ae0aec10955f98f4a205aaf7c873113e58d2abfc291229d55e60a9814f0f5259baab8c477008a0144080934aaac70efc33f446389021c3c05c84a308c6565aa8ec0d12f6a09841cb5515a6120eac0f1991d1319502612d9408a9831b6c251542d814603429acc8b705b94cde08a8ba09ef3120436e4f6f8ef263327a6c46730e53cf63ee93589deb069cc144edb84be5f02717c6292ac538260379676990f) (q (ReplayFast.packedGroup 6 0x3c14256886500a208f477784031d9a0584ce68041013a4eec08980cb1e720c6c0d4813ab39b66ac782814b112612b411e8eef1c526734cebc3f91e7108f6028823d0296213434680432e8a07d4ae58327061209947148f39035a58244bc81591d565dac74759cd84e24de2256cf550d1a03e407680f31e36392471480cb2b96673479c8eef04ca4de20a5d9ab10e200ec782804d33ae3a3c0ac822533b620fc0a599dd1ea9052e78299d71d1e0564112803b009a21c4ced883f095a052c71480f101de6762256c8fd08f211c47ac8f530ada12b2ceec0f901ee676678d961d88063b320a5cf0533ae3a3c0ac82250076013443899db107e1d643b3875f0d121d440a58f592e66524c7a999d92c39052e78299d71d1e0564112803b009a21c4ced883f0eca1d440bb814b0ac267547ae865d0bb258dc2ae414b822a05640a599d9868e3d1c1f699d91e35676e74786890d1611642308f5308ae15844b459d981ea0fbc76659d79e0a101478d8221009a00ecbd099d9107e03d4ceb59d982c2675e2038eccb3ab1584344868b0ad615cc7ac97851ea5674e0268225107d081e73699bd1e0a1d9c344875106a2081c11182051dde0cc418b8b4ab3a3102476659ad81b657bc42c420786a2088c103833b07ea3d1abd0c459335a1184430d9971ea5088e3b3875105160cbcbd042079cda058c1118eef038a0c5c1038861118e0d7ace7c2972c25673604e96f08197027406559cb8516667479c8265035602eace4c0e901ea390ace3c19b2805671634499b9b37231dace1c05100aa0b4ace0d34906613d3e7a78ec8b37b1a243468235042d5c6eb8d8ec29dfb66f477e59bf87d60b3ac23d847164166f61a08e86b377066cad359b98d5231c2690d44d1a8a34841d38b50a89b51341d6839f1b2d51365d783a116d10d66a268d9706b23512b8dd71b1d7d3ca67948ec30352399acdbc6f10ece0fd41ff8390b343668459c554b8a361e8caa559b5b3623d7acd7d9af1d9d66ce236846b1ed55c7e345971eb3631a6478459af8d323afa186c7050eee0c34a8759ad88ce11b47ac579f9dde5e7c78259ab8d121a34b7a59a98d121a2c31c8456b34f1a44cd2cef70a7a397acd1ce291c6214f47075989b3123c8266bccd71a4135366ba8d1907423532cd0d9a11b2e0ebc5b459a1874a0e8c5d7599f86524d32a34d4691caf069c0ce8e56b33b1a348cd544da89a0eac1d28d20b3373864760826d1d796246346868b00ea6242a34d4691cb5666620f855ab32f1a24345858908ad3b9677286911e095a0e9849683194166563098436ae7b5cf475e57ddaf1a3b1a700d7dd1c01664e16b8d0eb3230c5c77b598f878207d2cc6c0fd0111662e17883a106396626732853d1e35661e23b82c29bdb189c6f6428b8d1a0a2c8cd598585e21dfc12381e3290a51b418e59838dde1d94370868b0ea211d423b84cd0ab210eacc0c00d2c8565fe77886911ea55dae090976ab2fb0c5418b9222a91f0264c5e948e9b9f373c35c8dc6b2f71ac463b597997521ac45d6542788f2509a8e2d1c523b209b47f258fdb1fa3192934c6df24d126de1d583af136d25ee3c986290ee633e46a7897ab2ef33e43df59758a464f7aad3d5a70fc9544628d9510b2e71844b6bc52b2dad65062499940b1d31cb424484f8a82763a49e6883728261ceca5059718d523072cb7c7270f5661a2cb6c47308f213ba460c3ad2aaa2304190596b846e084acb4c05300ae167acb3c3b526414e5e3ae9396b2cb0b8415156958e2a5a5208cc799040a4f741e9899d1336254c46181191b55658e2df862283df4eec3ee80990ed614c40f78034a3e719148f959618bea1902154c0570551657e3cb87a3189d65760a79904b20f1bdc3729906b2b7122425b841509e56566ca1840ab2af302c1e98bdeb2ab316c3148c7ab1970bf4c6559538c2220aaca8c3b9315a1d541c8594f8e261ff2812d2a9204a06b4885594d8926181c3ad9526b29705bcac752afa55e440c29e92bcb293049c0c852f180d6210c476885925e2110a9a2c725268956ee38983bf04aa56ec3fe5059879e4162ca3c3af28dd4c0e1d39302b28b069c80c555981c6530caac59418e5a13e2c9ec98727d66062b32c7132cc925b6380871f05ae25b4c17593988e2115ac96c2d5059162163ee98850c0d53f628a94fcaa430e7c0c19520894f261c3f444a1894e1b342504dcd9b9a261ac90d4cb28ae36b2af8d41d13261fa29a2d34532421cf4af85921a75a1ce49a25517874a545ac64c3cf2ce95aa63ce96a8b1530e94386824711b226440c187e50e7a0dfac49c8a9131e1fa2c2cc6ff2b0d506e128941ab0af02645aa8213046e0cb2c1ac30304be0e62acfd7b901950c8e3bd83a92b3e04e44c688bb06455416a82930899774bbc9f5851b0c5a32ec8c452fb8a3618b497d57ad8f0204e4190576d8e165332a0dc72f28355b4e04f8034aa27544c2f656a18fba615a962d2c50fc9591604c8043066156d604c82fd317a5b4aa8fcc15025e3002a0ac09906654ff69bb86a0a58b50541bf45778c924b120a3c57727fa110c19c9645028d37863ca87bf0672378202dc8671062016c09d54f387d65f92a6dc9951811533e0978ceaa98f305c0978c02a82f0e9c46853d98e9217aa3f1c3a50fc64926a0a946ea3ff074c1314e03891a182c2634df18dee) (ReplayFast.packedGroup 6 0x3c6c07a814b1e5a5d741b08e2902c60e0c49f9495022604847ae8e8f33aa50e2256c4ad0ce63d6a256c3611c52041410381eb1e36052c79681630dce1d94378875107ee3d1ca9c81c32e6205b40ba8f0505963a3c7ac855b055a0cec13e811519b6337c46385a32df10d860e681bb034e3b340d686ac83d707340dd81eb1c52069cce841eb881207340dd8ecd2eba06a4abf8f38839b052c796822d04523c6c1118eee837706ec7aa814b1e5a058c0e68e8f022a07ac7148207027621a40f488970959081e0a58f2d0d1a0c2418b83151dde3ce414b81f883d70734747811503763d540a58f2d02c603cc0f4813b062e22d477741e98096052c7968163007621a4bbf9400839b06ec7aa814b1e5a058c01d87670d121d4402981cd03d62334434885110c23924024883f112626f47778331062e595409d8eab0226004c0f281e9169238a41368f1b1696081c355836096931a3434580412da526f60dd8f55029622d611187351e3521860dd8f5510a207ac43481cd00a6052c796816300761a344308f1b116a3bbc021976b1d56045c09d8309062a0cd40fc8f391e0a099414b99d31c52213435f48b583d621a44308f1b03763d5442881cd00a6052c796816300760c5cb2a813b1d56001c009976b107e01044498e2904da0792430c05302963cb40b182231dde0c5cb2a813b1d56044caee976a90a303e407b99d11e3507ae0dd8f55112e07ac256c0f901da12b478d8e491e0a116611a83f9857e4f3a0f5c03b03763d540e6814b1e5a058ca00804d1e0a052c79681eb066a3bbc18b89bc83d71d9c34487513381073622c846908ba21847ac41bb83763aac08b814b1e5a058c0e68309027621ac46787670ea20cc4197868926923c1413e8f4703d60fa476641eb83763aac08b814b1e5a073418487670ea20cc40b1813b10ca22141118850839b06ec755811702963cb40b183f90276219444281cd1d9a07ac428d61d1e3507ae0a5822303763aac08b8f2d02c60fe409d886b119e21a444b823106ca66f435c979e839b102445a8eef03763aac08b814b1e5a058c1fc813b10d2214478d81cd1c5209b435f41cd839a4c4425d8f5a839b22d477781bb1d56045c0a58f2d02c60fe409d886b119e21a444b82310d1209940f58b4b02963cb40b181cc916b06ec755811702963cb40b183f9027621ac4678223066a3c6c782935d06760fdc7a346bf811e03c405d43f983763aac0a58f2d0462058c01d87590eca1d9c3af868d0ea20c5c18a8eef1e72010c111904503f20cd414b8f1b04ca3c1471480f1009a25e442788432c4e5e847a984db292106ee0a58f2d03763b341fc83150d5b100479c43f982961d9c3a886ad06620fe479686bf040e2d0235fceef1c521bc43708f1b054609b459146ad83763b341fc8e29116a052c796823102c600ec344868d0d7e07e419a82651e0a5824026883f16961ab45a446bf82961d9c3a8832f03763b3479686ef26823a3c35f9746a68304340b6812103865b2c1da86712682064a45ac0f108123c6a0ddc14b1e5a058c0dd80f501de03a478d8e291c92088c020957f00a2137cbb597811eba3a3ccea93bc8377052c7968163037606e235fc6890d1a4d2478283411d1e04840a78083331d06ee0a58f2d110e222445a81bb1dde4d7c18486bea6bf052c79682231e3608b40b1803b0d1a07e419a82651e0a589c16e8f53055e136c72446bf82963cb40dd8eef04463c6c1168887110a21940b1803b0276001c08a88432f423a3a0ddc88711962214449886502c600ec114831702760d94003801310861afc0f4414b82963c6c2038ecd02c206ecb0e935f110d587607a81b8a6bf052c78d822f080e3b3407a8161339600ec43988432f42676a10fc22f2c4d052e0a5961d037706ec10f81a71c520fe67898f5a829706ec0a588650d1a0fe47148041013e572cabf8eef1e720c6c2018ecd02c204ec08981152776014c74743f9829621349af83f91c92023405d8265333a3bbc13899d687f30fe40dd814b10ca014405284031d9a058409d8113022a4eec74795dd80ee053a9afc0ef2c390fe618497451dde0c6cceb423d8582530a0ddc3f91d9a052c4268eab037638a40d0823d08063c6a11ec0f1047a25e21fcceab037638a40a5884d02c22dbccec823d07f23ce20ddceab022e672c0a5886526be3b34bae816102760c24ba28eef2bba08ac0dd55dd843e018cbd0846133b63d4c43a885b09b6577472459cb809a67329afc4031e364d7cce599d9822e052c43281a302760c2418d97451ddd4d7e0b9821f021201040a5889302ca05647ac8e8f08f24d7c4518f0504763bbc1fd8f3904d64de20ddceab022e052c4328ecd2eba058409d83092e8a3bbc18d8f3903760fe61fc8f1a83773b340b08eab007603d44218859037639247cc82af339b66ac78241bb80763b340b080f51086221c755814b10ca591c29b975d0082087c3b287670d1a1a2c028809d006a04ac0b784df1eba06ec32186471eb211e4cec421f843e673478d59d98f9a1782ce6c7351ea9672e1fd8f38847b1a34132826d2bd23bba10fd61d047a3924ce68e29011a052c44999ab1e0a12b4026977f109a00ec0b099cb1dde087cbc159cd87f21a34ae58eef33563c140a5889310ca3ce418d937904ca5bc404f8eab022e068c09d81612c3908f60a588933356))) (q (ReplayFast.packedGroup 6 0x3bc01c87590ea21f3c6a199b3008a1d94344864b1e621ef4118885315fe3d7c0279627107e213c4328db90a6e168c9a082c31c9a01cc043976b2e62166ccda8dde9b731b9c37780c11d26014cbb584f295ff0c9c0a58689267657dc2c985372c9a3a4a429c327034e052c357971f1efa03bc058943510a63d7c2748f3890a7045c04780390d16013cb138ba1109e14dc42946af82961d943a886af08ea3d1a57acaff0d522bd2357c14b0dc21abc37784cd1ddd1abe193814b1c921abc4d1c0f71ee11abe4d1814b0eca1d442ac95f7064e4dcc72499b32e5a1d647bd8e791eca00ec0278db91d6e39b42cd8f1b0d5d36e60a587650ea21564afb8f651c92268c1938f052e5a36e4c01832702963924b9699b326e63bbc24d89a31ee21d943a885592bee3d94783804f1cf200ec7bd81b50d5e55040dd46af8d122e1c3578b849b733a6c78d94529347052c72483271346269675b819b1cf11abe35786ab00d1268e7b88e7903523d0cabf97548d831a246dd86a91b711ade02b84f2808f011c36086ab0d6e268c03546c1808e1a2457989a50d8201aa782cf0502953d1e2ac82c29e5b11a42828afd0b653c1e49496569cbf03d40778e1e9c8f013c0268f069a8705a40b38f32969703dcbba43f9807600f472f432782960c9c1fc8b4b01fe350c33c8f589a873cb407f86e70dde1d943a881c30cf6199c27785592bed2d2e193814b080219cc20387592c221d443e787670ea20cbc56c85cfaf02173a56cc68d0cbb54e40fb45cfaa9e1ae46a143f9864e19740a58e512c22393c71b87590ece1d4420084071c8e0cbc72287cf062a5d3a193c65d029638f45a58ed108d6396c1fc8e1901e65dc4193816302ca3b0cab88ed6864f0c9c75e84591d7e0714026822b007a0114345883f109a219456c8ea13022173cb014ad988b23afc0808051014a5dac7408ad9068e08f476445cf8a6e173a688cec91d7a116475f81c50226027407e8e5b0eca1bc43b387511d0204ac1a3957f2ca23b1c199839110c6224418d937902760e8c68843f99eb65f5a193c3271696088cbb8432796963b44346823b2e8a07d418483271cb63d1c76b81651dba0fe47a9c4c12fad0fe601d8ec704ca11ac37886e11c320a9407981ad2c12674c1fc8ebe9e8f014402286ef0dc21a2c23b961102ee10dccc684cc9a871a246a1954e8d5b1ab46324de588de6654afb465d8cba052c7a98f471d9e3d54345846f086e57dc344933b01aa1b9c37784f50b263a046f28f5b89823b726f2c49b0a6e3864a27884f1bca396a7aac68b1d9e11bc21b849b1c9257ec70c4f4782963d6c0a580d50dce1bbc27980450eb21b9c37787650ece1d7c344868b0ea2015c237933b2bee13d421b89bf0b265b442ac8f4729213d4e32e814b1ea63d747aa53418d1614dc21d8f7109361304a278e2ca66f056499b4f5d887e035466d8f5bae3e043433d8f599e5a070a7aac68b1da211d472482c3086e386424d8039011a039c05e884f10ce23ac29b804908c2396c0608e811eaa3b0c0b1823110853d56cd58461087e66bc22385612d793d4e21f80d50dce1bbc27d84f29e8f38a4a4a4f1b9ef615b474d45438a26150a777c7650d161d4421d843708ee156232ec14b0cba3bbc7508f1b1dba392434584c11cb610dc0d180811d8e034c14897709e37035437386ef1e8e3b72777c65d01aa052c37386ef1dde3c6c7a3d71f09e63ce6b8f80450dce1bbc3b287670d12015c99d948b09ea164c0954f1b9e363cb60ba8f049e37035437786e71e3613cc08695b109f13c6e37780450eb21b84344868b00ae11bc99d948b086e1334284850b09ae070c0ba8e089ddf03540a586e70dde1a2434581051c923bbc237933b09ea10dc31a89bf0982070c782c08505861d943a885589ddf1bbc0a58e490dce4e9a755c33d2fb539263458475301d197606a814b0dce1bbc32e8eab1c92027c23d84f49d9b3dfc7b285731d3539260a586ef0eca1b8434587511d9a660c16184370ab2133433b8e489d9b03540a586e70dde5c7c27a4eab8cba03540a586e70dde2d2c27a4e8f8d16027c2609537301539b6029812116912d2eb8f8edc8cbb052c3b28751169611d4b8f82c30ab23b7432e8e49821a337e0ba81c29697052c5a58cdf08de66a40c98e298de21d9c1fb84010721337e06a8cdb8dce1bbc2794b4b82962d2cb088edc96973b440768e5b01aa052c37386ef0eca1a2434587511dae0594279846f267657dc21b85610b265b447408e19022a0234af39458937b19643fc861e927f1b9c27a48b580a255a2449c3690f9d218608281c290a312ec31146ad8d1237d2256d7d709e50d8625d9310840f1a24345993883d7209430e41e981fe070a0e6c84d12f106ee2d98cf90b6d052e736814b1e5a058c0e681bb03d63c6c1b08e290082081c2568ecd2eba03d404f8f5b1e263d540f48f5d0c921ab47a381bd2e0e221c9dd88cb02420d7c19e8e8e83d321440e681bb095a5d741b08e291d9a3d6c78981a91e7207ac78d80f502963cb410381630bea224c7ac97b71d1e04540f4813f0a6e2182449c851039a06ec2568ecd1eb606a479c87650ea216842ad88618ff21872428c643039a12b47668f5b03d63c6c07a814b1e5a0d84714820702c606f444388cb0cd60d943de8f588d5b07340dd84ad1d9a06a479c8f5b03d6) (q (ReplayFast.packedGroup 6 0x472484adac223dc2221c14b03ff3924000961113460c9a061c14b0002661c29b8065008e0c9c0b0868d2b965e040a0886b119e041c72480c300c203dc5a58f31013a11641af8f090676038c1608f4a8187052c00099870a6e0194023832702c21a34ae59781028221942e8406582960004b088e78808f052c0009611064e2bbc001957f1cf200360a580012c220c9c0d48f428007052c0009611134a0c9a000c1ff0002000c11299ab1e15000e00081ff0006003200ac68d2ede572cbc4400d800208940ff814b0d5e5c7c19380151e12192c0064015b35607fa006c06500c2087434699ab1cc23874bc4974503ea0c2413298228007000c34695cb33565dba001d9ab2f11000600080151ec60034193814b0d5e5c7c7b580f70d164dcc73a803b2c4e221c0238537087613040018e30808f000473a832726e607fc00a804702961abcb8f8f6b01ee66cc57c8eb301863a3c71840c380020c9c0a586af2e3e66cc9b98e751ed603dc0ff8015008e00ec41f88652c9a590c74b8113297d0056006832702961abcb8f80011ed603dccd9868b08de57dc21b8613093613049b98e750a0a38c422181a7121e2734421400d8002052c357971f33660c9c3448f7d095a38c4006933b2bee164c29b8e972c9a5d8a006c1ff095a110c0008e31064e052c357971f1ed603dccd980471ec6005424d800d01860b0a006c14b0d5e5c7c193853726e65d8c41f81a7109a02f40068ba08187052c357971f336600042568e3103fe110c0238f63002a126c1938f6b01ee1a3404393732ec620fc0d3884d018609940fa8ef704e20ff4bc64015864e052c357971f1ed603dc345843b086e14dc04293732ec601ac0d3964d15f223b45d08e97286a0054ac785612fc112b6193814b0d5e5c7c0008f6b01ee07fccd9868b09824dccbb1843b086e14dc040846f008e2be4b0094348003052c357971f064e276419380010c9607fc0a586af2e3e66cc270804702d21a2c256803b107e01ac426886511da2414429843b086e14dc0408aff15f216d4a1a87b310ce580471648679ebe069cb21964d028200547498309088a594ccda485382961abcb8f84e1064e192c7af849b098238b40d380bd001a0044b2185a3088112b6193800102961abcb8f9762800307fc0a586af2e3e66cc2708047064e05a43458001093610ec21b853710a612b422188450ac2219cb5e8e5490cf011c0b48537088650a4422808515f2158443388f1034e38ac2b6958f1c2523c63d9971890cf1ecc70a8e572e3112b6357814b2e3e66cc270800109361b9c37784ac90a7052cb8f832716965f5cba140018d5e052cb8f99b303fe13840004003864e069c0df4001808e0c9c0b4814b2e3e011434580030a6e0b0c21d807309825d0c221883f00d6213447885051ebe38b42dc8e711d5e069c05e944f000239342b6976b1d2516e60ce97e6888700ec01c8e0e808f66ac7234003864e05a40a5971f008a214c57a8aff0a0a243c4788867125216e402380031cde00ecb23806b1d5a0124b9c976b1c95000e47596270006110c3558ae71596184c55e4aff8ac20c9c0b4814b2e3e3d7c027856d1d2605bcac78eaf1ce22be60cd8b9695eb052cb8f832713b303945a59743013a602a429c1690b66249447d885301ee03d45a58f5f1e3e111c22c99b090a716cc4958f2d2db23d7a270c14b0d5e5c7c19386890d1611bc99d95f7086e158429b849b0982184c429974309c1214e357814b0d1611bc21b84c12e3e0c9c7be864b2ec62bfc71644e182d216cc79689051c5a39c401c81a7139a01aa0ffc14b0d5e13840ff83271a865c7ccd9868b10a614dc4ec8f331e62388c733864b01ee130401d843708de3cbc0278845107e15b44328e892c8e39b475249d982961abcb8f885315ea13840ff87590ea21f3c1938d4333662be4357814b0a6e5c7c1938b031ed639d471880f71d1e276441f943510ca591a581c6af029614dcb8f8327036a1ef4581864b2ec638b42608e8f2fae5d6ca1a8b4b172f045c5d04b038d5e052c29b971f064e276463280f71696184cbeb8e2c95eb1d643a887cf0d1200ec73a87bd15e92be60a586af09c207fc3ac87510f9e1a240248b970f7a2be43548b02972f38c47a98e4e93b31abc193814b107e01ac432890524ca39d471896471d1e3aca429c14b0d5e13840ff83271a865c7ccd9868b087657dc24d84c11c5638c4716804f0c9603dc707803b1515138637886e10d121a3410e822f046208ac1128f111dd23bfc0fa828b2eed07fe19381ff09c2069c73344e182961abcb8f81ff10a60c9c07780390eb21d443e78d4333662e5c2708f2e83ff214c19387590ea21f3c6a1814b0d5e5c7ccd981ff1cea0c9c077803902961a2c3de8c651bca36e429b89d9285136e6b8f868b0876126c7388a8b13b3013c73741ff90a60c9c07780390eb21d443e78d4302961abcb8f99b3034e2e5c0ff87bd13b251120ffc1ff1ec52e5e345846f2bee10dc3098b9690a70c9c6a1814b0d5e5c7ccd986891efa5d8c4298f33046207fc7b1933b2bee164c29b964d1d2d07fe1188327034e03bc01c814b0d1a013cb13883f109e21946dc85372c86050478b800d06123bdc0ff80ba9b7300e441f88650d1a1a2c161843b010e126c05e92f7001a099409d81f53321214e193814b0d5e5c7cbb181a71efa) (ReplayFast.packedGroup 6 0x1d943a882071d2639347b584e91eea15ac2ad8e710a7a1b02006c0471c56000c70c80651c1603ac00640658006386426d8064808f384c7078115027e15cc000840d008d04fe0018e191c6a04fc70581431c5a03e470f84591c3a052c0a4865b1c65052e7078e130002107c3b287670ea205cc0ba82231c46668c2ad8e1b06620c5c68941498006386407281c2828738d409f84df1c1504fe71a8e130006386407680eb1c5a387c09f8149028638ca0a4ce0f0eb21d9c3a8817302ea5ccc1118e2306621f3c71883191c35050e0018e1901ca5ea209fc0ed1c5a38d40018e190cca0004072841f0eca1d442b0856d1c6205d423c85d92f521572032ce2d01f200362048e1e8007018c07780e900060034ba18e0b08b2387426d8e2b0d320194709800109b638ac20684df1c1e38d42b985cd12d10196077800d00065d0c0748e0b08b2387426d8e2b0d3204fc028976b00c904fe000868900862bc43488e1a80cb03bc006800301d2382c22c8e1d2e86136c715869901ca000434480650516386c3488c6a80330064476964880cb3854707819b0de21d9c3a88e25072e019401494bf04460cb4061d781161101960a18e2706e62c32006c00301ee039437887670d1a1d44ae5800d1696032c779809d08b23cec784806501863abc1cb8143066639c47a5831b06e62f9a061c68d2b963bcc738937904ca453a032c0f7001a1a3400195cb1de62d2c22c8f09038a0144020809d2776044c065805f00c20394448889710d2030c749965100ca0d047a583ed1e61030e79d8e6d2ef239c418d813a80cb018407283472ca1003600080e9001a0194725840d00061a34ae58e3f0d22010403180e50dce1bbc27c813f00a6030c23c962b02e214dc044842b046a23bc72088fb2c91030e006868d0006572c0748e3f00ca392c000869100c6107c3b287670ea2393c0618e413356391427b8e368187000420686912c9223f444e80c3085504fe0748e4b00021a443ac87651c7204fc23c850d1c9e166c2b68dd7036e2e1209fc0e91c72000400186910d1204fc72797330ada376434c99bd1c8104fe0748e3900021a44001806101ca1a24cde8e412c921a644818af311424d2cafe8e44808f017c031804680cb03a400687590eca081c23884d71ca201942cc86692c6d01960748003001a000434695cb1c7e1a4423884d71ca2394c20f87650ea2665c72786470ab6393c0008065018714f471b40658cde3702006c0651e2601447368041013a4eec089800d1d35019634680032b96027403284df09b6030c3b387510eb21d94c42845900c20394000841f0dce1bc4344813f0286205c1cc99c501c60aac0a48ee50d2265fcb248eed0d32240c60e88a1079e08320a4c4db09be0144020809d27761d643b28c570c5a18a46258c610b2a0534284942705be56aa0a1c2c101c504febc58e9a8187000c22c80010d123c3c77d8f670d221a646354065813a014402093bb02265e2c0064047ae9a0522006c14300be018c00084df09b63b347b28149081a5d32001c0f501ee672472f8f1f013a5e2c791400182960c9c023800103fe397a000c32700ca05840a580012c220fe40018aef0371000e0a58001330e14dc03283271c920034736821f2c8e21a400181bf10ae584423b99971eca013c0b8805302c200ec0228f7108ba598ca008e51043a6632006c14b1c92030c193806502c200ec02380012c2200344348f711e463a6c324804b1efe26fc7b2845d045e5002006c0c3064e01940b0803b008e052c00099870a6e58447b88f231d361924025811501823dfc09f800d137e0c247b2845d095a500443a970107fa3cd418b83411df20cd478644ad8d1a087411381f71df10fe6061832700ca058401d804702960004cc385372c221a34442888910ca06fc57780031c9239b47b88e9b0c92012c08a8f7f027e26fc1848f6508ba500410e81f71df2089c79141bf82960004cc3853700ca0c9c43296472c223bbc24d83f9018206fc10f8e6d1d35087e0a580012c223ada0dfc14b0002584471940c3864e01940b0803b008e052c00096111dde126ccc385370186392472f8aef095a06fc442888707f2387c10f8e2a837f0c9c0a580012c22030c7248aef008e397c0328161037d12b6061814b0002584477799870d124cec28485bf0d590fe64268865330202f2061c04702960004b0897550959011e061814b00025844777849b330e14dc19380651c6603bc0238f6509c20fe475b404782960004b0880c31c661b8477786ef099a011c24d84db2bf63942270c32702960004b0880c31c6603bc777806502c200ec023849b08c21384728944f109e2134b1399d304623c34cd58f3489c3052c0009611018638cc03299870a6e0c9c022805108b25dac78697031d35110e07783f9ac8e566c2dc40c382960004b088e79018655fc0a58001330e14dcb08832707f213847288eb72c8e218ca1d966287f30c9c0b080c32afe041c0a580470002661c29b961108ee01143b2876700a2027422c93bb022604ac0b899970112391c7b2821d088611845d040c3820e052c724800108ee0114061957107f24d2a256c14b095a00021fcc6ef0dce1ada061c32700ca05840a580010d1a572c1fc8047330e14dcb089781028221a4061844309c2192477c8f351efe08a44df8f65009e1174a0044e18296)))) (q (q (ReplayFast.packedGroup 6 0x18b456f48f18f36200c8c4862b15324c3454d48ef88ba1e14022979d130e4bbc23b88ef152e1c74b89918915361adc54c48ef930e4bbc23b98c907f327ec1fc89e0877b261c9778477152a0ef452398c907f22aa21dec98711de1dfc3bb83bd159d23be23b8987265e23bc53f83bd159e545caab8aa8877b4bbc22e8477319229fc55483bd28cd23be4c688bb03c60bbc18e83a91395233e04c83fd317922d603b807500f201ec4db4891875a26c2444c6b9155d21ae35c8a9c90cf1c7437f96ce877b29fc1de8aa890af0ea44eb48538746275a3e2c0b902723eba24ec041008a3ebc24e91108d83011429185bb0ab51ade02285250c121572357c62d28811ab638e8cee8b6716cc55f4615808a155c304861515722b14a888ab7190e1aac56046658e8225822e8c62931c517363588af08b731ae457045b58756048a2d9c041008a184c2ab852d8cea1342286c077008a01ec2ab968d0ab9111629280450f12111227bc3c328e51386340943e88ef11dc51b44ad84de485a23bc82108bb289c35c8a1887db01dc022807b0e9a0fb222cc5a90f2a1efa222c60f0ab910363a6855a880743147f181a1231d0feea6994bc87f30edc0a543ed8eb61eb42ef855a86eb13f4a094327a37e0c6c8ed43198ed21572160c04505271d343ad855c851f1da42ad428b8456119cb264281a3861a448fd427fa18e61c48c8423d8752060cba0421f8e2a0a8a103c07700ea01e403d97ce83ff3e9485f819d215907960b390f6837f1c143868a4e836f2b5c3168ae082e72adc3168ab8829b109497e414b85c260da0a4c0450b76155a0a1c05500a21bdc37582d2827f282c3168a048203103403596fd11da14dcb038440816b1a443e28f4c80b30124828917709b6016202ec46f2c2901668bd80590e6a454a02cc04d229601248288e9d1d3e45dc02c82bb09c90166026914b0092414415f823502020bac02c840522b9016614a8fc10526459c024905104ca001402c805d016a225442780bb0356102489b40b5a2ee002474f8e9d04ca04fc272828104fe02d209fc26505260a3c05ad167227e0c4c0f24095a7165604109406382b65d2202fcb571755006614195068027188cb5f861c801b000c0098e81001a3a4c07c84091d0d003600c800300263a0400680e50002107c3b2875100be12ecad9810f0c46337c2ad405f80263a6a00cc00300263a040068001083e1bbc370867b1d2603b471c97d70ce6131a009c019002619ec006801300be4c4425d961300c6011a02fc01901ca337c04a805f00260034000841f0eb21d9434687510aaa5ccc1038f7b1eca3c6c05a95cb0f9e04fcb9a40b5803202d402f86e10de20a843b38751065e2b6205ac4010031025600c80e519be043c00680130976188c032c7510eca6664000405f880e0062023cf2301d63942009c019001a0394032804700be000420f87650de21d9c37080132fae04acc8483ef07f6380c1c8819280cb000420f86ef0dc2131cbeb8f7101da3942023c01901ca000420f87650ea2011c2ad81753079011e00c800d01ca1bbc3b280472b665804087862306ea1882023c04700c7102400c40478032003402080e50eb21b9c37787650ece1d7c3448751008e027400996130256043c07180630c3a070c9f485f502ea3824a4984ee80c7000420f87590dce1bbc37086890d16380c336865b032614b42778457010e0edcb2c405f8806011eba98e4301da3c7a00cc00d00061d943b3805f00323b440768e3d0256004a00cc00300be3a8408e800d008e000c750800d00820394000841f0d1a004c71e80eb012a3b04ae58ebd2e7a66f400c8057040e11c4b99934b2e36301a00cc00100063b3c2068059007e3afc0e2801880bf000c006805f00c63b4202fc00d0006017c03080e50d1a03b407c8e3d1d82004cae5823d1a21018e7898edc808f00a4bc58edc80270104346868b1169003600680f1008e0194b99820700263c7474380f11e4215b40788001083e1d943a8855b33122dd405a9622802701940239733040e0034073800301ca1a240a18013337a100c7408e3d1dae3afccd78ecf068e15b476482c1298651a45c34013828600340738003002611642018e3c8027050c03280472e66081c001805f00c60184000814908063b5c75f99af1d9e10342b684452dc2240c00997a48293050c00184031d01050e03280472e66081c00199bd028610243ac87510f9e3b0c3448ed7335e1ef46b74143b37a1024b8d413f8002669429e8cf91caa1a446ed406580ca0032023c00d008e019607980031da203c42048f1e808f000409f800d01e2039c72184db1e3a1034743806502ea11e402380630eb21d9426f859f1e4a17642b985370882588c47e80b510ca0304732413f8812019600680f101ce000c71e8ec109be136c0018459335e3b3c0288e8108f20394000841f0eb21d943448ee10b3e15cc6ec8adb2e7a4d2c1114047801a000c02380650cee19a476e406581e6000c33c8ed0808f1d643b280470c6a1662023c00d0006011c0328143029204fc74086711d35052676b86711ef5050e000841f0dde1b8433784ce827f190c07880e70006017c03180010d1219ec71e8ec11d9e1164206856d335e11146cf8dd911f6109449285b280cb011c00680f300061b9c3778ed11ee2196c2774047801a039c0798001083e) (q (ReplayFast.packedGroup 6 0x174455042798dfe4e54a8787e90ede1dec1cd8af71512274ca339689155d09a60a487e10ffe20ac134871d05825c4c00780452f3a09e2160c4fd0dfe003c4ce8999125a20dc39b84450fd20b541cd983714d60b5c5274269829201141348c652f3a0b044cc88372a1e2ba2160c14915aa1e6c481896084d305240078a690ede4e544c392ef036f4f7454d417382921f843ff882b02e601142ab85a102921e14bce855d0a4a23ec0db967715aa0dd456941b7933e4ec441d968515bd05ce0a486ff008a06dc55d81730f0a5e742ae8ab70ed21494b898ab9133238bc41b877b0fd229f41cd98bc82e705cc0dbc1490fc21ffc02281b70c4a52a447d979d105506de0a487e10ffe06dc3c2882a836f01142ae85250ed20524286979d0082134424484cf0e2a1b7c02182c10aae06dc13487770d520c4434f84d7246909a603a800f00f20bac0218a6b149e0b5c90a41b780ea003c03c82eb008206dc1348a6b149e0b5c8064269808201143bb86a90d220c4481584d70d3d06de02281b70eee1aa434883110d3e135c134911286232bb456d8e2f15c509a603a800f00f20bac02292790f9a09b4a2f9295062e28fa0dbc71d15d22b5c5708a4f0f3609c44c54149808201140a485570a5a0524134946b02e72b0c35c8abe8293052435b86c104d21bfc38e861313922ae455b8173125e1e6c9fc8183075a2a9c05a8a7c829309a43c281490c26153c5618615157d0526986878501321db41348041008605240db87e707360c445618a8d320e4c24b748a5286231ae42d941b7930e4bbc18886b9036e638a188c71d15ba46245724269862263cc18886ff0e3a1adc1348cef272a1ddc57042698d820114a5087e90ede1dec1cd8add150609a4c5e431186220ef498685b915c90ef618883bd130e4bbc00793dd07f329ac35c8a6e877b1c746778311152e321c5508a9d0d562a7a188c98725de1c7400780450f0a5e7435b831114ce2b4c9ee88f08623261c977871d001e33bc13cca6527ba2a5a05fc79b017d09a63b4885484cf4f7452141e7a866503a0e2c00f008a1e4c3cd8a6f2f3a29920a5c24b268904fe0f18a6a817f18ac40140b580860264cb3409385de138201bc961003b4e949ca400f877a284c23b8151027e53bc4c392ef2e26003c0a8813f08ee282c5029639132a1e6450f400f801e27d4aab8151027e1de423b9395130e4bbcc6489fa801f04fc00789a9027227ba00dca9b09fa2a4a00bc4251249003e0078151002e0e9423b871d31f627d200bc00f002e006c0a8814b07820e6c09f877908ee1f4c3f3898d130e4bbcc648a77153a2a5c17885130f3e0c4454f401b8086003c1b8804104a26594371801d003614ac31c818f0c0d005e007813f02a21de423b9395130e4bbcc648a42801f054409f8779006e4e544c688f907f2005c133800f0d221aa42a18a51132a292a00bc041008609440a583b732ca1c541338aa6801f054437f847707f21f7409f87790fc214dc22e87b3055601049ca898f131a261c4a9892d11f2003c7d788290c4601047079631149d003e977871d0fa609a439b846b045603cc00780bf109e225447988ff03ce02d43638017038a1514a0694fb1b55003e115800f0122024c0f3871b1226226a134c22701e20b7445988b1112a21340f3800f017d099e22e882904cd00de1fc845d1052099c134803703c627bcaab89fa84d3054403b8075008201e403d8401081224a44db98d71f49099e0a887e1027e14dc03a807b0936188c287849c806f0fe423b81510e3a1c3409f877908ba1ecc3e9807700ea010401b804500f201ec1338929136e1f9c87e8fa5217e39a44c7826d04d203bc4a990e30dba1014233822b081e43c4214816711cd099e1fc804107fe09e413382691f4109e623b8151027e1de41cd87e7131e22a41fc83ff13620ff41f5871d0e1a1f4c02080450dba27347d48fa71f3609e47d1840f044e059c4ec88c9113a3d324ecc45d0f6601dc020801d06c60cf40a78f96939b11dc0a8813f0ef20e6c3f3898f12a60ffc1fe845d0f6600dc022826d21ce438485d840f0452059c07784671e9a239e47b889d11ce20fcc6c86c693630104706826d1cc5268e864911b0c96447a1fcc9a9003a006c02183f91346063c85249a3808601047ce81a5033a433c20090b687f3010c1ee90d12aae0dc409f815100ee00740a7909307f227d44f7833d064525264148622925311740219472862311dc38e82512a1e263c49687050082010c022831115261c5415182d50e6e13ecc4b4311aa1e263447c813f0efa1a0423b87d3084a64844ca8a970f36144c2a1831112e514ee3c087d30f3a0bbc424853b06412496984945725f913de02184f6827f04fc50c48ef80964cda09fc13f2a1e05460a88a2e888b1ddca504151904a117209fc13f077a28044c392ef13ea11dc3ce81510c4a25820a8c45d008a5e744fa847700ee00740a8892908ee01144c392ef0086252419e91710d2244fa1dec82908b904fe22e8045077a5e743c289f5088a215435b851108ee1e744c3813f1a9e282a09fc13f08ed111623b89f50f3a23bc132845d008a5e744c392ef003a006c49286890e3a200c31288fb0a4a1114a5484930e2e181c4ea825b031d249623b89251253240c50248fb91f62b543148ad2924b11dca068a1e920718ac50948fb8c56) (ReplayFast.packedGroup 6 0x8244fc486b904a28aa42bc05700a616fc3d4859a90ab05a40b387be90a7015c029852b1b790ece28494af09e20ecc65a479fa9de4e94b89471b89da139c37c46c783465cfa360c2ad044257ba198c09906611afe2c3953e8d6f00ec07a99c68c2b185467c8c650b46313a30acc3b186e16a462045cd84de069435f45b9801e4cf22d9c15f2c7d15169f485de8023216c480945900221102296c03901ce20d223dc47b2f16155a286c09f0bea064227bc5230f52517224ec7df05fa562a23bc76f0ef624c222ec7c30f921542222c7850ab110a6007989f2d41103e052899687f30ac4157925087db41cc83582ad210d0f1e2949356877b0b84ac082c927123a2a16dc70304860b5c13a427381660b6c13943338666371c38482651ba20dc4568968306eb0e7412382f103c61dfc384898f131a261c4a788a911764cbc97e82751b1e09eccc5832106fe119c11681a102c62e5a199c8251b9d0b06007876328464fd2125c2ef06ae0712103c0eb01e23e4a0dfc15f02ba4a7a0a8c00f0eba1da4cb4990d006904fe6348c05079e306205ac09906020cca03dc25d01c202ba03cc8d9283a24dc4c985ef0d9a1fa203bc25b059501d63898043853e0a940e981f680830fc4ac2401f867a5c0200dc77929665f2a007c207001e0bb44679644801f01d435c801f003601dc0a880750eee1c140078a6f1542092c1e688d1074a0104529401f816a01dc4448ab0803701dc03a80b500361ae4558401b840e010c19583c10736054403a813f00f601e4007801f042601dc00d81bf14e629bcc2086b114d906fe03b8075079a1ae4550407ba4920de203bc077040e054403a87770e0a006c007804306d2517c19582ed07360f0409f882114e62a944684077816a006c4108ab280eb02d455782070036003c03b8075003e010c03c807b077a06fc57d83c106ea084c54e832b05aa0f341a898410e3e0b0457841bf949e06fc0a883a5077a2a74af89462877b003c4f341bf837e054205ac0b5040d0dd610383c1306d0106020804307fa101414f43118dee132a13cc2d72ed1081e00d82071042054437f827913de003c18889e70dfe0f2cac3800f003e01e41ef82130d62610460e43118796003c537958707be2ac213cc82306221e943d597e502a21bfc1f689ef0ef64e4c4c689ef04f237245508add16020bbcc3e4311aad61894c5d97e502a220844f7877b0fa227d45028a0b32be0bbc28d991a85831e8446242b5834e066c7e342798d7217320e2c77f2af904fe007824b048e28f2022c1390b56447200dc01b038a209413c813f151a0f1438995d904aa2ac4022839f13ad0116022801b038a209413c83c50e26576412a8ab107a21bb4120983705aa04fc5468725036e25ac3c8879911ae0ad458041c584f2006c160804505ae006c09f8279038a209454641c584f2006c0e282c1904a294a0e2c01b04f20b0403a800f00f20bac02181e3104a071442b920e838b006c021882500823fa4865839b077210040e281a723790b064128af684f304fc00d8045001e01dc03a8041008601e43d9886b06de0b04175827907721ae45278a8905ae0d5c92e920d04e24002160c86b0412006c38983c52bb20954444413f816a04fc43582798412222209fc01b016a04fc27b80450e4a294c5508ab110a663ea134c7150995006e00d8a2e84cf0c6c18b901083cf026499041c5808a2714c6a89d6836f0bc4af9413f80860f1c6f39836808b003c00d8a71104a09a200dc01b008a04fc00781b714ba234c52d41b78036079a09fc7790eee2b3200dc01b036e003c05a8267038a29641d5813e838b006c0db80b504ce071400d81b7016a22d4133c0450dfe1c740078a3d1486291c51f879d07a61de444894e2838b01140e2959d130e4bbc9ee8a772e462a720e2ca7f2e462b3209fc045001e04fc5318a4714fe1dec133413f801e01dc03a807900f61de43f3898725de07141338a5b14b226d41778139027e2302133c7e7130e4bbc4c788a927ba090c16b8a77290a2a720e2c00f04ce28f20dbc041008609541db96e88037006c0db83d313e906de0e280b504f206dc3bd80450dfe4e54c768987152a4bbc9d78a9d0e821094a6f89c084f3011455a81731525006e134800f003620a45344269801e0fe20e2c045001e079c52f8a6314ba532c4c392ef0389079e02281e715522a443bc987283cf1bfc1e88149074e01144e5871d0ef253a44e041b7808a29dc53f81738ef263b20a5c139307d05261e8814a803701140078173029201140b9801b036e003c52e81c5b192296a0dbc6ff0e3a13f40228173036e532c4c7892d0e6e0b54020804327ba0b5c0e28dd51485071637f871d09fa01140b9801b036e532c4c7892d0e6e1de416a807500f6190c28787e1038a29ec31189c5027212720e2c6ff0082010c1e8814b03ce0e6c14f41b7808a003c53193dd152905ce4cc883729de2ad42228acc8037190c02287e1001e5c4c00d8a5f14ca296c3ce897f317e299a00dc643008a1c749ee86ff0082010c5498a950036532c4c7892d0e6e0b5416b8a43076e0a7a022c00f04d209e44c392ef008a052652f93dd1525011613c898725de05240078045036e29a2022c1730c1a011413c898725de003c0e28a670c522582022c279130e4bbcb8993dd152e05cc3068279130e4bbc022979d1532))) (q (ReplayFast.packedGroup 6 0xe749db4af584e22bce3488bc095e304547554aed8102021c1754ae98f525882573d22104da406a502ca0520ca09b47c543339a5632b41998d8295cb2b9462f862718a52b963158629188d2b8e37286df33852b365f283d317952b2e5658acc95c300fc01e80391fdd2b7e56d8bfa95bb0f3c5f14adb87a20f346074ad9855a2f3256bc18312c52b560c18a8095a700cc1314ad1806200cc1834acf810e020c2ec423d827208f2566cc99079a320a565c3d1079e320253dd305279a060ca1885eb0db629ea562c6cd0e7617a2561c77b074260ea0dbc39f036d2a1eca290fa8a33120438084fd150e17b228bc2ff03e9093e177879d0fa6266c4cc88bb12e64c1418f83210a2e14649cd8353049a093c64549898ca226243f44ac18ed6155420f80008bbb1774c6447238e4662ba55fc77332ed2af64ca8c52957709549914ab9973613f45b94ab7a18206ac7d34ab586ae1e5c3df4ab3835a3f6a218c4310ba6156a558d3c10e2609541dc960b30120fd49924aaf8a2a12042128dad2d462ab44a88645121a127a556c425294a36b24b6c24312d92aae40e882518f52aa61ee97c6954f23e4ac94aa5903a2094550cc71153f1ae463d4a9d8c1e13aa54dd6cd08552a660429532952f06d43284a958e165a6ca55401d803a5c4a549cd4f130d2a4617884e0951f32a42ac47718ee234fc3c08dc490f316fc2dd8c6480b709b45b7400799ae0f3c1e98cce800b002c0048007000a069c02d96aa88bf0454b9f428782120a1cbdc88788377057c22f856d03752a263c9862910052a1e328819d30c924ce36986d112652a06526862929d929f61da89d294f318a45268807101224dcac64a758076058407a883484430884cd64a7187a256a24b8c25b07ba0b3a405c79d149a24dc31487d30a2a17a436986d7101625c44cc4a4d8c52267c281438185ee060c1c04a49a04e09c4916437b8e920dea522cb35169a5a645b2430f8d020c6c18798070d252906afb83b293db1204b6394a093870d4419749b9a6324ffa4d7d33b09e523063ea8f7886ef00f401c8a891fd62924555839d15010c36412839b061a0edc1da8a2d14e200f401d8a4d150e4c243bd898d11760c841778c06861b2874412839b007a00ec18683c1145a0ddc4e18a790ef61bfca66898d11762a3c1904377943a209418683c1145a0e6c1bb89b90ef6622453e4377943a209418683c1145a00f401d837713da1dec460437785e20bdc53a430d904a0e6c516830d135e29141bb882114a90dde1bb87212b7a290244bc6ff2b725c4a1bbc03900761b3c3f4898713222084977888114aa4f5c1bb81b2861b00fc01e8897048e0c3455648978e1a00e401e889694fb1dec53e4699a05e1a647ff4a8f85de2a3a546c09f031d2a2601c803d1fe23fd42b68fb295070c1451346af8ef61aba53fc7a930a929f601e803b0742636a53dc74906fd29de28a985e94e70c84a36827a94e31c14a379457007a00fc3bb8692912f624c13d406381ea018a09dd3790636225c434813a801f003ca1341ef801e07ba154c00f055129be00797be94db003c9e34a6b801e64a2534c00f2789299e00798de94cb003cc4c4453801e114a531c00f2795228e00788a294bf003c6964955801e25521a1c00f0685297600796c894b7003ca854a59801e5422529c00f2bd529460079572949f003cae84a4b801e5232523c00f2959290e0079410947f003c9cc4a3d801e508a51dc00f25d128de00792e6945f003c9754a27801e4f6a50fc00f2791122e007848a8b3b003c2ce4a19801e4eea4c1c00f1305284e00790b8806b003c01a4089801e0222505c7df0fba064a502c26f04d63e12500c26f04d63fca4fdc2a504ae09540c7435b86b60f4c1e88d4a93eb1d9422a800093df0b44b0d49e78eca1d6c3b0875331dd27861d6950492f7190c4bd405b8076016a4ecc3ff30592516380894492271c7c48946c18faa53f22a2c3470d8104760ba854480c70474031423d8efe08f24ebd9a70001274e17e948e939b1da49cb49cb8ef65452481c77712052726b908000938b1f7ca0449c1873a66124dbc16d038526d63b9956485f31df417c41c78e0e071a47fc78111fd23ce1ce88f293631c1cc0049a98c56540209dc15902751b1e08b86c69317116cc0a407b892a01ea4bfc63d328125ae1f0941a91af0f8446b4931813254c243ec09910f90cb604c832c865f0264197478f81321e3a42bc52310ad01660258058925f0944be9492981325eca489c7032d49217e3e8885e92071f44c8849018faa55b247fc2f1323d23ee3c095a491e71dfcba047b98faa1ee2478c7752d3d239e01f96fc91af0944a0c413b822a04ea008c159022a15cc008975e91a70ebc1d58b5091a33734a5048c58f0256da444c00f313e502a013c05100ae13c401386410926014402b84f30e5221ae51186a91435009e51d805100ae226c2788625261e009c4ff8a0f111221ac519949d1189222650789ff00de01cc3d98793118a28cc4448a030bc233e43b99737309a4e32462d3b1281a200c5118719118922269768889077227f23c1c7830ff9233e1dc92ec918b1ebcc344027804e148c42b8a1b0d7228aa013c05700a2122444d84c7004e01cc21c48b58a4616fc222489d8f0601bc02b805300e61d343a987893209226e36f86e309e5224621292d29113) (q (ReplayFast.packedGroup 6 0x3bce01d803d00723e72776c38b0ed53b9e27884731d6d3b3eb9e999b1781387e000829f1c3e3c5457a8ee69d2b029427a4e8f88e6516a465c48909e507260e48ece910f3bb45fa41b984623a520a0d0d3037222144438865119605047478ef30a02427487a90ff220e435418996b48a031404c7e4ef38372221ca019239009240fa776c6b917e13ba660486a9180d3b963a889f49dc73b8c946916906824932771cee322ae0cec8a24ee3867a0d1c9204ed9867a0d1c9214ed3867a0d1c8e34ecfb19e31b20e4c6b903910c663aa8318937711e44dd4df182ee0dbc04389ba9baf1b946f84a1982b6059c8ab412b82562862030c06101ee03a46eb9077210a419c827904106360d7a766c68b28c93afe5768d5b0bbd050606081409d2f012c74b4ebb83b200d275bc72d092313d4278849108ad3a7607b846b288939fe0258e9c9baf03dc6eb4e499c92430a730c33b2251050673f814093cf058473049bbafca177a046c08d26fe279c44282d7137507560ea81f91d671a343b54eaf866a0892755c0490229392639a90ba91d31cd4870422984520c5c724428ba2ae43d494892190516404a077c16701dd045601e869108ce23a2077d13d21aa3fcc917804b022a03bc233823117413a96296943b2be93a7e02e84152ce53a76027804d22853a5e026804920913a56115921c9ce7012c739423580aa08d40444e7f9cfe44e418d9154864f0c9c18a831723813a3e118822b219939fe18a83172275109e21387ba9ceb0fc41f08b55065539ce024904696e300ec5b84dfb84622e420f2cdbd03c937d66fa8c6482b3058c0b0815922551ad636286bd0d6a37ea6ecd0291f7608c46ec4e6389c6534a1b3cadd19c907c60f883670655395672a80ef01ee402272acfd901e64752073ce5520b6039c7ec40ed9cc639cc07980ed1f0539ce7f080e720bd398e07780f701d23e3a730c16702b6425a72fc05101fa022272ac0ef01d23e22729c2ff0602297c229841c9c9f1cac6dd4e4d845a3922715c1611c5539260b1965b06c93916aba82dc9c872d6c9a494149c833eac84e910f0072012c0ad84672805016e7dd913d00b6449a663c6b90d52331a71fc04920992bce1368af29c731aa45e14e3181d603c47c1441b88361572716c369105538ae0b281592265389e0ad8169213d384e346876703ea0cc26ecc46711dd36e60818dd89a6734cc19e834107ee4932699d14506760fdc8b44b9188da34ca5c0c2ad056240ea57cca99029d23d6084850e90c758dcb8a84790ab5164e2c98154884f102c1f0882a82db05b42138ee31da63b7c70987dd0c861f6430e87db15fe1f6c3ec85bf1055109e3ee87db0fb2190c7158161084e191c3248e271eda187430f85370a9a126c7ab8a0b1d62066c08b96472c5e218c7b0886f10d236e474a8589170218a45c548698c56189c5c844279c561f743ec86431f0238b430e400b82c2591c57c8869001623d42134e2d9eee14dc07b87dd0fbe38b40c98eba9c5b05840cd97f52c8d38ae73f86491ce5389e3248f729c470f9420541e9807e53220b6c1e902da102439a8f268eaf0f3c1e88cdc83d33ddc0b6c7dd0fb61d843ab86f30dd22b940b6859902ea13d432181e882db190c0b681e90de61ba427a4e1d8fb61f743204e1b8dc21bbc2654e139dc6191476c42279c26497c113921c9c2708a41169214844b08bc1188225246d033eb0f80ce93cf06e4a1e80d88b1f163c4f3405f80be2d9a1afc159067a007cbec835e92f714544bd4e0d97fa0f4c5e84e0b963a02e45e24a818a2a2a024b7c1ff035625ba704c50331c6655a701c0b92b2d2a0e1ee94eb138a5bac5414de7834606947cd41ff9fba07fa688cbfb1a222c2a110c2af04413796583813917a5377e3148b809267145431489333155376e21980349bb311d42874dd781d241f26eac45124cd276e4ed8dd516420f3c5854dd593b6375c6ea98b89baf2c1c1e68b0a9bab0f2c3ae872f102e2c2c4108b1d0f2e3754bf28b129bab2c743b786250eba0bb49ca98bb162a146c48049db85fa2c324e3c9c7074a276a6e7c7812b2937363bd934e85831d9c1604dc9a65e4bbc17b83cf2d51371612383a52b79003e028800e9b8308c401d81632c4d36f60b2816902d642f26ddc0a501560b3a6dcc1152e75367e3e898c69ab7020cc8a4917ae26245c3a7494d83c652144a68dac9a971e8c5ac4d438b465c4c315932a9a83168cb89862b309134b6857918b034e3f32695d1f72216066c8d84b8580562e12565cacb176d2d6e0ec821696a72d4c5b983cf16b5344ea498ad108ad34460c18c02997f611c6114b8d970618b45c64caf997e18a43158cae997f32fc3138cb899af1e743cc879b1ab5333e1e683d11aa132b60d0819d218132a6410864099172c5cc928c1895ff2b9457f8c68990740e48dd81a1224132062448bab8e5213ca5cbc3d12cfd2e16014830696df25043274b6585de1e74c554b5792164f3441d851896974cac28141d583aa07e2573ca0115cd2d060d681ab2191292688692ab204e06b45244b238206530c1ee819296071df43c08d4095ff606c62a4ab7a44a12b6256826b04e2403a256c4ad1fed292688692ab245a292457f4a87950e3f7c8f381ad21812a1e54381a9156d2c068109105034e47c257fc31b16452bee1ce83a316a20f3c5a04af79782) (ReplayFast.packedGroup 6 0x20841688e570016095cb00860d032e1d9c21380410325065e002866b10420b4407d82572c02183425887150016153c0cc83f1032e20345474197813e19ac3ed93651e22065c05a8df083331cb4002866b10420b4407d82572c02183425887150016153c3ed965f03320a0c40886b484af002c002866b1042395c2a7854701f6218c12b8427080e10147039770884f1d643b387db065e38fc2e742578e5a383c00282570c3203ec258800b0cd6208472b854f0a8e218c3ed965f1e220a0c213875d10225054393836f82ee0dba213c81707ee0fc421394769c1f001407d82570962031c33588211cae0b442a685470a9e1f6c40788130ed6597c1298e0f02ee585c2ef82a900e63c12707c0fb05062054393c00b0d6b3d74205425780160014335854f0a8e03ec3ed82570eb2043c30f863d0e4d095e07d80050cd6208416880cd0146151c12b86071f15095e07d80050cd6208416880cd0146095c3ed88130df21c4c70a400b800a19ac41082d10a9e151c07d88630a9a14dc148829705120a74869840107d60ff41db800b013e580424d84b10c1a58640cb935502421ad40ac8e0f0dce1d64bb99771102e26fc1344e0f8fb6154440686f880170014335882107fa0fac200854d0a9e03ec14e82890522151c43185371d22126c2588f490d121b9c3ac80012ee65dc435a8817000626fc70781610016239c7564f498fb61cb437c4e91800a19ac41087f901f60b442a3861f019a126431e8606951f1f6c39681988e4f5cdc30f8607310a1b8c37b80a314c65a5c066807f1c7d06669b2819884d30034b9c80012802239c70788cd1e923bc47978e91062e5ad207dc0050a9e19ac3ed88770d121eac4108269151e583407d855107ea1c9c38a89fa8e4f1eac7b940fb90ee2a3cb0683cb04d2001433594d5104258b416885470a9e4d54393996f0f561a243ed81ff1f2e1c5430c952707be3f2c07d869f08a2297c7cdcb07161a2c24c2c8b1e9f2f09a400288770cd62a3cb068547103a187c1fa8ef50c0d2a3e00288771f2e19ac3d5881d102a2a3a7cbc54d0e2a398c26584d729a53e2e40e861e9f13430c4b7c1ad1fc107fe4b781ff1bce3f0c8514269800a19ac43b87f907d609a27c2c2b521513e0e7e481a7215509a6b06854d29a6135c27182690f562a3a75bc1a903563eaa72bc0872c79385631e861e9c1f00047378e6702ce239a547d8bb0c3d21de41081c8892b51a470c8e571c1e066c70a40059046125400288770e9a1d6c3d58293151e5c5499d8eb730521224beb487790421f6c39684951dca0014a93966d10ee122438a996d0df2177c12980831f03084c7bed841039121de16889ef10ee03327bcc1ab1fa53dde8f78fe5034a464224ac0050e5a1f6c772882105a2125424487152c6265b426786f90bbe10cc12b8253010601bc01a96c330824cec7e598e89edb3efc0d390a0892b2084168800513de3db47b9874d0eb620443d58293151e4cec75b98290dc61254be380e296c32d1c5cc83a116c13dce4f782d10e5a55aca9383f5053e3bd45aa996d137613d4071802d2c093db641089ef000a3db43a6875b0f560a4c547933b082e60a27b8d1d90e6a48127b6c00507d655aa4e8c6bb0d662e724ddc72d2cf660a2002c821000a3b9440a8f5d0e5a1f6cb3689d109121c5437c82890506102c0bb8e8f137613ca4e8c2d113de033424a97b909e60a7414a89d11d1d0016410800509123c7c35fc4d71ec100164108f5d000a05dc1fe8e8f1b4e534c02d40058d7e18f440e86251eba16840028f0f9b4e3d7a002c821000a0a162748f60800b18f41db81931eba0ffc2d08625103a3d7cbf4882113de37641428f0f00090fe61fc83ec800b1cb4279881528f6056429b82650e6a017400282b121150a16772872d0fb60a142718f61a9a607227afcf611ebd3d8e4df8cda9ec32c3c27e8b169ebf2c5458b8b0f28262c7a7aec679104204727add0e9034646727acc1a7205d3d5e06380c901ad3d5604f83c69ea7059c9c24f4d805607da153c6e10de20a9a7a5c283052a1be27a3c6e10de20a9279dc0d701993ce687f819b23513c8619781f69deb1b8caa145ad8dbe16b26d3cef51b4e431a77ad82b035606a47d74da79dea3f925cfc6b90d62369a4f3d7e90e6a22c69028f21236d05664f3815885331f6cc2d405baea22e7a002ce410e6a08bc16e88b31162213402d804b10864dac233800528f2443a02dc05b22610a1614282989e6715242684f3183423f82793d60d0e5e63aa790c19b22313c7e38a84cc9e3b069c7c94f1ba41e497418b90e29e2f0c1401a4f15a2aa4a141a3923e9e230a6c9b04f0f8dc6619a689c7db1a263adcc74961a9e1b2e143b54f0ba4421a449564d3d8d621ae469e4f09976e0e845e34f0797ea307c1ce8bc49e0b00d42ce841c91d305840b388e89def05840b390f4864f0c9c85b90bd062642fa72acef71caa43fc18b92209d673acc8614ba182c62e8277bce55062a0c4c86a4eb3a3be0c5c8e1488b82ce222a72ad21921ea0c6c9434e41807600fc01c8fa89c7f07dcb078eb29bb3395477b48ef809e38fa0acc1592122057485e428b845a23ba077c04f009645ca002c22f0e6a0a2c72080ef1bb208a418b826d000a1b0c5b84a199432056c0b3873522993bfe026804b2251395607a8e549def395407c80f11fc1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6a408c05d082e13ca35fc08d211506e60dc94028d4f38e45e04591a53608a4918454f860600d22a3c09f070a063a2a2c1a9223114062578ad3087104ae063812b0999139e0eb8212899b1c5414486f888e72fdc5d983a517cd0ad615a9182881f2a3c870831321950fe607a8e30822304442dc43ed80a259b404e812a864f06840d1901e85231c54152410d8dd61b7c086810505210c5e18b835e84ff49f413f80eb21150886075822085233b24a9e427f9f7e49f2076c0cd053a5ee206cc2912ffd02a623c850e8017002c13f4061aeb639c2016c3f907da3a449394005800a1cb46f8882110460b4472b8f5d005a11e428785df091205dc03094a90152064cbb093c307be3afcb0683ff070e5e1410b840f2faa038c27c40a990423d7400280ed0152584c7e540a981b20f84002882110463d7407682d11cae02a4c20821300564d347e540a9800a2084016882308f2177c0bb80ed1cae0b446f880d910223d740308ebf0e5a02a44cb854f269a133206cc82100c20362076c82100c20fac06cd60d0391018641086bf005b1cb4030802d01b2064c9e180ed07be1224b0697c081b3208c4108e5705a21cb4b7b8493298613bccb6952707c21eacbc2859101b260ca076c8231042395c168881d1be2064cbb0861f07be3b94b0689bb042e03669f6825b2a5900b60028df100c23f347ae88231042395c168872d0fb600b40cc80ed091251dc27782a902ee3afc06c83e11022038c15f85171709066629298f481db001440e8df11eba01847e6802d10462084168861f1dca03641f089bb07be0f841e5881d03fe610473a8f9a81b300147ae80611f9a00b40ff88212c1a016a016c8231042395c168881d1be21cb41fe83ff07d6583440b8ee70eba1d6c01698f507920cc406c848909de07d4019978481b31cb440b87590eb61d34b06861f13761574793933b0dee13ba030cdf11eba208c4108e5705a214dc40e872d000a1f6c3ff863d102a203c03097af024a064cbb093c306e20664193849b09120afc3aa82ed024e0bf4273819103e613cc04584731d1e58140ab817704260aac266854d1de603b47f08fd9150e39541ec850111c6239446f885b01b2151435e86c518d9151642092390096412a266cda71fc10c9e16881250c4a16844e38f0e833318f46f880610326208c41082d1000a049440787db070a066415fc2bf0a9e151c2a68e1b0ed50afe7728f328333001431e8df100c25d84411882103260b440928f5d07fe5ebc1fe838706e22054312881d0e5a1f6c3ff85a1138e3b9438b86f90e36398c167821b02b23d7c2a2947a828313a415f86a680c30664002882310420b4472b8df11eba21dc0bb8815081605c40ab863d0a6e207439687db099a153430f849b0a2e4e8444384e9137e0c9c03081411bb607fa443c4891d2913360cc8005104620841688e571be23d7443b8177102a102c0b881570c7a14dc40e872d0fb63b94266849b0912145c9d08e9509d23f2ca83934d095e022c869832700c205040dc888712fa1b0c35d8c6c910f42040cf9056864f0c9c4434fcb83fe3f8274ac72d29a63f2a266c2d10c4a168474a419987fe21dc0378085101e205431e8df11eba208c4108e5705a2207439680050fb63f3c27489bf0332153c2a3854d0c3e1dac2668ddbaa0e597a266c8231042395c3968fa903925344c20419989c626fc27485a11bb61334a83934d059e0662266c4d1099a592c2a484152f7a5bec05781d92d8600d27e7c8211ec1376e3128dda90ef208441185df29aa21da7e5c4f32c2607fc02d4e9581a607fc7af4ddb81a63f3c6ed8f5e9a275d84a3a8191144e3a52054c5171a2500b69f9872d1fba038c408802d005602a4109996d2c0a13ba0ccc02d005606624ddc72d0fb63b9c7e580e30dc600b4cb6978513753f7640b87590fb64fcc7ee98b49fc32c7435c8b189fbb1b947e54fd997e22fb45fb8beb17ca1a043bb950f0faa552a7e7cf5f1f6748144fad119034e40ca296ce7323c644d48318fe504620cf43f5852c89cf56b427396130aa21b8400089f5083e132c4e34f6d963621ce3548b188a8b3e147b88f6d1db20f5c47188730a8a5c0486f4eada4da3ab48ec4fa19f9e3ecc7d081ab21c53f3e8e88fd9035a42ea7e6d6130e5a13d4a3b942c96671aa45994fc3af464f0a7e0cb5506613efe8bc929b24aa422c393c15d0e4d3ece0d381a920050c4637283109f530b3cb7d8310891f123c0574f7985fa54727bbc3fd066139267bb8e49203e06748d64e49833e3de24b7ceb712de39227ced34916b60cc27c2cf7323b10dbe72b836e9d7f0f7c9f68ebf08150ad67c282b5033a3e827cbcbb505ae2f327c5c19b034e3f3a78ecf1d20853dce80681a721d93d2637086ef098d3c0e37086ef099d145e28b832e9d93153465a4ddb8e6a5fa2245c48b1bb63c1228bc51706553ab60d5900c9d230acc91d49c78bea187a4d9c9c7136504ae3b387650255383e0d191909c0f297c1974df19042208c2eb4d11ac4a13d2547cf1b06360c5490648ef80e601bc2ec4863865e0cac3b38f108e4f0d0411046b59e063b22002c8230009109e02588ee84af0bfc198422ba3ee464489a91e3067a3442002c0051042175a0ccc2132c09065e118822f0456483207dc6b30d7631aa005d479216a06747d74005800a19ac2a7854701f6) (ReplayFast.packedGroup 6 0x658c415459f87d610041fe800f0ff213643448195039258a43ac876708f258dc00086e70eca1bc4344868d0ea21ecc2df88210c3a605cce299690b3e10a426d82cf04363a5c23386b51dd221c61e683d3179d06561f5800f0ff25f94985819510551f1e7298dfe8ec3069c8034103820602a226cc4d9001e1fe4a79882a8de764dc63c4547891260a226cc00f0ff216fc311861d091a1ea43e3852b0fba13642e4930b0c7221d42a885473066063c21c80a52cc213d22c4c6a91835160651c98d9144115fe16b8ca089b3003c3fc85bf0c4615fcc0b861d0fba12e43e387a90a5621d4c2d85512d4213644e6457f801e1fe42df930b0c3914be58e8b21161a0824585400f801e007e4ca81c8801f003cbab930f0b7e1ea400789951042009c41284010f8e007c29789e7013e5d845258fd48a5f27d400f452d8f123d72293d53b1e2d07960b081e48863067c6f343cd879a2b72162c5270861029e05382c489a73d8c49f41f1878207c2255c1611c4d0d0e2e28a7e828f1d240a3430d8e92378217dc77b337504d6128996482031c0409a40fb8ef6569a023c7dd14c900463ef8342801f172400785cb0f9a0fac2008001007e3b747918f351ea208bc0b384670022000c08184db01523d9424d810080233c8c1178001007e1a240238e510562012407d95da801f00442df8995104210043e3930f104a1ea40078581003e3f54005966d045739ec5c68ede803f2c5458d8b21163e2c444388fd8801f4c3c2e58011001e087426d84df104210041f587cd0f521ecc2cf87610a5e59b400f95ad0015007e438822a8023134c4ca840107d61f343d485c90f660c3417d801f002223d2115cec515e2460495192cf01ea3cca008c4bd09565c5408489951eda00443ef83b7099a5f8c26c93a31ebd004625e84ab02122a3c69597e9002213645cd84cc8023265407d822f02b24c3c2b0842704563ba407a801100d60cf4476916f131645d217dc5cb0b121bccbe2814e803f4c3c4ca801f080220843e383eb0f9a158479280e70b7e1ea417d8ea5001615fc7ea401f89361004073930f09a620843e383eb0f9a1ea42b089b91e4a007c29688711d4a002c2bf887490e32c545908629162d14b62b0930f0f9a126c200882109f61ecc2d0815901ce064c4dc8871001608bc6e08b0d16423e2c1e7888a89a726543e6930f0b921ecc2c384dd09a614b408488f5097a39743ef84cc9cbb10041f58e5c9fb31e64a784e5d899a064c7b68b9b97363972296c995261e161c2c18625104210041f585bf0f9a20942968b1516362c8458f8b1116161e84a78452d82b214b22a3c76b0aa2151a7eac87503250bee5908b15162e18a45878b2116222c5458d871d0f320bea266d7b909993e2e58a8b17164218a458b8b4b16411bce37486f309f1040602781009eeb01742774f59966a2c9c1048b2490bb1074738485b81d6036c42e82dc803f40e4847885b003d26e6806915121da26e48394f25a0c6431c89a8fe5137326e44b4493f8dde24fa757ceaf032d21d63ef957690e3431c7f29063226a25a442dc87110ea213442d985d05ae57d2752d47b1f0a3c746fb822f00920ac423080db287629d47d790f902ce3a92008d15b20f243e494b801125453bdeb3981d72c093b2e19e833b2291007e89092a32302007c9674af1a3f244dc8f28af12191370683c808d202d0046230801090b30abc7fd452d884e3e14073947b045e14b46fb8f1d08c20ac406d8ea510b2405c6e08fae8a5b4804230852c899b13349a640d78912035a762cf8b24c13a0e32084932fbd397672e8e831d8a2bc47654cc7a43a4a4c9518691198d35ce90591fd198d23a64748ef6858b0b149b6435b86b63c946ca83cd1ae53c961ad8d0c9bef3d6488a4deda9c24ce49bb9692852f0a5c9a9807f03e937767ba87351e49331e6ee95df1bda37da5cfcb9f198d3f3e3dd97d72c261224a2a4d638412358a7e6c68b0d121bbc37397c09f975f5cb4a96129e1f3c3c8db4fbf8e6a40ca6efc6df0dca0b2a5cdce7b171b066c75c4869971a2e6c4348b8a971b2e344348dde9f571cd48764f9b81ea03a483a4f93a58246ec0cf920a9c1f3e4c70790c7033e42d2707cf930352383a7c9d10323de066c8d64f8ba2a649d457890ee9f07059c0ad915a9ebf4c94a8383989ebb582cca795aa9e670cf44454f31963e2c34582937516413c6e135826f1fa93c5e5aa821b05fe0cb2787c73523413bb65468da69dcf2c3c58f8b091642373458d4ec987160f924d7cc81135d3afe8a78da686273afc88190f90626435a75fc1a932fa4a2a75dc16121f13a565e78add17993a4616b8b3293eb3e1439a89f51ee139d688790411d564352738ca5f079260d478b4e39807651c2718c0572f76114475d4df18e3a335c4b2c9650e6d1bf637e8703178108fe66b823e96672ccc5e045178a2e07ea6edd0431f26068482b4da98056075c4c04cb5a64a541c1ca49af891232d44d784d08b23164488c4d918206530a663d5cd1b51221e443900c977328fcb784ad38c3e188c2928606951f027c0c98571031d26ee6c8839f1a7125f66638bc087f32ee41d18c1081cf0fe4073401b8902006a472cf83033a066c7d148e391c642c47c5918c91c7238c7c5819d1f55238e79890c291bf209430f4887a4da485457a927690ef2224776440f881e)) (q (ReplayFast.packedGroup 6 0xf74312882b09ba08fc26b89d504825b8c3f18b4b337108fe2fd8444819f20ac249813b09c20f941c6818d105613ec3ee862509ba135c06796e31b4e2c1ccdc8e910ca504ee11f813b15ba17f441593e519ee2d6420582e105ce0b54c3795850d7e3c7c146832d06ed1afe67b8add0c4a0ddc66280990f9e1e9c50c88ec89c35a1c2ff413b847e102c09d93e50a0e05e451f413b9056102c17082650fba2a644dc963b0926563c238968730de17fcac28da709ba64fcb7193472f2e04ea11fca6b047e2b742fe8715098e1f7478f966d2c620fd441584e12bee13cc7458ec9065e4f941fa833504ff575439a827e8b2300cc189423f94d620ac3d98add0bfa0fd41e587eb0dbe08fc49893e50b22369c35f84e919b11afe6ec81591ee2574c39a86bf1f7d164636f97d7053613cc02e8b590b22218eaea85459ee21cd42a2423fa7ca08fa189c1f7053d08fe5358add0fd620ac27085fd07ea1f7418983e515e208fa189d83308761b7c41587b316b20a6c43183128fd729ac41584e115ba17f431283f50796346c49893652f361ca40ed87eb0a0666e23f5ccc5133a26644a788370fd636c43548c6e9a37346c152825107c9346ec19843b10561ecc5ac8a8d2c02027c017807f1c0e07dc189c591062632761d383ad17cd0c4e7b8831317ed16467b895d30e6a1642535c82b2d0e1f7464e8715091a17fc26e8a6b2c620f9264ec82b2d0e26e46d38493079617fc26f84dd09ae32744988cd9adc63b9a64ec3e51bba2bc6c37832e93730424b0044e18a4a11121bbc00706ee26e41d08c2286ef338c43883a119b10c2e9d0830b1a520ddc27083ab003a346a270c01d19390c2e3e98bc715e2347c6c38d931b021e6cb8985130b46078c4cd84e10616486a578c39d17ed23b610c88ed09fa2bc266ccadf19b12bc67718c0e943337c427e8e0c92ef0b5456e8625173e13f43294699abaa25dc1378af11fc908fe39882ab104a2d6456e8265053e377419a84e92dc6089473f8dd9047e353434c82251cfe376481b8039143247348f08341226508fe1128e7f1bb208fc34cc46d1ee2574c0b486992e1d08fe6ec8add0c4a40dc01c8a19047e1cd48eb4a19aba6286439a970f08c24b5a4bbd03704de25da50ece27143a574c8e24a1d9402192c78d4977aba6475a3f5c3772725164696f92d30b2214f488c44cf8e2210e426746a78fd6220a329c6fd1be10236329899f1076023471386a68fc70f2c6928977143a2f246aa98c30fc6371a6aacd890b46360a4bbc71d1aaa25dc6c285a31af9355638e897732e134966ab8d250dfa140c9d28d549ca340547de83411ff9389e713900b04e2484a713c26f04d63fd26fecdfd01ea03a48384dfda3ae03ac8304de1a4e248a46f0826b254d37ee965864723ed34668c0834724b50d9e1b38bce827748ac954916d24a204ec8854007959a001c68c4de1a2d6493c9539109027648a26e8c62b1ac330dca8f8c4e9aaf355c2d18d60943b37442d18de28d3300e434c8a1c9abf05ac6fd4d55acfa32549ba8d469a4b357c2d18d5499af0574899465399ae201a1bbc7790eee1dec69241b986ee039c2138de1011a11b40dc91cf225a194c82e41b982d206e2329d1e902be4bc2046c65320fe4a24935901d02ce02326f3c6b91895378678386b9310137761708251318a0a7a547ca8f0356481a598cb311655167e2cf8b7e9b9711d4238841c8b0f1c342c34dc18df25ee48ff4db19b9636c46d68dfc9967267c41d8999106e59f498e8cb289cf08dc2734c85875e3212695cce31a522f9c1d58bb69a530e841d28bb299ef4b2c963864b23ed338e6718c20850f1f742ff8add0dd60a1cb124a21944231e2667d6af013e3caa2f8c71d31c217c25cdd7b51b4d14b6976960b0dc61b7c296970911e92a463eb8a90971b168ca6249638e3a258a5c0c4930c0906fe7c181bf22690cb6c37832c96bb4af48f7864725812d6695e91ef0c964ae256ecb5915ba191c32492de96b3481c905864524092bc6325903295bb4b8432592e2958b14947418600850f0a1c77a4a8fa06e5ed48dc4a7f98f6308c607812f188922de45b8bac8f8f026429587c694cb2f4c5e6812f179d28865ae8c20937b000408a88e71de126e668794371b2d262e8d9910d0342409a051d61301a24c4405184f491f73c74831485991f6216415682b11f0d216642c8f8c91f723ec0d0898b055a0ac4829498ba0aa0abc8cb48fb97024374157903c91db33dc6678d7a916f2dfc5b4812f16b111564ce894f08aa4bf2067c109019d21b638682472589210623380008e0b1dd43b98d288b83014402b84f08b7b1fa456287e68b3f2ce45a88b73002e2e8a2c3c7051781160e01598f889b30bbc47d4429889e00d2194c5bd0b820ca214bc6ff27f5065637f886d2d21003e1ff84d90ea2003cb0887f9000200fc3ac86e70eca1d9c3af83fd08020fac2cf977f2ee206544748587052e20acb608817137a064c30e858309360ed4ac285371d5e0754134429787fa13643ac876707d6003c3fc859f032a161c3a8961108025dc4474977f0eca1a342b085bf1042187431198171c3665a46ee8b49013e10a4089829709a60cc407e94c32c263abc15582651082012c7468e930c9204fa420c003000200fc41a884110de22dcb9d82dd1d0d161eb0887590dce161c73688171c36) (q (ReplayFast.packedGroup 6 0x1141f8843d15ca3e4c90592e323024a8c58989a701ea169c116820081834f9402281bf0372369c1c788692302482c971912102b64dfc441888510de21944b485a3018106e60df8add16ba01144dc84b7021208d411c81b8846b2b745ae83f107ea2c8c11a823995ca0af211ac43d10d20d6c8c0920b25c644849518f9b0b5616bc14541bf808a19020dcc14115ba2d7428381b9105610143d981bf02f2022411a821d0472331c6b98ecb06c6232443283770c8e448422f9180837306e4205443da50649fc32391d8871f40e481b86471fc90dde94f911d08be45f21add28325c64a8c89092d5062a14f4726408d87a24cfa022c0451c1e01140468a2f06ed0c2e6f497de850f0a1c5988779003a2d7c596839d16890a1e5b38b4f073a2cda0dcc32d105502360228e0f008a1f74046882b037210143e187c906da5754b38822f0e6a3c3c7b8917922324b7c255804b08da1ada0dcc82b008a5a1c5c0408d808a124cbef84fb16262c846a18b10808b0114046838f03720a1c56e83f10bfa0c2c0c6818b2dd600d42228da686170a1c202882515ba17f4c19830b06b50a1ebf18da683730e3c0468045329e1c4c3a98405050e06e4213c86316b106e626b994f0e9a209426e81b8871f109c0c5818d011a2a941c78825008a10141f887cb2dd65b5450f80350a625e8c9ef8625087a2d64222843b143a2cd46539861165111163ee966d2f6a1c44ca884c70dda656a21ec18b031a0fc4b7580352f461f2c29893df143e5b54202994b154a209426e84df09ae4ea430a841d160e10f4ca884e7174a3782213c37701190e3e022808d329e1d540208377904a14ba046c045011a2d6420295d50a8a023456e85fb0fba20ac02287c30f921dac1f88cf706d638b42028b59084e0ddcb75838f096a1cc416593a9042e13a434f437786ee033a213c08d15ba17ec3ee882b008a1f0c3e4876b07e233dc20284b5077a59b409dcb3d053d0236022813b2fc6369c046842710550cb6285832c884f0da40c5818d092610141f887c32dd600d429897a31b96137c26e85b909ae4ea4285869f096a3b9a046c13b008a02345ae83f11c5a66840a08377884e0dda046c04510560da42fd87dd011904ee0228493027612b42fd882b088a1172256c5ff0ed2010222ec18b031a124c2fd84dd09ae4ed421e841d006a0fc4b75413b808a04ec4158da7021226e4196c5070b710af690581a9224104ee02283f1027620aa0a0cdfb259d04ee1b487dd027612d41de80a508ba063a09dc7dd1bf64b3c2fd808d88ba1f0c3e48f0d031d0116046882502762b742fe8045057a102c8a7843b065a2a940c6818b2dd600d475f8add095a52e4398875d12ee05046ea44ad896a33da196c08d0276011415e840b1d7e0cb221dc711311d0cb604688250276011415e840b05aa33dc56e8b59095a1894c1984bd315a10ec1968ba316fe2ae44488b72865b1c74196899d16a624b46df44bd81322c3457d8f59116d12b61858adc857b2b742fe882507960fd415e83dd30660c2c25e835b895a0d6cc5644bd95ba18945ac88b71eb2140c4cc9305097a62b4bda8698897b02645868a450d722bda15ec3f52baa2d644128545057912b65ac817b2f6a1a646538a8e857b0af4583435b9736369cae4808102490c2e2fd93de808b04ec04688250fba653c389966509d61d54185840b2b0a0ba41708cf72f2e369c141960126c60d6c00380451b850c2e275994f0e9a2d6441283f52baa151439a805b2f760cd472a941f169904ee09d808d08160b5424984fb061612b4552818d03165bac01a85312f46372c31284dd09ae58ecc56874d0d3e194a256c8251d7e14ba196d8e32e262e22185c08d104a124cca7874d0ea617fc26e84d703731a7c0e4413b8926023409d81b92fc60f7455283cb092613ec412832d0bfe1d4c6d387fd0df60c2c3158b1286172c1c3928809133a24b4185432dafc60f7455283cb092613ec41287dd0c4a17ec26e8a430df61fbc43b8791100e26744968da706172c1c3928737057b0b5c5e086b9166906e6ca787130ea64d941fa84dd050d04ee249808d02765f8c249882530660f941858da7116e3d640dc8dd116ba17fc02d83f5095a1d6c39593fc837360cc18583e52fc64f941e584fb0c4a137c26e84d70372016c15e86a283730aac45b8503133e016c41d86951bda1a8c9bb81b88617582c3c4971d29c904eeca787130ea60fd414384dd1a6a0f92046c08d065a33dc205882b02760c2c25e8ebf096b12d458344bdb0de52e225acba51641109e57d8b4307562d9a1bbcb27079e2c92185c13b011a2b745ac882b065a102c67b85fb088a3afccd0830b13b60cba196c08d07ea57544158add065a0e2c1ee813b079618945ac8545160e0ddc4ba873505ae2cac59c8b371966140a1bbc7a71d210cb609d808d07ea0f2c56e862516b205ec4318f30847f59b46d3408d9056124c270808d0276135c26e86251056102c16a84fb2dc63afc3298b20819f2ebc4698b38811b0fd4249882b09c204ecbf18da7027613ec06783dd0c4a20ac26e823f09ae137c15583770dca1c5c25a84bd059a142c283937715c2039c41593e5079605ec19696e302b205e4044821d011a2ce463e833331862da2046c3cb0dfa109c6f8808d13a22ccc3f18835140a0924ba5437782f604ec27d83cb019e) (ReplayFast.packedGroup 6 0xe8c53d4a938f261dbc01b49a5934a363235fc6bf0a362a4a57dc3a719091afe35f93f894b75e4c0fb4a1d94b628724ddcaf71376347a57bc3a9073e0eb464f4af1933a26645ab899e947f16843e748d3947e234c1d68c928acf159c2b991628be3146c2f84ae5817204e42d28fac95c343e48f181a7202d2b763aa9894958b5fc40cf81ab1f8d2b06808944723b52ae6005838328f52ac667f86b11a012a3e9e6981893a31e6c4e84a71b27a5db2535c7a3012529963b7939494b70eb41d78c88948b5bb480c4a43ab865684ac88ca2947f35141d48ccc943b34c41d48cb694331cac16742e985d26562502c2130d4126169f5932f1309276e48a986c93a31e4c3ce8d5c93770e7c1d18c90934f1ca422696e2841f083cbf949a59ac637aa4c9d4dd136925de95a92b10ad645824b4c3cf0f3a0bdc1d384a692530e9c37f93af0292244e4cc8837262523de9ac88f6894f37249c184a692231de43bb8d7c86fb15ac2b3917486f7060c1bd837c91db060c2f586cd0bd92386a7f8a5b10f91a1641788e08bd71f944c393eb030617b42f586db0e924b1228ec6850a3a25ca472c7292fe52326b75892891271e8c42f48918932125c0a1803490ef1e0409c8e6912e521be28d8cbc90cb1dec6cf48638ef61ddc69b460180261802329c8e50ca521666fb9200906b5614558950d2c1d20263d182f712e5201e4d28edc8fdf5de476347eb80161fe40ff47e3877e5702393c20f2cd11b8e1168e448d8f2094c0b46bf8d921fa2046ca71260e023235bd41d13265a42353cee11cfa069c71a46999a5a32b47ef819b1f4d19fe30897aa8ca742f47ed81a1230d18165808b411fce06a47d845cd8baa174c52345af81d61c9a159c2b1056648f22d3d1a3201e0684877459fa71603722b2c60f25c915568d390fb03424062185c60f061515163bb92fa8a5b404487881a1234903b629680ed01a514b626284cc88375e1499d841a89d70e641e444e790b24392270c7dd0dc61bac2469812897b12ac71590c48743317460b83a117d912de000841f1c3502be13080ae895b2974302423f847e12b2133cfa504ce3faa256cd990b56368223ac4750b56168c69744759a4616a46934473adb6556222fca6517bd1176000841f1e051116128970c885b1d443ac87ce882f49ec95b9031236a445c94c86c72b3617321c7c1bf08e50dde16496fb00aa011a15ec4ef25f213c2145d227254a408c57a92c2850f49bc84182af249505b625d816d2cbd08fe2d485a31b3506fe784839d0756308204bc045012e2bfc3208f7e812f011444480970ea21b843fe838f1e85025e022940b0002107cce28097037e3d24bf18f02837f3d0c44487670ea21d943af875915821b843fe8b931b4e06fc3e78369050d06fe3b387510eca1d7c3ac8ac105163dea04bc001083e1d4437087fd0eb2025c7a48f030192141c41585b90f9d025ea0587510eb21b843fe8ccf112620aa022c04501d206fc57f8045012e08fc0df8417031a062cbd1803509260c0ca5398fd162e55146338c3b10962fba0dfc097008a4b0415e8b1680c7018c22281be82770f7417094eb0276102a11fc097047e0ddc20bd87b15fd0dde022823f012e3e4c58b423f8326011404b84930bfe14cc20b41bb830646b204bc045012e03a641298fc812f19040228097037603a43ee966d1c922c5a0ddca2f0c8103a604b80450c822b145c0853302aa31a46338c49183230ec1c7905906ed025e9f28045047e025c274961309be03a495e91ef22ca4ae480f92b308d203dc2b681bb170632c449580b9122103a658b842d18cd025e11f804518d2319c58b8bbf0fa60ebc95e91ef1e8242040b480e9037a220ca1d93ff01b6516404b8912888b018c1d683af191910b61d78bbe882f3bb458b423f882e0114505823f162d105e9f280450c4a105c216950d079631a46338c0518c21ddcc76442d885a4af47a0916506ee31a46338b1718922fbc3ce8565087b1bfc42f442d98ce2c5c1d68bee882f05ec022813f18d2319c58b930318310e3e6338b17074e30621b9cb6106e626ea1bbd2bd23de05a48f79165210203a435381bc86e72d841d383ad1a390bae175840a86b710b44d74235874e05220dfcb4707562cba031ccc117320ea469c4045808a018c41281bf16ba2b741ad84171c920e3c43492e306e619fc976878906ee155411a86df0eb609c491a93fd00b5105e56e88250a5a2b941b9cf9325c60a2e14585ab0b462e221adc1bf00c601141b9838f082e0d6c6d3886886b72d7441292d524164b8c0d5855706b5105e56e847506ee4f0c21c437788ea582c976850f00ba105c36f967886e706fc56e8b5d00c6209402297150a5a2b9415e92d525c60d6e890853d05170a2c5be411782be045a145c5a916e908e678881b9821206e49884235966a16a4596414189d601d208bc16b225503d66fe91d720c247848998727239903060b3815b22b1018e02280c1037e018c1fa840502822d745728f9323764a8c8908373062a2c34c658b0880c703040df804500c65af45728f9316ba10f48dd920b22424a8c07a8117062a5fda100c59f175d018e060804500c606fc1fa840502822b947c9918125460cf458541b9aa0e587a031c0c1008a06fc5ae81b902822b947c9843d2376482c8c08b2106e6018c58683d32db62c1a0dcc1bf0182)))) (q (q (ReplayFast.packedGroup 6 0xddc3f5882a8dfb0f14415437780321bf442d83c90ff25fa424983c90ff25f7c1f5961312d60ddc46b496b8e62235e22f82d704a5216e3ee8e0f10561fd4308973701a200ac01480a114a6072237ec019092620ac1e294551c451616bfc8b588a931e245c49974895f16142a4419f895e2bdc0cf81a9215112be8e890e30336466208bc64b311a43aa060c1170182335c8f043ed8d121f7424995ae84ff00b413f8bd8844f089c60f434d801e001218bce0b18610b0e875919f0342402a129cbb717922ed41048bc4844f060c62d40438c3a0194b2f403b820a642200cc193003e190440e8813102a00640da84012a7204742048407007614b402180ff044e0a7c2228f4d01c5010e0c980190802101c01d801f0c82207440a84090a5a04740da8043044f05a459a8b6f0c8218943de8c650dfa1cd45a5898909ae534c3794043aa72064c1328043204a376cc0f82b1045a216a021c0430c3d074639a92b8807700642038409003e04749f495390802190440a8813103a38740c98105136e0fb446b81d12ffa05a401581f300760194b9882c30c3a18c201dd5392ffa00ac0f981052a0e56cc0c983ed0372597c2578557032e00ea0e8c019081254e420081d10d1a1b84378978683a3006400f8e1d020a26dc2038409023a4fa42008641102a204c40e896b03a235acc09834d0536089c02e855683a319040c98e1d020a26dc1f688d7023a54e424480c71e2226041298ba532b6155c0e84227844e185418b92ca974b031c08281c300de54e40c98cb703a307445d2496b8032102400f8641102a204c0c98e1d020a26dc0e1806f023a100440e861d0c3e597c25d80c704a60d3465b828988a2072200cc01f0c82001414483ff032607fc14483ff003e1904409881d1c3a064c707844d0031226e14a81071c3a604c2448f4a8513007c3208005051113167328ec103363a8a1a6c4c52c265f5c3dd871512d632cc1a644c59c3a13cc66d889b09890a2600f86411026203c0c98289056a072434f8cc189ae1cd4471444d80ca18744034289889a007c320881d10260f2470e864103921a247318288898b1224c09444d832607fc00f8641102a204c2269613013a03f43dd844504a22602226c01f0c82205420596bd003e1904409880f103a38740c981c90d1265bc707861d0c3e131425d8c812f7211342288ef7196f167401a8d692da132ce22296f2974b1874016845e83a3074404a48d791ae0b3c12e97fc8077064c30e8ba50075327e2d68ef509e514b664f852c996339ec75c81a31e890fe661a8c1117fa0fe4ade4b5f982208245fe43d188be29fc1e983d117f5006600c861e96832d7c5a04cad8f26573c3df4761a1ce1d848e94bb99772475a2d9c02d24e64944915916d210e4b2c07585b28c2f185c388983099470954a834c9399263c548af834124892d3687f901b034e47aa57dd6fb15f5100e5a684028aff15fc6794c9f993e06940d690aa993f3e8c0d18fc899273c5419e833b2281324676c8ecb22b52b061fe84071b4d058e0b181671d75058e8f18163218d04568de811523a508de11b809495672b04c068ab2868f425c86c834721e52ace55991da96bf0ab45af4c8da48a498c157907a968f05ac0b191009657578c5a38b2a89d70fac2754c899ff2436c0d391c889571f7cc4d415f8956057a642cb530f7a2b025dcd0eb034e402a270c6ef09c12bf65dc840a853b2bf47eb428985120a7437c4631a2064a2ccbe86308077440c93692a921024af48d6803b02ca012407582b11f3211b4aa444298b8210a42784ba59e1e068c7d5911889a31344bfd8fcb30492cde80f8b372359293e2cb80570f5e59ac5274afb84a22bec1514ba38f261e646b740d7abee035a5c1d94f03ee2e0a5cdc64b173344740cd91b897271c4c38897b4862f447494f9233062e45f25c4cee50af92e0eb1295c8897b027c9a697b52c1654920afce2b097a057c8484b5788d611b423392d085030a048ef440d8a4610349f84b4d969a3eb40ce90b2969b069c0cd8fd095fb2bf47cf819d214d2bf60d3819b1f892bde5ab918495cf2d34573428185023acc57b8d3e95f756049c482c895ef1ef490141e583ca36f457e49bb9d1634420b4c9bb15ee2bea08bc169022d2d9e5b3912c970359847d44afda3c2058c0b390c488d311a42828afd0b6d2d865b0926a96a72d4c8f64b6fa35640740d0910095cf3ce48f54acb9cc244aa145c28b15ce2b2a174d60105d25ed2599cb331d6e3e22559cab321792d9e84c81a71f6d0446088840a96c34a248b1907f0b5e491a5afc2b120d12d66afb859a969746a487f81a12035099e133826d23292cce87f8b4b16652d5e0d190ba83a307446d44b45821e2d125a9d101034e40725a7caf114f12d365a6819f035242c25a6d18d0346430a5a5c1a7203516de23485b6968f191c32291ea8c634abc3188cd2968b095438985ad1dea1be25a1d2bf0ada459a5a0d6ef20dd006608380192cbd2cde0d09102966b438c80181a12331010e38a804282ef05dc2ec4b33a40a1fe48f545638ac661da598c1e30e1209ea11fc23f0172329a553cd4f16dd168e46285a3154d29ee53d8998965f4b642b69178956b16a455a4b2da23a481c0d3903696574aec32591f096530b5c0ca4b278972238a480c51b0c4e2402592c77515692c8e35b94629603) (q (ReplayFast.packedGroup 6 0x27c41ab8a2883ab44bc7dc819d224905a60b487970f3a31ea0b4cc0b0f26303a073d77d1c323b1c0d68e5a815b02b42fe81908157001c05587670de205a41c8840102d202ac3b386f1000e0e441dc87df03e6271c25b84df0dce1d642fa981710560ffc16787510eca56140ea83fd032e51d407384df0a6e126c000841f0eca1d4431f84d70a16141c11b8e570ab508de04493cf02ae5dec4de41f388025c420b4c0ab000e38a400380ab0ea21d643b287df07063cac0ea8001083e66dcbbe8ece822b0fdc6d340ab815617d400381f3103a05a49f4811527864efc55281b528ea18943f887f5150638244cf883b046e625c27d865131f908de2fa8641132a06d4312861b0a46156c2d0864f1be907ce0038115015617d40b48237050207ccb6e428182d202ac003882b0b160a02141c3af17810a06a9c85f52ec23e0211bc3f702d302ac2fa823702d107cead68305297105a60b48115000e02ac41588130bea07ccc0b89c728ea0a04a5c82e305ca1d543b481270582064425f855b06520012140c82b1026605c4e380070fbe18fc24493d315da356c2ef828107221be43aa8769097e156a140c2bb1ef907ce05585f503e608de40e8207803e19020f9c169022a001c05585f50fbe20ac4e39817101e07cc26f95ad060a15441c88553062107ce05580070bea05a408a840b1056204c407976127520724cb586a082d30fd405585f5000e04541ef882b071a1f7c0f9861b1f421c4424486f909ba05a20f9c007022a02ac1ef882b0bea19041c587df0f1215f49e187892c163e84a3e971d02d31cd459940ab822a05a4204800707ee54e405584e92dba13b412d8281297102ae00383f72a7202ac12d94b90592286497a40abaa72001c0558abb03f62a9420383f7204a655c566820707524e42055c00707ee20ac05596dd014a52e431e9948815754e400383f72dd620ac409828503e6203c203858b050602ac812820700c6084c016829529a60a3411b84fd09e618fc4d78a610dee289c1828390851b05ec146863d0c7e14d214ac02d00c64fa40da862509ae08dc27e863f09c60d6c50e8cd10b4633d2103d28b24da440c80f9081244665f413682b118fd02aea9c80072dd607cc415817b27de155c1c880ab078e065c109820727d26104016828d2c962042146c0632a724fa40da862509f6228c26b86510b3618f44a18a1d279a5c945584207a5162d1c779926d257a440c840820732fa01245c84285ab0a583c14f428390560fdc9f497e52c590a06165875d29c24bd2133c3ad075e2eca11bd119035a40ca0b4cda7022b10040b48007070a0ee41db87df046e271cc0b83ff07fa20ac4078813047e0afc00389c7047e12242558285138e12fc31f81e51bb25d84c0b81f90a6e126c0cb8b5704ce1cd45dc87612472243c282864b27ca39cc08a426783ca0a0473a81a71f1e3fcc7559028847f12e425484aa846f001c1dc882b07fe0ff44098f85046e1cd47d9423795c23e14003838328f60e1c26f88fb059e0ac4415834d165a1ef45ef4169800e0ee400c4141a3ba0d048e5403b897608fa00cc63d1055001e0038409003218f400c80070076048c0a08e0f02d2654cbff41698032001c01d812305060a541f681c88283001c00c803b0246041cc1985fd0bea17ec546914f2c02008c090828d080a050431d88130b9e226a0a0c7dd10565994087994f1e961d3426e8f572ff2161404b412383fe17d46d3403b87fe001e00381410076050400380190fba189411b994304ce034ca83940507fa383c98a81690fde597c38c881304a629fc510870d0bb6048c1a74267803218f40039943046e050400c87dd07fa383c41593150fea043c066981300565c14745423f82121374c094237803218f400383f107fa05042c1801932860ba4092882b1f9e62b411b97050e9a3a2c11cc6a10391074620f800105a212bca924141800e0ff42038ac1292a07fa003c0190c7a001a03ac1d124d9001e00c83772a72001c22e882b262a01d408295b3019a1c4c207407586ee0064003845d10564fa498a8d6b06160504a9c852d00ea145c11c84171caa2d2c7ad8a010f7a323a11cc52d04721ef431c826718c908e639a82c280eb54e403a4141aa4a337a003c37727d254e400c98330bea160c0a0813d300a11740038b831055001e00c87dd02820ddc09e953908ba5964b368265020a337c4db9805013e160c2fa85fd2e2a11ec26e963104720fdc04a86310b6600b4003839f179d050600c837708ea050422e85f5105610ec9f498330fba10dc18c95390b0607cc2fa882b087660cca9a8639086e221cc7e8fbf047e4af40d6911c86334fa4b168cdf2a4a0c642a441418bea050223ac0190bea17f4c19837727d235ac200882b2c16133a0a0d53908020504415440f80560284bc34267994e11d41d48267081d1176200837780320ddc2fa86fd08ba27d23f9c7351f09117600c83770bea1bf46d3882b078a18e426f84dd09ae21641f587f30d1a11745778eef03f23b3a3f9c82b1b4e3e143f987f701ce124c3ee98d31ae21be42a8802f0242098c1648cb31de60aac0ac8ae1009e08b423087b10d2a4bc447d46fd80320ddc2fd85f5306618e454680230dfa0494bf197b501020b4404b83c90e224f7c21c94068dfb00641bb8a8d004617d431c86fd012e20acb3285d686ef) (ReplayFast.packedGroup 6 0x1b1c0eb419b9c7638f40cd8e3683af075c2164009800200fc16e970f1166013c00488951e5e3bc4b208e6e83af0ff40dc41d58dde1a34345818d12a9074e0e8800d0002107cbbf803f15163dacaeb988283a301340258e8483731fbcbbc8ea10346396a0aec3ef0721056e039806d0a1d04f60f3893104760bf41f880412dd607d2092c1932bfe4df208bc3a3075e308200cc4010031035eb88957f100d02b6344868d0436137c29c40ab81563b0c0ae8e808157056c0b38e888033001c1da83c1078600641fe882b0c7e18f40c9844d1cae384a00cc4010031029e2fd8534808f1204a894043944231f200cc043003202ac3ed8047014e204cb2f40a7800e010c05583c31c29010e1ff8043003202ac3ed80a7102602b2053c0ab0fb6006400383b501322a3440785508033001c021804707d60ed405383c310560ff41ff8813101e035c00c861f0c3a1f6c04c871b097e0d342ad81c90ed24ff41984019800e0f0c00c40d7a92a0ad432987db01320b3c06b861f0c3a123c08b80530b1e59bc2c9876b05fe122a08bc6530d320aec7cb82ff1f82075206bc7db292a1a6404c85f30ed60bfc15d40a7800e0ed41e180990016064c50583eb28f60ffc7c2882b1026203c2a8818f014a36ec47d82b108be0d34b454047800e0f0c05380d700861bb437a86e5310e011c26080ab024a0744a83806d0372567cbdc811707fa203c0e94117800e0f0c04c87692da208b4c7e813d0e6a045a0e9c6f501320cc43b581d30be6167430e41d18086541c03e806d01021bb437286f52f721bdc00380990bbe5f24747885d0af9045e08b91d6808f035c02180a72a0e01f437a8007076a026402381d1101e610a0e8c043000e0f0c37a86ed0dca029cbdc9507310e035c0dc86f7098e0ed4acf8047024a0744036807f2c260ff440781d705fe39c4131841507f5075e37686f5037222c437286f7310e131ca83806d2f7202643b583310832074c65b8a4b31fa18545cd920683a301b4a9281d1086639c2092c6ed0dca1bd4bdc86f7076a0f9c1f08dc10249011e37286ed0dea06e437b9887098e541c03680812c265ee4003809909e6656c52f858d0c825f7c023850081af010c053950700fe1bb437a86e50372584cacf97b9000e0ed404c8583031e098c2a886f70dda0fac16494bd0d3a2eaa053c3ff000e0ed402180ab01ae525411b86990ffe0c2415a83fd0ca6075c053829d055a0cec1a681e504fa231c44683da83af001c055880f0dea02640eb966f0b263d820ebc007076a010c1e180ab01ae525411b83fd0ca6203c15a86f50132075c12c825d059201541a68403045a16742ad876b1ce210547b041d78d323e5c15d81d703a908de40a80aa83e747fc092c25704c5035e37686e5000e0264005880f0531031643883cd184502ae00383c31055010e1e0800680771f749ad4007800e00ec34687670de2010c1c880ab03f20fc42e740ab80761bc43b3800700860e44087881510550116000841f2f6a5f8c7a44043800e0ee401d8001083e1b9c37887670156001c3ef804510560f7c1cc809f2f6a0494bf198911e92062c1a68042808b0edc003403b800e02ac02280d7018a00ec0f9827f04720d8411b427f820e0fd465a42399c1e0fdc98d403b800e035c02280c52b7657041fb871301561f7c1fa803b046f067c103c73515cd035e06283b9000d031606b80450156001c41583df264a32d406296b283e704141fb8cb481db0ea45fb40d7808a001c41583df306a02ac06b87df2cda0ffc409880f2752385425880ed00fe084c11c413da40646d40cd911681af035c02280ab000e04f441583df196a0316040806d00fa0314082994315f904f606b80450156001c09e83df105504f699296b281af011405580070fbe0edc415840110260ffc056c1b913cd0116055809f000e1f7c0229539020a601409e8ca3076e02b40f985f50a1a597cbb0830501ae4e7a0f9c3b7329e0fdc56e40d783ee0fcc4c040ad800e02ac022813d076e601438a810519462184037809f10560f7ca8c8127147a204c9b8404583e6207406b81f3000e0ee405580ad2f6a582c092807d00da020438884bd2fc620743fe80450e9a1d4ca0384392bee00c4cae40ad83e6207405680d78bea081a056c1f3000e20741dc80ab013e653c3aa958507ea63f4056812127ca18e40c840ad8e26001c12a82a1208a558cca787530e9a02ac04f87df046e09fc06480ad008a035c2cd40ad813e551cbca8033005e5fe40568f3a84ff5804a928426846f26e426e961e83e702ac00387df2cda20ac1ef881303e6453c09293a900fe01f4ca19367081608dcbf287df2f6a0e1cb2f81252cda453c9d497e305a209fa11bc2130c7a3b6a0f9c3b72a320ba409380ad276902ae0f987670156001c37896ba83e702ac0038295306a07cca9c823727ee0e4c1ca82130eba1bb411c4237880207ce05581f303fd07560ea833d06763ed4891819d225107560ea83411ff6472c0ce9196845b185431d861c83e7001c1dc882b0ffe204c1fe83ff01560a54c1a932506e2002c32982b50d3208b40f9834d0806079415d82ab04b65664a43823707b21d543b48281111a39042ad932d164e188a15dc2bb053a0cec56c42bb84363304a69429587ee02ac1f581fe851b2b14bf74281801612fc38b4237946e0b0430f41f393ee))) (q (ReplayFast.packedGroup 6 0x1f343b3832f0091013e7a18f35062a39e2024c4792c3623d403f947f03f6013c7a1403faeae005600687cd00061d9c19780cb08f21a3400a81f92f1e3d1a00ac001083e00343e680030ece035c1978eaf0d121a2cbce97850a6e032c414800d0f9a000cbc0884108f200243d98001007e586c08188f501ca012400a8f53013a2dc473340d7904a2522065c825001a000420f808b00061f3400487670d121a34345832f1d5e2524bce9785019607dc1198e470ece0cbc000841f2efe5c5cbc880ab800200fc05540cb801a1f34061c0030ece0cbc032c0090185013e0008ef915ea38ca001c0650d121a2c00680ad2f0a0024000803f1dba3d94001804f08b61f3479a823102ce500a056c5c5001d01961ff806481570274a0140658ff20034344868b00ca19a4007978508f213ec00486e70dde02ac0568625000a21a4065967b0c1a2b3a056c5a1001202b400299c4815b02b4344940d173a2e545c38ba70c9a1e6c3bb94f8815b26644cf883710761934c5240ab8d121a2c00680650cd2003cbc288410ff211e403080090002107c37386ef0de21d9c3708331032e20841f5978f054602ac2758ecf07920274056967b0936035c29b860d11ce21a47b340d791de075430e40ad813a1fe4000803f020e5edcc0b849b0a6e09a2032c3ff00c902760b0809c80cb208403286e7001a018433586f107d6032c11982cb001a003c000841f2efe02b4ce786890d160034bc28e4700121ecca9f84b50d69032e3ac87650ebe1a343a8998f1c7d01964108065001a19ac00799611f990196410876700c21bc419887f909d60034335800f00121ecc377876500ca14dc065860710d23cdc77d82291cf9032e00686f10dc20a8c00780ad2fae501432040ad89a6003204ec1671ccd019637886e105461b9c377875f11de188ca9f812a80c31f34006c00d08590056153810f0001003603087590eca1d7c370875107fa1e0c00680d7002a101470f4015854e1d9ca0a806500121bc404e83f101590036006801507fa1d643b2875f0ea25f8c06580d784760da471f40cb8de21b84bac4061904a018204ec0011c4a2bcc7754061880a003400a83fd1e261bc437082a50ece0274a0a806500121bc41f88061015b0e445b189d716f1005600480151ef6272473c40ab80063b040788e18802b20940328829001a08dc00486f10ece188c24d836907fa0e5c00a8f2b13660cb200ac0011d8e3cfc7358ea71c4a14f4221400d801a5cbc0068001083e3d240328829001202aa006c065105200344128015302e5d9200ac369104a0ff40328009139e02acc0b861d096e07545a4837302260052006c405001902ae0008b6b16ed0036cd986e70de21d9c370808b104a0da4cd583fd07e22084ba2976f072e0b2cce282a1001a5f746958f4e801b20a4575800c813b1a34af4408b80063b4407c8ec080c33cfc4e48e6a802b00243d980011e7e5144735400d802a00243d98001007e5004a22892b1dae0034a254049809e01247254015a6e65d9a006c001083e5ca2004c829002a00240ba946100190116a9c81f4801b00543e68767001a0cbc37380150012102400688290002107c37887670d1a54e466f83f7104207dc07f810502160e441678e1f0e6a0a2a006c4010013002400680e703723c4c7a18edd035239e2006c6ef0eca018400685ff002a20a400786e7100e02ac7bf400d802a20a40078ca9002a20a40048479001e018477281772e2204244039499008a099447780d709be0004344868b2f0a3d9422d85d902e25ce40068157007e0fac0cb80ad297608e2030c82500c2022c3538495002a20a400786e7013a02aea9795f915fd027600a87cd00c2022c24a80090ece027419882230d121a2c00a8829001e5e1437386ef0de213e46c883c107d64ddc165409d8d121a2c00a8829001e5e1437386ef0dc213e40288d9103aa0f241ff83eb088a04d2045c061092a0054414800f0bea32a2030c689002a20a4007800908f2000401f86e71e265e2c25d8237021203640108029011602742ea8997011213140cd8841043a012407587cd2f4e02acbc140098002107cbbf801510521ecc01f86f10dc2002400785c90b96039c0dc8e6d001a134c3dd80fd2c26397c15582df04ca08749b797cd03a208ec0558f292e1e3bf49c3400980123f3400a4009802a20a4000841f0ece1f3403080090b7e003c0dc832f01963d2466780448197605c7e784d280c3000420f86ef0dc2039cb8884950996041a004c0151052000420f86ef0012027c0eb8015001220a42fa80050c81002603081b9002a1f344df8001083e5dfc26987bb01fa584c04e80cb05564d4c13284c501f208bc00488e92ee1075e79d8ee52669074e1d389112729043e75e8ec715ea3862083c7f9138d0056216840700ca20a400087590eca041c0eb80152e223dec73685991cf23dfc76e8e9b0a7a191c2b58db6802b005407387590ea2546a00ac1d7020e019441487b30eb21d943b3875f0d121d4411b8e6d2eca16640af970b29261f3c49f80811f9e1eecbeb849b04ae55ac163801503a5041e083822d2e22201c41087590ea21f3c0848045021e20a412bc6f11c5a5d141fe84052f9908e637386f1059a3c8c31e888907ca00b416e4107845a5c444038001083e027c3778f3b020e5d5a11bc851021e0d82116c0651052) (q (ReplayFast.packedGroup 6 0x120405c84630d5209241228a9b094907466f9820f0ede4e544c7898711520744a888de683a34fac107876f18a630d428d886f13da308c0bd804f024a4c945fc8bc9017264c45f193f701a6303c0e883fd1c4223c2027c17b0dfe0fc41fa83eb07ba2f8c607821117f207441d682ef009e476a108d82702562f2416b828c841f30c463d86ad189d074e63e871d03a507ee62d8a9318bd0496af083b5024a632a0f8cb15161e2c7c5898b210c5a032a0f2cc5f186a29c45fc41d398ba31446778c32814b0294b3341979882302ccab817282bf36bc60940498092057c414813d104614ba0afc8290092188441186430cb2057c5a881970a565adccbc4197975e06e44c689190fa22dfc4ee89df175a2e2c36287950a2616941ae88991ed23a7476a415f905201244118659163a14bc0cb862103de062c0c68b1f0372261c97796ff096a057cba84197963e06e44c6891916262c245889923161505460ff840307fa1ef43294049809220a44118113027a29fa089cbf9188a303c63e81d1075a04e417786ff01f5043ecbd8c7a81df07ec5a640498cb220a4321804881cf6324070c6b1183902561fa83eb1f421cd44b78b4c809303843ff871d0c4205a407381131442025407785f90092094cbda83af2b86263c4c3895325de4ebc40183cb02ee08dc720856116ae178c1fe83ff03ca37640878e4f0f8d043e2c0862f127a223c4218883037a473a024c3c103e20b8408783cb077a012405287c71c8503be04c852b14c6088c11c860702a237fcbeb81f104a20b8437583f11f3a0b3204aca210ffe05a4310852b0476261c4c892ef11024ebc1e5815102f602541c783c92f6a08dc07740958b060944170809515f602940c78121149e072204ad7d72c020b2403f809482a3088c11c86072fae0b8437595808227039c07086212aae07bc0bd85f902e25ed40898c0d17ee31e46218c33178e0d5c09c83a9017222fc26c41139c82062c0c6856116ae178c0af8151022653aa0a8c3fd03ca05420afc7af2f62114cb5341518e3a1ffc0b495570476261c9778803131e254c1ee862f0e6224f4277843f041d03be5fa8c41062e5622073c7ff02d2039c09a8a2107a21dbc49498ed17f5039e3ff81690c42038429581ef027a039c6068bf718f22f841ab82ef07a64f74c9b899b0f5e5a72073c6210ffe05a4295823b131e261c97793af0796039cb5b815081cf062c1db81132b09038600089d10ffe1c7431087dd01ce05e451080e1013203bc12983af2b86263c4c388a925de4ebc1e580d3044617e42c198330e6213d427780a5031e297c2a889d90f621a74b34824107f24c040ed8f770169034e06997ff00fe065a077c00105562d5c31087dd04ca0f040f882e1021e0f2c1de840b009259b4b5e8e431c82088c6ec8fa1053e057c2fb8735045a0c9434e80ee821f4ebc0878999106e074cac840e18002358451089d10e3a1f740a3823b275e200c4c7898d0796254c47c84930e6213d4277966d01c2088c2fb93e5031e049c108838f07922d4c2b58b668423000421f873104a20b84165878f03fa1dac34e822882f30004310955703de0f742fc93e5031a05c4bda821d0476263c4c6895311f22714398926909de037c21f81791bbe07f4114821108a225520bcc1ef031a0f741ff840505c65bac0bc808908922552114c2291b5631cc61f814b189905c61ee9557076e0ba407540e793a21ffc073813514420f4422f876f1252043c4688bfa81cf18840f780e7027b0ed409e40e78c4217e42fb89d1028e4ebccab8acd1c1a039c12797b5043a4e544c7898d115223e40b883d332622ed2127c9d1275e0f2c0c683b72dd62554144841c828f266c4cc88f9106e051c11dc477272908e6c518222846f2d346428735080a3e820a8c8a902a208ce3588bf3178630bcc988bdc845b08bcb8742299a7a2fd2111c1ff03ef238c1ff81f6843b2f1c63c8c5117ee310c5728c32841f1ffc2c083ff070e3764bea81fd1b56210c3628c7283f71cd47d041d58e3a59d40ea93ac83ef1cd415a41ef94da0fac53741d7ab4230c20eac79b180107465fc8c7b06ae303a0dcd3950ef21dbc5be419b8f261e1a0cbd7d701a2034c164802b0b3d05de60f83cf181505c65e58bd502962f4a0a8cc3117ea2f7cc988bc4828f2fdc6288c790296310a09dd8e32cee33ea09acc1f18f231044028bde8257609c7bc411389264c9c1818150821f3094619817317f9042e28484d0820f16ec20641038c5a17c207ec4ad273903e62d5986081d70edc09d40e78ede1c1206cc7850589035e395820e81974ec4a4e896081871d0c0a340ab8f02093a04ec2fd03dd022e39e830c80cb1dfc18740618efa2aba027c3ad05f501266ef892e807f1d7471840158efa2ab2006c3b715510026037806d0385000e1fb83908003000434481c8800300040068175000619dca30400380021024bab8003001a000433687cd0ece0cbc00080090d1a5c5c32e9780801b10b4203800080071004000c0610002088c061400180061d9c030832f00020184001804f00290006001876700c20cbc030868d00061bc4370800d000212ec15281f900c9000603080010ece000c197400180c23abc01f8335002a000420f977f0006022c00497712f323c0402680aa807f01840018064802b0024b8b400d802a20a401f8003001a) (ReplayFast.packedGroup 6 0x1c7c594423f904a2f1201dc827007508ee4bb85671685010e0978c98807719bc0214001800200ea11cc001047d08d600088e082db00040b6423380025b7a114c001099908460008fd4841f000443a41fb80023a7a0fbc001138907c6000993e83cb0004b5041d7800255e20eac00127a5074e0008d7083730004c50419b80023cf20cbc0012c6105e600089d482e3000443e4151800213520a3c0010aa104d600084e482570004b374113800259b2083c00112e9016e00086f8809300043b540438086012402d860b1629016e4118049163e20a432c80490086184c0838b210226540c02d41138abe2c4a083cb7f16fa54445ba95030d622dea07dcb3926122d42024c823009103be0f197ac8197316ca638c388093010c024956f00fb20a40e4405f874e17aa024c0431052196430586131542012462e8c7918862744628823b0a2a16943b989631a9e276c9044049845a01243168de7189d01264e894f1186e544462040439046010c024807d0c425fac077805f068614ba02fc049008601f431080ef01965fac414865900be06e44c392ef0336124c27787190e625e5c9d640cbafd6032c5c58343116d032e5d78b7f0ef22dcc20f882901962eb2077c049008601f441486592fd618840f785f909de1ca402d40cbb18226d203ec609008620a458a8b1f01962c72021c8230085013e62c86b118b5010e021865900925fac02788290c42124c27787290de5013e02780490086188432c807d0a5603ea03ec659009e012402197eb0c4220a420f807d01de13c407d97d70bee054207dd7eb09260a04c7a40ef84fe04d203ecc3518f6311462989932995013e02186210cb2013c2fb81ee809f013c32c804900865fac310859703de17e403e404f8092196441480430c42013c0b4826908ee4e5438e814702f226349d68db3159a065c47c88bb0296643c600404f8226043c04c82fd1bfe09a2021c8290cb20124304854b009e010c07783a7183e308c60b951104523052077c0ef03ae261c97780fb020e05a49d7822902ed03ee0eb898725de064c12780fb03ca0494c6e820e824b30541048c0081f70f040ff97d703aa1bfc1e583bd024903be20f80ef18ba30cc5e38c2101721c3c08b82472b2e261448340ef883e095c0eb898f1216261c977826301de158412b81d7131e242c37f898725de094c0b493af02ee2d7c70182350412305a077c6ff0e3a04acc6e8c17177a3714601404f8092152c30488290cb203bc07d804f02e2074c1d68bf517f22f94566874a83cb30c45fa8c5b0d5e313a0ebd59103ad013e02781d38466074a027c16901f65a444c392ef009e041c9d783cb2b0a01749bd4107842231ea027c04f020e07520b8c3b702e24fda083c3cb264a05c40fd81f082030f4c600404f876e07940bd804f2b8103ee17e950d07760fc419740ef8092152c30485371052196420f80ef01f603b613380ed178d03ee3218263020e08cc2b086ff1486263c4c6890b125a246438e81f7180628346148c5b14122fb41ab82ef164a040436286c301f604cc42241f79486263c48596b712fa380c5cf410784c637cc0e986ff1486263c4c3890b25de04ac083817b03f60f749fb80d303ed07ee0ea99572a2208da095cc47184e380c5dd41078dfe290c4c7898d130e242c48c8cbb03f6300c6148bbd18b62fb41778b2501721dbc2b186d7094903be024854b0c1220a432c82fd05121274077839b04725474498955708620fc438e94ff150e1bcc1209957046e38343b7810681df04acbb097b5076a2764077428985fa0a241cd951d12621814aab83f1150e08e411d9957046e0ebca888bba847308e463e428980020a2c43e4263986a31f462f826317921c2c144428b82560ed4aab827d2f6a1ec49f281e716aa10141f88b530c0a2d9c34a8c891f422a1c2b582ad123d0a2605c93b92b2d04ae1da812b03fd0a06c19843501020af213fc493309501f69b3807d057909f61da893084d30004bf583b505fa555c43e87b1282a0cbc5aa83f12ac21a8a11acd671ab21ac411a4257875e095a131d5a12b2236d212bc3a7176d093e6298c7d18f6317c61a851b0ede32fc4f641e598a631f462f851b03c908ee628862d18b908e61d78bc8846f300c1e98bd683e330041e98bd4820f120437f87d1272a27b43a2898e809320a40248107163e182458a8609163a208c065cb0f164207c406585230c4a5adcba841079052012430486591046041c0e9852304675adc3794107905201240838232846b5adc6b242338c1208b60e88c5a841f374c60b41d18d72315a083c0490c12208c32c882903a2083cc9a85230cb2041c114d6b70ede4e544c392ef01cf039c10ec6b1181104964388bfb046a2f32083c7930ede4e544c392ef275e0f2c32c8609024a0874ac2822904b652e41cc83ff020e08b40c842298a4608a2116c7311b75041e090810684531dbc9ca898f11525adc119421d8eaa51f2108c6b12d6e31da107c523104630c463d96b718e6083c60f818302ee0842107c52318625adc63987990d06032c24086ff041e05ec2f3821d024a2fd442f8c0a843b1bfc1e583eb07ba63444af8bdf18161cf4120968f0231083e341871d144a28a461886ff0a6e08441e5812517ea5554538898f0a42147c48588c1041e2f14992817132ad08463cc98d1275e1cec5478998841f))))) (q (q (q (ReplayFast.packedGroup 6 0x63c1c68a0b02b60f2c31284dd0a06000415589990e22278c41b8a33328e286a0b9c82700de01c4036807300460d74010818f07be5f3c4fc9475079628cc0b9930d14050d761fb835c86c326b4010978b0fd5097e0c1825e86bb0fac1adc9ad03fe383c25d9736869f015c0298b2f25bd0d3603780730bc2214c2ec434393c6609c4f94331935a17cc00543298e3a2592192c6750cc604aa00fc01f1d050c66995880283730f8c0dc41618e0e0582188c6350b810c3e31985c08373050c57181b8861b18dc2e042fb80ae014446542e9a8861fa202ed6330aae01742ca42df8f421c8a16ec1270a9e063a0f9c93103e50b6ec7387e68557122415542cd8132297c02442c780a2015c2e098e902b50aae38a805a851b0e9cc73968884e7091c1d286b706f1093e3d18900841f0ebc12741bda67612cc2a341618a2a1204a6b408d85ee1e7404641358cb60a32088c629126a267433285e881b71cc44b840af831a02ba051c8251fc1007e412801e813763f4410882518ce301404d8625162e31a438e879d1006266441b80a318320e9ca378c60814720946028c690f3a2c5c633871d013618944018999106e55542ba8bee81372c5c0748c67013630641d380a317b22c8c60240a3962e03a4633809b18320e9c06d8bbf014631a438e98fb1809028e41083e10145036e0748c6701b60f046308777026a1f6c1f08110826b03a46338c610eee2c5c04d8c19074e0b1a06dcb1701d2319c04d8c19074e2fbc3bd80db07c20b1a06dcbef01d2319c3bd8b17013630641d380db058d04461708251162e03a4633809b18320e9c16383bd1e4e044c14f409b8fbe026c1db811117b20f74aab82e1077a5bac08980eb026754e4189411181d2319c0888c69180a4f744cc88372a1e318204dc09b18d204461ef80db9042028eb068df4813703a46338bbf05ba319404d8bd901b6028c5f740db85ae090c0748c67162e0ebc16681db05b604d44528739180a4bbcc8140a3ae46318204dc0e918ce2c5c5df83af0fa2555c5f7877b2aaa263c4c68987129e22a404d849b11762c5c50a8c610d021aa40f192fd0d7a318c13986bb132a3014624879d05de14ec28e8321026607a204dcb1701d2555c5f782dd18ca2efc61587310146026c61d86230f89026e58b95570e3a026c62a8cef0222312204dc785162e03a4633955717de55544c7890b01722644440892d131a1dec1ee82ab0e3a0ebc37f87d1142a284450b85e30a4a29bc0bd8c0513c206cc3ce82ef036a05844a2812d2d9e06f444188852876223c06d862f0ac214749f282df0136217c2b78b671f7a1f04107409b8db21b5c343809b105d0b7e2b1856b1c210b7607484c88223044457442cd876a4bfa163cc05027e522463441038902040a00dc70b00350a9e15387850ff6605a162c1a92fed0b0e14f85ad08890b0632592a0857f19243239298857b060c56a8a4d0e821d2449b94310db61b4cc7842b5879e1e74526893728621b6c36988db07010a8604c8a6714a20f2c1504275981608145ef4211983a060c58d40ad815a5caa097cc73025e30fa0e2d17b253a0d0492b416fa7ee53ac17083dd1b7665220abc3ab038904d638694b1115609d2095c0532901044627b979d08de22d429187b310f21ea402987850256282c0a3813b02ae183424496d1096612fc10895ff2ec2064c0fb81352bda0e2c0eb8d5b2a5204420abc12b141604ec3d48785028e52d450587a90f0a051c45a979d0a4613dc008818d11bd04ae3d988790a461ea42b0878531ea04ac64587df03ae05bc3e7412b8f0a156446f87850ab2156c3d9849b2da212cc0958eb51cb2385c758816501e611a2095c7850a6e04ac0eb952902ae07fc20188e31e5a0ffc6ec42a78bea08443d287a90c810a96095815483cb1ea40f242a3b29e2f02150c17b15010a5601d867c84bf0e9c9a1824731520dfc49b93d883eb0f4c3ce98b6838314543148aa682771ea43c28523009102d63b4832e81430a5498686130a12122405098311e3e185c05a8823105207d40e0862504be04ec583425f99fa1ae4680413b8276341c35c8d0c827704ec5d841c1a61a49a40e08b0700163ecc78c87f2838310041fb81c12dba11cc15341f58a12184c0509831052a18d42dd954124d210041fb81c12dba11cc5e7413b875e20f409d40b58142185c682882905410286414882705460aec14a8b07104e208c3dd82b50cbe199c312930d054e20a43098509057a375c0508ca304be095421996f100fe01b42ce803503ea0afc2ac80b50eda0a9435c8d0119f64bec68642bf870e279a15ec2bb0f760ad432f86130aae0aec14a882710464c3415387df1052130c9b18298857720a4ab78298856b184c2848489076607ee27a926926d21ba437681fb2ff50a6614c86a90d723422153cceb19da33c4679854519d10a962c38d071782340c66a871d0b690a8e68282a18d72342a14cd3811a050a5614a882717c10a5614c8be30e3a0a6414a8371261a184c0c982a305425e5c0dd8ad717aa10042dd95408547060c58342a1852a0dc4986861303260a843168b0717aa06ec2dd954107d246c2150d303167620a435c8b3e8533207cc588bde852b4c345eb41bb874e06ea146c65700750a2eb7b84f10e525e12144d78504fd0a061b38adb184509a666e94cf1a01098e5c781c8849f) (q (ReplayFast.packedGroup 6 0xcb64899712864b63dc60e43118ee61e743e98933066e25ea187c18d01990c360b480cb18162ffc5f287b917f50bee5f3820917c90bae1cf94b685bb051c54642cd8e52649a160c77d294614fa154c7410bd107360e689268543430c32290c8804b00948f091df0c8a479211ac425129e242c6d6931f0941046e08d8c9a82af17140ea411b992a082465540a381462c7c150898725de08d459082c105ba16844398b1b046a2c840518b1f059a2c141508987265e263448c88bb131e253c3e989ab0e562c2c3ce9517161a555c584877b07560bbc5928b1d01ae5b8c58c86810d761af40f192fd0126055c190853b02362c445d085d501ca0aa216ec0a3163e08d459082a1130e4bbc16082cd160a028c58f82a1130e4cbc4c688bb046a2c845859517161a555c58482ef05ba0d440ab8b1885bb0b3458280a3163e0a844c38235164221cc58d8b0b265e545c586955716120eac7f087a7131a22ec4c7894f0f9e2c643c2868103c64bf429d8b10853b18ac14e42cd81462c7c585823516420a844c392ef059a632458642cd8fbe028c58f82a1130e4bbc11a8b21076e2c2c9ee8b07058f0f74aab82e1077a044c16142c1960e4f7458542bf8cb219bc339866b03a9042e520810a8543543c58c429d9052026a14ad405031a5b9400042359632208435c8b1c84530bdc1bc400180020b720fac001059904d6000813483df000415041eb800229f20eac001052900ee000803a837300040f74191800217320c7c001046903f600080fc82e7000419640978002025a0adc0011c0d05260008f04813b000404e4143800229ba0a0c0012b6904ae0008a6c823f000453440cd80022552061c00114b9022600089d280e7000452c40718002294a037c001148d01b60008a3a80af000451740558002287a029c001130500d6000803480a30004044402d800216e2013c0271da60502013cacb225d009615f82c12539008e01192cd0c964b22011c6470aed0086b9285ed0902309a007c00f103a3032007c7e10042300431f800e80431f84007882118161dbc37f9393132220ec4c393eb131a246449087950c4a18dc31e809b180616a4480895b2e4a1ac4361864f0f7e047c24288550185003e585800f18121ac4010400f801e00864108c0a801f00845e6960d079630340078c030dfe1dbc1ef942f17f500863d59526801f208460686ff0c7a1cb4605876f2726263447c891900420664c7a930b17fe1da43ad8c012fda052c40b8351001e2f92010c17b181a1bfc605876f0c7a1ac4604960d07960f7c1f08bfb292e2f32004c61f020e188a000c05100ae00042788025103a009403789ad00da008c0e180090002008401386410ff217d430880cd03fd0096519802d004a26b400480230136281c037806d00e201ccbe78641112e17d41d383ad075e0d0c4fe402d80ae0144409897f004a008c00082fb0c3d009600480230136281c0008027000a0d3c40984fd05f627fa011c00100de01b4038807300460c34be740238012000402b8051140e1c741878a0f19de27fc640886a801300240008310801f0fac1974009804a26b40078857001201bc0368055004600840388073140600b40c88a0f0a2a014ccb781b9144627ac4fc86830f42081414e999f1032609c519843d13e5014e00081eb004d00b6007863910a5009600788570002008c0108025004e063c98581ea804b18fc0008023004200940288428801f28ac00786b11445003e02b80550d490006037806d0286070c016814302b61c44000806d09121f644d680230042003c26e863903220d6c1b082290015003e016814302b61c44000889d00460084095800f3202014c3fe40018002050e413802c800301bc036802d004600840ad81c300021844029c19106c100060ad806d00e600b43888143140e01bc03880532f9e26b404d9713133623e400087cb13e623144678a028287281c037807100da01cc02997cf135a026cb898999279a00b40ad87110912070c3ec80230042063c4fe83612e4e283cc3d9315262e1374114833080a7050c0298a0e8287015c028897e80a700b4029881b058d014e01089ad0046178c0c8802d00de01b431b81c3103200641ad402d80a6198c0a4802d028627aa0a4c06f00e201b403981492f9e1c740298a0f0a1227fc6778325140d00b60a48a3300de01c403680732f9e014c01689ff261a280c3bc88d113f100b60a4805300020154028860b2d5a00b416a806f00e201b403997cf140e1e6c38e8a330dfe014c27d87370652259c31688370a12283c4ff930d2996280a0a1c00100ae01440a193308293208c029c06d00e6014c0b9800109f626b4037805500a201c451997cf13fa1bfc38e83a702920654c9689ea82e726b402b8051058e25fc31f809b146627f45078a070dfe5c9c9c7968880a7056c27d89ad00a606e43968a3313d6075410789e280a713ec029839b135a01bc036805100e201cc1db8a332f9e278c38e820f032a27ac16a80da80a701b400080710012014ca8695571c5a0baa029c9ad00de01b402a805100a601c403989f314665f3c4fc877b075a1bfc64981f5080a036c4f5400182e6056c036807306ba13ec037805700a2014c0389475013625fcbe7800129520d3450185971a86281a000c17300de01c4036807300ae01444d6835d28ea25fcbe780230042) (ReplayFast.packedGroup 6 0x229c456948504ee0ea447281fd2bf60ada01ec8250a2a1f5401e8d74808720a454f4039960e2ebc06780fb115609e200dc0390036005c01c88250d72365201cc017184600e463e403d94d626546f1403997f2005401c86a9188a4c244c685150faa303c63b8a6b157900e63ef81971791006e2f18020802f0dc46228b2103062fe4178839f002e261ca378c7d104a29fa00bd3eb265e61440214015988a30d42128515002e2fe42f1801516d2373c65f98531229005600a8c35090214545fc8255084a1c1c0518dcf29be246c63e83bf0e26526a00bcbf9002e1a4400d8915007236745b985151b9d00e600d8915120e005c3488bf903c21a3c01e82f1002a09943bf8481188a1454acb8dcf05f2055429f849f01e60c6c23689df107e21344bc80bb0122509200dcc4517f20dc41788017007a1a3c0f0869100364fac979984f0efe1a043ea8515109200e428a84810efe1a043ea89df289a2ebc3f6898f131a242c47c849f2b2e055429f846b0c8a03cc3da856300d100e65fc801700364facc0e8187030a0bc43bf86810faa1454424984f1a9600544ef93eb303a1454240869117f2077c347803d04ca1dfc01c81610a7e11ac48d890b2b2e03cc4bc884f11d620c4354816480731ed44128bac80374cbc9f58d9d16e6548436d8042802f005c36d801b27d600e46ce8b7300871454c3f40398036005c36d86cf17f20bc400a82650efe31149f586810faa14542128061136236b40e396a3309e212416089510ad21ed4486891d093e055407981cd0b6d006e5fc894b003636b46224017802e14546224017802e2fe44a5801b1b5a2dfc65e94212a41006e45c82f11b3a2dcc1cf97ac802f2fe4997952116e62fe499795210d021f54240870712ba2dfc2128dad12a22434399401597f21dfc34087d503a20ccc28a801515922b1c6528d7b0e12078c178839d048e08f400d8043290a363c13d822f0072005c05e8137109e0c84479889f117a22e40c2894f265e21243499699084620c44238349055a0192021c39d05e2078c28a877f114e229445d8a91265e0c74b4c833f1aa100e611e8247073a0bc40f187090a2a1dfc421884f0072010c13d88a7114a22ec548932f063a5a643db833f1c71019634b820c808708f400b80bc8073091c1ce82f103c61c243bf88f314e6061c05e401b8a2a11b423382c0802f0e74047848702a500560e883330a2a2fe43bf87d509021c1c21280170c86006c0f18839029a071cb51801512a200e405b846d121a247424f82f902aa03a44ef804300d6019448285690f6a16da074c22f046227045b44043829a254448e82f902621dfc0aa870709021094486849f0a2a078c00a846d038e26c404788392c9e21ec39a894d048e062200dc1d10666109438384810a2a2fe43bf8a5514ae010c1ac8ccd0fca006ca6f81d2808707446508333008620946654017802e330c07485e3197232bc5c640e9932a1aa466440178e0e078c00b806101d1005e0f18707002e01846fc41d3931e26344a7890b11f236b4252892302aa0784047846b01e651220e8c5e303a2008410041d197f22a9461a8707188a1454212883929be33320b7c731076e05ba0b2c4470825055628a842505f2059429f41538a2a091c178837f11b224dc2f7411f8a520c1402440b58c5213f41944021804202d4412811f0d72310208fc021187a02d641280b5104e63f205acaa5016a047c0e8864319f21dcc3c9871d0fa6145454489330d72266c3a3889917e1047e05a8aa50e3a00843e983b9104a2074caa8bf50ee2047c401899d1336266445788f9279a054c28a893314ee55ec2f48b6505da0bd4179817b090a121ca75839732ae2a8c6708d6d04aa20cc64b88a112b21aa435e820a82a7209462d411f954a20943ce89d1132a2e8a05acaa50772209417e8153016a1e443ce89d103de359a05ac1532aae2a94412881d32aa38244ce88af32ae0554540817b304e02d441283b9154a555c0a9995702aa2a040bd965d05fa0e5c3769857103a6554704899b1242026408f86a3087e4ccc6274155904a316c0a9d557154a05544cd879302a505563c993af0ba208da0a9c6431232021455f40b5978a2f7cc318c0a810b0d4413e4021804220940e440738c52026a010c995004101c61ee825b0e4d00861dc8789104e209440e807125da1b7c01086612cba4c6c9fb875d07ee025c72b8a04804305ec40e882715fe209455289d10772582c38e880313324f3404d8021045901c61dc9793010a09841dc808500e602d4bc987f50f121f640a9804907120c140384085816a1fd41dc87890fb24f0c0e9808507ea054c1c58049028e3d544fd815483a753ac39581d30001021640e88270772582c04296b315fe07ca130c3b907260e543ae830504c20b3401a41f387725e4c04281f92c16209c552881d02f620943208a49046e38349a893291c11054e3ae83b92f261fd4b0583f507e2055412a8a1302a60e5a0aac81d104e190457f83b92f26582c41281f92a3a2adc5e086b9178902d63c483b90fb202d4413809b0772582c55281552aae0bf43c8862905ce00840bd98272aba0e5c1f8826103e50b9e3148937133e258205ac2fd0092063c1f880b482ab20941164153871613fc03f8f20810b1c4c1dc960b106a1f8c03f82e709fd00c6a9f815502a6155c0188085086d))) (q (ReplayFast.packedGroup 6 0x640433f96d70bfe10042eb8129151a2cb2006c00d014503063148af0801b20944138c6515562074099800d0182655462d8b4f1861003609980c1155620940068bf5104e319440e87e1186204dc11f871d181605a49d7899d133224b49828dbf31fe0b5c6d280ce826f2a746208d41189e63dc0e44133904a00345fa8aab02ee555ccab40c1955620940068bf5104e319446a802118b6307c0a68c0a803f07fc25d8ae6801b20944138c65103a1f841848007001a0084113819332aa0302006c827104a0c240038c65103a007c1dc8aa5320215946368c31188220e427e823f0e26003412a995702d208d44ce93ae803f209440e801f02f6307c63d839f02ca302a00fc827104a0c240038c65103a007c33f8c41186231ec6a0930b189d049e4488606824318ac2d49860822b0ea4ac440f589f6268c3248645218903ae159906d055a41d2066c0cd104e2fd406680eb183e178c0c98c79022a0f2415f81ba81d7178c0108115178a31e4aaa898725de1dec97d8c4f131a263c1d687ff181605a417793dd01ea2f7c09086d10e421b0407541218e1a1dec97d8c4f0c6a048416a8409032a13ec0ea85c30b8e01ba090c73104b60f744a98c4f144a28a43ea82cb03fa265463986832b4636ac290851f0bca118422086dd11fa0924122882e822b31e4aaa898725de178c08a8c0b27ba05bc5ef411598f20eb460f81cd181503d697d883d29e2313ca0680eb9882321c63940cd97ea01cc00380cd18f21dec1d692fb107a5034627899518e503362f187e10042064c11380c1819e46ec1cf87f9235d027e24084fd3116044200fc60f003e5f42041c8bb0103643c0514059931a266ca7b404d922a23e4977898d29ed012e21c960b086d0106109938b12e1000e12a80410012041412a97cd0096020c0f688610012601404f810504aa01349e180010005013627080cd27cd012e004810504aa5f341fb950d2c1e5462020c3f70729002609380090082095414881371052187a020c0410012082c14f97932e0a0584205404180b2082c1fb96eb026500260938255052204dc77a80090bfe20a40f74009824e20a4095820b053e00241c5960f167a644a004c041024e095409b82910f820022020c29f008201340938255052204dc14f87df010203041c583f703aa082c02593e50242053c09d8083022a296a060d86f2a31020612a986f072d01360938255009a0204c37800281030a7c12a804d167a0572026c12704aa0a440fc968730de0e5c02687a90b3204844148af8809b049c2d6829f03f25a1c02697f304aa61bc1cb82911dea016410580eb1b2213e4238845703e6143a02cc829024d013619a93490f4e05c2020cb3d0081012e09380eb053e082c19a85ad2fe65a1c025804d01ea028a026c1271dea16b4a61808100fe13bc18980332f86166422b404b824e20a404d825503e2049c14f820b066a20a42d682651dea04dc148804b009a2cac0128315054101361128dd90f66026c59580250c8e192c81a81c50356222a025c829066a0304026804b1dfe2a1402c8647228d030619a82251bb2102c060882907961ecc1b88f751c822d5c421940111ba23341b28025156634ec69c88631a2a0ec4a44420b8aea049a07ac0c101ea2d840d58e5120163ef47c882211ff907460e88c34819b4c9c06685f72f45049e2d6820b03e204dc1fb95c12a3220ac1008fc3024e19ec05d8d12841707e40f88137081608040b0c3cb02c2028a100c2bf105507e612a829f167a0fc41c841f380fe16420f8c5ad07be07820f7c52502290786c599518822b04ac0c593270c465e8c01a96eb022a028a0e9d6eb0b0504be0978c1c8047008c8fa91f323f10746613862d1851030e0618170839b0f3c17b879d094d071e3cd86be835b0a5408341a59f7640c42b6902c8313494c93a82af2111061e298841c830b1f5c4044165879e17720b0cab91b4d02761dd809c82ab015418741538c520af20a6c629056904de3ef8b44826304d44e3407185c601c208fc7df023d006e334801a822f0e9c47640fb83e21112079c7d5126501462e985d500a1005600a8c7081d32b341d68c0c819f307c4128c20817b0d1c05e90dd0682426a05ec33d06764252032cc9100c902eea8c93252dce000205bc755051d02461408ce310e20e9c5fd408f822e2f1a035cc9d014501a6005811300d210041154069801632c40894065a4a232448b68341251d002e005806508022cdc19381a51f5d019685a8fd3016206b459b84010015018692c908d22fe4a042d792a080bb148c02e403d87be063a01dd6350ca100e62998034803719c401d401797f2078c5e44015802a005c54f801b0e2a209401c8d970fbe095435493631c0900e62f18c45153e209400a801b0e2a2fe400b8c2304aa0edc414861d10961f7c35493631751006e5e48a9f0036209401e9993002e006c01e857f153e20945fc8bc903c61ecc62285151606178c1d59309045e263447c88bb0086018430e803902725eb4191854105de0fac0b583631db6231c0fc888d07ae48aa030cbc917f20eac00b801b007a15fc0218a9f104a078c2f180610c3a488a030c5e32f2607e201ecbf91792078c00d8c45007a0eac984898f131a22a445d94850486339417797ad160d00f654f882517f22f2400d8c45002a126c6878e010e121c7c12181e3007a) (q (ReplayFast.packedGroup 6 0x101c3e6882910421f0c3ee836d0f92075caf2809707e21014016836b002652a42ad8023025e10da011c4070f9a20a441087c30fba0db43e481d72bca025c1b5840507e206e4b7581372f6a3c4c08989ba80270084311801303a604dc78980c900c6008c07684b4826f008418980ed014504ce70782dd1b4d04be3ee85311d9904a60ff80a2824300849fb838f05c20b0a08dc21118b1045e010882a81f30f8422f40f5825e3022079cbf907562f2202ec021081201741f48287000603b2075c0213041039ea878c56819b008462e8c5f182e073460140c181820334802826b1fd90336138826f2421030690f926304da4062010c8270041007e00f8e0e814f03049f140a58c7261e204fc5130efa0612025c2fd0096025a044c7a70599021601f869e805f1c0404f4029805e00a40a3805280171f840058c5f010a4c344154085801a303c6228a7f01461dbc37f9393131a246445d990f17f2026417e86b118ee37fc62980852fd900661d680a28017002c116800d0ede1bfc9c9898725de638c31296ff0796050c051898d123223e40b4801927ca0224aab8de7123223e43b787d10c56026c98680a702962ffc59282ef0ac615ac05240a792321dbc3e88be917ca144cbf68337067a25cc052c2bf1d31022604493dd020218ac04d930d17fe052cbf68085159902265ea862b01364c345e9814b2fda02145e5401981c21f84415400b801a1dbc37f9393130e4bbcc7196ff131a246449088f90032002cc7b80e68017124c3ee80a30c4a05a400681250c56026c986815f07a2052cc1f85a50a265fb439882fb0d8a0d7c2bd843f266213bc08980df0036002c2b880a48033305cc648c02801b033405180eb000e0064079880f102a003460f98cb011205c40c780a6801b03d45e2800d18f2028c07580f3102a203c312825f01f103d60068c79019a028c075800701e603d4b48898727d6205440786252a1a307c6368777022e03e6c5d8c5a81e70334006882a81d7003463c80f301f231ec0b480eb006d03e60068c79014603e45e295c5131e254c45483af0dfe302c08d8bdf041e64bc14684fb1862307c2a383df087e583416f8c728237549c3d58c730d5231b207cc0f30146003463c86ff0236302c5ef828d183e548c1ef83b72a322fd4b0693ab075a31cc13a924a81e703cc63d80a31816048460f83df01f20edc39681e081f303cc63d80a31816048460f83df2fca302c0068c790fa203e45fa82ef014655544c6877b01e631ec0908c1f07be5834639955f0a221a0c47c80cd18ca313c0028627118a158c2b78c5b18821cb4c7a8493313a063430693e501a20c5c7de4121801a31e437f812081f3302c0798c7b001a31e405186ff01ea5a444c3932f01f20f041da8bc5183e091c146893b17be05ecca6822681f3003463c80a301e631ec60586ff01f2307c090c28d17be046ea9387ab039103e60068c7901ea033463295232aae0f7cc668bc517be58343d6820f18e6149c002864504ea491a07ac3af074e368a079c00d27c20336066882718f1033606680eb8eee31b2066c0a310461bfc15f8c7b144a28a407980f507360ff41ff8401076a0edc3f38bf5019a2f144c6899118b623e4440863301d606e4627817b261a24246208511022a04e42a181631cee43b44498541016643e423293b281eb03cc4118c7b181603d4aab995731d903d641180f302d2302c05186ff057e31ec38e8bf5019a0eb462d94892d9e015c1e586252dd63f0c0aa40f38146208c63d8c1f074e60ec60540eb8146208c63d8309019a316c070c2bf261d01e63f387e90e761cf4367807906fd033e5a08c8c80bb03ac0c4403180ba00c2065cb2b15ce03d40d481a3231e19148c9404b8f9a0cba010c0f90042012c0068aa5104a2d7c04d80a3000e028c0068aa505f61dd43c98825019e2fec1ab82ef01c2057c09c80f3122e032ccb9812481c32a94b0594a90c32305c1fe86292545033e0518aa50ffe20940068209019e582ca5483c5180604a412940cf81462a943ff8825001a057c067830c8043003455280210136038409086b90d62312cc7b8c6a81c30034412804b0042028c1dc800732021ae4616404b801a2a94025802101320f0cc5695570e3a038407c8e0d184a33e43b98cad06a224c207cc09b001a2a9409086b9104a098a070c00d014602641e18021315a555c17e860f2cca1f2ca8e83f707ea1ae475682a305ae2f6a025c13307860384b058aa5001a1e4c02580f91aee362c24087ff191604fc03995128097038405183c30132209430796b1061615945c9811b0396048c30793e9023a012ca72411b81c2183c98740f981c2305c1e1960b01462a9400685d101823042070c00d154a2094c7e811b11aa057c09980e101f21ae46bc40e1826600340708aa5104a63f408d81330c5663dc60a4133954a0034104815282370034552882531fa028c3ec8133026e30e431485d115e22664612819702362c046094137801a2a941e1882531fa032c3b9879301e625ec17689c282672a9441298fd014600340998cf9026e0574134875707a635220aec31102a71ae460341378ee61e4c09b851503822934540891d30d904de35c89a482670034552882531fa30e409981530d7235f2099cb9719ce0f4c6a34129874618a453d85d0819f23542468611001a20944138cf9000e) (ReplayFast.packedGroup 6 0x208c410806081131f4498496c5130d01d62df878502be5caa033c6292aa600cc4c3899927d60aa4401403d800a00f2032c60b021501761db82c680af015c09a812a808b031456f8e94807f308c5fc8bc90ef606a201ac12f181e225c600400181460fdc00086792b7e0194292805d0c7a00d408e87851c3a05d40e1810501fe518420485a1036a1f04200810711ca00fca4a8583028e157420d8307193e011201fc2c90c4a026c327894125de00fc2738091019d00fe5e78e950aaa140c1d380c8800319e4adf806500ba047470e817503860414a9c946108120fdc20085250f82041c5ad81d90e525b8c109845101ba07d401f80010242019c39a8b4a80cb19e408e8ca900b900d602e8679023a32a433c9539023a56fc02e953f02ea070c0d380ff020a00d410c840704fa5184204863d011206342fa83f70f82100408382850002345c0328bb5018201d407481848113101c13e867908120fdc9928401013603b406781bc806b1e143d382cd023e20843208493020e0c0c057803480bb19e408e95bf0f0a05d40e1810501fe54e4a3081bb1042017457f80890f4e1ca408f84f51a26122400f8c82811305d4a3081c301fe13c408e95bf0f0a4fa4248841b021a007a02ec0ff09e2069ca9f840704fa208433c828b2952022410a809b037a01740e08c0f186a31dc27e82051a6649020e0c62b184e040409f8beb1b9a31320decbe317aa0cb409b41bb82ea19e40e180ff28c206ecc19828b032506ee33c811d2b7e05d40e1810501fe518420483f7104206ec57f8c830b4e3e544c5854d003e0ac45c08e94837719e40cc95be81b300e406c41a9874a21b2075c1fd11ca03aa0d3c2e501be036a0cfc1fd27aa03aa0abc52502e252a40d6800680732084013c027025100c612c825d0071006e2dd863515d2006c0ab86731169006e284801b00610656414800a830f543c638418392d2028a0a8d40d133220dcb4040958fce1fa439c94f480f3060c3c5938f00f1011602295450ec60264051875d07ee04cc2a6806d098212cc04a4045aa8a0bfc1b4832b008a0da4aa282ff0656466c205409f8d02027a071ca3f0631030e31681c6817b113c4e6408793865fb203fc1870c0501861ef8005000e55aa02fc0c30a6a632a027c005319900ce9e688370b7900ae02f80a2804f1ae40164025874e028a002c823013600143d587a5043a302a002c3df033e1eac3d287ad0eb60014407802527ca3f0ca958edb00565bd40138d19259d00ae0328217010e395c22b8194804b0f7c002875d033e1eac3d287ad2b320e4cc1a821b08020ff40518065037e54fc5cc9206800b203c3ae81a907be06ec0cf87ab0f4a07041cd80050286007c2c3802509f606fc17480278c4e013a012c75d07325664a3b86f70dca1eac3d687bb037a132a002c1c1076a0f7c3ae81a90f561e943d687db070e10041fe80050e5e0ffc16782cb004e009472b821700660a2476d4025804a0034358835717e5009e1c3823900820542002c1c10f5a4f9420083df0eba06a40cf87ab0f4a20341ff802b004e00143248ee32fc608e44f7807f017900160df80e3000a0182071c1bf0f76530c168911f00ff028c0df81a71ca100ae10c821b010e01fc019802b1db6038c22b85f909f107061ef875d035206ec0cf87ab0f4a1eb4a7583912a9a05fc0e081c5080e324c07680a2838b028c0df826719260dbcca1950716a507063ae83df035223220dfc5a9001906ee3d587a502c506a61ef958483470ebc05c8a44833f1eac3d68c4d0d621e943d68c4e806f18a401b4195832a45f41be9180832b0654971857325b506561be92dc831f0a34051408f84ae023a01cc7dd007207d2008c369002106263e8956680230ff4008402180420802076c02101d9023e010808e8123008404840e9804203a20c3c02115a5061601088d282ef00841d0417380420e3a0b7c02114410596010986a82c700843794131804204c20b0c021037d057e0108e2c82bb00843c641558042520a0a9c0211461052e0108a2c827f0084628413780422f82097c021181904a60108c788247008462e40fd8042310a06cc02118f903460108c208197008463a40c98042343a052c0210791025e0108bf680db00843114063804230ca02ac021178d01060108716805b0084637401f8042187a009c06d306a03f41cc849709320c1401a40118fba1f243e683f1080e1014410882906da00440eb80a5012e17d42f98233003e5b9c9928012805300845ea8bd317c61e7c5f040138252004c068401f86da1f740eb80a5012e2e1400f80a280470084690401f8bea048c0cf978b040d004e051801f0e6a067a008c7dd06da1f240eb87cd0f8657940088525080e20a441080970bee20a4203809b0f9a04a441080970042028c42880ca8023008420387cd105220843e187dd06da1f240eb95e5012e0fc41198011004606e4b75815500aa0364311842f0892061a008c7dd04661f0c3e4836b080a0fc4016801101be1f7416481d90082124c014830680231f74119836b2c1e00843ee8233080e1f3441488210f860db43e481d72bca025c00980230022188c04d8173165500461b583f12dd6084cb73990b0f9a1f0c3ee836d0f92075caf28829080a101ca54855b002208ec0318db91656026a031c0cf17a9008e010812f170a00040cc86008027)))) (q (q (ReplayFast.packedGroup 6 0x312c0778c368073004c1d68c6b187e03bc5e1402f802600b43bd98ec805b004c0168bcb17ca4f744cc88372a1e2fc2016c02d002601ac01680a300ba03b2016c09b00262fc4a37898725de00b45f68bf12e262facc7b86a917e500b60098bf128de261c977807327c62f92013cc0131ba300a010c2f102c20dfa009c0a301b204bc3ce8013018203441e793af133a24b4414809b004e018c38e8dbf045e13f43808999260a008404b9699133e20ec4cd88bb12160bdc0a9814b036e0e7c17595bd0db6128c24f80f1033a0684233970f0caa05ac030402781b204bc3ce8013018203441e793af13324c1401080972d320154414809b02a6052c01380fd1016048c05181b7073e04e409b873f01562db435480ca804f028c010809701b204bc3ce8013018203441e793af13324c14414809b029a0bac2d8812280430364097879d0026030406883cf275e2664982882901360da401080fd014663fc0a6805502460f04013871529525014312817b306602340ad8137018e5542013c01301b204bc3ce80c1004203f41b480991052026c38e803900c613f401680750d5204fc065862b0f4e038a010c01301a20364097879d079e4ebc4cd802d0d52027c0658995027d004e0098829004d004e023813f01b204bc010815527c6266c00980970fa61e74091851b012600b2009c0d9025e00840aa93e3133a004c03187df2aae015c01d4021804203640098063005e026c315813f008f2654023402f8c4a52a403240218026018c05180d90e3a04bc3ce8803133622ec017802107360ed404b807b261a03f426c8357009501ee09783b5012e0edc02a899910fe266c45d88f901460ffc03d85250c1a055c016874d08a901ee04d809705de0e6c0bd80a301fa231409c84d92f5a04540d7813f06ae02c4136852b025243bc0488f728043036438e812f0f3a200c4cd88bb133a004c03180a300f6015404e803b2aae53ac04b80ed05da0a5401080fc813b4c34070813f00f6015438180d90e3a04bc3ce8803133624844ce892d115e004c03180fd0a260274a75813702ca0f4c39b88290252090c15c84fb02c637bc06a843f1901027607e80a301b21f4c17682fd012e03b443b407b8026018c3ef805784aa1c549b18046809720a4094404781961aa4016402f933623e44ce801300c6028ca0281b901fa00bc9fb8057013600ecc138097118a18e409f403b81b204bc09b83d3115e00e402a895901d6045a017c01300c6501407e899b1176028c097839b076e0ed402a809705de0086bd681e30059004e010802f03721894319849b0146026c27e802f00421c0406c812f0f3a4f8c194899d05aa242c01d83b700aa059405c825b07ba128c25080d300260e640a1983508fa107c03d80db00da0c1427481488077026c06c812f09fa028c38e879d063216843808329005e00849fb812b02ca0954c138397000e0044c37402f8e02036438e812f0f3a054c0a581230902011c04d815509fa044401780b527c60c64578890b133e1194c32883b01e200ea023c12301b21c7405080210936011caab83dd27ee4c94069839b0146015405c804a808f0364097813707a61e74c53899d115e008431a819f12b201541db8255072e2654176875d0ed204640654021814603640bd80210246126c09780472aae0f7402e80ed01a6015405c804b01360554053404b812e04bc15f8829203e04a41fe8357202d011e06c8123020604fc097879d026e0f4cc53804713324f344ca981d019603f4358801b025100860bd818b031a028c067802100ba012c04b809d005a1aa435c80c880970364097813707a61e74c53899910fe2674496890b13421c0438e80271052026c27e8dbf05aa0b6402580e901620a7c2d6802d16aa1aa4bf980ca81d30bbc0a9814b094612840d881b30db6120c23f8467025a29d4416802d0406077c0e7404b81b21c746df82d509fa012c250802d084a1aa407e80cb0f4e1ca40428106809702c40d580090c4a571a010c0a300aa02e424d97b5019e1c041b880d9025e1e7401c804b02520084074955702ba05941e998a704862674454827703b6079a074c0a3025e025c076835715824042025c0a300aa02e424d97b5019e062c01c80d91052026c27e804b026201b407480ed2036408454c862b029e2ba409f40e989fa1c043ef80d9025e1e7417e95570276059409f862b0651012e0519033203e2a64076930f28c2012a067c0a309360e6c1db83b5070e0154bda80b9019e20a404d84fd12da04dc0208178819f025c097803902520d5c08b82bf07fa405a023c0d90246055402340c981961e9c09440a199de04fa030c31f0efe00b202fc76f0ef62fd2027c04f00c2017c5eb98f717ba1aa45ed405f80e6017c05082bb17a10316414800c814304dc5e98779272a261c977898d11762c1c37f89e913ca0dc47b7984502f606040be842110520034b7f83cb264a632c5d880ed1796643c6f283d503ba1a1202fcc8700360a62027c00517c604dc5ea829d0c4a001406285e3009e2bfc0e880a1057e017a062c005001501860028be2809f013c3b7800c80bf122428483b330721eec0fd404f97c6527c5ea403d85da1d54c3a89ca800b028c030800502e20f7c027803d03d6017a042c75d010902d638080b480bb1f7c02e40c182de0362057c47111e9024609a82a680c3) (q (ReplayFast.packedGroup 6 0x1bfc5328987265e00a41469932805318f41f083cb000a004c07c8bcf03320e9cc954025800208b2010c995003a00040078005001a004c37f991732761ac40c78bdc803b000400c810f000200646078013001605a44ca800d0136004c532898d123224842f1876f0032314c57f81bf0a36240422c83390af100060098019003a20846078c530f4615d461182f700023114289890318e1000641080193372006400e88210136028c2ba8c2318a6004c0c3898727d65c9c62f85250fba264441d932f131e22a460786ff051a06f41d382f7146a28e41b4809906121e9c152804905fe0c0400083c11792091c139893b079605ec09394050802189461a80d31aa613f43298d5f05d1000604c80191042026c0518c2318a6004c0c3898727d65c9c62f85250fba1e9c02483010dfe0a340de80d7265e2634461898f125a1cc41d382f70f460da43d983090f9e5fcc0428191000201440fe80dd0266056407283cb0c1a09cc114834b186a1b543718dbe803b208400e80190aea308a00ec01300321f4400e80210ef253bc4c68821181e317c17b85152abe265463b40219042006403a8c44803b208400c8c710d5263dc63b40198136004c010801d003253bc3cf898725de63240234019803a004c01280130042178c00c87ff0052002c03a801d002607345ff40298136004c00e88970026028c4b48c00803b006409e80290042178c00c809b00261ffc00580750026305400e8777183500a60148bfb0042006404c809b05fa2ffc2f187ff0026002c3cf81e5180100a600c8013005a555c0148bd327ba266441b950f187900a604d80192aae1ffc0098779005e61cc014402f8026008400c82fd0bc602643ff81e5001500b601680210032026c609802f0c5630549878031130e4bbc9ee8bcf0e62028c036819b011d00c60188012805f0c240178c15064a004ca068999106e00c6a878c1a805f004c3ce877900b2248402694f927a226a498e874f028a03dc162402d805a304c04d80132b06261c97793dd179e263c4a987790f3a00842f180190ffe225c0058867291230543d48625079663dc9858c1d00c6113c0188052805b1e7400c80132aae00b44c392ef27ba2f4c3bc803a805b5a440094021805e00b400c809b002600d403980c3006600844cc898714f250349f583cb128e05ecc658956806b004c60b8c032aae2f5c9ee8999106e51bc62b402f802600bc0c18c02805f00b404d8055002500b600980250136004c016802f17f61e7460d8777006d00be00c802d00e6026c009829702f6632cc1383cb14f2266441b950f00260a0c051402d8032004c60b8c032aae2f5c9ee8999106e039a010c0730066266404a40198ffe00bc01c801902ee033200cc09b005a00bc010801900261ffc44b98f7182a2b0c01a4019802600640164021805e015c0b9804b002600b43bd87ff0fce261c97793d7008a026c0258013005a1dec017805702e61f9c4c392ef281a018424987dd0c4a1c8405f87990d061cc4010805b0df6019460a8bbb05e221940d485113239019604d8013005a00bc025805702e61c843bd87e7130e4bbc05f940d00c200849eb83cb0c4a263c4a980390ffe4c2c02980630f52002a029c7310f321c843ff843f08961a6c0fe82cb05a60ffc204806f09b6045c2e58b2a8043124c009877b0fce261c97793d7281a1894997898f12a61e64390824104b20974029817b00422edc60a8065087e1a6c5fd833b068a272c60d406580261dec3f3898725de5034312849304b2097402980630f52307c3558c1a80c714acc7296b880c300bc02b817300721ffc0664057807200bc009802d00ae305c5618c0280af012c009802d02a2012c3cc8683005e00b404d80130c4a18ac24980572616181c37f8c150a22219202bc17b009600bc009802d0ffe028caaa898f12a616042c48013005a026c0519555132222044c3932f25de263445d898f005e327431287dd04ca1e64341877b0fa22b0c178893906fe25cc36786db049a015ca54819717a623fc09c97ad29ce059c6bf942a80af189404d84930a2217fc132806d0a6e2ff4496890b0e4213f46df86a90946127c11786b301e2104447b842a809700bc009802d183a2b0c6044039813600b401780730096004c3bd80392726261c977940d27d6251c71785e30146046c03c89951829015603c80a280970064009403980261b24366801900cd00be0178013005a1ffc0519555130e4bbc01c804b15fe4f8a025c09b002600b401c879d005e1dec0258037132a3162025c013005a028caaa898725de00bca0680730d52315a01cc02f1806004c016809b014655544c392ef0ef601cc717940d29b63002017c013005a1dec04d80a3075a55544c392ef005e017401c879d27ba00ee0278866807301745e68725017e300401c83b727ae50341e5862501765464c8580bc805f026c017803b0c56011e77498f71801010602081f6807700bc009802d0136028caaa898725de0eb4a068013112e300401cd8f7181100be009802d01460eb43bd879d10ce004c01680a32aaa261c97793dd009e026c249802f0c4a2004009802d014655544c688bb131e254c0fb8039031214442ff879d00260eb402094a9097209fc21f86a90d3630f419d84d88073189424981f70c560bbc0099555131a22ec00983ad008252a401c98f71776) (ReplayFast.packedGroup 5 0x22a4001849300fe001cc978be30e6200444c688f92616314c4628c450172303cc1a801507fe036c06984df09d2007403b82172a72088a00ec1a70f0a006462980030fba026c3d382a500e2014427e81a4802b4c2cb5993f72a9a5b9c1ca990b0726068c376808502fd004600080a3000e189404d801300322fe40048bc92612264441d8987265e263c45480f30006308c05282472d320044c1783cb09fa0b5454b840a8013000c00c8c0f00022fe400a801d0fba0bbc009877b0032026c05183ad2aaa263c485800918460b6c5f182e10d960a7c74586fb0e2a02c40899581186a0f2c27e94c1282d002600980a32aaa263c496890b075a0064004801900ba2f8c38f8117013630d427e8dbf05aa0a7c7458c7101621aa42508c77083e5b8c0578f0a801309543ee8008803b005400180010032303c00e8b55022e006447299b8803f0eb4bd6401d84a21f7400c8bf905de004c3bd80a300ba327461186ff02f2124c398829b01f60f2c1fb94d902f607fa00ac013000200645fc8c0f076e308c1cd877b05b62f8c3988019181e004c1db8c23073600045fc877b05b62f8c12883ff0006066ccdf8019181e004c1db8c23073600045fc877b01460b6c5f19555131a000c2f1800b18e21aa463b87a701ae63dc629809f188a041c56880df134e10dc02880b68007000400c8bf9181e0bbc009877b0136317c001839b07fe00541db8c230146064c65f87e705b6261c1278be327d64cbc629873104a2556c1bd86250796265429c82cb00d24d2400f816d043d005600c80130136303c0008bf90ef60bbc62f8bc92612093c62980030032317c000811707fa00543c280ac8007026c009801918be303c0008bf92d02045c4c7898712164cbc0018c230046518c5f1801d004230d454a84fd18a6248c20f979d002900860cb8a0b197e3aa200ec01900022fe40099681179228e45fc801318e2005429b83748007006462f8003179200645fc801301365a044c393eb003a2f8c9fb94eb02f61d74b928c71002a314c2df803c803b004cb918c7080071f7c00c8bf900265a044c8883b130e4fac4c7892d1216095405183ad0006002615587293371000e00c805d17c61c7c04d8c5f186a007c28c84fd1b7e189495c82d5000600245ae81090151000600081c9004200740028013000200343b7809b0dfe00a49ca8025005a58340078625005e00ac60a402d803a00a40128013000200343b793950042026c1f080a3130e4fac002802d17f65c9c600402d800a004c37f802f005a3052017c00d0f2e263448c892100261dbc0df808b120100b61468bd48053007400080a33232003c002800d0026))) (q (ReplayFast.packedGroup 4 0x31145fc8c0f14ca020c4c64003802600140058005001a000c6e18003000a0034009876f25f6265461b40038bc600140068007002629944c6898711764bbc3588009001e0204001400f8026028cc87899517e50026a6d8026800f004c002800d0ede001c0058a6525f6261c97786b10f264ebc1e589610012555c02793dd020230241da8140801304944ca80f4800f004c6228005001a29944c686b118ee246453f82fd076a021c55e400590520002001c01317f22fa45f5855f17d9000600180050002026c009800900be028c64e8007001a0044006801314ca263448c800f001a2ad400ac6b904c50046009800517ca2f9c16d8bcb07c2583469e40099042000e000801900122f240018c0f0146004424d8015016631c40098bf917924c244c688bb01e60bbc3bd8a390d02092c00b89cb124a31ec00f835306aa107c23381e9188a5e74208808918a50056009801917f22f24984898d1176263c45480f305de31c41258017124a2cc463d801f083e091c6228c23035a18341494011800200645fc8c0f05de004c004801102f600fc00180a317924c244c78c35092622a4c98804117c5004600180a30026000400c8bf900122f24984898f186a124c45480f300fe0044c978be307ba028c009800100322fe40048bc92612263c04d8c3501e6) (q (ReplayFast.packedGroup 2 0xc2848007000a18d4a81807c800f004c0ca8000800b0004009800531ba266441b950f2a2220a463640059896000435c80c4800700040628013000a001c613800300024c34a888c28800f00140018001190e006c5cf40058002004c414800b000220a4009800d0ede527c00a4003800e004c002800d0006) (ReplayFast.packedGroup 0 0x441180010006010c63840038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39238 : (runProg 6 (evenMask 217) (s39238,get4 s39238 0) p39238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z199 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h46 h52 h56 h64 h74 h78 h79 h91 h96 h103 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3231,Z6818,(R u1 Z4 1)⟩,⟨Z926,(R (R Z4082 u15 15) u79 79),(R Z7470 u46 46),Z926⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2344,(R Z5862 u114 114),Z2344,Z2344⟩⟩,⟨⟨(R u68 Z170 68),Z3456,(R Z6997 u46 46),(R u68 Z170 68)⟩,⟨Z1104,Z4277,Z7679,Z1104⟩,⟨(R u53 Z1879 53),(R Z5058 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6174,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3647,(R Z7132 u74 74),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),Z4698,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u56 Z2047 56),Z5289,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6410,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z608,Z3861,(R Z7287 u46 46),Z608⟩,⟨Z1473,(R Z4868 u78 78),Z1473,Z1473⟩,⟨Z2219,Z5549,Z2219,Z2219⟩,⟨(R u57 Z2956 57),(R Z6692 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u128 (R u96 Z3297 96) 128),Z6845,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z4103 u15 15) u79 79),Z7525,(R u4 Z976 4)⟩,⟨Z1717,(R (R Z4977 u15 15) u79 79),Z1717,Z1717⟩,⟨(R Z2399 u78 78),Z5985,(R Z2399 u78 78),(R Z2399 u78 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3505,(R (R Z7049 u46 46) u74 74),(R u65 Z207 65)⟩,⟨Z1124,(R Z4358 u91 91),Z7724,Z1124⟩,⟨(R Z1946 u46 46),Z5114,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2661 u116 116),Z6234,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3719,(R (R Z7167 u46 46) u74 74),(R u65 Z424 65)⟩,⟨Z1313,(R (R (R Z4750 u15 15) u78 78) u79 79),Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z5339,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),Z6474,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z657,Z3886,(R Z7339 u46 46),Z657⟩,⟨Z1507,(R (R Z4892 u78 78) u114 114),Z1507,Z1507⟩,⟨Z2242,Z5677,Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R Z6736 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3352,(R Z6895 u74 74),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z4129 u91 91),Z7582,Z1023⟩,⟨(R Z1787 u39 39),(R (R Z5018 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2450 u79 79),Z6050,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z253,Z3570,(R Z7073 u74 74),Z253⟩,⟨Z1163,Z4494,(R Z7763 u46 46),Z1163⟩,⟨Z1968,Z5176,Z1968,Z1968⟩,⟨(R u52 Z2681 52),Z6302,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z466,Z3758,Z7217,Z466⟩,⟨Z1349,(R (R Z4784 u78 78) u91 91),Z1349,Z1349⟩,⟨(R Z2159 u46 46),(R Z5407 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6553 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z3990 u78 78) u91 91),Z7401,(R u96 Z804 96)⟩,⟨(R u96 Z1537 96),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2272,(R Z5768 u114 114),Z2272,Z2272⟩,⟨(R u128 Z3084 128),Z6761,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3393,Z6941,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4208,Z7640,(R u117 Z1069 117)⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2487,(R Z6118 u74 74),Z2487,Z2487⟩⟩,⟨⟨(R u103 Z323 103),Z3608,(R Z7107 u74 74),(R u103 Z323 103)⟩,⟨(R u96 Z1210 96),(R Z4626 u114 114),(R Z7837 u46 46),(R u96 Z1210 96)⟩,⟨(R u103 Z2013 103),(R Z5219 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2738 117),Z6338,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3806,Z7250,(R u4 Z557 4)⟩,⟨Z1418,(R Z4819 u78 78),Z1418,Z1418⟩,⟨Z2189,(R Z5480 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6632,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z879,(R (R Z4050 u15 15) u79 79),Z7439,Z879⟩,⟨(R u96 Z1588 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2294,Z5814,Z2294,Z2294⟩,⟨Z3158,Z6787,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3235 u64 64),Z6823,(R u1 Z10 1)⟩,⟨Z940,(R (R Z4089 u15 15) u79 79),Z7480,Z940⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2375,Z5934,Z2375,Z2375⟩⟩,⟨⟨(R u68 Z174 68),Z3472,Z7006,(R u68 Z174 68)⟩,⟨Z1110,(R Z4290 u114 114),Z7692,Z1110⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5079,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3674,(R Z7140 u74 74),(R u68 Z373 68)⟩,⟨Z1288,(R (R (R Z4735 u15 15) u78 78) u79 79),Z1288,Z1288⟩,⟨(R u103 Z2058 103),Z5304,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2760 53),Z6426,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z620 u15 15),Z3874,Z7297,(R Z620 u15 15)⟩,⟨Z1484,(R Z4873 u78 78),Z1484,Z1484⟩,⟨Z2224,Z5558,Z2224,Z2224⟩,⟨(R u121 Z2978 121),Z6719,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u96 Z3309 96) 128),Z6857,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z4111 u15 15) u79 79),Z7534,(R u4 Z984 4)⟩,⟨Z1735,(R (R Z4994 u15 15) u79 79),Z1735,Z1735⟩,⟨Z2404,Z5998,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z214 65),Z3531,(R Z7056 u74 74),(R u65 Z214 65)⟩,⟨Z1128,Z4382,(R Z7737 u46 46),Z1128⟩,⟨Z1952,(R Z5151 u114 114),Z1952,Z1952⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6256,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3727,Z7189,(R u65 Z431 65)⟩,⟨Z1329,(R Z4756 u78 78),Z1329,Z1329⟩,⟨(R u121 Z2119 121),Z5380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6494,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z664,(R (R (R Z3974 u15 15) u78 78) u79 79),Z7356,Z664⟩,⟨Z1517,(R Z4897 u78 78),Z1517,Z1517⟩,⟨Z2248,(R Z5695 u114 114),Z2248,Z2248⟩,⟨(R u121 Z3028 121),(R Z6740 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3359,Z6904,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1033 53),Z4153,(R Z7593 u46 46),(R u53 Z1033 53)⟩,⟨(R u103 Z1792 103),(R (R Z5022 u15 15) u79 79),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2463,Z6070,Z2463,Z2463⟩⟩,⟨⟨Z270,Z3582,(R Z7079 u74 74),Z270⟩,⟨Z1176,Z4511,Z7784,Z1176⟩,⟨Z1972,Z5186,Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6314,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3763,(R Z7223 u46 46),(R Z515 u15 15)⟩,⟨Z1359,(R (R Z4793 u78 78) u114 114),Z1359,Z1359⟩,⟨Z2164,(R Z5423 u91 91),Z2164,Z2164⟩,⟨(R u57 Z2928 57),Z6574,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4002 u78 78),Z7413,(R u1 Z819 1)⟩,⟨(R Z1551 u78 78),(R (R Z4920 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2276,Z5780,Z2276,Z2276⟩,⟨(R u128 Z3091 128),Z6768,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3417,Z6961,(R u4 Z157 4)⟩,⟨Z1082,Z4226,Z7646,Z1082⟩,⟨(R u4 Z1836 4),(R (R Z5041 u15 15) u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2491,(R Z6129 u74 74),Z2491,Z2491⟩⟩,⟨⟨(R u4 Z339 4),Z3613,(R Z7112 u74 74),(R u4 Z339 4)⟩,⟨(R u96 Z1222 96),(R Z4650 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2021 103),Z5226,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2743 117),Z6358,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3829,Z7259,(R u4 Z564 4)⟩,⟨(R u96 Z1433 96),(R Z4825 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2195,(R Z5489 u91 91),Z2195,Z2195⟩,⟨(R u121 Z2944 121),Z6653,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z888,(R (R Z4055 u15 15) u79 79),Z7446,Z888⟩,⟨(R u96 Z1635 96),(R (R Z4942 u15 15) u79 79),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2316 u46 46),(R Z5823 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6794,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3244 128),Z6829,(R u1 Z14 1)⟩,⟨Z956,(R (R Z4093 u15 15) u79 79),Z7503,Z956⟩,⟨(R u1 Z1668 1),(R (R Z4967 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2382,Z5961,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z181 1),Z3488,(R Z7038 u74 74),(R u1 Z181 1)⟩,⟨Z1116,(R Z4314 u91 91),Z7706,Z1116⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5086,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u52 Z2576 52),Z6206,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z384,Z3692,(R (R Z7148 u46 46) u74 74),Z384⟩,⟨Z1296,(R (R (R Z4741 u15 15) u78 78) u79 79),Z1296,Z1296⟩,⟨Z2083,(R Z5313 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2787 117),Z6450,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3878,(R Z7303 u46 46),(R (R Z647 u78 78) u79 79)⟩,⟨Z1495,(R Z4882 u78 78),Z1495,Z1495⟩,⟨Z2232,Z5570,Z2232,Z2232⟩,⟨Z2999,Z6726,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,Z6869,(R u65 Z32 65)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4115 u15 15) u79 79),(R Z7553 u46 46),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1740,(R (R Z4999 u15 15) u79 79),Z1740,Z1740⟩,⟨Z2428,Z6010,Z2428,Z2428⟩⟩,⟨⟨Z228,Z3546,(R Z7062 u74 74),Z228⟩,⟨Z1137,Z4410,Z7749,Z1137⟩,⟨Z1959,Z5158,Z1959,Z1959⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6272,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨Z450,Z3735,Z7196,Z450⟩,⟨(R Z1338 u74 74),(R (R Z4762 u78 78) u114 114),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u121 Z2126 121),Z5388,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6510,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z676 u46 46),(R Z3978 u78 78),(R Z7366 u46 46),(R Z676 u46 46)⟩,⟨(R Z1521 u32 32),(R (R Z4904 u15 15) u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2261,Z5700,Z2261,Z2261⟩,⟨(R Z3050 u91 91),(R Z6745 u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3376,Z6914,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1053 117),Z4170,(R Z7601 u46 46),(R u117 Z1053 117)⟩,⟨(R u103 Z1803 103),(R (R Z5027 u15 15) u79 79),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6086 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3589,(R Z7086 u74 74),(R Z279 u78 78)⟩,⟨Z1180,Z4587,Z7803,Z1180⟩,⟨Z1976,Z5196,Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z6326,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3782,(R Z7234 u46 46),(R Z543 u91 91)⟩,⟨Z1394,(R Z4798 u78 78),Z1394,Z1394⟩,⟨Z2176,(R Z5453 u91 91),Z2176,Z2176⟩,⟨(R u121 Z2932 121),(R Z6586 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4025 u78 78) u114 114),Z7424,(R u65 Z840 65)⟩,⟨Z1568,(R (R Z4925 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2281,Z5788,Z2281,Z2281⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6774,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3424,Z6977,(R u68 Z162 68)⟩,⟨Z1093,Z4246,Z7655,Z1093⟩,⟨(R u68 Z1851 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,(R Z6146 u74 74),Z2495,Z2495⟩⟩,⟨⟨(R u4 Z346 4),Z3633,(R Z7118 u74 74),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z4674 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2025 103),Z5233,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2748 117),Z6374,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3835,Z7269,(R u68 Z581 68)⟩,⟨Z1447,(R Z4846 u78 78),Z1447,Z1447⟩,⟨Z2204,(R Z5501 u91 91),Z2204,Z2204⟩,⟨(R u57 Z2948 57),(R Z6658 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z901,(R (R Z4059 u15 15) u79 79),Z7450,Z901⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2321,Z5835,Z2321,Z2321⟩,⟨(R u128 Z3196 128),Z6799,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3291 128),Z6839,(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7516,(R Z968 u91 91)⟩,⟨(R u65 Z1694 65),(R (R Z4972 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2391,Z5970,Z2391,Z2391⟩⟩,⟨⟨(R u1 Z192 1),Z3495,(R Z7043 u74 74),(R u1 Z192 1)⟩,⟨Z1120,(R Z4338 u91 91),Z7718,Z1120⟩,⟨(R u117 Z1917 117),(R Z5101 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u52 Z2623 52),(R Z6217 u46 46),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u1 Z395 1),Z3710,(R (R Z7159 u46 46) u74 74),(R u1 Z395 1)⟩,⟨Z1304,(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),Z1304,Z1304⟩,⟨(R u57 Z2093 57),(R Z5326 u91 91),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2806,Z6456,Z2806,Z2806⟩⟩,⟨⟨(R Z651 u79 79),Z3882,Z7333,(R Z651 u79 79)⟩,⟨Z1499,(R Z4887 u78 78),Z1499,Z1499⟩,⟨Z2238,Z5663,Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R Z6732 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3333,(R Z6878 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4119 u15 15) u79 79),Z7568,(R u68 Z1008 68)⟩,⟨(R Z1762 u114 114),(R (R Z5013 u15 15) u79 79),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u103 Z2438 103),Z6034,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨Z248,Z3563,(R Z7069 u74 74),Z248⟩,⟨Z1153,Z4482,(R Z7755 u46 46),Z1153⟩,⟨Z1964,Z5164,Z1964,Z1964⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z6280 u46 46),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨Z459,Z3741,Z7204,Z459⟩,⟨Z1344,(R Z4767 u78 78),Z1344,Z1344⟩,⟨Z2140,Z5401,Z2140,Z2140⟩,⟨(R u57 Z2914 57),Z6538,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z3985 u78 78),(R Z7388 u46 46),(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1530 96),(R (R Z4909 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2268,(R Z5755 u114 114),Z2268,Z2268⟩,⟨Z3062,Z6755,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3385,Z6929,(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4190,Z7624,(R u117 Z1062 117)⟩,⟨Z1818,(R (R Z5031 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u128 Z2483 128),(R Z6108 u74 74),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R Z304 u39 39),Z3595,(R Z7096 u74 74),(R Z304 u39 39)⟩,⟨(R u56 Z1189 56),(R Z4599 u114 114),(R Z7819 u46 46),(R u56 Z1189 56)⟩,⟨(R u103 Z2009 103),(R Z5208 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2732 53),Z6332,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3799,Z7243,(R u4 Z548 4)⟩,⟨Z1403,(R (R Z4812 u78 78) u91 91),Z1403,Z1403⟩,⟨(R Z2185 u74 74),(R Z5473 u91 91),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u121 Z2936 121),Z6610,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4039 u78 78),(R Z7430 u46 46),(R u65 Z851 65)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z4930 u15 15) u79 79),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2290,(R Z5802 u114 114),Z2290,Z2290⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6781,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3430,(R Z6988 u46 46),(R u68 Z166 68)⟩,⟨Z1100,Z4257,Z7664,Z1100⟩,⟨(R u68 Z1862 68),(R (R Z5054 u15 15) u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u128 Z2499 128),(R (R Z6154 u46 46) u74 74),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R (R Z7124 u46 46) u74 74),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),(R Z4683 u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u103 Z2029 103),Z5274,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2752 117),(R Z6386 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3854,(R Z7279 u46 46),(R Z595 u74 74)⟩,⟨Z1469,(R (R Z4862 u78 78) u114 114),Z1469,Z1469⟩,⟨Z2212,(R Z5526 u114 114),Z2212,Z2212⟩,⟨(R u57 Z2952 57),(R Z6673 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4064 u15 15) u79 79) u91 91),Z7458,(R Z915 u114 114)⟩,⟨(R u96 Z1643 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,Z5852,Z2330,Z2330⟩,⟨(R u128 Z3200 128),Z6808,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3232 u64 64),Z6819,(R u1 Z7 1)⟩,⟨Z928,(R (R Z4084 u15 15) u79 79),Z7474,Z928⟩,⟨(R u96 Z1649 96),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2345,Z5866,Z2345,Z2345⟩⟩,⟨⟨(R u68 Z171 68),Z3469,Z6998,(R u68 Z171 68)⟩,⟨Z1105,Z4278,(R Z7682 u46 46),Z1105⟩,⟨(R u53 Z1881 53),Z5072,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6176,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3649,(R (R Z7133 u46 46) u74 74),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z4699,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2050 56),(R Z5300 u114 114),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6414,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z609,Z3866,Z7294,Z609⟩,⟨Z1476,(R Z4869 u78 78),Z1476,Z1476⟩,⟨Z2220,Z5550,Z2220,Z2220⟩,⟨(R u121 Z2973 121),Z6716,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 (R u96 Z3300 96) 128),Z6850,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z4104 u15 15) u79 79),(R Z7527 u46 46),(R u4 Z978 4)⟩,⟨Z1720,(R (R Z4978 u15 15) u79 79),Z1720,Z1720⟩,⟨(R Z2400 u78 78),Z5986,(R Z2400 u78 78),(R Z2400 u78 78)⟩⟩,⟨⟨(R u65 Z208 65),Z3506,(R Z7053 u74 74),(R u65 Z208 65)⟩,⟨Z1125,(R Z4359 u91 91),(R Z7727 u46 46),Z1125⟩,⟨(R Z1948 u46 46),Z5135,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2662 u116 116),Z6246,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3722,Z7175,(R u65 Z427 65)⟩,⟨Z1314,(R Z4752 u78 78),Z1314,Z1314⟩,⟨(R u121 Z2112 121),Z5373,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2819 53),(R Z6478 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z658,(R Z3950 u114 114),Z7340,Z658⟩,⟨Z1508,(R (R Z4893 u78 78) u114 114),Z1508,Z1508⟩,⟨Z2243,(R Z5681 u114 114),Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R Z6737 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3353,(R (R Z6897 u46 46) u74 74),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4130 u91 91),(R Z7584 u46 46),(R u53 Z1027 53)⟩,⟨(R Z1788 u39 39),(R (R Z5019 u15 15) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2454,Z6054,Z2454,Z2454⟩⟩,⟨⟨Z254,Z3575,(R Z7076 u74 74),Z254⟩,⟨Z1166,Z4502,Z7770,Z1166⟩,⟨Z1969,Z5177,Z1969,Z1969⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6306,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z493,Z3759,Z7220,Z493⟩,⟨Z1350,(R Z4785 u78 78),Z1350,Z1350⟩,⟨(R Z2161 u46 46),Z5409,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2922 57),(R Z6554 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z3993 u78 78),Z7405,(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 Z1539 96),(R (R Z4916 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2273,(R Z5774 u114 114),Z2273,Z2273⟩,⟨(R u128 Z3085 128),Z6764,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3412,(R Z6942 u46 46),(R u4 Z154 4)⟩,⟨Z1070,Z4214,Z7643,Z1070⟩,⟨(R u4 Z1831 4),(R (R Z5037 u15 15) u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u128 Z2488 128),(R Z6121 u74 74),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R Z328 u79 79),Z3609,(R Z7108 u74 74),(R Z328 u79 79)⟩,⟨(R u96 Z1213 96),Z4630,(R Z7843 u46 46),(R u96 Z1213 96)⟩,⟨(R u103 Z2014 103),(R Z5220 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2740 117),Z6340,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3823,Z7252,(R u4 Z560 4)⟩,⟨(R Z1419 u32 32),(R (R Z4820 u78 78) u114 114),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2190,(R (R Z5482 u91 91) u114 114),Z2190,Z2190⟩,⟨(R u121 Z2941 121),Z6634,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z882,(R (R Z4052 u15 15) u79 79),(R Z7440 u46 46),Z882⟩,⟨Z1594,(R (R Z4936 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2295,Z5816,Z2295,Z2295⟩,⟨(R (R Z3179 u46 46) u64 64),Z6788,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3237,Z6824,(R u1 Z11 1)⟩,⟨Z941,(R (R Z4090 u15 15) u79 79),(R Z7483 u46 46),Z941⟩,⟨(R u96 Z1653 96),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2376,Z5954,Z2376,Z2376⟩⟩,⟨⟨Z175,Z3475,(R Z7023 u46 46),Z175⟩,⟨Z1113,(R Z4291 u114 114),(R Z7693 u46 46),Z1113⟩,⟨(R u117 Z1903 117),Z5080,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6194,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3675,(R (R Z7141 u46 46) u74 74),(R u68 Z377 68)⟩,⟨Z1289,(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),Z1289,Z1289⟩,⟨(R u103 Z2060 103),Z5310,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2761 53),Z6430,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z644,Z3875,Z7298,Z644⟩,⟨Z1485,(R Z4875 u78 78),Z1485,Z1485⟩,⟨Z2225,Z5559,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6721,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R Z3311 u120 120) 128),Z6860,(R u65 Z29 65)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4112 u15 15) u79 79),(R Z7535 u46 46),(R u52 (R u4 Z986 4) 52)⟩,⟨Z1736,(R (R Z4995 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2407,Z6002,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z218 65),Z3534,(R Z7057 u74 74),(R u65 Z218 65)⟩,⟨Z1129,Z4385,Z7738,Z1129⟩,⟨Z1954,Z5154,Z1954,Z1954⟩,⟨(R u52 Z2668 52),Z6262,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z436 u74 74),Z3729,Z7191,(R Z436 u74 74)⟩,⟨(R Z1335 u74 74),(R Z4758 u78 78),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u121 Z2121 121),Z5381,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2845 117),Z6498,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z666,(R (R (R Z3975 u15 15) u78 78) u79 79),Z7357,Z666⟩,⟨Z1518,(R Z4901 u78 78),Z1518,Z1518⟩,⟨Z2254,(R Z5696 u114 114),Z2254,Z2254⟩,⟨(R u121 Z3036 121),(R Z6742 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3368,Z6909,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z4154,Z7594,(R u53 Z1038 53)⟩,⟨(R u103 Z1796 103),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2472,Z6074,Z2472,Z2472⟩⟩,⟨⟨(R Z275 u78 78),Z3583,(R Z7083 u74 74),(R Z275 u78 78)⟩,⟨Z1177,(R Z4565 u114 114),(R Z7787 u46 46),Z1177⟩,⟨Z1973,Z5191,Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6316,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z517,Z3775,Z7224,Z517⟩,⟨Z1363,(R Z4794 u78 78),Z1363,Z1363⟩,⟨Z2167,(R Z5428 u91 91),Z2167,Z2167⟩,⟨(R u57 Z2929 57),Z6578,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4010 u78 78),Z7414,(R u1 Z823 1)⟩,⟨Z1553,(R (R Z4921 u15 15) u79 79),Z1553,Z1553⟩,⟨Z2278,Z5781,Z2278,Z2278⟩,⟨Z3094,Z6769,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3418,(R Z6967 u46 46),(R u4 Z158 4)⟩,⟨Z1087,(R Z4230 u114 114),Z7647,Z1087⟩,⟨(R u52 (R u4 Z1837 4) 52),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u128 Z2492 128),(R Z6130 u74 74),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u4 Z340 4),Z3620,(R Z7113 u74 74),(R u4 Z340 4)⟩,⟨(R Z1231 u120 120),(R Z4651 u114 114),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u103 Z2022 103),Z5227,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2744 117),Z6362,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3830,Z7260,(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R Z4842 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2196,(R (R Z5494 u91 91) u114 114),Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z6654,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z890,(R (R Z4056 u15 15) u79 79),Z7447,Z890⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z4943 u15 15) u79 79),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2318 u46 46),(R Z5825 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3183 u46 46),Z6796,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3245 128),Z6833,(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R (R Z4094 u15 15) u79 79),Z7507,(R Z964 u91 91)⟩,⟨Z1680,(R (R Z4969 u15 15) u79 79),Z1680,Z1680⟩,⟨Z2385,Z5962,Z2385,Z2385⟩⟩,⟨⟨(R u1 Z182 1),Z3489,(R Z7039 u74 74),(R u1 Z182 1)⟩,⟨Z1117,(R Z4322 u91 91),(R Z7708 u46 46),Z1117⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5087,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2585,Z6210,Z2585,Z2585⟩⟩,⟨⟨Z387,Z3696,(R Z7149 u74 74),Z387⟩,⟨Z1299,(R (R (R Z4742 u15 15) u78 78) u79 79),Z1299,Z1299⟩,⟨(R u57 Z2086 57),(R Z5317 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2788 117),Z6453,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3879,Z7304,(R (R Z648 u78 78) u79 79)⟩,⟨Z1496,(R (R Z4883 u78 78) u114 114),Z1496,Z1496⟩,⟨Z2233,(R Z5575 u114 114),Z2233,Z2233⟩,⟨(R u57 Z3000 57),(R Z6727 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,(R Z6870 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z4116 u15 15) u79 79),(R Z7557 u46 46),(R u68 Z999 68)⟩,⟨Z1743,(R (R Z5000 u15 15) u79 79),Z1743,Z1743⟩,⟨(R u103 Z2429 103),(R Z6014 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩⟩,⟨⟨Z242,Z3547,(R Z7063 u74 74),Z242⟩,⟨Z1146,Z4418,(R Z7750 u46 46),Z1146⟩,⟨Z1961,(R Z5159 u114 114),Z1961,Z1961⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6274,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨Z452,Z3737,Z7197,Z452⟩,⟨(R Z1339 u74 74),(R Z4763 u78 78),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u121 Z2128 121),(R Z5391 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6514,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨(R Z677 u46 46),(R Z3980 u78 78),Z7367,(R Z677 u46 46)⟩,⟨(R Z1526 u32 32),(R (R Z4905 u15 15) u79 79),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2264,Z5705,Z2264,Z2264⟩,⟨Z3052,Z6750,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3380,Z6919,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1056 117),Z4178,Z7602,(R u117 Z1056 117)⟩,⟨Z1805,(R (R Z5028 u15 15) u79 79),Z1805,Z1805⟩,⟨(R Z2479 u64 64),Z6090,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3591,(R Z7087 u74 74),(R Z280 u78 78)⟩,⟨Z1181,Z4590,(R Z7804 u46 46),Z1181⟩,⟨(R u103 Z2005 103),Z5198,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2728 53),Z6328,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3789,Z7235,(R (R Z544 u79 79) u91 91)⟩,⟨Z1396,(R (R Z4801 u78 78) u91 91),Z1396,Z1396⟩,⟨Z2179,(R Z5470 u91 91),Z2179,Z2179⟩,⟨(R u121 Z2933 121),Z6602,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4026 u78 78) u114 114),Z7426,(R u65 Z843 65)⟩,⟨Z1571,(R (R Z4927 u15 15) u79 79),Z1571,Z1571⟩,⟨Z2282,(R Z5790 u114 114),Z2282,Z2282⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6775 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3425,(R Z6978 u46 46),(R u68 Z163 68)⟩,⟨Z1097,Z4250,(R Z7656 u46 46),Z1097⟩,⟨(R u68 Z1853 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u128 Z2496 128),(R Z6148 u74 74),(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3635,(R Z7119 u74 74),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z4676 u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2026 103),Z5234,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2749 117),Z6378,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3837,Z7272,(R u68 Z589 68)⟩,⟨Z1450,(R Z4848 u78 78),Z1450,Z1450⟩,⟨Z2207,(R Z5507 u91 91),Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R Z6660 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z911,(R (R Z4060 u15 15) u79 79),Z7455,Z911⟩,⟨(R u96 Z1640 96),(R (R Z4947 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2322,Z5837,Z2322,Z2322⟩,⟨(R u128 Z3197 128),Z6800,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3293 128),Z6842,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7517,(R Z969 u91 91)⟩,⟨(R u65 Z1700 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2396 u78 78),Z5974,(R Z2396 u78 78),(R Z2396 u78 78)⟩⟩,⟨⟨Z199,Z3496,(R Z7044 u74 74),Z199⟩,⟨Z1121,(R Z4342 u91 91),(R Z7719 u46 46),Z1121⟩,⟨Z1924,Z5105,Z1924,Z1924⟩,⟨Z2639,(R Z6218 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z396 1),Z3712,(R Z7160 u74 74),(R u1 Z396 1)⟩,⟨Z1305,(R (R (R Z4746 u15 15) u78 78) u79 79),Z1305,Z1305⟩,⟨(R u57 Z2095 57),Z5331,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6462,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z653,Z3883,Z7334,Z653⟩,⟨Z1500,(R Z4888 u78 78),Z1500,Z1500⟩,⟨Z2239,Z5669,Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R Z6733 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3337,(R Z6888 u74 74),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4120 u15 15) u79 79),(R Z7574 u46 46),(R u68 Z1010 68)⟩,⟨(R Z1763 u114 114),(R (R Z5014 u15 15) u79 79),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2439,Z6038,Z2439,Z2439⟩⟩,⟨⟨Z249,Z3566,(R Z7070 u74 74),Z249⟩,⟨Z1156,Z4486,Z7756,Z1156⟩,⟨Z1965,(R Z5166 u114 114),Z1965,Z1965⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6284,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨Z461,Z3750,Z7205,Z461⟩,⟨Z1346,(R (R Z4778 u78 78) u114 114),Z1346,Z1346⟩,⟨Z2145,Z5402,Z2145,Z2145⟩,⟨(R u57 Z2917 57),Z6546,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z780 u15 15),(R Z3986 u78 78),(R Z7392 u46 46),(R Z780 u15 15)⟩,⟨Z1531,(R (R Z4912 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2269,Z5756,Z2269,Z2269⟩,⟨(R u52 Z3067 52),Z6758,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3386,Z6934,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z4194 u91 91),(R Z7627 u46 46),(R u117 Z1064 117)⟩,⟨(R u4 Z1822 4),(R (R Z5033 u15 15) u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2484,(R Z6110 u74 74),Z2484,Z2484⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3596,(R Z7097 u74 74),(R (R Z306 u15 15) u39 39)⟩,⟨(R u56 Z1198 56),Z4602,(R Z7823 u46 46),(R u56 Z1198 56)⟩,⟨(R u103 Z2010 103),(R Z5212 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2735 53),(R Z6333 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3800,(R Z7244 u46 46),(R u4 Z551 4)⟩,⟨Z1404,(R Z4814 u78 78),Z1404,Z1404⟩,⟨(R Z2186 u74 74),(R Z5476 u91 91),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u121 Z2937 121),(R Z6614 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z864,(R Z4044 u78 78),Z7434,Z864⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z4931 u15 15) u79 79) u114 114),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2291,(R Z5804 u114 114),Z2291,Z2291⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6782,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3441,Z6992,(R u68 Z167 68)⟩,⟨Z1101,Z4258,Z7673,Z1101⟩,⟨(R Z1865 u116 116),(R (R Z5055 u15 15) u79 79),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u128 Z2500 128),(R (R Z6156 u46 46) u74 74),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z358,Z3642,(R Z7128 u74 74),Z358⟩,⟨(R u57 Z1254 57),(R Z4690 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5282,Z2030,Z2030⟩,⟨Z2753,Z6390,Z2753,Z2753⟩⟩,⟨⟨Z599,Z3858,Z7280,Z599⟩,⟨Z1470,(R Z4863 u78 78),Z1470,Z1470⟩,⟨Z2213,Z5531,Z2213,Z2213⟩,⟨(R u57 Z2953 57),(R Z6674 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4066 u15 15) u79 79),Z7462,(R Z916 u114 114)⟩,⟨(R u96 Z1644 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,(R Z5854 u114 114),Z2334,Z2334⟩,⟨Z3203,Z6809,Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3233 u64 64),Z6820,(R u1 Z8 1)⟩,⟨Z935,(R (R Z4086 u15 15) u79 79),(R Z7475 u46 46),Z935⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2346,Z5868,Z2346,Z2346⟩⟩,⟨⟨(R u68 Z172 68),Z3470,Z7003,(R u68 Z172 68)⟩,⟨Z1107,Z4287,Z7688,Z1107⟩,⟨(R u53 Z1888 53),Z5074,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6182,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3651,(R Z7134 u74 74),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u39 39),(R Z5301 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z618,Z3868,Z7295,Z618⟩,⟨Z1479,(R (R Z4870 u78 78) u114 114),Z1479,Z1479⟩,⟨Z2221,(R Z5553 u114 114),Z2221,Z2221⟩,⟨(R u121 Z2975 121),Z6717,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 (R u96 Z3303 96) 128),(R Z6852 u46 46),(R u65 Z26 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z4109 u15 15) u79 79),Z7528,(R u52 (R u4 Z980 4) 52)⟩,⟨Z1729,(R (R Z4992 u15 15) u79 79),Z1729,Z1729⟩,⟨Z2401,Z5990,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z212 65),Z3527,(R Z7054 u74 74),(R u65 Z212 65)⟩,⟨Z1126,(R Z4366 u91 91),Z7735,Z1126⟩,⟨(R Z1949 u46 46),Z5137,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2663 u116 116),Z6250,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3725,Z7179,(R u65 Z428 65)⟩,⟨Z1316,(R (R Z4753 u78 78) u91 91),Z1316,Z1316⟩,⟨(R u121 Z2115 121),(R Z5376 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u53 Z2821 53),Z6482,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z660,Z3954,Z7343,Z660⟩,⟨Z1509,(R Z4895 u78 78),Z1509,Z1509⟩,⟨Z2245,Z5684,Z2245,Z2245⟩,⟨(R u121 Z3026 121),(R Z6738 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3355,(R Z6898 u74 74),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1030 53),Z4133,Z7588,(R u53 Z1030 53)⟩,⟨Z1789,(R (R Z5020 u15 15) u79 79),Z1789,Z1789⟩,⟨Z2459,Z6058,Z2459,Z2459⟩⟩,⟨⟨Z258,Z3577,(R Z7077 u74 74),Z258⟩,⟨Z1167,Z4506,Z7782,Z1167⟩,⟨Z1970,(R Z5182 u114 114),Z1970,Z1970⟩,⟨(R u56 (R u52 Z2684 52) 56),Z6308,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z509,Z3760,Z7221,Z509⟩,⟨Z1352,(R Z4790 u78 78),Z1352,Z1352⟩,⟨(R Z2162 u46 46),Z5417,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6556 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z3994 u78 78),(R Z7407 u46 46),(R u1 Z814 1)⟩,⟨(R u96 Z1541 96),(R (R Z4918 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2274,(R Z5776 u114 114),Z2274,Z2274⟩,⟨Z3088,Z6766,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3413,Z6949,(R u4 Z155 4)⟩,⟨Z1076,Z4218,Z7644,Z1076⟩,⟨(R u4 Z1833 4),(R (R Z5039 u15 15) u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2489,(R Z6122 u74 74),Z2489,Z2489⟩⟩,⟨⟨Z334,Z3610,(R Z7109 u74 74),Z334⟩,⟨(R u96 Z1216 96),Z4638,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2016 103),(R Z5221 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2741 117),Z6350,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3826,(R Z7253 u46 46),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),(R Z4823 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2193,(R Z5483 u91 91),Z2193,Z2193⟩,⟨(R u121 Z2942 121),(R Z6638 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z885,(R (R Z4053 u15 15) u79 79),Z7441,Z885⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z4937 u15 15) u79 79) u91 91),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2306,(R Z5817 u114 114),Z2306,Z2306⟩,⟨(R Z3180 u64 64),(R Z6789 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3242 128),(R Z6825 u46 46),(R u1 Z12 1)⟩,⟨Z942,(R (R Z4091 u15 15) u79 79),Z7501,Z942⟩,⟨(R u1 Z1663 1),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2379,(R Z5957 u74 74),Z2379,Z2379⟩⟩,⟨⟨(R u1 Z176 1),Z3477,Z7028,(R u1 Z176 1)⟩,⟨Z1114,Z4302,Z7699,Z1114⟩,⟨(R u117 Z1905 117),Z5081,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6198,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3677,(R Z7142 u74 74),(R u68 Z378 68)⟩,⟨Z1291,(R (R (R Z4737 u15 15) u78 78) u79 79),Z1291,Z1291⟩,⟨(R u103 Z2061 103),Z5311,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2762 53),(R Z6434 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z645,Z3876,Z7301,Z645⟩,⟨Z1487,(R Z4876 u78 78),Z1487,Z1487⟩,⟨Z2226,(R Z5560 u114 114),Z2226,Z2226⟩,⟨(R u121 Z2982 121),Z6722,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,Z6863,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z4113 u15 15) u79 79),Z7536,(R u4 Z987 4)⟩,⟨Z1738,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1738,Z1738⟩,⟨Z2413,Z6006,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z219 65),Z3539,(R Z7058 u74 74),(R u65 Z219 65)⟩,⟨Z1134,(R Z4397 u114 114),Z7742,Z1134⟩,⟨Z1955,Z5156,Z1955,Z1955⟩,⟨(R u52 Z2669 52),Z6266,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z446,Z3732,Z7192,Z446⟩,⟨Z1336,(R Z4759 u78 78),Z1336,Z1336⟩,⟨(R u121 Z2123 121),(R Z5384 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6502,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z669,(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z7358 u46 46),Z669⟩,⟨Z1519,(R Z4902 u78 78),Z1519,Z1519⟩,⟨Z2258,(R Z5697 u114 114),Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R Z6743 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3373,Z6910,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1041 53),(R Z4165 u114 114),Z7599,(R u53 Z1041 53)⟩,⟨(R u103 Z1797 103),(R (R Z5024 u15 15) u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6078,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3585,(R Z7084 u74 74),(R Z276 u78 78)⟩,⟨Z1178,(R Z4566 u114 114),Z7788,Z1178⟩,⟨Z1974,Z5192,Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6318,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z523,Z3778,Z7227,Z523⟩,⟨Z1364,(R Z4796 u78 78),Z1364,Z1364⟩,⟨Z2173,(R Z5430 u91 91),Z2173,Z2173⟩,⟨(R u121 Z2930 121),Z6581,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4023 u78 78),Z7418,(R u1 Z825 1)⟩,⟨Z1564,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1564,Z1564⟩,⟨Z2279,Z5786,Z2279,Z2279⟩,⟨(R u128 Z3097 128),Z6770,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3420,Z6968,(R u68 Z160 68)⟩,⟨Z1088,Z4234,(R Z7648 u46 46),Z1088⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2493,(R Z6138 u74 74),Z2493,Z2493⟩⟩,⟨⟨(R u4 Z341 4),Z3621,(R (R Z7114 u46 46) u74 74),(R u4 Z341 4)⟩,⟨Z1235,Z4654,Z1235,Z1235⟩,⟨(R u103 Z2023 103),(R Z5229 u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2745 117),Z6366,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3832,(R Z7261 u46 46),(R u68 Z577 68)⟩,⟨(R u96 Z1439 96),(R (R Z4843 u78 78) u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2198,(R (R Z5496 u91 91) u114 114),Z2198,Z2198⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨Z891,(R (R Z4057 u15 15) u79 79),Z7448,Z891⟩,⟨(R u96 Z1637 96),(R (R Z4944 u15 15) u79 79),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2319 u46 46),(R Z5827 u114 114),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6797,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3247 128),Z6834,(R u1 Z16 1)⟩,⟨Z966,(R (R Z4095 u15 15) u79 79),(R Z7508 u46 46),Z966⟩,⟨(R u65 Z1689 65),(R (R Z4970 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2386,Z5966,Z2386,Z2386⟩⟩,⟨⟨(R u1 Z186 1),Z3491,(R Z7040 u74 74),(R u1 Z186 1)⟩,⟨Z1118,(R Z4330 u91 91),Z7709,Z1118⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5092 u91 91),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2613,Z6212,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z389 1),Z3707,(R (R Z7154 u46 46) u74 74),(R u1 Z389 1)⟩,⟨Z1300,(R (R (R Z4743 u15 15) u78 78) u79 79),Z1300,Z1300⟩,⟨(R u57 Z2089 57),(R Z5320 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z6454,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3880,Z7310,(R (R Z649 u78 78) u79 79)⟩,⟨Z1497,(R Z4884 u78 78),Z1497,Z1497⟩,⟨Z2236,Z5585,Z2236,Z2236⟩,⟨(R u57 Z3002 57),Z6728,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,Z6871,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R (R Z4117 u15 15) u79 79),(R Z7561 u46 46),(R u68 Z1002 68)⟩,⟨Z1760,(R (R Z5001 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u103 Z2432 103),Z6018,(R u103 Z2432 103),(R u103 Z2432 103)⟩⟩,⟨⟨Z243,Z3548,(R (R Z7064 u46 46) u74 74),Z243⟩,⟨Z1151,Z4474,Z7751,Z1151⟩,⟨Z1962,Z5162,Z1962,Z1962⟩,⟨(R u56 (R u52 Z2673 52) 56),Z6276,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨Z453,Z3738,(R Z7198 u46 46),Z453⟩,⟨(R Z1340 u74 74),(R Z4765 u78 78),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2131,Z5395,Z2131,Z2131⟩,⟨(R u56 (R u52 Z2878 52) 56),(R Z6518 u46 46),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z758,(R Z3982 u78 78),Z7383,Z758⟩,⟨(R u96 Z1527 96),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2266,Z5706,Z2266,Z2266⟩,⟨(R u52 Z3060 52),Z6751,(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3382,Z6923,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1058 117),Z4185,(R Z7619 u46 46),(R u117 Z1058 117)⟩,⟨(R u103 Z1808 103),(R (R Z5029 u15 15) u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6102 u74 74),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z281,Z3593,(R Z7089 u74 74),Z281⟩,⟨Z1182,Z4594,(R Z7812 u46 46),Z1182⟩,⟨(R u103 Z2007 103),(R Z5202 u114 114),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2729 53),Z6329,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3794,Z7238,(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,(R (R Z4808 u78 78) u91 91),Z1397,Z1397⟩,⟨Z2183,(R Z5471 u91 91),Z2183,Z2183⟩,⟨(R u121 Z2934 121),Z6606,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4027 u78 78) u114 114),Z7428,(R u65 Z845 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z4928 u15 15) u79 79),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2284,Z5793,Z2284,Z2284⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6779,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3427,Z6979,(R u68 Z164 68)⟩,⟨Z1098,(R Z4253 u91 91),Z7657,Z1098⟩,⟨(R u68 Z1857 68),(R (R Z5049 u15 15) u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u128 Z2497 128),(R Z6150 u74 74),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u4 Z351 4),Z3637,(R Z7122 u74 74),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z4681 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u103 Z2027 103),Z5248,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2750 117),Z6381,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3840,(R Z7274 u46 46),(R u68 Z590 68)⟩,⟨Z1458,(R Z4859 u78 78),Z1458,Z1458⟩,⟨Z2209,(R Z5508 u91 91),Z2209,Z2209⟩,⟨(R u57 Z2950 57),Z6662,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z4062 u15 15) u79 79) u91 91),Z7456,(R Z913 u114 114)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z4949 u15 15) u79 79),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2325,(R Z5838 u114 114),Z2325,Z2325⟩,⟨(R u128 Z3198 128),Z6801,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u96 Z3294 96) 128),Z6843,(R u65 Z21 65)⟩,⟨Z970,(R (R Z4101 u15 15) u79 79),(R Z7518 u46 46),Z970⟩,⟨Z1706,(R (R Z4974 u15 15) u79 79),Z1706,Z1706⟩,⟨(R Z2397 u78 78),Z5978,(R Z2397 u78 78),(R Z2397 u78 78)⟩⟩,⟨⟨(R u65 Z202 65),Z3498,(R Z7047 u74 74),(R u65 Z202 65)⟩,⟨Z1122,(R (R Z4346 u91 91) u114 114),Z7720,Z1122⟩,⟨Z1937,Z5106,Z1937,Z1937⟩,⟨Z2659,Z6222,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),Z3713,(R (R Z7163 u46 46) u74 74),(R u1 Z398 1)⟩,⟨Z1310,(R (R (R Z4748 u15 15) u78 78) u79 79),Z1310,Z1310⟩,⟨(R u57 Z2097 57),Z5333,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6466,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨Z654,Z3884,Z7337,Z654⟩,⟨Z1505,(R (R Z4889 u78 78) u114 114),Z1505,Z1505⟩,⟨Z2240,Z5671,Z2240,Z2240⟩,⟨(R u57 Z3012 57),(R Z6734 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3341,(R Z6892 u74 74),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4122,Z7575,(R u68 Z1013 68)⟩,⟨(R Z1764 u114 114),(R (R (R Z5015 u15 15) u79 79) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u103 Z2441 103),Z6042,(R u103 Z2441 103),(R u103 Z2441 103)⟩⟩,⟨⟨Z250,Z3568,(R Z7071 u74 74),Z250⟩,⟨Z1160,(R Z4489 u114 114),(R Z7759 u46 46),Z1160⟩,⟨Z1966,Z5170,Z1966,Z1966⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6294,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z462,Z3753,Z7209,Z462⟩,⟨Z1347,(R Z4779 u78 78),Z1347,Z1347⟩,⟨Z2151,(R Z5403 u114 114),Z2151,Z2151⟩,⟨(R u57 Z2918 57),Z6549,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z3987 u78 78),Z7399,(R (R Z783 u15 15) u32 32)⟩,⟨Z1533,(R (R Z4913 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2270,Z5758,Z2270,Z2270⟩,⟨(R u52 Z3072 52),Z6759,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3388,Z6936,(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),Z4198,Z7633,(R u117 Z1065 117)⟩,⟨(R u4 Z1825 4),(R (R Z5034 u15 15) u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2485,(R Z6112 u74 74),Z2485,Z2485⟩⟩,⟨⟨Z310,Z3601,(R Z7098 u74 74),Z310⟩,⟨(R Z1203 u32 32),Z4610,(R Z7827 u46 46),(R Z1203 u32 32)⟩,⟨(R u103 Z2011 103),(R Z5214 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2736 53),(R Z6334 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3801,Z7245,(R u4 Z554 4)⟩,⟨Z1410,(R Z4816 u78 78),Z1410,Z1410⟩,⟨(R Z2187 u74 74),(R Z5478 u91 91),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u121 Z2938 121),Z6618,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z869,(R Z4045 u78 78),Z7435,Z869⟩,⟨(R u96 Z1581 96),(R (R Z4932 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2292,(R Z5806 u114 114),Z2292,Z2292⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6783,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3443,Z6995,(R u68 Z168 68)⟩,⟨Z1102,Z4266,(R Z7674 u46 46),Z1102⟩,⟨Z1871,(R (R Z5056 u15 15) u79 79),Z1871,Z1871⟩,⟨Z2502,(R Z6158 u74 74),Z2502,Z2502⟩⟩,⟨⟨(R u68 Z361 68),Z3644,(R Z7129 u74 74),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R Z4692 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u56 Z2044 56),(R Z5286 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6402,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z606,Z3859,(R Z7283 u46 46),Z606⟩,⟨Z1471,(R Z4865 u78 78),Z1471,Z1471⟩,⟨Z2216,(R Z5545 u114 114),Z2216,Z2216⟩,⟨(R u57 Z2954 57),Z6678,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z917,(R (R Z4068 u15 15) u79 79),(R Z7464 u46 46),Z917⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2336,(R Z5855 u114 114),Z2336,Z2336⟩,⟨Z3209,Z6813,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3234 u64 64),Z6821,(R u1 Z9 1)⟩,⟨Z938,(R (R Z4088 u15 15) u79 79),(R Z7479 u46 46),Z938⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2347,Z5895,Z2347,Z2347⟩⟩,⟨⟨(R u68 Z173 68),Z3471,(R Z7005 u46 46),(R u68 Z173 68)⟩,⟨Z1108,(R Z4289 u114 114),Z7691,Z1108⟩,⟨(R u53 Z1891 53),Z5078,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6186,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3671,(R Z7139 u74 74),(R u68 Z372 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z4734 u15 15) u78 78) u79 79),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u103 Z2057 103),(R Z5302 u114 114),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z619,Z3873,Z7296,Z619⟩,⟨Z1481,(R Z4871 u78 78),Z1481,Z1481⟩,⟨Z2222,Z5557,Z2222,Z2222⟩,⟨(R u121 Z2976 121),Z6718,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R u96 Z3306 96) 128),Z6853,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R Z4110 u15 15) u79 79),Z7533,(R u4 Z982 4)⟩,⟨Z1734,(R (R Z4993 u15 15) u79 79),Z1734,Z1734⟩,⟨Z2402,Z5994,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z213 65),Z3530,(R Z7055 u74 74),(R u65 Z213 65)⟩,⟨Z1127,Z4374,Z7736,Z1127⟩,⟨(R Z1950 u46 46),Z5148,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2665,Z6254,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z3726,Z7182,(R u65 Z430 65)⟩,⟨Z1325,(R Z4754 u78 78),Z1325,Z1325⟩,⟨(R u121 Z2117 121),Z5379,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2843 117),Z6484,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z663,(R (R (R Z3973 u15 15) u78 78) u79 79),Z7353,Z663⟩,⟨Z1510,(R Z4896 u78 78),Z1510,Z1510⟩,⟨Z2247,(R Z5693 u114 114),Z2247,Z2247⟩,⟨(R u121 Z3027 121),(R Z6739 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨Z88,Z3357,Z6902,Z88⟩,⟨(R u53 Z1032 53),Z4150,Z7592,(R u53 Z1032 53)⟩,⟨(R Z1790 u39 39),(R (R Z5021 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2461,Z6062,Z2461,Z2461⟩⟩,⟨⟨Z264,Z3581,(R (R Z7078 u46 46) u74 74),Z264⟩,⟨Z1172,Z4509,(R Z7783 u46 46),Z1172⟩,⟨Z1971,Z5184,Z1971,Z1971⟩,⟨(R u52 Z2690 52),Z6310,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R Z514 u15 15),Z3762,Z7222,(R Z514 u15 15)⟩,⟨Z1358,(R Z4792 u78 78),Z1358,Z1358⟩,⟨Z2163,(R Z5421 u91 91),Z2163,Z2163⟩,⟨(R u57 Z2927 57),Z6570,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z3996 u78 78),Z7412,(R u1 Z817 1)⟩,⟨Z1544,(R (R Z4919 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2275,(R Z5778 u114 114),Z2275,Z2275⟩,⟨(R u128 Z3090 128),Z6767,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3415,Z6953,(R u4 Z156 4)⟩,⟨Z1077,Z4222,Z7645,Z1077⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z5040 u15 15) u79 79),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u128 Z2490 128),(R Z6126 u74 74),(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3611,(R Z7110 u74 74),(R u4 Z335 4)⟩,⟨(R u96 Z1219 96),(R Z4649 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2018 103),Z5225,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2742 117),Z6354,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3827,Z7254,(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),(R Z4824 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2194,(R Z5485 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6642,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z887,(R (R Z4054 u15 15) u79 79),Z7444,Z887⟩,⟨(R u96 Z1633 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2308,Z5820,Z2308,Z2308⟩,⟨(R (R Z3181 u46 46) u64 64),Z6790,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 Z3243 128),Z6826,(R u1 Z13 1)⟩,⟨Z950,(R (R Z4092 u15 15) u79 79),Z7502,Z950⟩,⟨(R u1 Z1666 1),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2380,(R Z5958 u74 74),Z2380,Z2380⟩⟩,⟨⟨(R u1 Z180 1),Z3486,(R Z7031 u46 46),(R u1 Z180 1)⟩,⟨Z1115,(R Z4313 u91 91),(R Z7701 u46 46),Z1115⟩,⟨(R u117 Z1907 117),Z5085,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2573 52),Z6202,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u68 Z379 68),Z3691,(R Z7146 u74 74),(R u68 Z379 68)⟩,⟨Z1294,(R (R (R Z4739 u15 15) u78 78) u79 79),Z1294,Z1294⟩,⟨(R Z2082 u120 120),Z5312,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2763 53),Z6438,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3877,Z7302,(R (R Z646 u78 78) u79 79)⟩,⟨Z1490,(R (R Z4877 u78 78) u114 114),Z1490,Z1490⟩,⟨Z2228,Z5563,Z2228,Z2228⟩,⟨(R Z2998 u114 114),Z6725,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R Z6865 u46 46),(R u65 Z31 65)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R Z4114 u15 15) u79 79),Z7540,(R u52 (R u4 Z989 4) 52)⟩,⟨Z1739,(R (R Z4997 u15 15) u79 79),Z1739,Z1739⟩,⟨(R (R Z2423 u15 15) u39 39),Z6009,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩⟩,⟨⟨Z225,Z3540,(R Z7059 u74 74),Z225⟩,⟨Z1135,(R Z4398 u114 114),(R Z7744 u46 46),Z1135⟩,⟨Z1957,Z5157,Z1957,Z1957⟩,⟨(R u52 Z2670 52),Z6270,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z447,Z3733,Z7193,Z447⟩,⟨(R Z1337 u74 74),(R Z4761 u78 78),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u121 Z2125 121),Z5387,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2847 117),Z6506,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z675 u46 46),(R Z3977 u78 78),Z7359,(R Z675 u46 46)⟩,⟨Z1520,(R Z4903 u78 78),Z1520,Z1520⟩,⟨Z2259,Z5699,Z2259,Z2259⟩,⟨(R u121 Z3039 121),(R (R Z6744 u46 46) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3375,Z6911,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4166 u114 114),Z7600,(R u53 Z1043 53)⟩,⟨(R u103 Z1802 103),(R (R Z5026 u15 15) u79 79),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6082,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z277,Z3586,(R Z7085 u74 74),Z277⟩,⟨Z1179,Z4582,(R Z7791 u46 46),Z1179⟩,⟨Z1975,Z5194,Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3780,Z7228,(R (R Z540 u79 79) u91 91)⟩,⟨Z1367,(R Z4797 u78 78),Z1367,Z1367⟩,⟨Z2174,(R Z5451 u91 91),Z2174,Z2174⟩,⟨(R u121 Z2931 121),Z6582,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z833,(R Z4024 u78 78),Z7423,Z833⟩,⟨Z1566,(R (R Z4923 u15 15) u79 79),Z1566,Z1566⟩,⟨Z2280,Z5787,Z2280,Z2280⟩,⟨(R Z3102 u116 116),Z6773,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3422,Z6972,(R u68 Z161 68)⟩,⟨Z1090,Z4242,Z7649,Z1090⟩,⟨(R u68 Z1848 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u128 Z2494 128),(R Z6142 u74 74),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u4 Z345 4),Z3632,(R Z7115 u74 74),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z4655,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2024 103),Z5232,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2747 117),Z6370,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3833,(R Z7268 u46 46),(R u68 Z580 68)⟩,⟨(R Z1444 u91 91),(R Z4844 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2202,(R Z5500 u91 91),Z2202,Z2202⟩,⟨(R u57 Z2947 57),(R Z6657 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z895,(R (R Z4058 u15 15) u79 79),(R Z7449 u46 46),Z895⟩,⟨(R u96 Z1638 96),(R (R Z4945 u15 15) u79 79),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2320 u46 46),Z5829,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3195 128),Z6798,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3263,(R Z6835 u46 46),(R u1 Z17 1)⟩,⟨(R Z967 u91 91),(R (R Z4096 u15 15) u79 79),Z7509,(R Z967 u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z4971 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2388,Z5968,Z2388,Z2388⟩⟩,⟨⟨(R u1 Z188 1),Z3493,(R Z7042 u74 74),(R u1 Z188 1)⟩,⟨Z1119,(R Z4334 u91 91),(R Z7714 u46 46),Z1119⟩,⟨(R u117 Z1914 117),(R Z5099 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2622 52),Z6214,(R u52 Z2622 52),(R u52 Z2622 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3708,(R Z7158 u74 74),(R u1 Z392 1)⟩,⟨Z1302,(R (R (R Z4744 u15 15) u78 78) u79 79),Z1302,Z1302⟩,⟨(R u57 Z2091 57),(R Z5322 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6455,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R Z650 u78 78),Z3881,Z7323,(R Z650 u78 78)⟩,⟨Z1498,(R Z4886 u78 78),Z1498,Z1498⟩,⟨Z2237,Z5586,Z2237,Z2237⟩,⟨(R u57 Z3003 57),(R Z6731 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R Z6874 u46 46),Z35⟩,⟨(R u68 Z1004 68),(R (R Z4118 u15 15) u79 79),Z7567,(R u68 Z1004 68)⟩,⟨(R Z1761 u114 114),(R (R Z5012 u15 15) u79 79),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u103 Z2435 103),(R Z6030 u74 74),(R u103 Z2435 103),(R u103 Z2435 103)⟩⟩,⟨⟨Z244,Z3550,(R Z7068 u74 74),Z244⟩,⟨Z1152,Z4478,Z7754,Z1152⟩,⟨Z1963,Z5163,Z1963,Z1963⟩,⟨(R u52 Z2675 52),(R Z6278 u46 46),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z456,Z3739,Z7199,Z456⟩,⟨Z1342,(R Z4766 u78 78),Z1342,Z1342⟩,⟨Z2136,(R Z5397 u114 114),Z2136,Z2136⟩,⟨(R (R u56 Z2883 56) u64 64),Z6522,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z773,(R Z3984 u78 78),(R Z7384 u46 46),Z773⟩,⟨(R u96 Z1528 96),(R (R Z4907 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2267,Z5754,Z2267,Z2267⟩,⟨(R u52 Z3061 52),Z6754,(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3384,(R Z6928 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1059 117),Z4187,Z7620,(R u117 Z1059 117)⟩,⟨Z1815,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1815,Z1815⟩,⟨Z2481,(R Z6106 u74 74),Z2481,Z2481⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3594,(R (R Z7091 u46 46) u74 74),(R (R Z303 u15 15) u39 39)⟩,⟨(R u56 Z1186 56),(R Z4598 u114 114),Z7818,(R u56 Z1186 56)⟩,⟨(R u103 Z2008 103),Z5207,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2731 53),Z6330,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z546,Z3795,Z7242,Z546⟩,⟨Z1398,(R (R Z4811 u78 78) u91 91),Z1398,Z1398⟩,⟨(R Z2184 u74 74),(R Z5472 u91 91),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u121 Z2935 121),Z6608,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4038 u78 78),Z7429,(R u65 Z849 65)⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z4929 u15 15) u79 79),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2289,(R Z5796 u114 114),Z2289,Z2289⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6780,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3428,Z6986,(R u68 Z165 68)⟩,⟨Z1099,(R Z4254 u91 91),(R Z7663 u46 46),Z1099⟩,⟨(R u68 Z1859 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2498,(R (R Z6153 u46 46) u74 74),Z2498,Z2498⟩⟩,⟨⟨(R u4 Z352 4),Z3639,(R Z7123 u74 74),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z4682 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2028 103),Z5257,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2751 117),Z6382,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3841,Z7275,(R u68 Z592 68)⟩,⟨Z1461,(R Z4861 u78 78),Z1461,Z1461⟩,⟨Z2210,Z5525,Z2210,Z2210⟩,⟨(R u57 Z2951 57),Z6664,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z4063 u15 15) u79 79) u91 91),(R Z7457 u46 46),(R Z914 u114 114)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z4950 u15 15) u79 79),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2328,(R Z5842 u114 114),Z2328,Z2328⟩,⟨(R u128 Z3199 128),Z6803,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3296 128),(R Z6844 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z4102 u15 15) u79 79),Z7522,(R u4 Z973 4)⟩,⟨Z1712,(R (R Z4976 u15 15) u79 79),Z1712,Z1712⟩,⟨(R Z2398 u78 78),Z5982,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u65 Z206 65),Z3501,(R Z7048 u74 74),(R u65 Z206 65)⟩,⟨Z1123,(R Z4350 u91 91),(R Z7723 u46 46),Z1123⟩,⟨(R Z1945 u46 46),Z5113,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2660 u116 116),Z6224,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z404 1),Z3718,(R Z7164 u74 74),(R u1 Z404 1)⟩,⟨Z1311,(R (R (R Z4749 u15 15) u78 78) u79 79),Z1311,Z1311⟩,⟨(R u57 Z2100 57),Z5338,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6470,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z655,Z3885,Z7338,Z655⟩,⟨Z1506,(R (R Z4891 u78 78) u114 114),Z1506,Z1506⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R Z6735 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3351,(R Z6893 u74 74),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1018 u116 116),Z4126,Z7578,(R Z1018 u116 116)⟩,⟨Z1765,(R (R Z5016 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u103 Z2444 103),Z6046,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨Z251,Z3569,(R Z7072 u74 74),Z251⟩,⟨Z1161,(R Z4490 u114 114),Z7760,Z1161⟩,⟨Z1967,Z5171,Z1967,Z1967⟩,⟨(R u52 Z2680 52),Z6298,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z464,Z3756,Z7212,Z464⟩,⟨Z1348,(R Z4781 u78 78),Z1348,Z1348⟩,⟨(R Z2157 u46 46),(R Z5405 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2920 57),Z6550,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z3988 u78 78),Z7400,(R Z784 u32 32)⟩,⟨Z1535,(R (R Z4914 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2271,(R Z5762 u114 114),Z2271,Z2271⟩,⟨(R Z3075 u64 64),(R Z6760 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3390,Z6940,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4206,(R Z7639 u46 46),(R u117 Z1067 117)⟩,⟨(R u4 Z1827 4),(R (R Z5035 u15 15) u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2486 128),(R Z6114 u74 74),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u103 Z317 103),Z3606,(R (R Z7103 u46 46) u74 74),(R u103 Z317 103)⟩,⟨Z1209,Z4622,(R Z7833 u46 46),Z1209⟩,⟨(R u103 Z2012 103),(R Z5215 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2737 117),(R Z6336 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3803,Z7248,(R u4 Z555 4)⟩,⟨(R Z1415 u32 32),(R Z4817 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2188 u74 74),(R Z5479 u91 91),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u121 Z2939 121),Z6630,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z873,(R Z4047 u78 78),Z7438,Z873⟩,⟨(R u96 Z1583 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2293,Z5808,Z2293,Z2293⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6784,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3452,Z6996,(R u68 Z169 68)⟩,⟨Z1103,Z4274,(R Z7678 u46 46),Z1103⟩,⟨(R u53 Z1877 53),Z5057,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2507,(R Z6160 u74 74),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z365 68),Z3645,(R Z7131 u74 74),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),Z4697,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u56 Z2046 56),Z5287,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6406,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z607,Z3860,Z7284,Z607⟩,⟨Z1472,(R Z4867 u78 78),Z1472,Z1472⟩,⟨Z2217,Z5548,Z2217,Z2217⟩,⟨(R u57 Z2955 57),(R Z6690 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z922,(R (R Z4076 u15 15) u79 79),Z7465,Z922⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z4956 u15 15) u79 79) u91 91),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2342,(R Z5856 u114 114),Z2342,Z2342⟩,⟨Z3211,(R Z6814 u46 46),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39238 ok39238)
