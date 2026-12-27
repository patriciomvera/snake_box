import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s38637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 990888685379911706) (lf 90117)) (node (lf 15637881001) (lf 7516717084) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132620) (lf 1026933971449659456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312604388730732592) (lf 124809335144496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1384601) (lf 8926396460) (lf 936853186835775550) (lf 1384601)) (node (lf 62125695672361) (lf 95663551791148) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564237461) (lf 1135019264605814860) (lf 14564237461) (lf 14564237461)) (node (lf 1007707) (lf 7231790286609372577804) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 1035940073407561804) (lf 7674737344151785357360) (lf 1812111379)) (node (lf 1548349) (lf 1144039658134208556) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 1144050653250650202) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 1153003977508569102) (lf 3211535) (lf 3211535))) (node (node (lf 14966595727) (lf 126452763590758) (lf 1153043563148984382) (lf 14966595727)) (node (lf 127007486173379) (lf 927843783054721082) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117020816129196200) (lf 1022424877485293588) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 7010609506107596963860) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597573) (lf 2953019397) (lf 1153025968546758682) (lf 1597573)) (node (lf 26941055082509) (lf 113256140750876) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 136347495645248) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056419) (lf 1022431477776384068) (lf 2056419) (lf 2056419))) (node (node (lf 11476885643) (lf 95666438012974) (lf 140750777221190) (lf 11476885643)) (node (lf 3959840803) (lf 1144016568389681196) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038389123694614) (lf 1035941170838765646) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153060609606910140) (lf 936836692819181580) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1252013892092182534) (lf 1117005966212005966) (lf 1153049059767681072) (lf 1252013892092182534)) (node (lf 69823350956079) (lf 9150422825756193669166) (lf 69823350956079) (lf 69823350956079)) (node (lf 843875) (lf 9298194966416557129828) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 1153012773601722382) (lf 3277083) (lf 3277083))) (node (node (lf 999903581619536014) (lf 1144050653250650119) (lf 8191327260602071187536) (lf 999903581619536014)) (node (lf 7047094345) (lf 9150503897146556252218) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 1022439171270885398) (lf 2056431) (lf 2056431)) (node (lf 3490135) (lf 6936669408524805292054) (lf 3490135) (lf 3490135)))) (node (node (node (lf 565253) (lf 9060433948) (lf 120957286219812) (lf 565253)) (node (lf 25841409253391) (lf 125351037190172) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 136347495825472) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 999913473130086480) (lf 16712130775) (lf 16712130775))) (node (node (lf 9961448974183116652550) (lf 102263507599418) (lf 1153018272636338212) (lf 9961448974183116652550)) (node (lf 16577454247) (lf 1035940071326973996) (lf 16577454247) (lf 16577454247)) (node (lf 9076798002144061571222) (lf 1117010363385856086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310257855) (lf 1153018271025725452) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805780631) (lf 1135024762768031830) (lf 7231979464182001549372) (lf 10805780631)) (node (lf 11806208975238779568176) (lf 918829987938271278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108203214782563847118798918) (lf 1022398488668962828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 140752253468686) (lf 3522861) (lf 3522861))) (node (node (lf 1026913085091496068) (lf 837765192095219740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302214667) (lf 1035930175722438714) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 124808529707088) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 7231970436092025864214) (lf 3490145) (lf 3490145)))) (node (node (node (lf 204817) (lf 139646903238684) (lf 999895885037682736) (lf 204817)) (node (lf 96218744414351) (lf 1144039658134208540) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 9371909871923351961676) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303956300009) (lf 17181925596) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5435957263) (lf 8926216256) (lf 1153022671488221232) (lf 5435957263)) (node (lf 16711622825) (lf 1144031961552699436) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 1144031961552912470) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 8560172032700990390284) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 136348368306272) (lf 140752253845564) (lf 12550627467)) (node (lf 13758931139) (lf 95663954804782) (lf 13758931139) (lf 13758931139)) (node (lf 62129454243941) (lf 1022398488803180558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 846764700808478740) (lf 3473723) (lf 3473723))) (node (node (lf 7046766631) (lf 963872580610506780) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 9371981919621785370682) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735087) (lf 1022439172210409508) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 792721505682587674) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 7231952423892539605018) (lf 155655)) (node (lf 3959791659) (lf 927853678659469340) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784583) (lf 1135020364117164096) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 140752723509296) (lf 958515) (lf 958515))) (node (node (lf 1138699) (lf 138547391594540) (lf 140750240350270) (lf 1138699)) (node (lf 62126769446953) (lf 1135002771930857516) (lf 62126769446953) (lf 62126769446953)) (node (lf 118761350267028) (lf 963883576398102606) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056379) (lf 990874390789013516) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 1144026464464650316) (lf 990906279042613296) (lf 14161191059)) (node (lf 33539064438813) (lf 138546787516460) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579599) (lf 1117018059967332448) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178773) (lf 7010456380421731205134) (lf 3178773) (lf 3178773))) (node (node (lf 14966546583) (lf 1135033558861054054) (lf 1153035866970128452) (lf 14966546583)) (node (lf 8486466154191170060422) (lf 1026922976333267002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892971) (lf 140752723279892) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 7674701299961603538964) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597575) (lf 95666571690012) (lf 8191291202118238208026) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 1117005965339246620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 126450683084864) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389599349) (lf 1044959921273897028) (lf 8389599349) (lf 8389599349))) (node (node (lf 24740957921293) (lf 1135002772535476270) (lf 1044949473497514064) (lf 24740957921293)) (node (lf 12684927125) (lf 6040322092) (lf 12684927125) (lf 12684927125)) (node (lf 135804653084887) (lf 1144027563506270286) (lf 135804653084887) (lf 135804653084887)) (node (lf 14093884496544902529118) (lf 1044923083876270092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253527) (lf 1144027563976278094) (lf 7969840217733447778360) (lf 1253527)) (node (lf 17114325179) (lf 927837185984954414) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 9298276031209849946212) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 8560081961807954444302) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 4295327772) (lf 1044956073788506192) (lf 2617548835)) (node (lf 14564270279) (lf 927843784262795322) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 1022413882771505178) (lf 1859755) (lf 1859755)) (node (lf 3342681) (lf 846764700942696470) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1613957) (lf 126452763508764) (lf 936839992696242214) (lf 1613957)) (node (lf 91277957880799342247591950) (lf 138546787336220) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192781) (lf 1144050653250650176) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089207) (lf 140751447810128) (lf 2089207) (lf 2089207))) (node (node (lf 9961593105863866925062) (lf 1026922978548154426) (lf 1153035864822644772) (lf 9961593105863866925062)) (node (lf 135252682408102) (lf 1144026463994478636) (lf 135252682408102) (lf 135252682408102)) (node (lf 1777753) (lf 1035945568885276758) (lf 1777753) (lf 1777753)) (node (lf 9445881521099197104318) (lf 7969822179145682452492) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12416393365) (lf 125353251864666) (lf 990896384243122236) (lf 12416393365)) (node (lf 1597507) (lf 927837186790375470) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 1022408384273760268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 6789077440436839301140) (lf 3522863) (lf 3522863))) (node (node (lf 10847144907794660253702) (lf 963865983540641820) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 13758980291) (lf 1144016568389943354) (lf 13758980291) (lf 13758980291)) (node (lf 16980484325) (lf 124809469231198) (lf 16980484325) (lf 16980484325)) (node (lf 3424613) (lf 990895282181341206) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014184452) (lf 8926003244) (lf 936849888300892216) (lf 79791760605869320014184452)) (node (lf 8781442908838841073806) (lf 1144040757645852700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728707) (lf 1144026463994593356) (lf 1728707) (lf 1728707)) (node (lf 136905775325369) (lf 140753059471464) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956877) (lf 8926396480) (lf 990895283926171696) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 7516930092) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844702937114) (lf 125351037239386) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3383707) (lf 1153035863212032012) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 139646433230853) (lf 1153029269497610302) (lf 33537051025421)) (node (lf 15369609413) (lf 1035923578652721198) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 1022408384407977998) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375425) (lf 999887088139354132) (lf 3375425) (lf 3375425))) (node (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 9298276008120105762874) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1022425978204897318) (lf 16040911023) (lf 16040911023)) (node (lf 3441009) (lf 972865490777735194) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 7010609509406131847194) (lf 286731)) (node (lf 11745452171) (lf 1026932871938015260) (lf 11745452171) (lf 11745452171)) (node (lf 43435743043599) (lf 1035945568885194816) (lf 43435743043599) (lf 43435743043599)) (node (lf 974899) (lf 1130507972691607612) (lf 974899) (lf 974899))) (node (node (lf 2885804043) (lf 95666437619758) (lf 120959433703492) (lf 2885804043)) (node (lf 91882494649641645491159056) (lf 927843783054671916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775721031) (lf 9150548944137946316878) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711436586065756220) (lf 6936669403027247153164) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 945840594210685075) (lf 113258758094926) (lf 990910677089189936) (lf 945840594210685075)) (node (lf 68723839311917) (lf 7527109347266800336942) (lf 68723839311917) (lf 68723839311917)) (node (lf 139652943757518) (lf 1135033558256894048) (lf 139652943757518) (lf 139652943757518)) (node (lf 3293461) (lf 792721504877281294) (lf 3293461) (lf 3293461))) (node (node (lf 12819030159) (lf 136347495825415) (lf 1153049061109858372) (lf 12819030159)) (node (lf 4899528773) (lf 1135009369000771642) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443)) (node (lf 3178833) (lf 990906277163565076) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 112159246352412) (lf 999920073890840602) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 117654187327516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131406606491791) (lf 139646433230912) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523817079) (lf 1022435875957178438) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 102258876825607) (lf 140751985180760) (lf 81000834017446539126980612)) (node (lf 12349374612) (lf 136347495432236) (lf 12349374612) (lf 12349374612)) (node (lf 135804250415255) (lf 9371981930616901648462) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457101795695841518534718) (lf 1153011673955860492) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1253401) (lf 117654187327493) (lf 990906279579484216) (lf 1253401)) (node (lf 1564847) (lf 1026916379263500334) (lf 1564847) (lf 1564847)) (node (lf 107598678076773038304280612) (lf 1144040757645934694) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 7010609502809062080526) (lf 3162407) (lf 3162407))) (node (node (lf 1017906985415508131) (lf 6040158236) (lf 1153049061915164752) (lf 1017906985415508131)) (node (lf 15638012101) (lf 963872580879171642) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 124805576917028) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473755) (lf 999887088273571862) (lf 3473755) (lf 3473755)))) (node (node (node (lf 581639) (lf 8926396444) (lf 1044926383753330726) (lf 581639)) (node (lf 97318524510351) (lf 7516979228) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 8412643151291691417676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2039929) (lf 124809335472216) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 1116994971095728186) (lf 1153022670817132582) (lf 11745222795)) (node (lf 1515577) (lf 1035941170838618156) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1144031961552781398) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304291885304) (lf 7674692288364302270476) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14564139161) (lf 138547391594586) (lf 1153030368875036732) (lf 14564139161)) (node (lf 13624729795) (lf 9150512897748741242926) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022424876948422668) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 720660612706942996) (lf 3309873) (lf 3309873))) (node (node (lf 127005338427555) (lf 1035923578652311580) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 1116994970223116346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584211047) (lf 17181925536) (lf 7584211047) (lf 7584211047)) (node (lf 3424615) (lf 8191246163922941165590) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646727) (lf 112155286667271) (lf 140749837697080) (lf 1646727)) (node (lf 1450033) (lf 1135043453861691420) (lf 1450033) (lf 1450033)) (node (lf 14832836819) (lf 1144026463994642508) (lf 14832836819) (lf 14832836819)) (node (lf 136904835801273) (lf 6493893502061884063756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805715085) (lf 138547391594560) (lf 7674701315354766327856) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 7516979244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16913244364) (lf 138546787385434) (lf 16913244364) (lf 16913244364)) (node (lf 3260681) (lf 1153043559793541132) (lf 3260681) (lf 3260681))) (node (node (lf 10805797015) (lf 1035953267547095140) (lf 8560226103384309628990) (lf 10805797015)) (node (lf 56630687899719) (lf 1144009971320225838) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108608659657) (lf 1022431474152505358) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522881) (lf 7010555462912068419604) (lf 3522881) (lf 3522881))) (node (node (lf 11879653543) (lf 1144016568389681180) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 963882476215304256) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 140752723427366) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539313) (lf 140748227035162) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 1153024869035114522) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 1135019264605519900) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929465358) (lf 1144031961552699456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395718072385586) (lf 140754334220348) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624254603) (lf 963865986829303854) (lf 972886381901316166) (lf 13624254603)) (node (lf 97318457376912) (lf 1026922976333217836) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 113257214591054) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224653501) (lf 990876589812301836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1243008891927830532) (lf 1035941172919189582) (lf 999920075367235632) (lf 1243008891927830532)) (node (lf 16912982202) (lf 837765194645454894) (lf 16912982202) (lf 16912982202)) (node (lf 193520556818512) (lf 139646433362016) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277079) (lf 120957017636878) (lf 3277079) (lf 3277079))) (node (node (lf 855771900466610318) (lf 139646903238768) (lf 140752253927494) (lf 855771900466610318)) (node (lf 5436416069) (lf 918836584605384762) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 1022425977131155478) (lf 2056429) (lf 2056429)) (node (lf 3359063) (lf 999920073488187412) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 113258757996572) (lf 747687708834709540) (lf 1089541)) (node (lf 34637904994343) (lf 1117010363385823260) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297806) (lf 1144039658134208576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 140752723689542) (lf 8523800663) (lf 8523800663))) (node (node (lf 112159649513604) (lf 927843786745823290) (lf 1044957170078908510) (lf 112159649513604)) (node (lf 16577454265) (lf 963882476215304236) (lf 16577454265) (lf 16577454265)) (node (lf 122609976533143) (lf 117654187360342) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887647) (lf 7010555458514021908492) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3825410069) (lf 1026938371710943318) (lf 140752253812792) (lf 3825410069)) (node (lf 35738356260921) (lf 1135002771931004974) (lf 35738356260921) (lf 35738356260921)) (node (lf 1044961022799544484) (lf 1144050653250650224) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3309863) (lf 1153030365788028942) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 7516553244) (lf 140752388325470) (lf 10773348921001831055364)) (node (lf 1663051) (lf 9150548933142830039098) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 124807187529788) (lf 7584194637) (lf 7584194637)) (node (lf 3375457) (lf 1153018271696814102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 138546786828293) (lf 855780696961564720) (lf 1630343)) (node (lf 105015240155279) (lf 1035953265466703900) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 963882476886474828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164280) (lf 140754334449752) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 1144016568994218042) (lf 1153035864956862502) (lf 7600842263877932630150)) (node (lf 1515673) (lf 117654187327532) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 1035945569556414550) (lf 14564384969) (lf 14564384969)) (node (lf 17249042680) (lf 990896381021896716) (lf 17249042680) (lf 17249042680))) (node (node (lf 50031738707987) (lf 125353386082400) (lf 1153035866433257532) (lf 50031738707987)) (node (lf 1613893) (lf 963865985285799982) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 124809334849548) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 7674539170375017906196) (lf 3277113) (lf 3277113))) (node (node (lf 1384489) (lf 1144009971319816220) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1026922977138868282) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 1022420480512458788) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 1153040261929697302) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1646725) (lf 6040158215) (lf 120958896832572) (lf 1646725)) (node (lf 35737416622121) (lf 95661806960684) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832787605) (lf 1035940071998275660) (lf 14832787605) (lf 14832787605)) (node (lf 1121531562716496056) (lf 990869992742436876) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14027071633) (lf 963882479369502796) (lf 8560145030894435418160) (lf 14027071633)) (node (lf 1126004373065261210) (lf 1035953265466703916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 69825498701915) (lf 126451354222682) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 5682272792713718054926) (lf 3195149) (lf 3195149))) (node (node (lf 10805764239) (lf 1135032459349426276) (lf 1153040264614051902) (lf 10805764239)) (node (lf 113812943986883) (lf 1135002771931398190) (lf 113812943986883) (lf 113812943986883)) (node (lf 1117020816129425608) (lf 1044959917650018318) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342661) (lf 6936804515414115024916) (lf 3342661) (lf 3342661))) (node (node (lf 12416524453) (lf 6040322076) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629901) (lf 1144026463994478656) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510992432) (lf 1022424879364341808) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408249) (lf 6936768489915630878746) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1153018271965249562) (lf 155653)) (node (lf 1400875) (lf 136347495432220) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1035941170838618176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 999895880944042032) (lf 974965) (lf 974965))) (node (node (lf 1646745) (lf 7516553223) (lf 972881983854805054) (lf 1646745)) (node (lf 35737416605713) (lf 95663954444332) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832672917) (lf 1144026463994773580) (lf 14832672917) (lf 14832672917)) (node (lf 1007675) (lf 6789077436038792790028) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 112159112429644) (lf 7969885249331675054128) (lf 1812127763)) (node (lf 35738222026797) (lf 126451354222636) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451415) (lf 1144052852273938522) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 6493947546356924235790) (lf 3244303) (lf 3244303))) (node (node (lf 14966841505) (lf 126451354222599) (lf 1153049060707205182) (lf 14966841505)) (node (lf 127008023109831) (lf 963872580610555962) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020815994978472) (lf 1130511268542185492) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391821) (lf 7674692292762348781588) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138823) (lf 2953019399) (lf 990900780007997466) (lf 1138823)) (node (lf 33538393350157) (lf 1026933971449659420) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 138546787336256) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056403) (lf 1022435875822960708) (lf 2056403) (lf 2056403))) (node (node (lf 13624369291) (lf 95666572230702) (lf 972891879459455056) (lf 13624369291)) (node (lf 12685090981) (lf 112155286831148) (lf 12685090981) (lf 12685090981)) (node (lf 122610110882003) (lf 113257214640206) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153060609606779068) (lf 972865489838211084) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10256777027746147745798) (lf 1117005966346223694) (lf 7010609525898806263864) (lf 10256777027746147745798)) (node (lf 69823216705583) (lf 9297996778346138517550) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876195) (lf 9371981942711529554020) (lf 1876195) (lf 1876195)) (node (lf 3375389) (lf 6936768483318561112078) (lf 3375389) (lf 3375389))) (node (node (lf 999903581216882830) (lf 1144052852743716988) (lf 8560262142076933308496) (lf 999903581216882830)) (node (lf 7047159881) (lf 9298077849736501100602) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1044959918186889238) (lf 1958091) (lf 1958091)) (node (lf 3178841) (lf 7010456384819777716246) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155205) (lf 9060483100) (lf 1044925284241702948) (lf 1155205)) (node (lf 34637770743823) (lf 126450683035676) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843434573) (lf 138546787516480) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 1022439175163199568) (lf 2040055) (lf 2040055))) (node (node (lf 9961593089371192508422) (lf 102263641817146) (lf 990895283120865316) (lf 9961593089371192508422)) (node (lf 16577454231) (lf 112157702848556) (lf 16577454231) (lf 16577454231)) (node (lf 9076770979996205891734) (lf 1135024762163773526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106334) (lf 6936804511016068513804) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 7305766440476973973564) (lf 12416393367)) (node (lf 1441187619047702584) (lf 918829989012013102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118798886) (lf 1022399588180606988) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 1153043559927758862) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 95661806960668) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 102262098313274) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 124809066578008) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 7305757412386998288406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 139647037456412) (lf 140749300826160) (lf 335889)) (node (lf 131403384938639) (lf 126451354222620) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 112156629221452) (lf 1728595) (lf 1728595)) (node (lf 141303956299993) (lf 1044959923018727518) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3288473613) (lf 8926265408) (lf 7010609521500759752752) (lf 3288473613)) (node (lf 1531963) (lf 6443188268) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 9298276023513268551766) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3416479) (lf 990900779068473356) (lf 3416479) (lf 3416479))) (node (node (lf 102264984453258) (lf 136348502524000) (lf 8560289152679581302844) (lf 102264984453258)) (node (lf 125907840311491) (lf 95665028546606) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022399588314824718) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 936836693356052500) (lf 3506491) (lf 3506491))) (node (node (lf 3288670245) (lf 102260621656092) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1116994970223247418) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 1044959919126413348) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 846764701211131930) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3441021) (lf 7674674281662374150170) (lf 286727)) (node (lf 3959808043) (lf 963882476215304220) (lf 3959808043) (lf 3959808043)) (node (lf 44535523106831) (lf 1144027563506122816) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007735) (lf 140754334122032) (lf 1007735) (lf 1007735))) (node (node (lf 1006739467) (lf 139646903238700) (lf 891820489096872004) (lf 1006739467)) (node (lf 62126769446929) (lf 1144009971319816236) (lf 62126769446929) (lf 62126769446929)) (node (lf 120960373522580) (lf 8412679181188222074958) (lf 120960373522580) (lf 120960373522580)) (node (lf 2072701) (lf 720660612170072076) (lf 2072701) (lf 2072701))) (node (node (lf 10403111059) (lf 963883578881130574) (lf 8191291214212866113584) (lf 10403111059)) (node (lf 68723570860077) (lf 139646433361964) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967038159) (lf 1144039658134208608) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 7969687072256372719630) (lf 3195157) (lf 3195157))) (node (node (lf 12819062927) (lf 1144040758115811430) (lf 8560262135479863541828) (lf 12819062927)) (node (lf 8486466157489772093574) (lf 1035930175722225722) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909387) (lf 140754333892628) (lf 909387) (lf 909387)) (node (lf 3408207) (lf 990896381558767636) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1204363) (lf 102263641554972) (lf 1153035864151556122) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 1135020364117164060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439694991) (lf 7516979264) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131109) (lf 140752723673156) (lf 8121131109) (lf 8121131109))) (node (node (lf 42334217805837) (lf 1144009971790233646) (lf 140751448309840) (lf 42334217805837)) (node (lf 103366442385556) (lf 6442975276) (lf 103366442385556) (lf 103366442385556)) (node (lf 122610110881943) (lf 1026933972255146062) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529086) (lf 140748226920460) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1237139) (lf 1144027564110495822) (lf 990895284463042616) (lf 1237139)) (node (lf 12819325103) (lf 963865983540789294) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 1153018271159943182) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 112155286667292) (lf 140752254009424) (lf 11208532131)) (node (lf 15638012103) (lf 8486430117691059191866) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 1022424877887946778) (lf 2056395) (lf 2056395)) (node (lf 3359067) (lf 891800697216483350) (lf 3359067) (lf 3359067)))) (node (node (node (lf 122887) (lf 126450682527751) (lf 972868789715271718) (lf 122887)) (node (lf 91277957943850287122169870) (lf 139646433181724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 1144052852273938496) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 140752723771472) (lf 16577781975) (lf 16577781975))) (node (node (lf 96216999387275) (lf 1026922978682372154) (lf 1153049058962374692) (lf 96216999387275)) (node (lf 135252682408086) (lf 113255738097708) (lf 135252682408086) (lf 135252682408086)) (node (lf 53332287348809) (lf 117655261151318) (lf 53332287348809) (lf 53332287348809)) (node (lf 9408965512754617893054) (lf 990893082486964236) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877013) (lf 8926396506) (lf 1153025970828460092) (lf 14563877013)) (node (lf 4765294659) (lf 927837187193028654) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 1022413881831981068) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178801) (lf 6936651393026784149524) (lf 3178801) (lf 3178801))) (node (node (lf 11745435815) (lf 95663551791132) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 1026922976333529146) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 138003608764510) (lf 15906676941) (lf 15906676941)) (node (lf 3457381) (lf 8560136009401529499670) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187975) (lf 9060220972) (lf 972878685319921720) (lf 1187975)) (node (lf 8781505959783715651726) (lf 136347495825436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728659) (lf 1026932871938179148) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 5534662810227242549260) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805715087) (lf 9060614208) (lf 8191201142220318539824) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 139646433181740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388194831515674) (lf 126450683084890) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 990910674673270796) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 139646903238752) (lf 7969930293024530235454) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 95665028595758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1022413881966198798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408193) (lf 1044923084413141012) (lf 3408193) (lf 3408193))) (node (node (lf 7046832169) (lf 102262098051100) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 9372062984415078187066) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1022431475763118118) (lf 17114718415) (lf 17114718415)) (node (lf 3457393) (lf 120957017735194) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 7674692296060883664922) (lf 548875)) (node (lf 12550758563) (lf 1035940071326973980) (lf 12550758563) (lf 12550758563)) (node (lf 52232104534031) (lf 117655261069376) (lf 52232104534031) (lf 52232104534031)) (node (lf 811091) (lf 1022424880169648188) (lf 811091) (lf 811091))) (node (node (lf 9597722763) (lf 95666571837486) (lf 1044942876427747396) (lf 9597722763)) (node (lf 91882494649641645356941328) (lf 963872580610506796) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232775720983) (lf 9298122896727891165262) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065690684) (lf 7010456379322219577356) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1220629) (lf 113258623926350) (lf 8191327243009885143088) (lf 1220629)) (node (lf 68723839311901) (lf 7600896323561772761134) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690018385) (lf 1144040757645852768) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 828750301896310798) (lf 3162391) (lf 3162391))) (node (node (lf 14966513807) (lf 136348502524016) (lf 8191291226307494019142) (lf 14966513807)) (node (lf 5436416071) (lf 1144016568389730362) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 1022420479572934678) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3244369) (lf 8191291198819703324692) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 113254932381701) (lf 140752253567002) (lf 1597587)) (node (lf 1433647) (lf 1026938369496236060) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1035953265466703936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1022439174492110918) (lf 8121147495) (lf 8121147495))) (node (node (lf 112709673787531) (lf 102263641604154) (lf 122060555944030) (lf 112709673787531)) (node (lf 12617810068) (lf 138546787123244) (lf 12617810068) (lf 12617810068)) (node (lf 122609976631495) (lf 1117005965339525198) (lf 122609976631495) (lf 122609976631495)) (node (lf 141304358953199) (lf 7010510422517748121612) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1677910037) (lf 117656670437462) (lf 8191291218610912624696) (lf 1677910037)) (node (lf 17114325167) (lf 1035923578652459054) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 9298276032309361573990) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211559) (lf 1153024868229808142) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 6442811420) (lf 999920078051590232) (lf 1351717)) (node (lf 14564335817) (lf 963872581281824826) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 124805711134758) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 140748227002390) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 9060614172) (lf 140748629737510) (lf 1171591)) (node (lf 105015240155303) (lf 136347495694364) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858317001) (lf 9150512914241415659596) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528306077785) (lf 1022439175700070488) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 1116994971229945914) (lf 1153025969352065062) (lf 13892706443)) (node (lf 1405158271937216536) (lf 113257214492716) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 66526963769369) (lf 8486529212276024311894) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304291885304) (lf 990895281510252556) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 7969822190145161576596) (lf 139646903238746) (lf 7969930291925018607676) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 9298086850338686091310) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1022425976460066828) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 6493947549655459119124) (lf 3178809) (lf 3178809))) (node (node (lf 15503515811) (lf 95665028186140) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1135009369001033786) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 1022408385884373028) (lf 8523751535) (lf 8523751535)) (node (lf 3457383) (lf 7969930271034297679894) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1187973) (lf 112159246352428) (lf 855787294031331388) (lf 1187973)) (node (lf 26941189365801) (lf 1144050653250650140) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564352197) (lf 8486529206778466173004) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410315186392) (lf 6789041407241773760524) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11879456909) (lf 139646903238720) (lf 7969849220534656024624) (lf 11879456909)) (node (lf 105016045559963) (lf 136347495694380) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 139646433230938) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1153049057351761932) (lf 3293449) (lf 3293449))) (node (node (lf 10805797007) (lf 1035953267681312868) (lf 1153035866567475262) (lf 10805797007)) (node (lf 56630687948871) (lf 1035923579323858990) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 124809334865934) (lf 136904835915945) (lf 136904835915945)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567))) (node (node (lf 12416524455) (lf 112155286831132) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629957) (lf 112156629106752) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695761) (lf 1022418282294476848) (lf 62129722695761) (lf 62129722695761)) (node (lf 3424627) (lf 990882088310046746) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 7674701303260138422298) (lf 1138821)) (node (lf 24741897609229) (lf 1144026463994478620) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 6443188288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056439) (lf 1022424880303865918) (lf 2056439) (lf 2056439))) (node (node (lf 10403045515) (lf 95666437832750) (lf 120959567921222) (lf 10403045515)) (node (lf 11879694480) (lf 1035930175722176556) (lf 11879694480) (lf 11879694480)) (node (lf 103367511432038939215151174) (lf 1117005965339344974) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224522429) (lf 792721504743063564) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1220755) (lf 1035941173053407310) (lf 1044956071641022512) (lf 1220755)) (node (lf 1564735) (lf 8412553062806469427246) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1135043453861691488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293463) (lf 999887087736700942) (lf 3293463) (lf 3293463))) (node (node (lf 999887088542466190) (lf 139647037456496) (lf 1153043563685855302) (lf 999887088542466190)) (node (lf 5973286981) (lf 918836585008037946) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 1022431474689376278) (lf 1941707) (lf 1941707)) (node (lf 3408215) (lf 140752253517844) (lf 3408215) (lf 3408215)))) (node (node (node (lf 106501) (lf 117656670355484) (lf 792723705108496420) (lf 106501)) (node (lf 26941189316623) (lf 1135024762163740700) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125265038) (lf 126451354222656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 1022435876628267088) (lf 7986798679) (lf 7986798679))) (node (node (lf 112159850864772) (lf 927843786880041018) (lf 140752387833950) (lf 112159850864772)) (node (lf 12416508055) (lf 112156226453548) (lf 12416508055) (lf 12416508055)) (node (lf 135804116066455) (lf 1026938369496268886) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 7231916387398939181068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5972893717) (lf 1035945571099918422) (lf 8560289150480558047288) (lf 5972893717)) (node (lf 35738356260913) (lf 1144009971319963694) (lf 35738356260913) (lf 35738356260913)) (node (lf 1062975421309026468) (lf 1144052852273938544) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375405) (lf 1153035863346249742) (lf 3375405) (lf 3375405))) (node (node (lf 10773348923201055662084) (lf 136347495268380) (lf 140753059414120) (lf 10773348923201055662084)) (node (lf 5302231115) (lf 9298122885732774887482) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 124807321747518) (lf 7584194605) (lf 7584194605)) (node (lf 3408225) (lf 6936804516513626652694) (lf 3408225) (lf 3408225)))) (node (node (node (lf 139271) (lf 138547391594524) (lf 936845490254381104) (lf 139271)) (node (lf 131404458762415) (lf 125351842578460) (lf 131404458762415) (lf 131404458762415)) (node (lf 941365585509941392) (lf 963882477960216652) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466033208) (lf 124809469722718) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1187857) (lf 112159112134720) (lf 1153049059096592422) (lf 1187857)) (node (lf 2039993) (lf 1026938369496236076) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 9150621006130030886998) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 8191210129628363997196) (lf 3162371) (lf 3162371))) (node (node (lf 10404224881745549475850) (lf 126452763508832) (lf 8191327249606954909756) (lf 10404224881745549475850)) (node (lf 11953832472922519257092) (lf 9150548926545760272430) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076843046387410583718) (lf 1022439170599796748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 990876590349172756) (lf 3309881) (lf 3309881))) (node (node (lf 2751782949) (lf 102258876825628) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 1035930176393625658) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 1022424878559035428) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 140752253534230) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253521) (lf 8926265388) (lf 999902482107449404) (lf 1253521)) (node (lf 62125695688745) (lf 918829986595848236) (lf 62125695688745) (lf 62125695688745)) (node (lf 14161584277) (lf 9150621000632472748108) (lf 14161584277) (lf 14161584277)) (node (lf 1153058409375531192) (lf 720657313635139596) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14027202705) (lf 963882479503720524) (lf 1153025970023153712) (lf 14027202705)) (node (lf 9224227824150619963546) (lf 125351842578476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690001999) (lf 136347495825498) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 6936651389728249266190) (lf 3244301) (lf 3244301))) (node (node (lf 12819112087) (lf 1144039658604183652) (lf 999920076306759742) (lf 12819112087)) (node (lf 118211393167559) (lf 1144009971320356910) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425576) (lf 140752723230734) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 7674674278363839266836) (lf 3211591) (lf 3211591))) (node (node (lf 15637749925) (lf 6442975260) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 963883575726948416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225344864161882050265136) (lf 1022425978875985968) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3424633) (lf 7010555466210603302938) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 6936804518712649908250) (lf 548869)) (node (lf 3154485291) (lf 138546787123228) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 113257214492736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 1022439173015715888) (lf 958563) (lf 958563))) (node (node (lf 1646761) (lf 9060614188) (lf 120959031050302) (lf 1646761)) (node (lf 62126769446957) (lf 1026916379263352876) (lf 62126769446957) (lf 62126769446957)) (node (lf 120960776290500) (lf 9372062994310682837068) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072827) (lf 6936651388628737638412) (lf 2072827) (lf 2072827))) (node (node (lf 10134659219) (lf 1117004866700378188) (lf 1153030368069730352) (lf 10134659219)) (node (lf 35738222026781) (lf 1144040757645852716) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451407) (lf 1035953265466703968) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 6789095451536813932558) (lf 3260687) (lf 3260687))) (node (node (lf 10403111055) (lf 126452897808486) (lf 7969930296323065118788) (lf 10403111055)) (node (lf 7896134315035445444742) (lf 102260621705274) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 1022439171136667668) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 990895282047123476) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204359) (lf 9060057116) (lf 7969930273233320935450) (lf 1204359)) (node (lf 33538124849165) (lf 1035941170838618140) (lf 33538124849165) (lf 33538124849165)) (node (lf 131406606508239) (lf 139646433181760) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859795) (lf 124809335308356) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 120960239009872) (lf 7453250302387237781643)) (node (lf 12685090965) (lf 113254932676652) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748167) (lf 1117005965339394126) (lf 119311441748167) (lf 119311441748167)) (node (lf 1139548160517701820) (lf 120957017620492) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1252047977019793414) (lf 1135020364721520718) (lf 7231970454783723536440) (lf 1252047977019793414)) (node (lf 12819325103) (lf 9371783754641110941742) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 1135032458745348196) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 7674638246268285353998) (lf 3490077) (lf 3490077))) (node (node (lf 10805772432) (lf 95660598984732) (lf 1153040265822011472) (lf 10805772432)) (node (lf 13490512069) (lf 9371864826031473524794) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 140754333909014) (lf 1958059) (lf 1958059)) (node (lf 3227993) (lf 990876590483390486) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1220741) (lf 125353251864604) (lf 140748495519780) (lf 1220741)) (node (lf 34637770711055) (lf 7516930076) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192783) (lf 139646433361984) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783975) (lf 1130525566220091472) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723237347941498886) (lf 102263507648570) (lf 1153024869706203172) (lf 81605370723237347941498886)) (node (lf 16577257623) (lf 1117004865827602476) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061472918) (lf 1144031961552732246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106302) (lf 7010591487311040937996) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14563877015) (lf 8926265434) (lf 7674701321951836094524) (lf 14563877015)) (node (lf 1441187619047702576) (lf 9150503890549486485550) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108203214782563297027211302) (lf 124805308317708) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 1153049057485979662) (lf 3408175) (lf 3408175))) (node (node (lf 10846892702916925472774) (lf 918829986595848220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107521035) (lf 1116994970223067194) (lf 6107521035) (lf 6107521035)) (node (lf 8389500973) (lf 15235514528) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 7674692293861860409366) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598033) (lf 95666437472300) (lf 846777895753318456) (lf 598033)) (node (lf 7010555477762724118670) (lf 1117019159478976540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 112157702963276) (lf 6107619411) (lf 6107619411)) (node (lf 141303956299961) (lf 140752723886174) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5435957261) (lf 125353251864640) (lf 7674692308155511570480) (lf 5435957261)) (node (lf 34638710399003) (lf 125351037190188) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 9372062999808240975958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3514795) (lf 990906276626694156) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 138547391594592) (lf 1153043563014766652) (lf 15944730714125)) (node (lf 13758963909) (lf 1135002771931217966) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 1022401787338113038) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 972865490375082004) (lf 3522875) (lf 3522875))) (node (node (lf 3825541157) (lf 102261024309276) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1135009369001164858) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 140752723410980) (lf 17114718439) (lf 17114718439)) (node (lf 3375473) (lf 855771900465889306) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548871) (lf 3473789) (lf 990893083426488346) (lf 548871)) (node (lf 11745452195) (lf 112156226453532) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 117653784674368) (lf 52232238784527) (lf 52232238784527)) (node (lf 974947) (lf 1022424879901212728) (lf 974947) (lf 974947))) (node (node (lf 1812045835) (lf 837765197128482862) (lf 936856485370658884) (lf 1812045835)) (node (lf 91880723694654925561987088) (lf 102258876825644) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960776175764) (lf 8486466157483194499150) (lf 120960776175764) (lf 120960776175764)) (node (lf 1711436586065756268) (lf 6493947545257412608012) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161207443) (lf 963883579015348302) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 68723570860061) (lf 1144052852273938476) (lf 68723570860061) (lf 68723570860061)) (node (lf 17114587351) (lf 126451354222688) (lf 17114587351) (lf 17114587351)) (node (lf 3227925) (lf 990876589946519566) (lf 3227925) (lf 3227925))) (node (node (lf 14966546575) (lf 136347495825413) (lf 999920076709412932) (lf 14966546575)) (node (lf 8486466157489704943750) (lf 102262098100282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 124805308399638) (lf 909355) (lf 909355)) (node (lf 3440975) (lf 1153025968144105492) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335435) (lf 8926003228) (lf 990910675612794906) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 1144027563506122780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131406606491847) (lf 136347495694400) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 140754334285892) (lf 8389566565) (lf 8389566565))) (node (node (lf 80999653353768227677749252) (lf 102258876825605) (lf 120960775880792) (lf 80999653353768227677749252)) (node (lf 12617973924) (lf 125351036977196) (lf 12617973924) (lf 12617973924)) (node (lf 135804250415303) (lf 9371972923417646891086) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902398014) (lf 7231862344203410636812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429642899) (lf 117656670388310) (lf 1153024871048380472) (lf 14429642899)) (node (lf 140200551866543) (lf 95663551938606) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 1117019159479058534) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 6936804512115580141582) (lf 3260709) (lf 3260709))) (node (node (lf 11476967587) (lf 113254932512796) (lf 8560289163674697580624) (lf 11476967587)) (node (lf 14027399365) (lf 927843785336537146) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 124809334964250) (lf 2056363) (lf 2056363)) (node (lf 3391835) (lf 972865490509299734) (lf 3391835) (lf 3391835)))) (node (node (node (lf 188423) (lf 126452897726492) (lf 120957420437542) (lf 188423)) (node (lf 97318524510375) (lf 125351037239324) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 7896134317226884448332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 140751448006736) (lf 2023655) (lf 2023655))) (node (node (lf 11745239183) (lf 102262098051077) (lf 8560081975002093977638) (lf 11745239183)) (node (lf 135252279607446) (lf 113256140750892) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526963769431) (lf 1117010363385905238) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304359002361) (lf 1153022669072302092) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12416458905) (lf 9060614234) (lf 7969876248729490063420) (lf 12416458905)) (node (lf 13356277955) (lf 8486430111093989425198) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1022418279878557708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211569) (lf 7674521155976508391444) (lf 3211569) (lf 3211569))) (node (node (lf 15503532199) (lf 95663954444316) (lf 15503532199) (lf 15503532199)) (node (lf 13893198019) (lf 1035930175722487866) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 127558583844968) (lf 16980484301) (lf 16980484301)) (node (lf 3359079) (lf 1153024868766679062) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1253511) (lf 112155286667269) (lf 120958628397112) (lf 1253511)) (node (lf 8781505959783715618958) (lf 138546787516444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 112157703012428) (lf 14430134467) (lf 14430134467)) (node (lf 141303956185273) (lf 5682236762817187397644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456911) (lf 136348368306240) (lf 8560136023695180660784) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 125351037239340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 7516979290) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 999920072951316492) (lf 3211529) (lf 3211529))) (node (node (lf 1279055281468424212) (lf 139646433230855) (lf 990906279982137406) (lf 1279055281468424212)) (node (lf 1630279) (lf 1116988373153349678) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 1022424877082640398) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473729) (lf 140748226986004) (lf 3473729) (lf 3473729))) (node (node (lf 7046897705) (lf 1116994970222805020) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 9372080998813587701818) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718383) (lf 124809335062566) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 999887088542007322) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 990895282449776666) (lf 286739)) (node (lf 12550758539) (lf 112157702848540) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1117010363385823296) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 1130525564877914172) (lf 811059) (lf 811059))) (node (node (lf 10403029131) (lf 918829990421299246) (lf 140750643003460) (lf 10403029131)) (node (lf 97318457376912) (lf 102260621656108) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106488855) (lf 9371909873022863589454) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347516) (lf 7674539165976971395084) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182728842672787832836) (lf 113258758144078) (lf 8560262124484747264048) (lf 10182728842672787832836)) (node (lf 68723570745373) (lf 7896044228741662457902) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315920) (lf 136347495825504) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 936836692953399310) (lf 3211543) (lf 3211543))) (node (node (lf 14966841495) (lf 138547391594608) (lf 1153035867104346182) (lf 14966841495)) (node (lf 5973286983) (lf 7600977394952135344186) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1130506870629826582) (lf 1958125) (lf 1958125)) (node (lf 3260753) (lf 1153035863748902932) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 113258623778844) (lf 1153043560733065242) (lf 1597603)) (node (lf 34637904994347) (lf 1035945568885194780) (lf 34637904994347) (lf 34637904994347)) (node (lf 8191291231262545068174) (lf 125351842578496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 1130525565549002822) (lf 8121147479) (lf 8121147479))) (node (node (lf 79174300680324) (lf 918836587491065914) (lf 127558114082920) (lf 79174300680324)) (node (lf 12819308711) (lf 139646432968748) (lf 12819308711) (lf 12819308711)) (node (lf 118211661586583) (lf 1135020364117442638) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953183) (lf 6789194529629104635916) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3825410071) (lf 117654187327495) (lf 8560226100085774745656) (lf 3825410071)) (node (lf 2089151) (lf 95665028333614) (lf 2089151) (lf 2089151)) (node (lf 1062977070778040516) (lf 9372063008604333998182) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227943) (lf 8191210130727875624974) (lf 3227943) (lf 3227943))) (node (node (lf 55528357437477) (lf 125351036813340) (lf 1153043564893814872) (lf 55528357437477)) (node (lf 15638077641) (lf 8486466146488078221370) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 124806382223408) (lf 7584194661) (lf 7584194661)) (node (lf 3539291) (lf 990882088041611286) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 136348368306204) (lf 828759099197292592) (lf 1237127)) (node (lf 97318524477583) (lf 138546787385372) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 9371873843126332932172) (lf 114912858316945) (lf 114912858316945)) (node (lf 66527500640313) (lf 1044959922616074328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 113811198697611) (lf 1135009369739460666) (lf 8191291208715307974694) (lf 113811198697611)) (node (lf 1405189058262794264) (lf 1144027563506122796) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691792317210438467608) (lf 9150611998930776129622) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249059068) (lf 1153024868095590412) (lf 17249059068) (lf 17249059068))) (node (node (lf 1269787) (lf 139647037456474) (lf 990906279847919676) (lf 1269787)) (node (lf 14161633475) (lf 963865983809404974) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022431474018287628) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211577) (lf 6789095454835348815892) (lf 3211577) (lf 3211577))) (node (node (lf 15503581351) (lf 1116988373152940060) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1144016568389992506) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1022413883442593828) (lf 7584211023) (lf 7584211023)) (node (lf 3539303) (lf 8191291199919214952470) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1253509) (lf 113258623778860) (lf 936852087324147772) (lf 1253509)) (node (lf 35737416622125) (lf 1144052852273938460) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352149) (lf 9150611993433217990732) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410315186360) (lf 6936615359831718608908) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14026940557) (lf 927853682350473292) (lf 990896383437815856) (lf 14026940557)) (node (lf 103916399583387) (lf 138546787385388) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 125351842578522) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 990873291411587086) (lf 3326217) (lf 3326217))) (node (node (lf 12819112091) (lf 125353251962980) (lf 8191327250706466537534) (lf 12819112091)) (node (lf 98530627489893313900199942) (lf 9371981913024715604014) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 1022439170734014478) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 990888684977258516) (lf 3195205) (lf 3195205))) (node (node (lf 15637749927) (lf 113254932676636) (lf 15637749927) (lf 15637749927)) (node (lf 121509793800333) (lf 112157702848576) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 1022420481317765168) (lf 62129454063665) (lf 62129454063665)) (node (lf 3252619) (lf 7010510430214329516058) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7969849208440028119066) (lf 1204357)) (node (lf 33538124898317) (lf 963883575726948380) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644899552838074382) (lf 126450683035712) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023651) (lf 1130525565012131902) (lf 2023651) (lf 2023651))) (node (node (lf 11476787339) (lf 95666437881902) (lf 999907979665588294) (lf 11476787339)) (node (lf 97318457376912) (lf 102262098051116) (lf 97318457376912) (lf 97318457376912)) (node (lf 103367511432038939215151126) (lf 1135020364117262414) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104127525053) (lf 846764700271607820) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253525) (lf 113258624057422) (lf 140752253747248) (lf 1253525)) (node (lf 35738356244527) (lf 8486340039101441851438) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556769360) (lf 1144050653250650208) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326231) (lf 140748226936846) (lf 3326231) (lf 3326231))) (node (node (lf 999903581619568790) (lf 1135043454465704056) (lf 1153049061244076102) (lf 999903581619568790)) (node (lf 7047028805) (lf 8486421110491804434490) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1022435872735952918) (lf 1941675) (lf 1941675)) (node (lf 3424599) (lf 1153043560330412052) (lf 3424599) (lf 3424599)))) (node (node (node (lf 172037) (lf 117656804573212) (lf 828752502127525924) (lf 172037)) (node (lf 34637904994319) (lf 1144031961552699420) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092016033906830) (lf 1117019159478976576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800375) (lf 120960238510160) (lf 17114800375) (lf 17114800375))) (node (node (lf 1171471) (lf 963872583764852794) (lf 140753058922600) (lf 1171471)) (node (lf 16577405095) (lf 112156629106732) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 1035945568885227606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304358756543) (lf 7969786150348663422988) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 5973155865) (lf 117656670568534) (lf 1153043562746331192) (lf 5973155865)) (node (lf 35738356228145) (lf 7600977388355065577518) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 8191327224318187470862) (lf 3391789) (lf 3391789))) (node (node (lf 15369281699) (lf 138546786959388) (lf 1153049062854688862) (lf 15369281699)) (node (lf 6107537483) (lf 9371909862027747311674) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 124807724400708) (lf 8389501029) (lf 8389501029)) (node (lf 3440993) (lf 1153022669743390742) (lf 3440993) (lf 3440993)))) (node (node (node (lf 204807) (lf 138546786828295) (lf 972874287273410608) (lf 204807)) (node (lf 131403519221903) (lf 1117018059967332380) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791199888) (lf 9150548943038434689100) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543862660726840) (lf 127558584336488) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1140973581) (lf 117656670355520) (lf 6936804530807277813808) (lf 1140973581)) (node (lf 16711622825) (lf 117655261069356) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 1117010363386036310) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 1153025967607234572) (lf 3195139) (lf 3195139))) (node (node (lf 10404368996933625331722) (lf 8926396512) (lf 8560262131081817030716) (lf 10404368996933625331722)) (node (lf 11953940559313576148996) (lf 9298122879135705120814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 1044959917515800588) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 792721505279934484) (lf 3359035) (lf 3359035))) (node (node (lf 3288670247) (lf 918836583665713180) (lf 3288670247) (lf 3288670247)) (node (lf 100344827885064449117683724) (lf 9150620990736868098106) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927727) (lf 1022425978070679588) (lf 7449927727) (lf 7449927727)) (node (lf 3457387) (lf 1153043560464629782) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1384593) (lf 125353251864620) (lf 1044938478381236284) (lf 1384593)) (node (lf 62126769446959) (lf 927837185984806956) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832836805) (lf 9371981929517390020684) (lf 14832836805) (lf 14832836805)) (node (lf 1024123) (lf 6051198665889813790732) (lf 1024123) (lf 1024123))) (node (node (lf 1204243) (lf 112159112298572) (lf 990899681972748336) (lf 1204243)) (node (lf 1126003273486385306) (lf 1117018059967332396) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825498701911) (lf 138546787516506) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7305586271203111387150) (lf 3260685) (lf 3260685))) (node (node (lf 14966595735) (lf 1144039658738401380) (lf 140752253861950) (lf 14966595735)) (node (lf 127008023060679) (lf 9372062977818008420398) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 140754333843470) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260743) (lf 990893083023835156) (lf 3260743) (lf 3260743))) (node (node (lf 12416589993) (lf 125351036977180) (lf 12416589993) (lf 12416589993)) (node (lf 8117504253868195217548) (lf 113255738097728) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 1022431476434206768) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3449251) (lf 7231916395095520575514) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 7010591495007622332442) (lf 90119)) (node (lf 3020251171) (lf 139646432968732) (lf 3020251171) (lf 3020251171)) (node (lf 1695823) (lf 1117005965339246656) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 1044959919931719728) (lf 958547) (lf 958547))) (node (node (lf 7379454317793767374980) (lf 136348368306220) (lf 999903581619077182) (lf 7379454317793767374980)) (node (lf 62125695672337) (lf 1116988373152940076) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960776290452) (lf 963883575995449422) (lf 120960776290452) (lf 120960776290452)) (node (lf 2089211) (lf 7010438364923710062604) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 1135019265209892940) (lf 7969930285327948841008) (lf 10403094675)) (node (lf 68723839311931) (lf 136347495825452) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418639) (lf 125351842578528) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 6936669404126758780942) (lf 3326223) (lf 3326223))) (node (node (lf 12819062935) (lf 1117019160351539302) (lf 8560226106682844512324) (lf 12819062935)) (node (lf 8486430125394151096454) (lf 102261024358458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 1153024868632461332) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 95666437472284) (lf 990906277566218266) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 113257214492700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609573945487) (lf 125351037239360) (lf 122609573945487) (lf 122609573945487)) (node (lf 137455464104146) (lf 1022439174357893188) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 1155085) (lf 1116988373152940039) (lf 999913477223727184) (lf 1155085)) (node (lf 12416491669) (lf 117653516058668) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 1135020364117311566) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089087) (lf 999887087602483212) (lf 2089087) (lf 2089087))) (node (node (lf 1252047976952643590) (lf 1135020364855738446) (lf 7674692312553558081592) (lf 1252047976952643590)) (node (lf 1564859) (lf 918829986595995694) (lf 1564859) (lf 1564859)) (node (lf 1859779) (lf 1144039658134306916) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 8191147080333092323342) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 102258474057756) (lf 999920077514719312) (lf 1335331)) (node (lf 14027399367) (lf 7896134307331279798330) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 124805308432410) (lf 1859787) (lf 1859787)) (node (lf 3277145) (lf 828750302433181718) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1351813) (lf 125353386082332) (lf 792724804620124198) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 136347495645212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1135043453861691456) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783959) (lf 1044959922079203408) (lf 17114783959) (lf 17114783959))) (node (node (lf 9961593105863934074886) (lf 102263641866298) (lf 1153025969217847332) (lf 9961593105863934074886)) (node (lf 104465954029718) (lf 1135019264605519916) (lf 104465954029718) (lf 104465954029718)) (node (lf 9076798001593970114710) (lf 1026938369496318038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 7674674273965792755724) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10805780629) (lf 9060483162) (lf 7969849227131725791292) (lf 10805780629)) (node (lf 1441187618913452080) (lf 7896134300734210031662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 135805726957799) (lf 1022407284762116108) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457327) (lf 720658413683654676) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 927837185984806940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 1135009369000984634) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 16846127264) (lf 7315497005) (lf 7315497005)) (node (lf 3391845) (lf 7969840199041750106134) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598057) (lf 95666571690028) (lf 855785095008075832) (lf 598057)) (node (lf 8781505959783715651750) (lf 1135033558256893980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 1117004865827717196) (lf 1761491) (lf 1761491)) (node (lf 136905775456473) (lf 140754334498910) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436219409) (lf 126452763508800) (lf 7969840213335401267248) (lf 5436219409)) (node (lf 34638576115755) (lf 126450683035692) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844703002650) (lf 9372081014206750490710) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3547567) (lf 8191291194421656813580) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 138547525812320) (lf 1153049060572987452) (lf 33537051025429)) (node (lf 125907840344261) (lf 1144009971320176686) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 124805308334094) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 120957017686036) (lf 3350935) (lf 3350935))) (node (node (lf 7046766629) (lf 1026922976333217820) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1144016568390123578) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 1022424878693253158) (lf 16040911055) (lf 16040911055)) (node (lf 3408241) (lf 936836693758705690) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 155659) (lf 3506557) (lf 1153022670011826202) (lf 155659)) (node (lf 12550791339) (lf 112156629106716) (lf 12550791339) (lf 12550791339)) (node (lf 52232104534087) (lf 117654187327552) (lf 52232104534087) (lf 52232104534087)) (node (lf 974931) (lf 140752723574840) (lf 974931) (lf 974931))) (node (node (lf 1812062219) (lf 837765197262700590) (lf 972885282389688388) (lf 1812062219)) (node (lf 91882494582086001678942224) (lf 918836583665713196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 963883577471844430) (lf 1761367) (lf 1761367)) (node (lf 14020088513050675347516) (lf 6789095450437302304780) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161240211) (lf 113258623877198) (lf 1153035865627951152) (lf 14161240211)) (node (lf 35738221912093) (lf 837765192497971246) (lf 35738221912093) (lf 35738221912093)) (node (lf 17114587343) (lf 1117019159478976608) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 747685508603494414) (lf 3277077) (lf 3277077))) (node (node (lf 14966841499) (lf 136348368306288) (lf 140752253911108) (lf 14966841499)) (node (lf 1646665) (lf 1116994970222854202) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 1022408384944848918) (lf 811051) (lf 811051)) (node (lf 3457359) (lf 990900779605344276) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 9060220956) (lf 1153040262198132762) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 117653784674332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439662223) (lf 138546787385408) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 1022431477910601798) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 102263507386426) (lf 999917875270238296) (lf 81000833945388945089052676)) (node (lf 12617973908) (lf 7516717100) (lf 12617973908) (lf 12617973908)) (node (lf 119311441649815) (lf 1035941171509903438) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544365527102) (lf 990882087370522636) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1761431) (lf 117656804606038) (lf 1153025970560024632) (lf 1761431)) (node (lf 17114325179) (lf 95663954591790) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1135033558256975974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 1153022669206519822) (lf 3309861) (lf 3309861))) (node (node (lf 11476983971) (lf 117653515894812) (lf 1153043564356943952) (lf 11476983971)) (node (lf 14564270277) (lf 9150512904345811009594) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 140752723329050) (lf 1663147) (lf 1663147)) (node (lf 3440987) (lf 120957017702422) (lf 3440987) (lf 3440987)))) (node (node (node (lf 319495) (lf 7516422149) (lf 999890387479543846) (lf 319495)) (node (lf 105015240155307) (lf 126450683084828) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 927853679464792140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 140754334384208) (lf 2023639) (lf 2023639))) (node (node (lf 13892722831) (lf 102263641997370) (lf 1153018272770555942) (lf 13892722831)) (node (lf 135252682260630) (lf 1026933971449659436) (lf 135252682260630) (lf 135252682260630)) (node (lf 53332287348761) (lf 1135024762163822678) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304291885304) (lf 7010609501709550452748) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 14563942553) (lf 136348368306266) (lf 1153029269363392572) (lf 14563942553)) (node (lf 14161584323) (lf 927837188266770478) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244337) (lf 990874391325884436) (lf 3244337) (lf 3244337))) (node (node (lf 11745419427) (lf 1026916379263352860) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 102262098362426) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 17181728928) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 1153025968278323222) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384583) (lf 112159112134700) (lf 999900283084193848) (lf 1384583)) (node (lf 8781505959233624260750) (lf 139646433361948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1117004865827766348) (lf 14430134419) (lf 14430134419)) (node (lf 141303956054201) (lf 720654015100207116) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940559) (lf 136347495432199) (lf 1153024870511509552) (lf 14026940559)) (node (lf 94905178115550791936065562) (lf 126450683084844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 136347495694426) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 140752253452300) (lf 3227913) (lf 3227913))) (node (node (lf 1279055281468424204) (lf 139647037456480) (lf 8191291221909447508030) (lf 1279055281468424204)) (node (lf 47834058006599) (lf 1135002771931267118) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 1022425976594284558) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506497) (lf 1153012774004375572) (lf 3506497) (lf 3506497))) (node (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 927853678659469376) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 1044959919260631078) (lf 16040714415) (lf 16040714415)) (node (lf 3506545) (lf 1044923084815794202) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 8191201130125690634266) (lf 548883)) (node (lf 837765199679471754) (lf 1117004865827602460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465414) (lf 1135024762163740736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 1044959920737026108) (lf 679987) (lf 679987))) (node (node (lf 11476770955) (lf 963865986695086126) (lf 936857584882286662) (lf 11476770955)) (node (lf 11879694504) (lf 102261024309292) (lf 11879694504) (lf 11879694504)) (node (lf 47834326425623) (lf 113256140849230) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304224653533) (lf 7969687071156861091852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1243006692703223812) (lf 1026933973664432206) (lf 1153040263674527792) (lf 1243006692703223812)) (node (lf 16980091067) (lf 837765194242801710) (lf 16980091067) (lf 16980091067)) (node (lf 193520556818520) (lf 138546787516512) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227927) (lf 972865489972428814) (lf 3227927) (lf 3227927))) (node (node (lf 14966841487) (lf 138547525812336) (lf 8191327255104513048646) (lf 14966841487)) (node (lf 7047028807) (lf 7896125300132025040954) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 1022424877619511318) (lf 1941731) (lf 1941731)) (node (lf 3342673) (lf 990910675210141716) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 113254932381703) (lf 1153049058291286042) (lf 7158066364012550996100)) (node (lf 26941189349391) (lf 117655261069340) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781587041621250719886) (lf 1117018059967332416) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 1044959921408114758) (lf 8523800679) (lf 8523800679))) (node (node (lf 918813498284261508) (lf 918836587625283642) (lf 17181671584) (lf 918813498284261508)) (node (lf 12819308695) (lf 927853678659469356) (lf 12819308695) (lf 12819308695)) (node (lf 135804653068487) (lf 1144027563506401358) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953151) (lf 6936768482219049484300) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972893719) (lf 117656804655190) (lf 1153040264211398712) (lf 5972893719)) (node (lf 17114325167) (lf 1116988373153087534) (lf 17114325167) (lf 17114325167)) (node (lf 1062977070778040484) (lf 1135043453861691504) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260711) (lf 1153025967741452302) (lf 3260711) (lf 3260711))) (node (node (lf 10773096719422698307588) (lf 126450682658844) (lf 1044957174105440350) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 963872582355566650) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 124806919094328) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 6936768487716607623190) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 136348502523932) (lf 846773497706807344) (lf 1368199)) (node (lf 131403519221927) (lf 139646433230876) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912791199944) (lf 963882476483821644) (lf 114912791199944) (lf 114912791199944)) (node (lf 13872496543863466164312) (lf 140752723837016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892968591) (lf 1144016568860000314) (lf 8560226090190170095654) (lf 13892968591)) (node (lf 1515689) (lf 117653784674348) (lf 1515689) (lf 1515689)) (node (lf 12691900403601495359512) (lf 9371972927815693402198) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249059064) (lf 7674701295563557027852) (lf 17249059064) (lf 17249059064))) (node (node (lf 50031738724379) (lf 125353251864672) (lf 8191291220809935880252) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 963865984212058158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022435872064864268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227961) (lf 6936669407425293664276) (lf 3227961) (lf 3227961))) (node (node (lf 8486285992611741450374) (lf 1135002771930857500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 8486529196882861523002) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 1022418281489170468) (lf 7584210991) (lf 7584210991)) (node (lf 3309929) (lf 1153035863883120662) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1384581) (lf 6040158213) (lf 972880884343177276) (lf 1384581)) (node (lf 62125695688749) (lf 837765192095219756) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787653) (lf 9371972922318135263308) (lf 14832787653) (lf 14832787653)) (node (lf 1153058410315055288) (lf 7010402336126691033100) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11879587985) (lf 927853682484691020) (lf 8191210149419573297200) (lf 11879587985)) (node (lf 1126004373065261226) (lf 139646433230892) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 53332690034767) (lf 1144039658134208602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 1153002877996924942) (lf 3178765) (lf 3178765))) (node (node (lf 14966595739) (lf 1117018060839911524) (lf 8560262132181328658494) (lf 14966595739)) (node (lf 98531217785703672605851654) (lf 1116988373153480750) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835899561) (lf 1130525561790906382) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 1153018271562596372) (lf 3227973) (lf 3227973))) (node (node (lf 11879653541) (lf 117653516058652) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 1117004865827602496) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 855780692867924016) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 6789194537325686030362) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 990896381961420826) (lf 1335429)) (node (lf 33538393350181) (lf 113255738097692) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609573945547) (lf 7516930112) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023635) (lf 1022425980218163268) (lf 2023635) (lf 2023635))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 1044943975939375174) (lf 13624270987)) (node (lf 11879645328) (lf 1135009369000722476) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038939215052822) (lf 1144027563506221134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606910172) (lf 855771899526365196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1237015) (lf 113258758275150) (lf 1153043562209460272) (lf 1237015)) (node (lf 69823350956091) (lf 837765195719196718) (lf 69823350956091) (lf 69823350956091)) (node (lf 827491) (lf 1144052852273938528) (lf 827491) (lf 827491)) (node (lf 3162395) (lf 7305658328797149446158) (lf 3162395) (lf 3162395))) (node (node (lf 999903581619568782) (lf 1144050653720461432) (lf 990910679236673616) (lf 999903581619568782)) (node (lf 5973352521) (lf 918836586081779770) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 124809334931478) (lf 1958115) (lf 1958115)) (node (lf 3473751) (lf 1153049057888632852) (lf 3473751) (lf 3473751)))) (node (node (node (lf 303109) (lf 8926216220) (lf 855774099891798052) (lf 303109)) (node (lf 61027123601455) (lf 6443188252) (lf 61027123601455) (lf 61027123601455)) (node (lf 1712209) (lf 1144040757645852736) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 124809335406672) (lf 16712130791) (lf 16712130791))) (node (node (lf 43433863553039) (lf 963872583899070522) (lf 1153012775078117412) (lf 43433863553039)) (node (lf 12819161239) (lf 1026932871938015276) (lf 12819161239) (lf 12819161239)) (node (lf 8191327264458147414166) (lf 117655261102166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388959) (lf 990888684440387596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10268893333) (lf 1117010364258517078) (lf 1153049060304551992) (lf 10268893333)) (node (lf 35738222010417) (lf 7896125293534955274286) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273252903) (lf 1022395190134030348) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 1153040261392826382) (lf 3457325) (lf 3457325))) (node (node (lf 15369314469) (lf 139646432804892) (lf 15369314469) (lf 15369314469)) (node (lf 6107553867) (lf 102261024571450) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 124807858618438) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 7010609507207108591638) (lf 3473761) (lf 3473761)))) (node (node (node (lf 335879) (lf 138547525812252) (lf 120958091526192) (lf 335879)) (node (lf 105015105904807) (lf 1135032458745249820) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912791167120) (lf 9298122895628379537484) (lf 114912791167120) (lf 114912791167120)) (node (lf 13872496542763149099064) (lf 17181728988) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3288473615) (lf 117653516058631) (lf 8191183127821809025072) (lf 3288473615)) (node (lf 16711622809) (lf 1117010363385823276) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1135024762163953750) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 7674728317161321299980) (lf 3252619) (lf 3252619))) (node (node (lf 12550627475) (lf 9060614240) (lf 1153040264479834172) (lf 12550627475)) (node (lf 11953940561512800755716) (lf 9371909855430677545006) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 140752723214348) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 828750302298963988) (lf 3391803) (lf 3391803))) (node (node (lf 3825541159) (lf 927843783054671900) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 9298194943326812946490) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 124809335046180) (lf 8523735119) (lf 8523735119)) (node (lf 3506539) (lf 1153049058022850582) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1646737) (lf 125353386082348) (lf 140750106132540) (lf 1646737)) (node (lf 35737416605737) (lf 963865983540641836) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832836757) (lf 1117004865827897420) (lf 14832836757) (lf 14832836757)) (node (lf 1040507) (lf 6789068428839538032652) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1026932874152804428) (lf 1153029268558086192) (lf 1543675923)) (node (lf 1126004372998013082) (lf 1135032458745249836) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701903) (lf 139646433362010) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162383) (lf 8191029986742780477454) (lf 3162383) (lf 3162383))) (node (node (lf 12819112079) (lf 126451354222597) (lf 8560289153779092930622) (lf 12819112079)) (node (lf 118211393151171) (lf 918836583665762362) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150634525732254580904) (lf 124805308383252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 1153022669609173012) (lf 3342663) (lf 3342663))) (node (node (lf 15637815465) (lf 126450682822684) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 113256140750912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488242360368) (lf 1022435874480783408) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3473785) (lf 7674638252865355120666) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p38637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa2956c5d30d511f763ee8592a557191c36146e38dc6201a90fc4430bf91ba63408813102e1ba437188050f5a487c2c38692a5531ba4402868ea54f083c2d852a5879216c2951c0d708714a861b483faa53b1a043e0929d252d49ce939879ca53f119c260529d8f561aa43748603100a1a3294dc2d1068d4a6640a87aaa52f1a0427484e70b164942357c67f0d5d4a561c191c2a527177c35752918cfa171418882750d264a3e1a2928d900e20243b5528ba39a1e223e0c67d1026205c37486e3100a1eb494546e58dca1f028f2c68923c94a2e27484e70b0e181c3465289842a0584943c32724990bfe344832f05fd4a163d586e925071ee428c42f98d120c9c17c52818b4a49f293fc68905f1475e19091d6a4d7171493586a8853711a42358036852f0a6c03e8296a4fb1a2419491c0a4f71a2419486caa4f3193c09782cea4ef1eac37492758fca17f2262c12f097f131430f84bea4e71ff440c5271879e0f3401b526f8cfe18dc2ec86aa8a8b14842a2526d8a4a179c1c1864b0ab949ae3a48692a4d30cb4362526786661b12932c1f503de14da931c5250a52075a8ead1d50d511f6637487d90b25498637287b2a4bf170c92ec5050cfe496c34688050dd21eac40991f6a4b714141df85df0cfe180c30386a908ba139292cc8090f590bde34482f687930f2c1e4803688bb11743d6525781460d540878036a4ab094c14e5253a45a2062928c60f0d51493e2938529006d493634482fea49718e428386a88f0b1fb43c252498bf2491e40388090fcd49168e787e4a48716ec91485f924831d0c40a87e4a47f0ef433f88170dc61eb440986e9100a1a3430384e4a47b174c91dc67f0d5548e614285fca46f148c2e48536a46b035c919c20f065609aa918c20f04d548be327812f05951d2690b88128dcf1b9c3a4522d8ffa1f42915c20b048d48a61028277048d1f6e3ed8592a44f0dcc2a252258fa61fb43cf52238b261ec43f687dc85ef0c9c17b52218d02082c19181572397472c358521f8d0213943038690a43b16242c885fd046e1062354c67f0d511e0627283df0f5620543c0521b841609f412352198f56485e40a88048e8f1fb43a35215867a0b4a378c7e30de1484e313810d059548461a68386a41f03dc0d251c38c9a470a84cc4a30952189a84bd09721320e4c8515097872a0e7c84b4149808a0524043509f835607021a8c05906a20f1c1c250939b7e0e4c6e0508ba116427c1c89092a1170e5c1ce908aa41b06bc10b520b82a20edc90450518bce0f1c2d8503983ba078c81c5043a41641440ed9042a41707840f39038a413015c0f980868003004400081e5036d12de25b84b30c4d481e02c83ab010d481685e85f52155480e29286870c8a189a05ac04301691ca640187289d6b03c407b8eb48d2b19f43ae87630dd21b9440287b309ce13a430385870d294806177861709d547fe34285c90d4147d61da80868dbf1b7c67c51f38bde10f28ecc8150eb947468f18514a39b20543dc445d8dc6205a22bc45700fe117266cc12f034531e622083bb07bd2dce1bf8036930b450476783d92289260e22085188dbf298c6988cd90dd21da436f815502ae2f6c344898518760bfc1078b730642260a4c2c31b065630ec5b98983960625fe13a91cc8dbf34c45318cd90dd21ee43b48723130a2f6c61d84f90cfe25fc4c18305063e146428b816d02de0d141a1839f027603940f480690dde1b7c3a7879318f20a3c2f0820b0d5e472e8f582ec98f3039427c867f23ea02ac27483bf089d26166988a6319b21ba4402898523a234ba4c2cd31062e1a2427c867f130a472c40b86e30f5a13a41de8c7909de17343524cd989f2204c3d5867f23e6336435686a90636162c8ec84e902ae2f6a66cc62f0c6218e46968cd909b6119c8fec12f098147ee0ce8259033547d610487b30dca1d8c3d686e3102e0c0c18f91f48a6b148c29a51f98c9e189a8f9c67f23ee32bc2858cd90c7211948f951f78cfe177c1df86a90c1e13928fac67f05d2184435684f919f147ce354858b09c947c640f83450ee31b9c3b851e3a39e1ee28e5c67f2396478a8f7c6930b120ba21b1c363006d474633f91d1160547b629183690a75479e34482f6a3bb1a6c36a475f8cfe479c374880523ba1d7c37188170d5a1abc30185850d1d4776175860923b947ae40b91e990121d7a8f3c67f0eba204c17586110d59479610782f6a3c70c945b951e1888214528efc4c90a35477617685890d1d476e33f87ab0f5a1ba43718805102e1a342c286a8a3b31a2433f86a90b1617842748b7302aa083c17f51d78cfe1ab440b86e30f5a0ef42e391d70c2613924c2c689130a0bda8ebc67f0bc2081435591d58b26205c3edc8090fb5474e3b491cf902a204a4c2c68905f2055458185a50d02261469785c523a2201437487ab09d2473c27351d18b8a1a4c18a8a62a39f0efc657858b0d021194303860f19b21a3440286e910261aa469886470a121b2a4c2c68905f205542ce8681130a13a41de8c7909de1a924c2c20f16e6084c2d286890f5a1b8c40b91cb130a34c28e6c30f068926164c286492382062416782cb03e6075a8e5c5e10d5e0c8461d51c9861e02ac74e51c7861e4716055816ea38714942f481d50ab9470632486caa37f13ec1dd8373082d15ee03d8081053d15e62bc80850af5) (ReplayFast.packedGroup 6 0x2c601d80b0815b00ec05640af807602ba091c04d0245049e0268126824b01340924121809a048208bc03d022d030602580c0818b012c06240c38096030a064c04b0191031e02580c6838f013c0e341c5809e071208cc03d02310d7e020835e837700fc0dd41c9809e072208ac03d02290dde028837686eb01441ba46ad8cfe1ab22a1c5210a851cf6404873c8f0720243c147c390121f1a3ccc8150f991e5640a87988e6f1f8c39b472d8fc61cb237ec7e30df91c163f187048efb1f8c3ca47778fc61df23b9c7f50eed1cd63fa87348e2f1fd438b470d8fea1c323a0c7730e811c9e3b987268f431f0c3d047878f861e1a392c7c30e491f5e3f687dc8f931fb43f547b78ffa1fea3bcc7fd0f911d9e3b387788f531d9c3d447978ece1e5a3bfc7670efd1dd63db87d68ea31edc3a847398f6e1ce2397c7b70e5d1b7640186dc8e63200c3ba46db90021b6a37ac8010e61164e3f085928de71f7c2c940698dea01a2376c6f300d11bae37680688dc31bac03440198dc2006236ec6dd0031472e19185e10cfe055c10591ca8ecb1d943b9881f0d611eb640b88090f5a13b2949c67f25250ba634182e885e31a0c17842eb8d060baa177c68305dd1a3633e868c8d2719f434946b18cfe1ac2274c68109d113b634084ec89cb1a0427244e78d02139a275c68109d514c628f8530a56b17b495a52ab8d0e4aaa9b1c0f3016949962919264a423016490852358bde48d2925c5df2495427e0f7909e83af015c0eb438980b20e221c6c05907190e1e02c8386870b01641c2438b80b20e2a363c6870d8d1b1634386c48d931a1c36446c38d0e1b0a365c6870d95470634391c08383011c0e046a38d0a1a8a05cc043017106c629481b086af149c1ab40d980a603622aec5250ab902de02180b68177010c05d45378a4614da29cc5230a71156e292855a8ab314942ac45578a4a155a2aac5250aa90dae024836a85f71a2417d42fd8d120bf229dc5230a751a9634286a48d431a14350469f8d0a1a7a931c05724c53ac6111821f1d611b6e36d8018813f027c2d85361a242445c32a90e095134d845448b3904ee2aca544c27d050a2a229b0cc4316f209d4584535f8712149c1a98626a6bb189c088935a88df16a410a82130c4e11b6236846f006d4d6e2d485a7014a493a982d30505914d662ec8542a6af1874339424d849e09341645355864e49e29a9c059097d434e1dd844108310b7e79b823b21a50b7616f82dca6a3190426d8676a69f42442969040a61700bc1e7930aa69b119c244534b879e034c0525349829e06929a3c4770c4d4d161e3843885bb0b7404353438c860b7c09482ca8ebb19f43ae47c5a39e1f12965c20b06464d0a28ec51d100f4b2c40353438bc2204e33e8812a68318b42de868f8cfa1a3a7abce9d1ead4cfe31e92688e7f1fb439f533d82ca369a99dc045008e0aca99ccfe11eba059474d51d3a3a60d0a348c67d0d214cde7b681651d554cd603a807303494cce7b68eab02ca3fc290bc4650a06139a409c68f242e204a3c7c7ed0f1d4aa628186a89d3b3a740b28fe28ebb4aa43ae533190221dc41a044a5894a189a992c27526494cbe022804726591d0e40a8742a65b0b6c158532b8a5a39a26f7c1db1bdd4ca6039807705294c9e022804923be1222992c205048d1eae3d588150f7214523e8c7d10ffa1e32991c4db09791f2e3f687ca8dff012c40086ff01854c862ec85408ddf1fd43778068a5e34bc403452fb80d24bec0db531f8f921ff4405425384a6075a98ec7a30e272004389531b8fa61ec271ac6871c694c060a69300a633102c989c49512191c2e401870a9c6b14449898e34a62f03fc09153138d0e4c4c64ad31709ea13dc27c8c94a62f4c5c654850119a14c5e281850519114c4e343931319e64c5664b850719714c4e3438c87193f331427d8c9e990f13f427f8c86a62330c460d8503181d1d5e3ab874ea61f347c986ccf10a06333a985c38908791fce02a8057059d18663fe87f30c311e963fa87a4a613200437f53078c6e176421c843709e60db435892530a81489631d849b244a150237cc8030df14c160ca82cca60704bc166530181ee021a97fc05500ae0b3297ec0f9010d32ee27c8cba92b3255c4ac8086a5f71ca437652f9829a4bde07c81a48de301a437887a6a5e34bc437752f581ee4bce0a681a4a5e31fd43c952ef8d120c62976c05304dd1cae3fa872a92fb25ec4be8086a5d703bc04352e9a3a60d02973c151010d4b9626d84c08f6718e4281846509ce1ecc3e18763103a0bb42c686b0a443178431c9220a5c704d409e849ca5bb0bb496e84eca5c30d4c1a68484a5bf17141888692a4d31a1c2f69268a5bb1d943b987b4a5b71a1c32285e50d8947368e687aa8f3b1ff43ce51d58ba6140c31c91d4a4031a0c0ab9200a5b31dcc3b247d38fda1f4a96bc2750495204e409875d0d5719fc355861105d14b568ec8804a5a716642ca833523814b4623284f509c94b3e07d8461259b021414f52cb90121eea964c8050f1320543c452278a42489a963c6370bb21aa2962c3730a814a5e3e09296a58715842fc4c798b8e02ac63c52c186224afe13a8344a57b0f1c1fd471f90021c7a95dc6f100d11d5e3fa8756a57307ec2c0475b8f6e1d6a95bc46509394ad6344832d0d914ace0948086a563174c94e52af8dd2)) (q (ReplayFast.packedGroup 6 0x53ce27e8b15061a2722a38c4fd28e153c61b4848aa9df49142fb46df8dbe3432a76c45708c203bc21e54eb8cce189a086c10d0c4d53a63bf8706a9cf08340e894e58bd2099aa6dd4db0dc1538e07f8116880b16542d183fe87fb10142cd83fca9c30fe41f385b0a9bf084c17e54dd822a0b4c3ad8710a9b71c4c09054d98076039437054d78a9a12b41c454d58b3a16bc20054d3876a1182a51c3b7294510ee3bf871c886b10d421d47518bca1b2a147c6ed0ea20a3aa68d4130539533e2c094cd8102138aa65c4710c4d532607d8460a98f01ec27154c587de1182a61c0f508bd50e60409438802b048400a81c4a983504c14b548d811e5234a3154bf853a07f40ff867aa93f1924a4f54bd8c921b1aa5dc3ab071552e60a794af296f01fc0d254b58bda0cdc36454b38b2a168c20054b18a26443aa57c14f09c552b604181a4a95752ac27a84fb169152ae5aa84f7168d52a62fa91bca94f4c2406054a5810a01f422f54a38ce2160237fc08f0dfd528607b829d01020692a4fc3350d8d52760789348a8f316dca3c549b81f6117c042829ca93319342f481d50aad0fc63e4876c87c70f8c1f885b0a92f195416a549588e6189aa49c42301b1524607f8114a91f04040b28114a91b1c04058548b812a02daa44c08b018602bc380c6f90e01521e03d8458a90b1be4057548381160312a2fd45f0e051aae8e791d90d551dae3b5876923d2473c35554818c3a0b32a3fc68328fe1f5c3b0881b0d5551fe306861528fb48eca3dd1eb05d12dce236945d097a04b45b95479a4921a32a26d271289951de0fc81c0a8eb190c16447c189f21f0200bd2bb00d21c643bf8123002e0dd26c1c03d0082360aa39c7b70cb14f5628193d4a8e313e45aa546f8c6a133427a849aa8db0a6c244546b89fa140c67446118c220ba2a34c30d06262e2aa33c1030241519606f905aa8c7023c061546181c23c42a2fc71702411dd6326855c8adb1bb43ba856ca8bb11b42605243874a490aa2dc7b7103132ee66b8cbb198d51668f18518a8af0c54a2ac5c50d2547e634491f8a8a71d2434952dfa5be09aaa28c0f10175513e08a870b0e2951362f385b0a89703a405d5449862e1a842ce82fca88f11045a154458882316aa21c1e7257551063148690a87f0ca4a0e941ea87b0ca493f543b860a0c3c54e543980f60a72a1bc325286b083c92647a7a5761e9aa19c5e116d51c8e94c8722a86318c4356542f8f7e14623d3c7a709ad50b60ea82cea857170c34954298c1e509e2c584e4a84b0b6c1575423975a11045cf54218bd6507e32483290d8950762d2924ca823190ca08535185b64d42a0dc1b306b214eaa0cc5e70c960e0c2aa5417876e160aa0ac5e10d5d504e32487f58bda1fd2a08c2db0ced503e16d82aca7ef170c9fb540d8b7a171457d540b8bda0cb43655409877e178c20e5407a1120bcc7f85405a4e64adaa01c5c318d9500631e86c6a7ff024c01b53fd8b8a1a323d9c1570f654fee2e2831504514e062e19380a7f3476c94b53f78b8a2b0a9fac3a125e11f063e086ac85f7085417d53f38abe155a9f8c6130fad4fbe3778702a7db18a49b953eb81e20ffa9f4c55f0a6d4f9e1b08484a7cb01ec23053e38e161baa9f0c3170d494f7e18193dd84120bb29edc5ef0b614f668f18516a7af201c28b52f1a5e2113a9eac6310c524f0a9e9c5bd0c5a1a329e8d1cd26e94f3e10993cd842a0a6a9e5c09701694f26392816ea78f15bc9b853c58b8a0c4434753c3a3b613942c3858b0d1a1d2435453c1899a145a9dfc7bb0f721b8c8e7868d0b0a1aa29ded1cf09ca162c35453bb8f9614ba9dcc55f06da15529dbd26109cd4ed62648656a7671d2434753b18bd215529d7c0ef04d54eb61a68384a6434dcc2209321101d4eae2f2864507520edc2aa53a98bca19142ae855503ea160a9d3c4670909032e10880cb04d54e961b58484a74742ac850840b1e394e8692c84e4a73f0d6c3b38068a73b172434f539b8f321fda9ccd0b1214212547d943678b960d9c29a5397841e09ba9cac2d105594e4e2e48534a7231b8c3fc538f840215f29c6c62b0ac619629c5c2010b014e263db87aea70f203c347538589364e0e3ce87aea7034864347537f8dba1c029bec12326f71c4c37052a18b964a829bcc5cd0d3d4dde31e86c2a6eb0ef43ef51cda39a145a9b9c5c30d194dc62e583690a694dbe90c86908ffb11043fe536d8c52170c98b92190d194b5696a82eca6d71e3c3d853698b9a1a829b3c5eb25554d962e684ef0d3d4d6625384e2a6431b9428a531788ca4c2e1de84e4a60f07fc2be5301877e1392149c6ed0ea20a4a96fc0eb010d4b762668656a5a3082c17852c583fe1602935c63d24cf17ac361478d8f1a1e7424d44358b4610d2921c34d071148fe2b18656a45319fc98352258d064b728eac67f23a948762f1921c8f031a043c052178cfa49aa8f7c67d23dd4856011930aa403148491251f7877a48023d9c6830f6546fe13b9242902b18ec962480983d24852401c5b7247d200628291f68ffb176c8df47fb8a424d623fac68724cd1fb602693168fd71484990425380ae094a3f1c1fd26011f8633f92168fbf1a0496847dd8cfa4b7a3e6c5d724511f1e079829e85db1a0c176452f8a3e14ba2a0c5210a8106e601f81b8836f00fc0db435b80820d6a1aec04106b9) (q (ReplayFast.packedGroup 6 0x35f415f82c51e6e4d7c0ea92db114e268419088ee80bf01740278f2100a23ce46be8d7b096a12ea02ecf4100a23ce41d58f4507523cfc0278f210012017402f8ef7022e1c443ad82bb292e3cba7a0c04f1e4235f46bd82c50c4e11e47a044bb80aa0b1415d86750aa24d7a25ac4b50976189aac5c08307120d4c1628626a8df1194a3755898c9a0b2aac3c21323cd561629d81fb0a692cf622484451679543e315950eab07199431353eb81f24faaac0c0f1080153fea7f8516aaff015402981a2aafb03dc9a4557b88ca13b217fc2ff13a555e624483f5090d1c863828720aaef0c5c35055758c860b2aab6c63908ca4f0aab4c4ed24c220749255381a7024c5a889d3b30d512c6e232956e902b148440a42ff9396444cab682ff163627642f589c70a0255a2889d56d09e6444aab6c9cd05fe118cab689c70baa11144e189a50b760a142fe95738fce55c692c9300aadf1a3490c9300aadb0bfc30f8b1b23f22762ab4c467139147e62f5850f24f5444e17f861f163649ec4ec42ff8ca6272c8fc89c908ca444c4eb85b705fe55a2ab5d3c5248e54f217fcb1b13b2192417f543d8c6a13343469391a722195a17fcb1b13b2272c1df89c70bd6444c4eb82ff13aa47e44e486350b6e119432989cd099a1a34405879d0f6e51bc32b836d0abe159c2aa89d085ff444c4eb85b723f227244e58b1b13b20bfc4e684650ca613d434688052532139c0aa943caad3273427a868d2432139217fc3011636276431e911313ae16dc4e591f91392119432986890d1e201494c89cd09ea139c0aa86270b520bfa889d113163627644e189a5052e0a1470495218c925542889cb1b13b21b3458d89d9138626941428297139a47e44e489d5099a272c27a95692a42271c28794b92225548622295210a3555a64e189a5050a0a5c6da952aa3f32c6c4ec850d23f1559eaac8456aacb1b9428c51f99636276432383290d96167c8fc55638a82195c1b684c9097955862af856b2ac154862dd84450baa1efc3e495210bf955869b889ceaabf1e64402555d901a1f242fb555b8706192c25e52a98c724aa258dcb1b139955563219550a79b15ac32b4b1b963618dc4e886392aaa272258dc9c30ba64f34354881b0f922c6c4e284490b7217f414289a49637174c9e686a9102e1b8c58d89d7062e55662e684ef0d49555e22283bf082d5556292955388ce47e2828c52520a155463448626aa9f473c963554da5b2207c91d554b83ae0b22aa4c5612a8f1744a9e44c58a161312aa2c64f05955436a868656a737195c9cd8540aa871964aa0c7b70fd154fe1428228aa7b16ec14285f8aa771f6439d46538ca62732a9bc5d3063e51faa9ac56f0cf1537e1b9924b0a0e206c3c784168ca7537c4ec86870ca6275c314862d13aa273c31e852313a6270c4e59537138a54d427a89c92a73119c31355378b6e4dc49e389a50abe27443ee82850ba24922a9ac65313ae272c4e186072616498440787dd134954ce9809531a4c2203c349552fa432139aa0dc4f1216d194ea6f89d90ca616542e685c9138a26944e789d30c5611244ea863d0d9a1b0c4e18297050a443c28784568ca7537c4ec865313aa1b3434f89a52836270aa96c3732401506ea6f89d90d9a50444e98285052e3824413c4712a55194ea6f89d9104e20a431589cf0a46194c3528301062e274c14b89c31382269414285bb041254ac23589cb283627149b883690abe14ec0d981bd04520f243a083fb0fe210fc300552b8d0e1924313541b93a611241e982090b760a14a6f89d90c12181c1de910908ae17aca0d87610f620ba4985831b09e64702a0dc7850e7e0f6ca0d8228aa531e1c3f7465389de27144e594df13b2274c4e1865309e613dc27a89c7139217ac3239527866a1b2a329c4490b72181c98587b125321f243dc89a50a2a0a143298600a9bf537c3018607139613e49859261103a4ab44e955258ba616e422485f6aa470c7ca8dc20905d1537ea8d88170c06274c2e994deaa37271492c951b1395548614289c2aa371b8c8f484f90c0e548c4eb951b0b9a1a9418086092a42270c4e0831f05d208244d255239636274aa90c4f90c06181c4e985d30d52205c92c951b261627142e693e0aa3f157c9b8551d8c9a189aa8dc4e509de0ef44e255198c920b22a6fc6a9279b13e44e55395a9be4f3417e4531903620643e587b70a6219640d99394aa2f53e440d551586d2172c29d82a90915544e154848caa0716dca818692963716dc58d95130d261a341898629166d1f0e3e187e6a8e751cc40c55138b6e544c314868caa272c6c4ea551188ce138aa87c56b0a5d54363e187f8a7774eec3ff550ba39e48ea401c5d309f2200c35455098e821fc22bbc5cb07f6100c29a80f50aee15d40435501861a1a4aa7cc7c90bf12c6e58d94f8a9fb187c33c54f98d161a9ca79c6d528212c6ea7c84db099216dca7e94f32a02541c58d8692aa0b190c16d82ca963718b458d830d2a092c6e18d8b1b278e0da49b885cb0a7619c42bb81bd03ae51d2a83c5b70d1954164e0831f13855406588831f164d53ce2db93730d26180ca7985d32a0153f6a7c831b0b6e174ca7e86931396540e189831514f15406a7a94ffa3c61aa2a7ec4f9253a1a4c0aa830124fd53ee92286a8a9f3132426d94710ba64f6435754f78dca145aa7ac4490a29) (ReplayFast.packedGroup 6 0x1d2e06f8291294e1d2a17fc2ff13815896049962484a303b4128405d809601724d0c33513411d463228750a75b0e949d65211874a484284fc047213d5b5e2f780d704dd5b5619491e6ada7476417456d182ae13a2b67c50509d1553618f81572a9a0bb2b66c6490d895b2e22e86b0ad931f4c2a156c78b0a1624a3e56c58a1a1d42973c1fd25cd5b0e0fb829ead8307fc2c156bf873e039c37056bd81ea02ea9c5c3b52715005e1d384210715001623d86268007005c00280032ba15aee042807f05395ae602681370ddd5ade29a81c0ad6b0214b59c07f053d098e1088263013d5ac62cd8438ad5f17bc21b56a983da1dce09e86ee801b01043b986ef001a0d6a7e1c0f32c893f062d285af08793ea6a6491ed0b05364e6c98fc107363f1c7e1814f1f513f0e7e181a51f513f2e07a83ef29153f0e6c98fc107325aa47e24d939b263f0c1ca8fc708fa0e5c7e5838f1f9a19ac36b86d92d225ab69d48578ad5703e49a451f583fe47d26cac0a3014216c26c9cd931b2958d6b1a8626a9af03e42304d939b26535c6c98fa901f2534ab53c40728c5364e1a6838f1b263f12a6bc3e91f913656b53847d1f91364e6ca8d93073e0e847e38fcb29ae5252b54c0f91f515a9e7e383a31f954bf60a092fcad4b0eec1ed56a3850a4f14b50d2470bf95a7e13e85f8ad3b187c33b569b874e0e1ab4cd4630206517aa63d3090e26030c007812084db01fca63426584da169413256978bae092a305c60d0c16164ab4ac56f29315a4e2868c88ad231724352568fa3ce5a362ce86a4ad1703c4b2251978c52444a79ecf3d2342102c8cb520186e6158c900544f81fe513ab26c39906961024b26549182665242b44c3852c6e0e22b43c10f0c4d5a160459684a3db172c8f65677848a59daa4bc081292d5a1606e80aead0706a40e256818752021ab3fc08f2c5d59f6203848f070959eeae286deacf30e9c2118384abc303d4af056778a7e0722b3ac663021959ce20680c2ace30edcb33566f8e320482b36c42308bd59ae2478122a8db00ac012801d006251b2b34d45f2c11599e0a79622accb00c4a8e81d6acc70eac1c45661876e138ab2fc3f5016d597607880b6acb703c405a5659811a02bab2bc6470a125872b2ac201010d57f63ad871aa89f04cca2795fcaca703741ec840d2911594604580dd01850b0e1618626ac9f0ea41c2564d89320dd215cc2b90c4d592e0fd9206ac9317ac36456478766138ab22c0950169590e00e8025010d590600d8023010d58fe03d807f2a2158f6320863f071158ee028834b273d58e6100857eac6f179c2ab5635821e058ab19c097013216c2b18c245018158be20580c2ac5b08ec06055f3807a57cab15c03d02760e7caf95629869614fc1bb562781160f64058562581d202d2b11c04301e2021ab10c3b308c1587e1c8834b06ea0d6c398877aac3b17ac365561b8c521a3ab0cc31f04121aaa9b3c50926cd585e0808114ac2b08840584231806a0e040eb4227844e1624118561383521ce43ad872f036e071413a82d2a88700fc09b804d0746510ab08c69b0da5583e0ed81a90371583623384db091100163bb92bb000a0dd2128c09d04a20362b05c3a5085e4eb28fac0fb23e9582604780c0ac0f12546d156058136493ab01c5f51b8158063128359091157fe09995fd81fe0482afdc61d059e1fccafcc12b26b557de30e817f02f20b3a619c567186557d63e487b0abbf158463d55ddabba38a41cc8e469bdf577c6f78de2abe74aec3878114abe311fc15755ef810652daaf6c4ef06d557ae07b95e9828e0692af3c18104dd57960a395e381e20692af0c3ef016d577e0f381e11ba557761d0839d1c414bee0d492faabb71bac3858118abb35664a6283b30911575e0768259053956a61d495a8aba718742cf95d2abab370c6e485131b81574ea9386d6aba31c6409155cfab3e39a2ae6c5f51c01567e29185252b3d572e0ba8171059556e6091931d09a930f62b08c3cab3f567cadc95c98ace15ac52c55c781ba4aeaae1c5232b8657162b185671a0d570e29185251a0a15ac68655c18c4a1212adfc52d1b7956f62778460ab77187431285250a4e130c2608421070d383e7348e570caa383aadcc5230a4a56de531856314b556d60678438ab67148c2928578ab631af436b55af89ea56b623284e6ab5714fc2fa8a62ab53149429384a70711569e1f483ad06d54bfe30e92feab1b0114ac655a5834a02040a095a38c3a149429482cb059a0cc40eb55a18c3a0cd4165559f8a461494aceca5d14d61584532559b8a1e14343b3c3b3298e117a1afc0690ece0d7aaccc3ad01ea0fac2305597902e47a4175559582f20b2aa62c0f529891bd637a86e0a62b1a9c64a9314ab27148c292938eab23148c292857c9b4338cc72984951b41563e3128486ab1b041c04a924eab17148c2928083010215f2a4bc07d03493d0634d8dce9e7f0efc2744f0182ae33ba6bec0fb08bd26862f5850f2381229e2e9863124751bc628184f9176512ee5d884fd177d0176026805d1e01050e37884d480bf16542ce826a80bb014479c8d7d1af612d40278f2100a23ce46be8d7b097601740a181452b163cbc79f85510caa3d1202ec4bb00be01740278f2100a23ce402a8d7d058a0aec9af8f2f0aa23d1432a84e31e7d12ee02f805d009e3c840288f3900aa)))) (q (q (ReplayFast.packedGroup 6 0x1b6496d58278b6a1f5a3afc31f0ebd60963238626b047586439d58218db21b1ac0fd1cf0e75607614b90e2b0330c84c05580fb01e6062c0dc6d70d45606657a8313136506fe0df81bd03ad33661988cd8b02f035c1325815afd6604e578827516d5604607892f2b01f0c441878a54b01b16ec91c580b8bc248eac04c1ef03ad601e2e985b7276560161898690b00729549e98a4cb003117498057ff8d363f8abfec32116315fee0d0819d01360362bfcc31f063a2dc2bfbc1f105295d6629083bf2eb14a9e34385ed254d5fd628686c6afe70cd4b6657f185ea16c2b49c50f2d255fbe1e383fea3830cd48e057ed866a14348e057eb850a09f454157e983321af40cd57e7934226b2bf2c3372fc7143cb0e57e1862e5eeabefc57b241d58d66ca9634afbb05ac74557db9342271abecc11f09395f5eb9687410f695f56182830313655f4e2f28554afa309f4b9157cfa2a61a6c8cf57cd887e10d2be4c2752f915f2e4d08b4eaf9343d434d90e2af67191c2f697b2af8f1f243df57c5863a1fc4be1c7712ef55f062e4853aaf7f09f4bdf57b38a1a5ecabdfc5d70bf95ef602480470a755eee19691e4af73191c25e57b789e65ccabdac5ed2f670cdc36557b1866a04bc28681a0af5f09f42eb9276af5b01ac01b57ab866241cabd4c5210bb60efc3eb53038c9e4c0abd3c65506815e9630e8327250e05843f9815f249d11be327846eaf47081413a972caf4358cc05c579f81563b4c1798ed8ae5f5cbc177579d8bce1552bcdc58f0c2a0ba2bccc55f2f2545fe2fa917eaf2f12842a29795823e070c167578f8abe5e3abc9c6432f230b6c33c578f85a219e2bc6c5cb07fd5e2e0b28ea4af1317bc21c57878c7e1552bc2d73316c55e0e4d08cb2af03178c3eb577f8abe5262bbec05700b2157239bc1c50e6e1c62bbdc27d068940062e89000aef32ba413a8b62aeef0554a1b57758356075abb9c5d10ace18cc2a15771841a06c2bb7c3012e055db619e9084aed7172c29a57698ace18cc32c5767862627a2b81c3292e055bee31d8521077e14041b996fb0de55a9622196a4aecb073cb6c576382ae1f2abb0c33128595d76198922e8f970c7410582ec8b8317043e5873f2eba08b41ac80a707f95d7e3e98814aebb170429751c5860a4712959c12f033503360cf819d019a4acabadc5210bb61f5abacc5db0fb15d5e18d96eeaeab13acba9c59105d95d1e2ea9746aea302540b1574fac4a09a415a826aae9b17bc219574ba1d25c9c76957498b6a15ac2fb5747888617da3e1d50f0f8617daba2c31d21c54fce2eb87470f921f349f9953cae871d1c3e482470bf24fce0e193f2ae831d848ec87470ed2091c1a0973f83860b44164573d8bca19142ab573b8d061ebc3da861925b2163c1785739877e4892b9bc28506895cd610681d103615cce2f6833323810f561ea85fcae630c1418189bca90b5214375572f8c2a1f5ab96c0ab0b8e08b27b8cf711ff6059475c572b82d641e2940c3bf09d9487e2ea921ea003159c2fc4d259a6e34942b18d2e9a6715ac6994f7586524a0492643f79eea40040b28ebe87cb0f941fb85b0a86b0cb4a1a5729877a13aab93c0f301755c962ca85a307f55a36b4682fcae47175c2fc45378c7e155a1b1c5cb0a6a0d8c29b572186564792b84cfe102d23a6a034c0690f2e11325bdcb7b2e122c2a7becf7d201a0594765571f83e6075ab8ec5ed24f95c6e91184eaae3303d4b224267a13e099c13781f72df91e663cc87e4a9cb0754a72571783fe0a7a5bdc28504ea2deaa16c64d28595c562b38d22ae27028c04a8400ae23015402981a0ae1f0eacb82570d86720cf4873570b81f60a7ab84c27d15155c1e0e78264ae0b56142c08534a4cb49940eb5703a3ce16948e057018b7608b2b7fc3fd080201241e456fd81da0a7ab7dc7a109410d8e0de8362adf31f4c2a252a38bde4a8a236d43702c2057c92793550c9e073c2369550a3ef0ef42c987d725b21ec48fb56f7a552119428193a1102d5bd604a80b8ade754f4b78c7d90fc95bbe0ea864d29320b242af82d10cb15bb62af85f8add709f4a8b40cf819e10d2b74c20d039e06c2b3bc5d72ced5b9e0e981b0adcb51cc45355178ba616d4453856b2a2d5b8ea0f85a52da95b4e402858d2da55b868e194992dbf0eac1c252c384fa4b0ab6ec5e104fa47c435756a98cfe178410583230fae1d843d882f10c2e13aaa9dc277040a54ec1165543aa8617e29d9d3b324755536182954ca89b1494a264003809a000a5b9c50b16e548a629092289f5307fc7d4561383ca584ab1dc3912c7554ce27b9532a9bb04e4a6e446f8d1211ba9afc05926bd1e061de8780ad470e8cb54569f8b6e5a8ab3bc5b72d3d58661819618accb0784b3b562da4c659928cbc631232d1bc6047962c89771bc425d548d81ba5232a6fc5df29bd528e10094a2a99f0edca6751bf8bae46fa08cc13902314bf602a92fcac2f04e4b0b567f81c259fab0ac0e32c2958be070962eac530e74b1456db8a46189ab13c0e12c4d522606e9488a71b18cc9c656c58c8a5b12b61c0f32d855a3e18b968ea8db046ca36550f8b6a543ab6cc2db28e920562ed8814a9070374a4154a783ee0702a32c0e128c951860739460a7ef16dc9fb540d8b6e50323fdc6370ff51fb609987ec8fd718dc3f5425383e2094a4e0c1fd0f8d) (q (ReplayFast.packedGroup 6 0x13c2a256cbaf8a59dab2ac335304151ce95d875905a549ae2ef85050d51499e28196cb0fc12a6e1df8a9a9a5318c4a39984497c3159c2b08d2897bb10cc5edc3a907112f362e994ef25592f061ac8484976b03dc14f4baba48e5efa5cec3b52ca9090e1218bcc9537177cb7b49e98ba65bda3c0c5c701561e02121cb9d1756090c5da8bdb13d25ee43dc49e997b62f0454d8449173a2eac4f48243176a13d49ba92610a2a20745ef8be10a1e499c2668bdca4cf18f43669266a43f143c9354b9d953627a41218bb509f611045e093750f62498494c87c9103a1ee4925851517c213242668bdd0c7a1b34339855f17b616e4c434b1d850a487a54dc243176a2e7454d91cf17b62f7c5f0976716395ee68e78bdf13422f82bb3c9e92dbb1b349b24bdf89fa2e2e31c92ac963b2a6c58e8bab1782090c5da929931412c764f48b9d26ca268436b4a9b971627a45ce93650fca1da41218bb5163a13345ee86cd17c22f6c2e98bdf0abe54f454d546986425b725efc4c917be2f6caac8301068e0a1454d4bdf85a22f5e3218678963b27a45ce955926ca13bc3fb8243176a2c745f086cd17b62f7431a93cd17ae4dc4a679512963b090c5da84fd268927a65ef8bcd163a2f841218bb513d251a45e0863909fa4abc2e98bdaa8bb11142db8515100e1a3258ecbdf163a5174b0ec3350c926082a2ecb1d17ba090c5da8bcd099a13cc2878bab178247368e698a0a68b1ee428b4b1d97b62e2c5e68243176a16dca2e949f2c3a0c6c19b86bb163a09f4bb3880d100a1d1c3e492992f7e11245ce9345017a5a5c2c887df17815d9e2db98b4ac3b16dc31e86c70d9658742f68bab163a1114c58545d979a090c5da850f17562f0423297672a651f8e31886a884872f341218be10fc613fcc5797b917ba18c4354881d0dca145ca2e8bdf0fc662bcbdc8bdd08ce61ac5ce84ef080e132424292113177193c09784c2b0d713fc31886a930632074372986aaf731f8ca2e8bdf0c82090c5f084ff080e62bc23384db17820efc09784c306da484424284ef173a110420b928b30d551763f1824317c251744029299239e20045e0545da8ba496c5e0545d8d1a16dc5ed47e3975626845f08bcd025e193c28598af08ce13045e084c909b62f74262c63109f253fa1bdc12f0c9e142c2f780d7066233640d091df2f72073c0e5983128ba1314050837b04d61f8c1655831829e021c1d483b308695ee61989278a3bf035c2f780f901ee60c2720c1b3246d090e323850d066a58745d58bdb179a477c5ce84570b720eec28686472c3a2eac22297b3163a62bc5c597bf0fca2f043c4868109ee45bc720841904861f628efc50d0c8e58745d58bcd088a5ecc58e98af23be16d45eb8bc1171613dc13e85190f7e1f24a8f85fea3bf1434323961d17562f3422297b3163a62bc5e083bf09ee2e2cbdf87e50fde1e24372841706da119c8ef97b8b17352cc23e8404b1631b345c58bdf2f7e1f9c37198b0a68b10fc2229345175562de1809558a5cb119c97258b5aece1a4ac59c6070d1962c63ee8a9ab15f2f6c2e985d717c25ecc58e4031805a00c40b158ad81ae10dac55c63d0d954bee0ed92fa802b1c5c39a8014b153022c06058a781da0a729ddc3af0092014c07692e6a71b4e342b193baa7c704ec08093e2b14b07ac97858a381725bd410a82fca7b7083c9ed58a188ca1404980589f82ae627627b8f3eaa2747b41b49512b1370c1418189beabe703fcaf9583b8a4660eabacc6812eb162663428626af470c3cbd15731860e5cc2b75c3212dd51bc606f86f0aadb13e4ab645458c6e1512bfac6472fe95e962d497a4a9b7013ca6d45318c5614c2a94d5292fa5625e03e8582afa70ef41ef44598766116230cc6452fa5163e3d787b50c324b642c782eeb12b49643ef58938b925ef2c48c56b310d2b560558ad4b11f035c8f9588d8f92621ac45c5b52a8315ac9e69541310d62263dd8514b10f175422285f6b10b15ac530588386b2157c9c9588184160ba290fc5b9243d5d262ea84452e91614e3259852b0ff30ac27c8c1ea63f4c7c346587d869a0daac3dc70d2921579e0c195e6b0f3184c9855877888a17f2c3ac4490b7217f2c39c5d30bed61c62dc8ac6b0df13f49e0586d888a3202c35c4ff13054ed69b883690abe4ed424255b9826e56e2c31c485090e0d94c3158698b46100ac33c50b2ab5619634182090b761f5a9e6c62b27993146222844918a16006c2885053001618e08e8086b0c3133428a585fa5b2207c3b1926108ca140c358858b09d961762d78268a7c74f8c08b585b89f24c2ac2cc5671029615e574815713715ceeb9d84eab0ab055cb9451e189fe4782c29c383098d61462ef85050d614f269e48762b09f05a4755584d86da105ac25d6c727651f0e2b587c2829307f40a458498ba6177c651584780aa014c0cc53b9877617dc9dc8416adf35be43cf42f18eca0bc2a86c56b2a1a543aabbc31723ce1674abb58458c624ab2c21c7e130831174954583f8ba64aa2c1ecd9502c55cbe18482090b765cbac1dc5250af239a2c1cd09f05995e76326979cb06f0c8c453547d86461784105947cb06b1174273583381ae17bcc18d2a3305f16bc135573faee65cfcbb45781877e5e02c16c0d7034160ae0e782c88a8b17642a252d5a5aa1a42682c56b1a0906fe0df82b0b053) (ReplayFast.packedGroup 6 0x14640538113099210fc2208c7f09de173424394d5080211ac1e583c902c6073caf38fea8bbb264c4c7864918f234b42ee8b772e42502ca0994370db205dc34d86991b8a343a2eec31b05ce17744d08cb3320e33741b99915048a1072c83c6490a1a641ac8ac3bf0fbe4c6c5794c79863629ac173875125b61b6458389a130ca32cc3d8878518f231fcc87c4ef2d1d6426a1b81892859347617384f91a3a4b1c18d831f064234b45f18b77286e083c2f481d5285a061413759038d0254cc3099780b0cb14342878cdd314232ca409c5e11025617e31c985eb04f0c5c8f2578982aa610abbdc5c5062a1a3a913c313244d5bceaa78804ad8b0b240c382cca44f489c34956558fa62bca20ec3bf31424dac20e5281a6de13a2913c5c5160d347635786ad24de4a4c2f086391a5a32cc5bb929519b9346e23292809a1f50dc19685ed0d96083cc8481cf031a09ba677c3c72f1133369378c2da4a61fea5e8c3a707112bce31d922685cf0b9c6774a538c6e1ac22c9c1d30ee911b6233985285cf0b9c666846d1a1e192c29296551a36119cc4c446d88da2f445298c2d0b2634742ec863715e60824aa642e78b263474173926108da2f446168a531c830c7c281863908ca0c140ab84ed30be5d4a2c9c59315e534563b6977a9a13147cc134b6d866a5fd22c9cc2d0b260efcc81459388da2f4418196551a361a14c8798651a2a1d8432483351342164c28f85212f363424687831d2d8a2db4b7091c306a65b6a2c9c649050a16ec2368bd104121a0c2c98e412de61b9c684855f0ac2343c2f294990aae2db40e1831d048d644e18e90fab0cb1f2439f846d17a20c0c1048d150b766194a9f953d0a3e06cc2af92371a11643ec878d149c831a0c10483030fb25bcc39d855f1c8254fac88c209318f16ecb7956559e021a2cc638ccd0a1a5952c82c8050d251d763ae82eeacab191cb2a58c785ce4984c8258c181ea534aa3dc5250a4615fa780cd151a3a11b45e885b70ba62bcc104830b185a329618f881390263294304947a994b48ec30188128edf4b6c0eb42e7985a0b9c3b1846d17a22bcc10483031e020bba173c46d17a20b9c616830514a50b9e2368bd10ede0b9cc8886151a2a1a0cc638d1d134232942ea98c119dd631e3b7846d318d644668a85bb15e51dbe3b78af2b21f1754c81476f9a2a30b43b79736b21b16dc347590b861617141048763101e055c347860905dd3c067808a52b1830efc3795821a4c220743da92d92f3f0c7c30852c18a46084414d952a98df07ec0e0496384264932236c46d18de50da4b0d63326c511b6960846d062e346a236cb6d12c234745798c2d08da4a324b0cc6f12c62584197924d0b5219249e79550aa171db41a252c198de0be2946c5e125824a343b486032a154e1e1de872298df33bc9c38d1d065e4e1c68e86493042346c637968f304213bc68d4c6f95e630b4c108d1b270e347468a828514a60c3c2368c6f2dea5e7c0558ecf1d721a6c934d269052d608661693871a3a0554579868b0c92608427987dd100a4a6427384e908ca0efcb49538792c625849c38503199a057c0b0924f2aa55e7e529846d15e631bcb7a979ea70f11b49c3881724b21a9c0aa929709d2346c1de8c6f2da71b5c9b25387a5261abc35692c7194a178431c8d0f16da4a54666472389d21c8c8e3446da70e2db461698c11a3a33bcb698af312c625842368317199a346c31c84650a064ef440287dcb18319249c38b6d2fc26302c84c649286e554492b92a6a44f176c91356d3a70e5b4a9f4c69927d217e29c3cc2d06423474324831b270e13ccc83d8f730414e1e6168af314a60c3c4b097a506423474a95846319de268465283bf0d020814c8383171a36171427287b124c24e1cbc0590792c230b4bd283211a3a54ac18d8963279e479a9c3c605270d4f0e23285030c724f0ab67c3bf2d9d6416c50990393423292c80d1cf2479612e04a8036ada75c845b656c78bc20c8435852d18d4e1b5a3b2c6170c1e0c8c3b292d086ab185c3078607060e0c7cb63984b2da61a3a1a7c355069e4faac7fc047008a0ac2adac4552b69327e64a8c9eb1fb06f4c35d09f0aba61ac2ab58fba38263e62cf952ab1ef0c5cb8158f5a1ce1a6c88843f187e20d12900c5db2401327627a84fb193963ce2b585631875002e0f1828d0e9e1cac377800b036d63c602792fab1df18ccc4558eda48e621ac75c61709cd63a630b84eca73718d41b985db27354a369e2928d25814b7631a92dcb1cf0eac1c358e58bba1502ab1c6332ac5638e87f852d21815fde07682552fed63862b585d704ee51e2c6fc36d0c316376a4c8242a7670c1c18f93b2a737158c9cd58db8ba618c4406880b100a1f243db91cf0bf2196419e88a6b1b30ce49a058d78a32635607380e504594ef694c93bcb1a71174935545b8c626114a2d93ccb1a3055c27c9296a82b0c84a0a58cf860e27b2c66c3230d5d184635786ad0b1a1842bcbc5db06e618ecbcb5795af2a1282c65c20b2f011cb63968758b193047c0e196f9adf21282c63cbd1063e30b2c62c3111405630e2e986aead2f09dcb4b58c18db249a2c5fc561102962f613e8307063a4a3c9a058b58b7a55bac58c33525b55d7ebaf87b0b15f1584c435805a4326012c29c12f30a55d5ebab86acb0d70eac0fd8582af7317948e0576780a2))) (q (ReplayFast.packedGroup 6 0x29829e4c3b308bd4dee2919552a6ab0ef41df8beea5d70ecc97552d78b6e49722a2d2c724a6151291fd04120be08847525233a08a3aac1109062a44f1714b0d51ad89fe4b1a8cdc27d21f546565968277155144d646c97a52aa5435688790c904423ba2827c03503a60e1a79dc5952d61236603a86891e7623643279539241e373a46cc12f064e3374a1688d9004201e43278689246a0e1c23384c7031a48cc2cf95389e773cec66e97b30da93cee66e8d39862e5c8269bc39d26f533761939355245e07cc931955291b301cc193922f025e50dc97988d8932309d414288a091b301cc00d899101b2066246ad0850d3641ca465c3070d25230e66e904e917f1ff43e88814917711949ea48b78b8618a42b3955d26e522ce54680ab13b5104620888c6911f3cec20a9194892f46bc8cd840b1e851046208806b00b2015c029806f00e2132445988d5092e236468e8243119e230c44790d91176117c22284f7232646bc86a86cd0a7e16048d6488f919e01ac02c805300e222dc2308449086a22ec27b8d390a29125e208806d00e2132444788bf09c613f446588b7092e198c89a449789fa016402a8fdd2336125c461930b25321ee469b5135916e1044035805900ae014c038866b119e11842ad8449086a090c8c983731175232e038806d111e138c45f88b311aa104402c805700a64d94331866b119e4dc42ad85d317be232c121881b0ac216d491387c911765f342fb488f8822193c4474d3780b2014c28a91e1087e10d445d48b39186104402c80531a6e22dc45984f909ee236445d90d98bd60f1c21e48b39a6e22dc208805900a6132486c88bb086a0f1c21f843d0a2a17ac2f387b91166236286cc411099234e486c85149a730efc02c80550f761ee492c91cf26021f7c4008463117e236432384c69a6f104402c8053099234dc21a88bb09ee11042ac4d378822132421f855909ea13e445f88d90c8e223e2338b768ab334b4c4444118992231c20888bb111e23544618559116e13cc69687bb0a2a11244674d2da4b21b8c985860726e51566279805900a60f1c46785b71a5a10dc21f85150f7e1eec3e492590dc61a3430394270ab134b627985eb0bce236412193d9258d1566467805900ae014c21b843f0bee157c9b885591a5a232a459d54f0485223e46188cf118e13cc2648d37117e48fc038806d09c622fc69c88cb119e16d420888bb118e016402b8053078e4d9445986630d9a19ac46c855b0ba62f7c121881b0ac21f24be885f7111e10fcb574d37919e34e44658411117613cc264850911b2516c69b4d39919e34e446384f3099244d426d84ef117e230c91fc8b708921eac9ba51359a72172434f86cd11b2015c02c86630cd6156c12184f3258e207437288c709924dc4a7a88b69a73104445d806d00e2142c27144118822231c27984c909b622fc86c8d390a29436622288ce9a731eec92c98a11185128e774902b02ca3e52208c06d00e2138c25484a311a6104469c862911aa1a14b6d4d3980da01c42718d390a1a236269cc41111a6231c27984c90c621f8c40c881d0f6e1b9432b855f26e2478445b4411880e01ac038845f119613cc2648d3911aa18b420888d321b2202c40287b7239e1f8c46c8d1d048618cc91f47e38bbe1f8a86cd3d3119510464658d3911aa16f433e851f118e13cc02c805700a6233c2ea8445226a236496b82430c7e156c2ae855f0cd617a4c438f3b232a436444787e7082209043ed52d78b7a4b1c2b0988d103544d646388cf088a34e446a88cb0b7a01bc0388d1d048615f42b0988723621f9c35e866f0dc645c445998d9226934e646588c700de01c42648d3911b2347412192d7119e15f4222856123614b5e68e82430d9a233cc7788d29a73177c2038d38a44f231c036805900ae01c445f84e3249619ac331881b0ab6233c3e482430b6a62ba69cc6a7118e13cc264851109b6234c31894fe9a6f136c4694d2d8ac2090a68ec5e50c8a5df2687c3a9076610ca67dd2a317a2623a66ed0b90a7e4272659c6290b6e174c3188cb319ba0ce419d954299bb32cc31485b70ba618c445396e510360cfca7c4cb38b6e18a4c6d961a98ff09f41f897be98f3011cb254c41988213f42818cec9883332c27c8cbe97c7081496b4b7780aa01642634b07923e247401b4a6b86262e324c9c319055d2646285819c931f0164b40434d878e0fac1a68436931b0c2405593c90bb905be0b78cfa8bbb0c249ee4279a5324a5a0b7c2e714d631040b78d390dae13e468e8817103e49643718771244e34dc4c9815502ae2f8c58385dd064209e22eec97f04f350dc5bb416f85ce05bc27b978282df05bc5bb941302de2ddc36c82792fc22f8a13cc5dd14d631040ab82790f6a4b649ef8b0684f305bc5bb84e708ca5ecc66e416f8bba29ac1738c41132226344c78be302ae0c143e5876323b2498437287250ed2627c27485170a3205b40b78345077a0e7c09d80e504f24bc24c7c98f0db208cc2ee8c4114d631e4a50832f160e0c3cbe44c7994d60cbc842869b20e60c3c583498f8bba310463c898f17c531e65358157060a1f2c3b1869524c234dc4c9c4e9077a4d9463f498f865250fcb7194bd02aa05dca0345dd94d60b9c6208993131e17745f18157060a0c745bb85ed28265ccc4d086d930ca32cc3da92990e4e1ee40b7816d0a2e) (q (ReplayFast.packedGroup 6 0x5ac6a409436ac0b07f4b8555cd9cd238ac2968de4ab7f34c46e6548182be05849274bed831e0bf2586cbed161a26fc1868aa097db52045f6831513e152061859480ab4b590405a5595a5e6569210fcdb5043e36e2aa5c5230a4a0804aa5558baaf20daaaa5c3b10afd55266a28db5044236c2aa3c5290a4e01ccbd6551b82e20b3aa6ac1f503ad4cf699e8d7ea9030c0c6254ddf9c02377c1108d58a7bb07940f48dd487d70fac1b553d98c4a122a998c5250a4e12bc1c44dd39ba614b46f3531fa6624d02704c61d0a4a14a41658253290134c6adf8db09a5718ec2a14b0b81a610e2297d31f0a5d1de63bc8b0b05b61b5a63bd5cd1cb92c2e3bc8c770ef239a458582db1a5531de60592f31b9d1de630e8c770ef25352691cde51c1208846af4cb183ea498a3bcc7790a4631dc29486d518fb1a6c61fcc6f05592a2e30e86250c4205ec0ba935c8ef331dc69885250a461de430e8a8b0afa07d4164833116f63802545d2ff0c3a14942948079010a568c095924f15160644068954a95170214ad1812f18ee0eac1da8d310a4a148c2bc8c390ef22a2c3f4922d0cd6157c2cf85a70b5210dc61f8e012baa2dec0ca826a987f33446898815195130e6605958b0349302e291852516eb01fc9ee4b0582fa0b2a545c5250a4615e4335855f25fe2c2c30e8625187e16d461c8b052fa2302c02483b1090e15f40fa82cd020a493c5458d1316ea621c9ec80d519612a2e61f85b52fa2169c2cb85d12a9217dc545843f27b2024c2004c3f8a46149458095471a452c162d385970a4a16d461c8c0b07f610fc2fb86010ba20a145824c398b6a30e46898b0508920a143004c398b6a1744aa485f708922bda605cc7d2a922b223bccc770a4614942bc866b0c4a12145858523187216d42928c770af21b546188ab511e6165c35283010cd634c42af92ff0c3a18941ac83b1090e15f40fa82c9059a0c6c082924f18161fa43f3877923d214bc30483172a362e4a605c525187e17442918c390b6a17e4c43827718162cec06a93d89b5b1744ab54d358a4a149cc734d318a4a148c63b81ff2d664c1a63bcb0b0c3a31dc69a4d2b8a4a34aa63bcc770dad32b659d8277156931de63b96e5195a373430e817f2b29335e27a8c24995b187433c84db0c42149426f935f18ee5b9471b8d31161616d426496b10b3e169c656843f19ae30fc60c8c310ba20dcc2fb8c0b0fde10f43728dac99af2c2c69896b10c3a19e426d86210a4a137c9af8c772dca32b42cf85a719ae117c21e9605053e07c498256059c0e2dec6e693d92c09335e07c8dcc995b35e471b859f0b4e165c21b8e47081632a42248c5509de0ac424083fa98ef187433c84db0c42149426f935f09922c2c2cf85a70a462c046918c391a16335c2dd828518ee5bec21b8cad06e6111471756fb961614942918d230ba2342c21f85fd0fde1b94b7d8cad08be0dcc07d8dfaadf710fc2cf85a7087a36b6279851a98ef165c585861d0cf231dc23e85230a4e137c1b58c3916020a1426d8cd71a1625ec27092ff0b4e589420092eb294a5d3c6d6829698ef34c4158852318722c2c58082850b76187433c84db19ae342c2928d230c42137c9af84c90b4e165c23f96fb1bf60dcc65697152e9e0fec6fe844918ed5d3e29184271c0a33de27a8cf6ae2b14942918d230ba2167c2d38437087a10fc27985fd2f8e146ab7dc47f2afa3712b72cb0b1a62187433c85250ac230fc58282852dca14b46ea957d1b615b9614282b1090237e4abe8dbcad631b5430e8d358a4a19d47348d2b9a5615ac2b08d349a57148c29297151a55550e2fa8e089a63148c29494a71a6136b630e825904aa0b22698cd312a8607bcb254d319a620abc6e7861d0b2e36b2b40cdb91b6e0cfc6da4d319a6253fe2918529294d34c6a7f8d311b9e550cb25d2632c0b167c2d483312b4605e413555438c3a550a698c1ef0c3a34c2b01c4652df553fe30e852329fe1b4434d909f05920b340bd8dc4a9ff0aa4023861d0a4614a433c86d50d36070484f81f70c4a187416482cd091601f49a4806f16165b14095819126b65664a7acdcd2c0636d215fc2bf04d5378e36a8dce9b5b1b5c33c847f0d4a1b52585c99916165e945f34d3185920b340bd8dce96172c2c6f194ff1a6236b436a8d310d3637126d6c61d161653fc6f18d310dae19e436a869b14de4d2403e8cff2b46055c0b88dac9a63148c69385251a621874a7a54ff9616187429185250af253fc33594d59b9e5354aa1c2c902f60b32a7fcb0b1bc6149429185792b161874312867729fe1a6c24283b10afa01f40d28dc4a9ff149429185790c3a2c2ca03c6d50ced378e62294ff0a46349c2928d311bc6501c58582ad0c3a2c2c2928d310a46349c62294ff1bc619e429185291b72070403e93489bc7148c292954296172c2c16d8de2abcf377c2968e24aaa71894aa7c3af090d378e0fe85231a4e1494698857902de158c14f80f71b992c2e2918d270a4a34c4aa782db0af205bc2b18e07188a167c2d482a31bc62c2c5bd82212e9e3572aa7cc4529fe148c69385251a620b6caa1c16f0ac615e470b54ff86062c2aa7cc10b2c0953d633a816f0ac639a296fc59f0b524b7c93154d58c3a148c292857903ea52f633b9427876e15f2a03c5230a5231bca0753dd80fa15f29ecc59f0b52072c13453d5a6e2) (ReplayFast.packedGroup 6 0x1bfe22686ff0f2138360048df981e2148c2938df907ea52b41b54df981e24d240789451034a0124312808100da618a6d0d3492b1d32be07883f50175324e979867887d7148c29383ad07d5000e6fc8003195e5a2c00485a70c4a148c2cb85271926554c1b584872d561002643cc872629324e05e80090b3e169c29295a7087248446458dbd191b390c2058e329917002423e85252422189430e84bd02e236642918c8b191a32246498561191d324e004847d0c4a18742929211097a148c64595a70a4e36841d895ed192614be316852e9b43398c72385131ca914be2de852e9b3b392c73285131cad36666d08d9d0922124c6cc4d9d9c6212646ce4caf800602f4004861d0b3e169c31285251b92159421c8dc1242210346df8dc508fa370caea84bd092232222b2d5a71b89000e00480032b4e3832001c17700050d962918525260d000e6fc80090b4e148c2cb85250a4e35fc6e080e100060ebc23e95a903120dac8498dbf1b1a0f4c2009713081604cc07f936306ca1e4c22794f51b9e19ac2bc43658e1a045a001c0bd0012167c2d38525000610dc2859242800737046e1839f1bf235fc09d8e1f01c2002430e86250a4614949088dbf08160d9437e810b0986363424a8c8b191a32ac6e68565000532ae31285230a4e0ec4ac543658a4a00249088dbf1b8637e46bf85230a4e35140b58db91b8a0d941b583d31a8a37041cf8d7f0276038401e8cab1afe00f42918525260e15f40fa81fb1b6636c4aa498f09957022c6e0840b073e03840258dcd195653d4a7f8db103ce5364984962e9957148c2928cab195e1594978436586ca373c70dc69b09e137e600484831bf2383470d4e1f9b82370c05e859f0b4e015402c8d971b1a10dc98c8dbe9c37120c72d4e1380f6117a706c1771b8937e600484831b8a2c2c6edc4f30b4e120c05e859f0872120431284f30c3a149490884bd1c7e394428984f30c3a167c98a95270ef136f620684151c5d02b638080ac9b571c840ae4d978c3a18946c0c05500b2130a6b6c05327fd354611e874a97a3194436b4089820a493a004c089001236040228dbd028e05dc0d28181030601fc03e806b01e203dc96f95fa8e5b0fbcb5e40899c4a1cb40444b0b828e4bda3d1c0532dc91c3e292852717a1078656c80ab18b102266de81e11c42389c0048d810c3a167c2d386250a4a149c0a381a500fe03ac0448d6d087236ac206838702e2387c2638d97093232220f0ce211c4e00246c085130e1d02260048d811c42389c022815508fe388c58581e10f464c243898ddb1b2e01540828d51249e024c0448d6d01c259ca6edc1032f92048a6a8c04500aa04140bc935a961700246c0813d1c1a0a9c1528ddb1c262c2c6a88169044a26ca585c0092bca3602387c47f1c4507867108e27001236041cf84d52f9207840828d9683c3389c0048d81008a167c2d385250a4e123cbe484911b2e387c02a838d1616493a004cdbd00123544078959480130784387800902ca36ac6de8de78c3a572a3bec0f72b291c3e0f08e0d03d207946fc94ff1bb500263968e2103c2383409c80091b2e03fc08a870f01ce38246fc470f81fe013471081e11c1a04e401e85250a4e1c24387871325760e3c1c98e1f2cd60e22004c1e10226002415846fd8a52149c021984a80131cb471080091ada167c2d485230a5253fc6fc8c6f213e38a46f382690bea08ec4e9400980121c3c0f08e0d2c2e06146d540098e5a38ac004445183e2095493140098e5a388470d81e11c1a04e401e861d25760144027804b1c3e379c6b68009010a0ea41d592631c4638a433c82550caa37e42fa816e801300f43968e211c36078470681392576012c6b680511c3e001c37e877d0a4a149c1c39331080e10bc7118e270a26114422683d300124fbc056944b1aa14fbe0258d6d009e379c14297f71bf1002600481e129ba383270dc38f073e0e4cba78e228e5b36f407c959483c336f497c81e11b791bc634d831883c34bccb1c8df91c361bc40f08e2b0df2187407880eb1aa235b4b8b808b015a0594a8d8daa8de3386c6f396391bf20774715804f0e5a00f40ba8dab02f605fc6cb8d6d02664fbc37857178a4614a411097ccac734bd46de4e2b9c42039c07080e51bf235b4b8b8d509c371cb471081f324c6386c07380e11bf209546b6472d871e1cb270dce1b0576365c0998e2b007a577695d87192bfd386e0f992630466148c29497ad0e321c1470d8df904aa35b406384070816529c70f8ddb1a6a079c7144e1b8a4614940f58e2905b615e20f0c7152f5a0782396c5230a4a38841cf95dd1c4619c4b1c41e19bce1ccc29185292f060adc3968e2903c2386c0e281a92f9b51dc6ed4e1b9c3608cc12282391ada37e40fe98a6af071c54bc157c9891e149429384930932388c5ed8e1eaf5b0aecbc1d5ff1b2d38ae027804d1bce0aec6cb472d8a461494715866d0af106de16a872d036d5d3e9988e1eae2f024c9b142bf8b3e16a415f8cb0ae2b158c2b0816eadf7014c02b826ead6317e4923990ca5db5ac402b859f0b520cac97696b0adcb011429485270136041c01b558d98165c5a6d1cd8f1b4614fc6cc4cadab1a01acb224b7b96f632b462256b39a16158468c4e399c7236faad3c5230a4e569a71ccdb30a7e37326f8cdf11cd1377670f852d1bb937c66f8853f1c71))))) (q (q (q (ReplayFast.packedGroup 6 0x1c46336954a85c300240018d671c46148c14783b10a4a15f46db8db51b8235fc09c85270a460ec41b580530092169c2cb852903ea07ec6d98db105c2370c23e8401012600dc07e81172c261c42170c04f1b6a039c6bf803d09920e7c65587a525f50a3e2b28e231b9a37041d08d7f1aae3514072828f05c204e409d8db72776370a170cb731b6211446d9804f1b9a079c01f80490dd61c2c170948f1b4d0b862288db300a614a4293809b29f200dc6c680fd29b50a3e6e08d571a8a03946bf8dcd07422dcc6d881e7007e014c024861d0a4614942948db529ea552457d888316065c546ac94f91b1a04cc14782331b8a11f433c82e125f6075c6d94d599a8a4cf44dc4d57812603a4b2f8dc4995f114430e82ce96e7169c2cb85651aae2dcc712962508012dce5b98db71b9a159430e8481195d355e6e68b731b6e159430e847d195f370c33c865529fe53d40b74b738a4614a4a3b4119800604646e747a58a4614a463795488233002430e8b73195e1e941d881188f4b35ec0c08b730f493536646836a995f0024ad38e5e991b169c2cb80f92b012dce0a792f708fa120471280490b4e165c20085290a4e35ec0298093006e1f0e312817902e604423d2d3571cd23674255d5c305cd06d607c845e823356ccac98676800700240018119095606d225cc5b50f8512ae00485a70a46165c29384ab0972051c24195ef06d6578c20045698c3a1894310806b01e24d7225cc525080e48446de8c8d02ee060c312861d02fa02f4024862109721fcc9ae44b98c4a12e4657848689af391c2058e36897311f42d385970a46149c1d7836b293a1002255c0091616569c07c8da087d7101c27f9314838b354c20a8d5a836b149420392110c3a189429185271b7e102c20a8dc11b920eb4ad383eb06d635141e9803b01ba5a1437d870d0f4a06d42408dc3072a07146c684c3092a5ae409b8a3503b2135c2b4865128f637320e2c7351a8a037401d804b017a367c6e68365057e36d46d9823b03ba07146ed81a91b6e0a9c6d841b58c3a167c3128d7f090e52446c68145095606242718da7291e144409c81951b6e19bc36241198006002408c81b51b7e2dcc2918527074a0dac2929243242202f42cf85a7087212e46c68d4d07ea37126a6c3d30b4e165c6a284012d0a120c37d987b1afd2dce29185271b7e0e941b583d307d652246a241b58012148c29381b5075a0fac1b583d316e652246a94b738a46149c1d6836b0a4a484492183d307d602f45b98171291256ec26d85792b3e35720dac0bd001206d42d3859f017a10dc29180091a9a0ec4292857d017a167c2d481ff03ea37ec6f482690476271a6a6c0bd0b3e169c2918525036a10dc6a68e369a8f012430e859f0b4e189431085230a4a149c02c9211074a490c21c836b2b5212e4abc817726b906d62cf85a70a4a387a08cc003017a00242cf85a70a4614941b681b51b7604646a384371c8e35365128a230ac2289a6a3c5230a4e0eb41b583d32912351a6a4c1332be5351e1f595a71ab104661b683b10232037406f8d4707d60d946a541198a46149c1d8836b07a60db408c86fb0e065a146a383eb06ca352c0638233047632c46a44d478a46149c1d8836b017a167c2d38d468233148c29383b106d60f4c1b6804b017a167c2d394890232351e21b8d5507ea388441c962303fe07d46fc8dfd047637aa08cc3eb0e1a148c1d885250afa4e3c0ec81fb1a9a351c01f81191bb635042408d569bf3148c29383b106d6167c2d385a9086e35541fa88391c42271c70696229bb70e543b94dbb8a4614942938dc1075a569c1f5836b1a8a0f4c01d808b01ba02bc37d86f7261203141198dbb196236cc11d93071b6936ee386804b1b9a0e5c6cf8dc3090235fca488d8d1b7636dc09c81ed0ddd36ee15d8db3048a0adc6dd4d9f872e1cd4025862509925a8c2438db7054e36c40f396b91b1a0adc15d8dbb2cca36ca0dac36d000602f42cf85a7087e10dc0da80091b8a11f41b685230a4e288c6ed8d9f0abe0ec4af6852f1455376e6e1836d0c3a18946c684c3092a28726cfc525144a148c511861d1b9a38e42b18a29057619e20dac0091bf206d26c2c3f52bde0daa0dac0090006169c1b6859f017a10fc21b81b51b0a11f40bb861d0c4a12f40b88d99143936162d38597080238946ed81771cb506d62d3836d0b3e02f421f8437001220e4024859726b6367c0da84011c4906d6004836d0b4e167c05e843f086e20e4024935b1b3e1874312862126ba03f4070804b08fa06d40be84bd1ca6287c50e85030ef22a2c36541b5801211f40be89ad0a46288c1b6861d0c4a14a425e8a1d09223614b1581d9036a07046f04d9f86da18743128481020a130c50e84831ca212546cf4e258c4a148c293954f06d538360fa8268800700240018e0d1c4a3714291852707ea0dac03f80ba9c4b351499e8e2389063712706c0030012383471184831c4938a673495431c95389600480bd0b4e16a405280490c3a18943108e2502224d74aa38e2780da0692712c0bd00920154afc4e239c4252dc2d385230b2e149c1b5840101f24d2431284870b2e169c291852706d62c2c2004e2180921894291852701060204036807b029e618c1b54b738b52169c05280490c3a189431085250a520164921935b025a2dcc240935c9c3f4844921850b0871) (q (ReplayFast.packedGroup 6 0x203c9e9897723da13c241ac3d1124a18a445c84670c3e011c43a89131216243c27a936d11ea47b441a48759172187c43a84f32f6921d61e889250c5222e42338047130224cc4a2887526da47b447e498187a2249445c8463009218a430f8047106a14e429d855f0b661a34ab798ed129522e69978075008a012403c84892f66138a43ac933128a244c4ab8465316920d6bda84f32f6620d448b8939099a51744ba4835a7a6203c37288352782242a41ad3d3101a1f242de989119f6252a1e8d893265e0f444a2894f121e2524bd9892d099a18d4c45894a87a3624c99785ed0d0e01d40398045003a006c010804900f25ecc19b84e3070a123424484ef08c6187c31281a507a21fd4bda869b0d2e13cc9d491e50b62058c1018941130220d445c887502ae0c2465549818d020efc98085d50f624a6468487b912ae25dc49c8c5130c1250600e801b003e00844ae816f160e24f44ba8981099a4802492d32f12ca24944ce97b31282133431a84fb132a011c0248445311614544bc87bf0a7214ec3e4855f0b66621a69fd28526e934c694298a099f72c6c49e4cd988ca54ca669c045008e0c041594cab808a010c7ab4c8d8b6e1a4a645c61f0c8e138c24449739ece5e2c7f5496b8d9a504a4aad34f216924be1e3845e9253055c430491181ae3f04b6b47a586324cea399c5c510f91bf6314943c815b022c06e80ad31510e961d280870e661bf43d2488381ae17bc198826b04ca16bc0ea8cfa8f4b035c01084f30f4a07541c48cfb086a0f1c23047a581ae0cc4010804709e65b5c13285af19f64a8ca4c932f1f511bf639980d7074a021c27996412c861bf466c4733874a021c36e83a5010e13ccb99892912d613dc4a946dd8dba251427f890e8dfb23640b146dd89f2141448943a589e65ccc0298059074a1b7449591f306620faa36ec4f32e660e9402b833124f2250c280895487d7015c02985af0b4609ba1d2c3a507d6116e22d890d0a06244222dc5070a0a24ba1f5c05700aa193c19882ce874b016402b805309e617bc7e0833104dd02fe07780be86cb0e94c3e425382be50da0e3c3a72cd902fe1d3842308b5024e01d804b2b8d019623a862680c313e48de40198032018406d80651b3603840498d6280cb00646c6806100ca0fbca2840658032363406d93490f85016e65580028033016c00c80db00060d6431293490911016e032801980c2036c1f586fd1b4e040c3d28da700c2010c06d85230a5207146b380df011e36d4a5383651b62016c00c80590e1e0e9c646888280b714a40e2852504a6066200cc0031b7e0d2c6e6805b00c601046d98e390352006436e877f0e6658a405f81c68dfb018400183590a4614942948c8b1b82334c37e81c500ae01646b380df1b6a529c1b295bf1c7225ca669c00300c2322c6e08fcb020e32aa657c0031f9632ae1ac93d8991703840738d671b6a062c65747a58c4a046c08843eb9b8203846b38093812602d20e2c0430a52149c6b64061838a038c3d28c8b11061c3c6558dfb1b22038c6ff849500060d2c06e8d6b1b6a18742cf8d470f4636a4081818102fe01841f58e0499573824b028c8a9107187431288830985322e0e280e301ba03946e08d711bfa114430e817f059d1e960e287a501ca3704071957d1bf91e9606d93490766071407180dd01b6359c6da87a519160d942288e391b9a36fc6c6800306b2187431285230a4a3724263849919a653fc69847c380060d64ae041c5838a354c6a287c32b52060469f80e11aaa1c3c441c3a72b751f0e0e28d531a8a187431285250a4e3504260888307520e1c3e18d3f01be55f46a547c380b2351429485270f86034c06b803700ee32aa6a0c61d0b3e169c31085250a4e1c3c1c6935f08724a8c0428caba4c657da0e2cd430c3a18941b688831a8203fc65584f3098e1264279800306960db46a2861d0b3e01840e28d3f02fe0fae36583eb0ef1351eb0080029957356c6a28cab030234fa655c8831a8a036c06f8d4b034a0534a7f82b091073514032c14701b60692030c06100ca220a646d2e71c11322e2118c8a8a7f000c1ac8ddd0a7e374a645c5250a4e5a6a1b2c3b506c9220e441812296e70d2c1ba4b0380c2048239bc7370241220e38c877706e91e96213845e872f0e5c95d41f38b3e16a4292852903e6075c90482b501f64eba2b4c49509a9022602a8088851f0a14b8041198c564e32004ce552c0e38da001c009051e000c08c8e2105c303ac0d24119851e000c17081190ad20022388c69b0db115a630e847d01d64bcc33c859f0a46149caf795ed0da605fc0c086ca80070024001828f05c215a438885230a4e36140018009051e1c44ad38d710f4a35842cf85a70a4a34fc0b28d6502ee35d421c8c8b242210246b745698e22569c23e87a51ac2012431285230a4e57bc6a3836b1ade55e42b488830282513c6b148839ae235e429281a500fa01ac07b92df1ad656ac6b447118f4a1c446d047a5890657a4388c5230a4e01fc6a642e1851e0024291852707620dac1708483191a57a22b2c1032b710b86004800302320a3c170856507620d9438880490c3a167c2d48cab0ad209ac65882c88ad305ec0ba8a8b0ad2389a2b2c47d1ae50b86147811900120ec429187110c3a14942be81f502f20b32147c119000600246b3828f07620d94388856505c1) (ReplayFast.packedGroup 6 0x174c47f85b70cfe00043e487d70bee17f42af852d0a7225dc44f8235114d23fe22485b70002011c024881b102e1f2437185f70bfa15fc2af8539113e09dc43e48e3851a174c35380450092238c780960d1266086c4a248e38002227414686310c52541c40291cf3032238a47ac4492355239e669869290eb0a342e9893f2552253a3a7c63911cd0a36997816f0c5218c400088a10bc221d43538047009225749b9874f100a157c8e785390d5201844ba84fd051a2472468d60d11a1225e0008045009218c431c88a52c1a225a409c20b102521d64408001008a011c450890323da25d415988e9060263fc13a832110e9239e27e86a891af4ab4444c7492a0d21ee40d87c930e521d6168931e90df011c02485cb0a75212697486ae8ff7174c2fc47338ba654f2000d32f00011c8e0268d488aff18b49b943d187a224cc27c892c87a313f4281894484370ef4b7b400180ee01e410d852b0b0600042bf88fd04361ccc31583d10c6201d40398045009201dc03c83a5293224042b192c710321edc32b92dd09924d3447c46dd809a4df22bfc6dd0afe0f44399821b00ea01cc03b8079074a16fc4a546dd928a15fe10d873307a215fc39184c90ff61b74a2d895c8ff701d403c821b0e6615fc39184e3099218ac1e886311092195c3ff87f70fa6473c3fd929512b51fee1e892c724de1fac3fd84f3063621461b681c3122121262af85632832256a391c62b07a2011402483bd0c62122423184671266140cb7b93bd09ca17643fb926112b62074bab457f8e660f4427c857f0e461324266884930621f8a424c04500924d3448547238afe0f4410d873309f216fc48e91e123c61f8a2bfc57f06360c94424457f84361ccc315852b00ee01e439188510afe21bc1e886312ddd21be1e884f90e6618c403a8045009201e43fb93bd08c6122494a84e290b74dd49c492dc90a321241e884f910b6616c930881d258e5264428485b87a21ccc318821b08c65264437885b258e214242dc8190f6e216a428c85107a121be399821b07a2158c428c243063e239a424c85107a2086c39984f90c621ab440c88170f6e49648f4985b08c6185c42d855f0ac65264424485b8c560114024865709921222424c24311ce082418182e88e471c8c1e884f9077a205c92c977709d11c8e42883d109f21ccc31892c70d521634391820f077a4794926830102aa13a43d8873f246a09c4b96882c8e470f4427c83bd04361ccc3158631286e055427487af0f6e5bbc391884890a30f4410d873309f222042dfc5bf0ba615ac22494ef30891d3694a82428e67000448283d105ce253c27c83bd02de174c22496f7127e119c99387bb0f7249648e7985b04f3183c956421b84f200041e886a70cfe01cc0218047009201e439982e712ee2414c49853b0d9e16cc0b784610436221a399c27900020f4435380730086011c02480790e66255c47e98930a761b3c4b2859b12ba1184314887b0ba651e49fe8271100a43548e78443308a244c27992a28e670f44318827900021a9c0398043008e012403c8733312614ec36785b308c21d34483886f120618a49fe85d328f2202c40282710f6e473c86a86570a2661123a6c67f0086011c024874d0e9e265410dc5d308923ba486491891c9217dc1eb821b2de11d3e3188045009218a49f6880b100a1edc94c865725ba1324244846308ce616c496474d911222049f685d308925572399c27900020f4447f89750ba616e422485f70fca473c4a4865989f2611213cc0470092157c29c897712ea159ca4c897080c313fc3f1400187a21a9c46b86d307a2235c02391ed0002157c030827912f2158ca4c898884f30f440008061008e47b432c8733008e47b413c473387a2157c39985bd0ac64974a4c89188e670f4448b873324b91966030855f008e47b4353827911760a3449c89752832159c4b8428d8abe15ac2b1893d28321b7a13cc94b0ad62522030c55f11ae011c8f682e712ee267431680612e2a261ca0c893f2ada253a030c8d7133a011c8f689770b7a248492e894e800301dc03c804723da160c1e8804500863bcc7cf800105ce25dc0b785b50ba6235c4ce894f10aa13e40b2929c8003011c03b807923da160c0228f9f00863bcc46b83d1000225744ca89750c5216f4346894b10a2201427c816504f1000602390cb00863bcc46b83d1000225940228f9f00863bcc4a8885b00c2059481b8177217900061e885d30c620f4c11986291966541ca3c880b0442038c0f1828d0f6e1d3c3a686590e561be400080b087a3011c03b807907a24cbc43a890923da160c494899f11ae011c8f6897b0c5626644cf89a311ea541c40587b7121d235e03a8045009201e446b487580ee4cbc03c89253126160c49483d1133e25ec315899911ea243c3fc925907a2254c1de887492530f44997899f0c6652644c5492587a2254c1e88999265e267c4d1862911ea01d4039807700f20ef49b9880b100a1edc94c890f0c1e0e94272490f8cb20b44c7f48f580ea01cc023804900ee01e42af856b0a7225f245cc075008a012403c88b891af13bc45cc48d2a22122a43ac07700ea01cc03c83a507a213a40aa94371252235a41ac92f08050f4699783d12fca01d4022804900f2322a1e8d32f00ea0114023804900f20f4449288b908ce138c2468835127e24844a798a124c2))) (q (ReplayFast.packedGroup 6 0x58823b7c5ed0bca075a37dd4130edd031609a81208163022c06e86fb0e061e4c05880c504ee113a490c4f5163524762ed960291ff175c47f401d873e007220ec50108392466315939a922f18e493349138d02632a432c44310c9244634493da921f0ed4ac847658bc21d92485c3c72b6923262f688c892130e445b94079879e01e2483c311244d076e0ed9682920b0374c5448e188ce2382481c3092e6d2406341972e91ff16eca9d48fd8c56543247cc6812f0102be2dd953e80375db482f4013808258ea006c5b92d49001e1ec800d0df602bc0038013003523ce09980ff093222bcae8401d8a260072478c30d25a923b6324812f09b6143494f48c9866a08340e788c904dd23a62e6905091cf1b5485d47c5b08a1f14a8748e58b2a166c21b48e39d4a42941ec909091c3016402a84db0c82130a46ed39d0cd64e4a46dc4951e7923667e8840b1fa9234602c8053214e3c6c205909c88634dd49b587fc885710c421585b091935ccc3248193059d23160009213254923062018401075a03bc22f48bd88ca600245cc001173922d63279538915f1c143bb80c300260dd2455c1e304725a0a1aec34b07220d72454c03b01ca1bb2452c03b01ba1b82450c69d0d2e41fa44fc4670c824c8a44ec07f00fa160244dc6350baa0dcc2b387d18a821f4420b44c781ae17bc1959396825b04b426348978766532244ac03d007639ea448c2db213e0ac2445c5b50c6a1334aa0488188ca1404ab7486f8c6a13349e648698baa1f243c78443277121961dd85d5082d218604d9214907f039c0a1482d88924dd427a92990f726182409c5bb040a09dc1144033805e00cc0b147a5a1120cf4838435b81de524a11ac39b06b5035609b812280f3084406a80a480ef11242218ba880eb0c5c1594073a23a5c9c77740478ec64b64930881109d601162c386928043000404392e703fe19d200fc00101f647d49738674803b04ec24984d5263a1fb200dc04107b20e649cf4001800200743d24001902608d4000807500e60114023807700f20accc7f830105a2006c45588f31116171413a801f121221bc4be862d107e1a3a00fc045008e0acc11a801b10c2204c44588f3000222ac18097a30e7e2034a15401b90264cbc00d88ed0c5200044488045008e0acc43482050b8a20b401083010d1e203439f972d11b621bc47298e111d1006e32491f900420ca4997801d0002007c03b93350db21dbc00d402180420004448886904ee23a2010c00113220084440401b803601cc00080d92652219482c8f11048a411a432c001008a011c15998ff05a20c0440988650fba20fe4088771068d204e997801d11e2259441f8813120e0004454807300f2265423086d9089209f4887483f80024ca2409c01d10de265400e8001115220fc00e8979000201cc03b8079265e26742c1829d0db2204a446cf2921f2091486643d79e8a460c12290da856b16bc1ff404988ca13aa021c64906520b2200ec01d267500e68778ec1044a430200ec043003a1b341eb401d803a624c03b8079265e160a00ed32f003900860008048803b010c0009329003e01dc15a81d700ea01cc0d283173126007400d802100f2058c446859f0bd603641c3845f293e5ec4a9584f309c6118c01c89408093264413e88648073011401c80470092410c7f8908b240a41748238f111eba013ca3293e2911b5fcc02142b5a5b65cf415a98fe910f0e149d4487d899a40ba021c23511e6218403a8073034a010c00088ab11164ca413a830f20ae21d634d905e90ab1a6c8364043846a222c000807500e6010c0239329034a48ca422c68123ed204e2b5912087a31dac1a24235a65e0f44409863110aa207c3b88875064208d499d888106024afa11ac87507a2204cb7583210c62215440f8771046a624c99d884510f921d6409863110aa206c3e4823531260f442f088e911ca16d42b585f904ee21a242ac3d10bc26064c058323115e236446e92a911c1204e03b8079046a624c2c183d111da05bc4bb83211026261c42a9819318618e449f9419124214144a7485582de0f44476881f0ee20c8499d8887108b0c04b9b48138b6a0c842f092c3248a49ba11ac235132a0f44409883f84fa23c2409d32f102520ee0b29002902708d44ce88f10c6208d44ca83d10bc25bacc0c897910361f2402380492f7a14e42d996ec87af1a6c45c43d1800208d44549893113e2284432933b062e2234448831f1322545c99788a4851b0c8c4094235851a00040228049046a0f5c40291cf07a2225447e8bdf11f2583448288a70646236445a43d187ae20148e7828d0ba60004022804907a222744a292a91266583446c82e7306e23121e8c8450c5a0f5c40291cf051a16dc43a883b07a220fc460830d259520fe1eb8805239e0a345ef9299008a012427c98d1308a234445e483b97be0114024883b107e583427c984510a921d61eb8805239e0a340008897113613e495643d187ae20148e7828d11b20f44c22932f10e9211602391ed07ae20148e79299051a000403a807300ee01e44ac8949108a2f7cc68893919ba23221ebc28d0b6e239a11ac28d0b6e1a2c35380730086011c03c83d308c2238c224932f0d9e43247748235101a4fb43498225110d08d60398079051a0f4c230804311c6112434586a7265e1b3c774804923120f5c02390c91c92) (q (ReplayFast.packedGroup 6 0x2b9427b89a1159d367e5728dfd1b661944b0e8db31bfa36a456d8afb105a2afc6cf8a85066e13bc8bd4d9f95b636cc57d882d1b3e2afa6d4c6511b425ecc542829715f61b6413e91190d3636a48754dfd9b6637ee279850d0a1e2b6c5728acf099a47326d9cae51bf62b6c6d08afd0d9a2bfc183940d1b661194a99850f159d37ee2868db29b43504c5428aad1bfa2bf46d08a9906524b6c57d82970af237ec57c4da1a8262a14556831d066a36826fec3351bf937fe16d86749bfb2ab4a098a851b422ab4a098a85063a2a6489a8ae5136a364456d4dfb8ace09f48904deb84160c8c1764dd395ca37ac5728dd315d937e61de84ec9bd72b6c4da8ddb15d90d061a0961c9bd30c5cc0d4ddda8d22bea6e9c31f0c7213f4356881724b2374a6edc4f91bb6205c92c91e9226a2a6418f8157060a5d4cb684ddb80220c7c89a8a989ba739044da4dbb8abe159ca4c8af89b672bf4a4f86cd15fe0d0418989b486832bec6d98a991b762b6c31e940b150a527c3668aff281a136c349880d06821f2418d97bf2cae11145674dbfae662a126dec519100e1a4a6ddcae5293e1b3457f940d08ca54cc56785eb1b6649f454c4db395f6527c3668aff0c7a334cbda8a849b530c144da4da184662bec14b919a9b3f08cc9b284ef052e2bec13e90f50d7a4462424c2711091366e313848506b2000a5d5d7b3150a2bec19a97f50d9a2bfc5768313281a11145d586929b23364418d8d9a9b2318f4bf18d909b3b14042228d309b372ab46cd8d9d15320c640ab86cd293e0cd4a828189204136766cd8a99060a0cd44d0914b159e1b3457f940d1321366e31e91f91b232bb456784f51a62111457d4d8582be49fa6bdc6812e350f562e98209050a0c7c18196191ac651fc3f283d4994b0c441048ca49aeb18f496d94bd0ce935c604193e4840307ec10082b09adf171c91c4cdd8b8654c49ba488991122f7a59cc6d50ce5260e27e850319e11dd60ea877490b7193c32692428ad304dc1ca85688fff18c427c86a88b7f2cb442d87ff165e19442df84f71ae21b5a42dc7ff165e194459c86d913062ca442d9367165613d4596485b967613e459647ff965e15ac2da86510ffe2ce436c89831652337459d8631255a216c40b4cdda6ce1bf45954983ae921f9c42dc6e327a51ffe59787ff16525d2442d87e51676473cc2247ff965e15ac2958651165a16fc36b87ff09921334595850908ce556c2bc8e63125d216e59797490fde1b942ea844509720d644458b2b08ce216c24284c90ffe2cb242dc4ef13062c9a3ffcb2f0ad616d43ff8d6b16511ffe3288b2f1aea1b642b585b50c5614ac66e8b2b0c6a216c96e88fd164e1ffc3fb835909de17341e387c90f2a0feca37843f08a60db42fb93a90ba22cca66ec651165e35d436c8b2f0ad616d429586511af62c9c2248cdd0a2a17443de8b330f6e35bc9e64d7b8a1213bc8db8d6d0af135d62b585b50c5616fc59c86fd28ba35d459545bf8a5616fc9b28b268b7f2cc42b5862b165e216c59585bf09f213dc59d8d75a6ce2ca22dfc62b0ad62cbc42d8b2b0b7e2cec9b38b292e921fbc372898293d30ef44f44d7193422ca26b7c635165635b6284846c9ad717542228cdc9ad3166c2d183e72c6659726b2c10302b92d0e5a1828504ee2c9a5a1cbf504ea2d0a494c959250d1d0652984f9276d0d064088771101a1f2413e96772f1e0d02305c205077a5e8c2e387410c151cde301860f1251005634986910b0a180c957401189f2294c35686af24c250a2007c1dd002a1c0c060800f00221cda3bac5e70eea0e0406b833104de0844106803702565d82529cd69103a294a2eec1570bb9294e27c8a5331861a9c36f92930d5a1abc31c85e11ac90bae30b82ea9ad313e440e9431318605ba6b2cd65169e2d64285846c9acb075419896d894a717645294d638412174c14298232e013586366949e9abb04f4a3948f182ae23c26acc1571a91355e304990c9aab055c1828d53affe3faa669c31d060e334a6a6c1ef2ee9352618387cb25b2011c40886070d21350e2788e3c9a83446c34d90ec99f70cc4097942c99bb1454be385f699a716dc13e928f0d2532ae13b9722991702acbe94b9d85360d5a5b9c5b728a62f7a58dc5d925512c0e1898692951718f433b49a3807600fc1428226933f0c1c18f923b102e47a437186910c1247ba1eec03b00820eec2dc844307b9267640a925324952666c2e96ae932b185c17749918d26263e90c98a0915700d40d683e506d51bd601f804f0dea22aa4c5c135018a57f4404498982064c243898b032c111e3631d83730bb614041df84650f1a105a0f9c13702763d3a000c00103e5261e00092de81130004044498180024baa4bec00125d925ee000948092f30004545497780024b024bac001131d11be000846e92e30004bd2436380020d8a066c0010199259600092fc92bb0004973495b800257ea4acc001279d255e00093948aef00042bb4953800251324a8c00126b9253e000935a9297000492b42dd80020b724a4c00124e10f2600083c88537000414d49458002482a4a0c001240d00de0008036810f000404349178bc2245a49fcebf22120f6487e493d97e22cfc13a8ab89273088c14949339daa0884862492f8d0e6092496c20f286a479c0aa830125010dee000837a92534dbc273492584da) (ReplayFast.packedGroup 6 0x23da905c59d041a5ada904c03d2bb5478e8f18d059a0a0b9a6fec0531bf9481e02b8086a4031b5436c863d2fc53c9606e80e51e4947de33788b509c50aae0fb81fd055544ce8998618a3e73a6c072905a9e2b25248f94f119e22037474d4e6f9e2a03940708e6e9e2b3a8406e8f149bff190c6ff51f58932587a8f7d46528c23c92682c5671a09478e7b0856b18a118060fb81fd056117fe30085850bfd46562db86292d612a068ca828504fa2a0241ac83508c12a1e13e8a8694fb0a1413e8a7ca3c308049018580a3a729ec13e8aa2912709dc59b486b90ce224c13b886aa39b17a4bbe51bd8c3e3474c7e829a835b014c04e81ad05353dee108809f04d13d662218bfe9e9b3dec7ac8f4c990f2cf46438b40a36f037c78a519ba3362a8c2218aa4a33709dc5a184431651111e223844b17e54626497859f0d9545ee2569538a237015c88d4efd80963bf2576c22115d944ee06f80e31cdd437ebf590dea2674eb41c283530915036602980d92ee20a6a88dc03703560aca876c13b02663eb2433c28504fa219a1cbc051072d437e5558277165d3e2603781c09eb33d647c4898b8206262a72cc3c90aed38b627e84f5149510ce21990db1ba1360e1d484af028a138a687c041273d10ce86d90df1cc243b4343861b0b5616847338513150a396421984391a1e053c23f847d00b203ac0bc94af1b1638b46c18087004236941cc81d91c16013409980e72bb943f638995fea1db04bc311861b0982436c73093490b56166434284f108fa4faa86fce4f21b71a1434386d4a1ab165c2d383fea1a3102cb3f94e912113fa675181691fd1433686881dd21c10bee17d8036a1931724b879392a18b437c89985f522753d860b78449088a314a261c64b098539ee0b381691cf53a7674e8f60801f08ec00748f387261024479508b826e5a6279cd1ab1dde0f648c746c78d9a18f4363869f0b2a424a363c6c7029a1b3431e86851e72424c2ca859f0bca1a8484581a516ea532c33950938d86060c3624f3986b2000c31e8685268d3ac6795840b22092c1624b840d08123ce2363c6cd0c7a0cd458286c6926707940f490c0800f0e64003403980723ac4499483b90763b02845c2a30a751eae27b84cd0f566282824c9f726ea27e2823c4f9145d410e341820b0bae5bc4bdf4fd586c200da7e8c5c5040a19f41df85e31fa21f5c3d8880d2602181c9fe4fd18c261814ab74fc1888a17542db953326020cec93b4fa98e924ff27ccc4450baa0efc20b92c92a0d3d7e2ed952c9eaf0f241ff49d1939627344e289c7139210c44e84f4588ca4e14c504f3d8ace558a794d83100c124464be89109e3716e43e4878507b6620c2fb4f018a4a547245cc14d01f222e2756c69b1fe1396e3408449077a17f43f3925930f21f6a4c0c0531301395eb9986d68acb0e7c2b24e55827604f47af4e538b4e167c21b4377881659fca7483768143026c050826a9ca30ed422f401586264ef440280149c8f140c721d8211c8138fea6f85f5133938ce97183429c6317bcc564e2f9e2a412411d905a9c57165c34f4c9f8d4e2b8464f4e2588822b4a64fcc9f15c5388e5188503147d38865ab850316c136a64f884491b512b8657084f909fa2b5a570caeb09ea2b8270fd69d091138360cc819d01ae144257cc44915f138165de84f5179137f607680869bf73bb481881651f3137762dc84492a5254926edc3c70bce10da6e9c05500ae0b1a0d1d57f0346067407580869b7f1ec43da87850e7e4b641ef972d0be224026ddc05703ea021a6d9c4f9132a205c9634da988ca1e026d0c5d70baa17445a64d9f82d63da264fc50315b1325622e9850990f2dac2218b4a960314440c088e495ff11242208a2695fb2944507844314412be62218acc844b0894576c52d06812b9632092e480ef01dca118bce80ef01dc5cd844517292b6e801902b0bea40da4dac30913692b3e2ce85952df52afe020803f00763ab2556c15730852a1664a8a848e83055c3a04a99ac82590c0b14a85990e327c67949b58412171c422456d8a5a0e742b64995a3d249640ab96d109ce16444ca487f862e5a323f0c5870c0e13921a0caed06822b92237c44928b10d064da8aad0fc22a64237831b06822c0400888170dc6294c93084f91bb62b6c9ba87df157e161c1958b03150a2bfcaac83011bb91f863f08aac88df2ab42378a990fc30d046e98b0088df367c3f08afd0c5211bc57f47e195ca2bb443f8aad1b3e181c4da83411602376c56d928912e2555414d896302aa1f843a09261103a0d04580887f226a2b6c556924b06422b3c5728a850eea2c6c57c4d9f86822c042378aff226a2b6c9e18ae488df0c5c2374d918642474cc0c446f86822c0443f972123ce49fc54281550bc211bc56d984315c92eae44896d895f7427ca07492d8b2213921a0caed155a36846cf8a99125a2a141a086cd15f60a5c57e827d065e37ec3a88af90af2159cbb78d4086832b9457f89b506260d042868dfb15b6364457e492d95ca367c54c820f065a36846d494373212479c49686cd0d362bec2bc8afd02ee36ec85a492d95fe367c54c8da909e60cb44da8db315b6142456783bf175624b43148afc9b672bfc2328da909e6367c54c820f065a26d4926831302aa139c930880f281a1a4a6d4cd9f2e3a2a626cfcdfd1b3e0c746df4d9f9b3e)))) (q (q (ReplayFast.packedGroup 6 0x60c1654f91805618f47c887f5052d3e460158c371f223f562788ee59dca1a827c8c02b243e115c74d4d339d823bcc2fa8ee8986f30dc7c8931d04da34ca7cac07100da138a7c8cf91186e00ac49288273162533a7c8cc3729713aa67548f769e4f1a7c772c5952fe53aa67cf85f51f293a6e8d5911d0bea46ea717d8e3224134ce01594d0986f0cd431e802b0d8a167c2d285950d0e2a7ca65869e953f493418c488d9f223b940b29026904f4814831478d8ba2090a015c9a100551d9e82b8e9b02d63d7232fc561136d122e1e385cd08010ad609a800e84cf5224793409f8b3a0ad2015c267013e00ac13696452c4a4d247ea42678056027c13680bb0ece1af4966826d016a02ec1e596452c4a4d240cc814509c60ebc38883fb0b9a1b6204fc09f005609b49e4826707fa4354413426786b2000c32f41ad860a0c4c1878a9e82972dfc1848aa2813f027c0a5802b08fe11d436c86a50b2e54aa0a5c09f08ea63ec04f814b054a00ac2718071023611d434386b50c4e4b94ad0409f835a027c01586d904ce4b4c352426788e263ea0d6c09f005652e4136892509921b648cd869b04ce05441518c8709c65ccc19a923727565fec15d81ad2166122c0c2888d1c5e1e32245d0fd1d51099e19a802b013e4c7432486cb2a32493c158409f813e1ae435a86bd005652e498e89250d0e1b6413384712db6626429481c10565099e8cd92c30d4a5a442ce8c370566099c84f986b035b4ae4834409f9c36016c35c86b50d7a00aca5c89250d0e1b648cd8699062e478c04f92e71a66054415191f7246e4eac87e90a8813f533c6438c37028a016c35c86bd0d0e0664899848b0a7606b404f91bca2671ad497d4d338d0e4b9c899805b1a6652547404559a9324ae2015c68709be198c0158559090211fc96594c326530194974c5970b4e0fea965c55908fe120401586630d0e3e240325131867a415a7c4c5970b4e100a2acc66f0cc61b3401585591f1244c4157516d88fa52ca898c4df0d0e31dcc5585950b46167c313949508e2100ca6183faa0fb4b2c83e4f898ab23e24b12949d1fab0cd40cf4f898cc600ac2ac83353156167c34394cb0b3e168c2ca92e88ab31af498f85589ea30f247ea8b9c85f7561c6c282fa8ab31af4343866b0cde198c3668f508057156405d962501725c9c03e802f005a00acb278f8908ea63ec240866b0c321af435c92a503ae5b627c4c3351f121564a2896252dea067a7c4c66b0ab25bd436686630cde1a1c35e8f519f12509263bc2f30631156699484750ab20cd47a845598d7a4c7c994847f0cc61b3435e933b0ab21a1c6e280648ab31af422b86cd0cc619bc3358687099255f463b93470ab245b48aa833922614d1e813915502d23b9263bcc7700c94cf64c590e8a6771a1c18c80650b524c7c926455993f615644fb84f513f14cd613e827713514cc633782aea653509436683190652198c994866b0d0e62ac2ca859f292a14d45d553298d7a4c7c36684f126513e2618c8f89265f16a492653298cd619bc33186cd0d7a1a1c02d94251f130c644b1924d2aa25254158859d12b214d47c4532782ce3faa61ec04d18794c8e2f686bb0bd65fea7d5c051009a3eaa76fc04100763b7a98fc1892a09493e0d5876e9af3493c85244d789ae35e27a8d8f931553a862db89909d3b3d8c0b58ea09cf73a7473d97dd1ea14c7604294cc8a3b2f8468285b70a3a1a4a98cd33d1a894c5675281691fd54bf6ad48e529e1f08e411e8f0e8ab327e44fd8a050ab227ca7b9cf7302ce3ffa97dc68729294bb608d894ea5d709f418e830521c54ba6a4a84028f1b52ac5a58b5716d21e345b052e79ed6417c2fa8ea8a5cb06240c9894ea5bf148c03250699ed62744834910ca5ab041c0b152cdaab21b62965d0570bea41d2961d2c31ecd4b2650198cf14e14b0eb958ea4a5830cbc0d04c738ad6159c63951e38d0e58d27b5cafd15fe11145044ea99ed63aa40b28feea1fb478c87e92b9ab92567287ecf631fce05947505087a8725aec271465f88e654aa32ec65d0c06197a598d0fd0e112a1e830833d210d16fe2df8b3091272a1c1428892950f2a1c55852a584ca09ac02b85af041a08445ce529f929210da947c32905952e262b08b88a50b29f4594827715494a0619a9256a2e33d841734b9d973a00da86bd7c70bf9321e3359660911b09948f18c87111a381e70390dea0d345c411c90d69a6742a4834908120b60cf46194237843208dc0564d218b6e16ecc384be197c234cc6904f1f80a2013c0258f1ea4730edc95c4e81a7260edc91c403d807a010401d8e80a4c720b45514efd8c4e16a49314c3d80a23bf261bc3b70b065ab40409266986730f46198c36a2674eac899527da94a5c2a8cdc57b23353b7e76f8ebaa4ef14942bc94f4a3e747cc07380e31d4139f601e803f007639f28cdc26d259a138a703cb3d04fa466a6facb4315453756adf95490681352e0018d4b1bea381c1128dd4964f2cac593882d166d49c6222844917dd499e1d49358a4c709ac93152578c920b2a61ec56b1879493e82f85f5216948e62c0857903f65f02913d05b20d20cfc83a52158bd647be21c91b7886a0f341c44ee19dc247ba81ec1e303d240f2770c0e7236d3b7e77085f51dbd0d7e01f852d073a0d7a452c8a52612520a908c20f065a09ba47bc449088a) (q (ReplayFast.packedGroup 6 0x2a7c12c829688870414221957d08ce31dc96a920488870414abe92b285bf0b7c221844518a940862db92491919096e2db92b0834304141d98d7d29920f1c0d085cd04b6595c28ed33b26c9096e3428297049f093c12d85b0834304141d98d7d0a3a04bc28581a1160b035c14b41a1ad56068228ec105076635f428e86d50d6e142414b940b06311476b558105076635f407d902324da532421f83010992136c44793710a3a42f2325c5b72d423232082c1050c96136c388464b8c962c1471496ab1b9d3c862918525257260ea582c1050c9611f42cb852509b62c1216fc449088508e616f8239047a3c827c6c7170fd90dde1c98376912b3e3476e8165204120ee41d8f768c97041444a84db08fe192ca5192390561192e08284670c96554493b989909e149de08284ef063116662cc85ab07fd493e07796209a6f2524ba64895a49e5aac92781051a6e11f4247812f076611fca6288951f65493e097924ea4ab059456d524f9a6e3f5c082848f08fe3aa48c7c7ed0e2a1c2c6ba4d3789b61c4408248af8fda22bc38c4895912a01347558f6d217a418c84a81330fda07ac0718d36a31310ac04e82c6800f0394003497982fe25e24bbc20d12ed2476340891ca04707c492a4f8f8d025ea2655c5bb19550f562dc83d49cbf16dcc434dd3864a6422130c3212519027604e82609aeb04cca714d69a5fa4b9a698c649251d30de2d58d6883df07bc92748c59ba6231245bc5d72e85007e1d9801e801700fc00540cd866203323e8c5db0fa112c627a8d30836f07940db44af8ba222da221cca9088631c2096cd7522e5041608282a502590e1e07592f2825b016c233864f226a626418c410b83425c440858036820b0414a4e812d216d0e0e9b2944a825b0414b1284db0dae5274bd84105a3120e0c0828481025a3ce47308e5f00ca12a425684b1231d04b626d86d909b613642338685095e4d2436b806b01d6191c286920300ca1294293894f070e04b2257c68509b64bec96f927700c904161c19189076630dca6b962108ae01ac077850b033612c408284af129e01942d085ab087930de1c18481186e3e3c26d86d925560f4c24796ab20464ca421184070a16035c85d92cd21fe587c882502389b646241c18f8f09021b64b558f8908ce408c2589204a04737440cd84a900c93e3e34284db09024d947c480650c8e1b5a1c1d359204646249ad84d929ae136c26e81a51d363e3c44e850b0706033a9add3592046136c23394f126b64d2403e94171d354d6eb559358a55714349555359a16e408e23384db00b624bc36b4f8fa35603a47b54ee39f1e408c0b28ee2a69f3ce48c75327a6ca5bd28bdc43525ce45ea8c4d327231242da9a3c7a520c54c560c79504a31346240c58185262a4cee26d86d6a65303bc9e453158c8e0b2a8c4d31502ee05d423384db0dae191c8c444a5886a4b9c252532782ea48ba98ac4db2f621b5a97dc6470c821b5a973c5a70b3e10e2972c50b08694b5625484b1034140fe74f8221207d4b3686f8b7b09f22a02938d271259a28b427c8a1ea59b13dc27f8a4aa597281c4fa927389fe27ea938ca571442141451f400fa0c63c7406f800e9acb023c6b2520d9e3a52247555205aaa20c628fbd1af2952447a8c6caf704ee2dc2837c5ef305e5aba485cfd51215327e64f8ae115ed40f68d38eed07b2463281dd03d2076079482a426184c2483267bc33100bd32ee05a807d03812a1e543906e98eb32eca358cf71a1531ce6398c74a3eb48f492287fa97bb149c29285a70b3e2f728decc7118c6140c62c517fa2de45fc87b50b9a17241842fa90a6a377281c4fc850313ed411e13e828514fd38b68238a571c5a28f2823ce231c5a411a8ccd49d1bf5458e7b3932720f1455e87591630bea455a24fc6390d5249cc24f4f59a4e23d628c8cfc325853a2ea3196511d1524a649495509e1b53ec2fe4ef58b6a16ec1a0465f8cbe0d0273ccef51cf205947864c75abbe31d28c7d1ab1fb646e48cc918f081247d289fc09525a93f7e89f8fde8363100c2d781b107912c161db97050af1223e1db92c4892f2c144478496a27703840738f2a9e4b038c79246c9a83a1b22899d19107b23bca85fc1e503be42fa7cdc5b72d426432788d13b1e2103a68198f9b02ca3bba015c0e90056527a074c0e9005644cc2cf861d031e1b12899c649226546c6184830d2e622aca89fc933227d467623894eaa337039407380e11ce1003e8318f1d1f66003c829516d88e25542899c687299600ac85b817701d143f6b9889a7062227ba849c3c72d5d421e31289509d2b05ac74a502782ca059c76a40e98c9203a27efd13f224246c48ce91911fbe04d4073801281d30cd407494b901d200ac96d94cf0fea566c84388269faf3f7c7dc85f51fad35d62fa9182986f1654c3440e989be143c074845f0c7a30dc3438d75090211fc9944d7581d2424c015833509c2137cc2380871bfe19c40fd82b081d3424c03e863d005630dc6ff867101d206543628d7523da493ca8c40e9805630dc813807d09c218f44c0819701d262e43625093805618f461b909326923f562d1859501f203c47ea50a981be0ad27ead16d27d53d667ac8bf29f230ae433a4c379f2209b49a48c3700563f5485b5069a62a41e27c8c02b186e3f547c85027866a06627c8c63d1f2219c401590b702fa) (ReplayFast.packedGroup 6 0x25bc3748b8aa7df190c33a4d0585ce3414b3d52558b6e514a89cccf302ae2f52096c12d21f53aa675492551a6540ce8be8fdb227244744c59032a7cf190c03253e594ae27ec528946913994f8e0be93492aea09b243fc87f13f54f7e287802b09e6132496d8ccb19da328c9edcd0d0c760dcc7a253d981ba5a629e7d0ed1ec94f360ef81e9219d4eee06e8f1ca7733d649dc41fd83fa5bf29dccc0508822fd29d7d3a92aa94eae26884cb18294356001835921a9121e14d8486a7532564926539f986630d4c79816e9b3718946cd539ba9fe0aca709c0831c2523beb85960503ff07fc33c48df91de133446f5397a0ee420c19c906a9f13000c1ac8f889bf337e485853958c3a19e249cc1e91271038e07180df01ba3a32071cf0301c639b2898d1651de2088c88f50738c86189a82ac5b7280537e685d85132155359682a907322624192390cd650e42518a4f4ca3114a2283c4f48a3e98d7331c6748df918d54e3e14d93e7006d4e366208d189c4338845b84df988ca37e29c4d389062a0c3454b538995ea0c245e9538596ae2dbc45d8b6095f32af457c8af0a12315bcbc9504b8c6a33421f1c0fb07c53bb609b8eec9f4f03d41f14f17937613344d74eed827a3e9a15aceed20ba3c5c8358fad056a412a3c0c1ff1282424c14c43e3ad7a4f2c1f1443b9fd642b47d78781213642440818909087603529bec465077e55a29b5c9eb14da0c2c4dc4fed9ed63fb29b3c5b70b7626f2974c6610c4d21ee43d98c2996f01fcc4b42df85be32da8eac1d5058d3bb682e80df1e2d134e26984cf19c9309e780838886af0eb41d3835683a3074413444858f864ba424295591b52309c68c8af7050a295c7c9830f2e95309e9748485184e606c77689572aa93bb624292e92ab2309c6d48e051dda5a3c142905f06560a5a776d5592dea38146368c4114a202ac3c38eec9c0b2bc45718ad913d22af26d4cc0f183630c45f989e91855309eb4886a52ab216cc61391d510fe36a45ea8d1915ee3e4cc4d937c9b5321fc6d48e05061e4d9c9b58bcf26fb0a14ba5536b861e055c6b18ceca6cf029c83451d582aa21fcb7a8e0517aa3e4cc4d8ed29c0b21fc6d48e05177e2ecc5cd89e9179d381618f93df25b2207c70283d5237a630a702cccb30be33b26d4ca9715c62b6418f97d50f65335e2e9984109d9309e6078c1b170e30c46138aab17e630ac1de851f0412475249fc285127d2f2684f930490ff279452b8a51141e0f544d94485890a21fc9744bbd89fa335a43fc6a50b3a0bda3c3c87f031e5a3a3c0cfaf213612548564485a5d21e04aac84850f0e2f247028bbd174a2a846d48be68f0f1e1c9b583bd26fa174cb7b8a9326ce27829beca9d26ce27aa9b5ca8f13ba4d9e18790788f0f2f0c5d88b99152a174c5ef8449248a35ba242d2e90d4a1a8c36b85b32ab21e04242989b20f1121618f936726fa13e452992610f0e121455c8c5b060608242e9828507a112161de930b26d6118c242835907b6112451b537d997e315c1ea8ad6a6cf0c7c31c84fd0d5a206c40b881f0f9249643b8936726ea390450a89ab26db5e643995367863e4d9c9b58a4507aa26c29b5c30520f14d9e6328abb1206283297dc3032e6d1e063c08b8517062e4caac8b7f13d22e323c0d55925f630646128bf9156a311427a8780a5f75564b4892fb20f14d8e2e99842a5f74d8c9b392fb155227a455752fb84120c244fc89fd14020ef497d5367954e0c244fb536395460c244f9478188ca11243c08a0696eb2dd4a69535d85b6503c3219838a6b7190cc4c51b185be3462652c5c5194943f68d881ad835a43f28d8d35b23622a3418a8b90a6b7276c4d4830b14094d6685690b30a2642929a7c083290d419e0c7931e8adb079c2b65059899a2e3a82ad05906760ce482a5059a0ce0cfc82c533bb01e30bc555831513f54bf6c098c2aa5f7147c2da91d4a5d31b5485b52d5860e0c1452a52b3981e306c61888bb185d4ac625d8bd4a557166420296349ed33da423f90b2a51f2e340ab8c1ea51b40d477881651f3940a67c5901f02ca3b627f6caff14293e4e63880ab15ed3da67b48ea702ca3fb265bcc83088232da773cee71f2605948144f6f9dee08ec7b7401b803641b293bc331058d49a636c9268a4b72f3c615831f1a3144f68c0833d2279492682f80e31d490e46001839d072238da902d839056140fe02980590869408e0e980369bfb0cc4a824de3863e4602639c32f2fe92c1619995048fc340fc82c43558d261f84348404586aa0c7c27c80113042205c27286e30089257618e988091c70cc4380488fa4b61a4440292991003473c400484586361c0609795048a3b265418f84a489bb137418f8323166913765c68321163d129640b8010834306cc9964105820a0684292852300060d64252957d09b6223c25684d929821a6c97497271b9a238c63944d98db2373a256c6d71b9d129608284a5020a0ecca6481a10a3a5aac6f141a183421a1445a44a984162112252d7b3052d110e2f4963486ff5a14380890483ef0dfc01b41a1820a07dc58281052afa07dc28581a125ca12b42218dd11169110e36a8687094907de0fb84a908ce481212cc5ab2c6907de08284db0db2137423384d90342110c02980ed1bfa25740fb82591f86061418c82b12aa211fc24084ad269d0966082844304a2))) (q (ReplayFast.packedGroup 6 0x11c4342869d052e4a8c06b85ef079a555421a963d2c693a9e23f866f0d360aba48bc321122d36a6010838303462a146d48f6901e642cc27780ba9b532a147e190b3150a11fc43090ba8043068c1c186d52836138426f88e726224e345428ea7261e008418982710c9610fc6d440218ba617444b78d130c7e0082753c0fb216e13c46d4c3c725460a5a64aca852175321e6078c310a0e2ffa430d0b30d3619a6334907a8f5b602c8f58dea8707321c1c189fb1c5a294488f828513650e0e6438383034642ea2d6cc0f1862306c5f9863908ca16b49854383992a321c9b2868509be2a1438793e710c232549c69311190e4d9434281a307063dc426f8471150a1c3c7334383950a0e0c06b87ad2671321e4308c9509c2068c2648c871b52295c5188e2d14a228fc2e98639255220643ce92b7023e066c753955906023e4406b93e49f23294499490b89d4f294492790b89b5319bc64a886103463e4485984ef03463a9c6d44f91992a068c7c884ef1216417a7c8c861192a2a149c693110cc619bc34284df03463a9c7b880650e1f169c2cf8bdd0e1e53b27b8d05f12e609f4a258e211dfb0cc40cf4ea78d0a11c423f869b1cf65a04a258e67833e0b0c0cd4c958346239c36a8c9490c321847338e9b94ae28c431c89fb02aa132452885d31c5a28fc35484651032205c3ce9259093613b41b683b9077e0ef45108a0f311e55644e6830128d1399e43081a30daa38b485d486190c2068c6cfd0bb192b242c83148618daa198c4308c95266211fc23a86a50b2e554264ac3170da9242e9888c9f050a4e32430c6630daa1a140d188612ab25bd448586a52586165c032490b8cde57c2430c6d50d0a198c2708c870cde137c0d186990d365b14485810700ca0aa496f81630a4a167c0018dcd10c22a14a11852d1bc1242e02d932d292a14d484f47ad84fa3882334cd9f1d4d16b69c192b688e729446658d19271a50f222eca851996346468b8ced309218e495741a3a972117419a81a30cde11749ef940088bb068c338866f2afa5aac22e831b030616b419384728b5b11749a480eb030655f4b5581a30ce219bc3348bdd12163cec74d869f0d0a11c47c84473950a47dc6158a51199634645e78ca319da18e464a8e4088bb4d24075806b00fa5274abe96ab034619c4334866f08ba13cc0bb85111ad216b412c84731cce1a143d6830100ca3aa49f247ada6ca1a8c23f8ea910fd11ce18c933b08e516b613285ef00f209ac2d6820d05363bf222ed34901d601acabe96ab034619c4334866f08ba09640aa897b1ee21eb44858f3b1d3645b434f4e9ba86213c474d938c8f5b2a148fb8c2b199634646518ced16d618e423283bf0f5a5b1a7b8c45d03464d24035825902aa19c4337957d2d5603ac91a9231150a3f548fb918088bb068c338866f2afa5aac22e8f7123ee399e6158a51199634645e78ced16d60c149104473a29645648b390ef0bea496a22ed833150a47dc6158a511996346492d8bcf19da612431c86b108ba39020d1d57d2972068c19a934900fa52740d1817b02ea060c0a783310c86568c2398c871f3a242c7338e2d271a4c44710827d1fba1a14032883a9fbb13c488e4f9d829e321c321949d150a399e7338fdd00ca4a34a278f9c88e74d2403e81a302f6568c32183312d5605d40c1817f0cea436c36a806522623cec3219899265a11cc16681ab2d6d44c632190db00ca52745429131060247748ab51318c860194a1250c5809622920d1d6ab03453996313949508e2100a24fc59f0e1e10f20e6c1cd2c6d096699793ae83474d24075807f27c639940d187512429068e9f193491cca2f74136806b093e068c9f1934901d6399479d80cf23be2f74136807f293a55f486280332c7a2f6c2f382590871431679d8f7122620c0418c93e50d3e11fc9464f71a5624e34710931104fa644a0d1d34927c639945ee826d00d6068c24fd199275d068e7329349240209b4331957d21b6053c64393e3019e0db48ef8bdd01d601f403f949d099250a40d1811f1ee2127c862830100ca1a6c8abcdfb27c9127e6658d1916d6178424f50c5a2fe43148ab8339233b2e1c6188323165d3dc69588e2d271a3884988831d04fa01947b84e65a69209b49f18e65005662ac3638c2b14a2332c6518d171faa0c4c82a899119d939969a4826d233239928c0cc2b14a233b4636938715e140f614d95549ccb40f49a4826d00d64f8c8c08a851cca4eba8c0d34904da03aca4e957d23020c6434293ef0cce302c8ce8065273a2eaa8c0ca85226344c488f8f43230240d48b28ef1047a05a4056519982e255d281ed199207950766078c313086306a8ccc171283940f69a4826d0cc61b5486d80eb00d601f403f949d27c6053c0d18a85289a0c0434d8699207a4f940959199129e019281ed34904da198cabe90db01d601ac03e949d04ca592cb3a8065039e4664b7f9495207a283aa26d34927c601f40a7807f034609b433190db01d601aca4e812b129e0194157543d979e33b49108b6aa86313c48dc5429886a0ea45ee80332d122f6c2a984390b3609622d5c5a10b5610e2a11cd0b149a331c6748bcb30922ab27c0d0111f020594767541da69209b433182caa8172dc4618831d17a9500eb598d12a7ff102c651501f9db205a480f49679d863de40b29004928f251c4b3893712be) (q (ReplayFast.packedGroup 6 0x14045ff4d9f9996345c5e78ced08ca367c273926132162bc26cfc5011a0b268465144278332109c0ce4c6b87de13c25e5c47f216d27a631493912881242e318904a90ff3e74a054535921614d452b89e9062e008448585350dae4d9443f49e9aab227a229ac535004209b498e81a317960a7c6cf90630a2248d473345358042242c29a83013036242c0108535060231acaac826d034611fc05d8e7a98d70084485853506025564136931d0346522c63586852d224b0ca0b8475216a3c046824c6b804209b4485853506025564a4581a308fe2f2c12c45358042242c0d18535179642dc23f933326ca09b405d4bcb80421b5a29ac0211216068c36b8f8909e614440c7818d216e09b436b9365291624940aa868508fa42ac83f90890d3a496c5e58f750a692f2e36b931d05ce1324a0b8bcb18e2342c2b591329797174ca2d8bf318d660845e54f898dae09b498e829f1b3d3dd66b494cf0bce1934b1a490b80420b9c4858a5714a229542e985b7267638b48cb490ba676068c01086cf216e068c01082e704da1b3c7ba890b0a2213cc98e84f108fe3e241e3933707f2244414e8e6720c5242e0d180210d9e42ec0d1802104da1b3c98e890b053e418a7bad3891ee9239e89c88e69f13239c7c48ccf0706345a7c4c6310c5251048ed8805252e473cc228cec91cf334468f8cf328821194a9742599eda05ac7554021899200842798259005618f428788e70d9a3da63fa8a511996328c6768b6b077e11946d4832f25b64f6a6d4cc2b179e38340ab8d0784160c7491248e780420964287802b14a2332c6518ced1a2e30ac18998a124c2203c9a08d070f621f4c4738f68925b0dcc68648e7a6e24f1c2af88151a1916b614286390ba61aa440f8771125909662d68a311086239c01084f31b520c9c12c4da994a2295c2e986390d5226cc4fd8285103e1dc44f2892d863e5f541a2473b89de28fc10d8a0e8b5b16b439d8c3111ce008427981a315ee24b4288878719a233cc2328c3115ee3464142830f0d0a1de45ea8209227236a49b285cd0cc601947c4897320be17bc4b0492d99a213bc6798c7108ca4c2c3d887b50e7e1c9cbd18b71286e23fe5ea913923891cee39d84e10b5a347c3bc8cd111ce008427981a31a322bdc18a851119e63f5447f897308ea554433190b691ff41542328af70b6e25bc05388ff078e15dc6859341101a201439f9299125a08b282ac271246a463247fc0a715ee19f4638972727020ef491a860511fe2dc27eacd1f19e611947ea473b8b5a239c0d1847f0e7639ec18c84710ef2555239dc0a70b5a347c57b85c5062a334401084f31a3213c41fc83e70a2233cc2328fd512222dc48c68205045a1cec39f9299101a0d527eaccf317aa44e49db990a9f3b4674bfc97fc9f2318e431b8cc89ccf437c97e494792e61a6c73d45ad91ce251c2d68301004213ccaac82f90c1738342e9860a9c1b2f3c1828c2a8c172fcc1828bb3177e61047ee45ad928e00842d6860b09de1e1a305c5ad0042239c2798327286e068c2648e051ee22fcc7068e6718b22d5c30591d69ccf18e423292a91036206440b87470f3a496495b930b023e2d040cc8321017a2f8a706ccb90c72399a5f9cc1b181e086c5f945ad928e008447384f3034616b42778e0d06623e22732c90315b239045714e0d834613247c48e0d023e3e747c88ccb1cca2f3a7c8c5d31faa2ecc7c88a969fab0c7cc618819103e1e743b8890315b22b8c31c92b69f3b30ac60d8c0f0ba64aa431c94048b5b1ecc2e9802109e638142d6831b3186205c40f92590ee23f7448190548b5b132401084f30f6638142d6811f11ce068c7068fd48b5b3e742d64fd591ce068c70287b3004213cc264829721be3f547ce811f0332512c99c847f1f11415660d815728393f765d98b9b262e2efa7eacc1b181e2e1c9108b2e8f67332c6768bcf24b61eca7cec5d31f2231641ea8bb29f2318e43548819102e1e748f492b7093a2efc30b95229f1311cc14b90df20bd251e99d86d50042239c27981a3128e41fc7ba83270d122a7c2d4895920e53dd60d186d5063241fa7b8c5d328653da682a86929d4f0c346174e9b863e565c3574e6798c62b8c5b096c7303e5e8a732ce4319d936a667984e72fae31c26a4c43f150f13bc24548e7a0ce00822bbc3690aed1c3e930880f19190f362e98cb9199e16dc94e43838c72174cc2186a924aa33c2176d37117950086010802b14a20f340158ccb19da0bb47ba8bce85db358468b8c2b062618f4bda8b6b063a082c0ab82ed07061a5424fc50119450f36010802b14a2332c0d18d611a2e18f4bda829702aa30ac31e97b516d60c4c67683831946140434a87cb179e0cbca00866f150d0e0e615863d2f6a2dac8fc8d49179d00860d18383004228c47168a3f079a132452b863914a2174c95488190f3a4adc08f91fb052d0f360108e2d03463a6c473402180421a141c181a31b520f34733870f0b9a0f1c14b80d72546067c24f824e8e1f137c38782972e4e399423a89729ccf0f346d484df00420e0c0d184ef08e21c3c14b8e658d0a035c73343cd870600847e18da90d0a0f3475393650b9a0f1c7c486631cc93a9e6d484df0706532481f82972546035c3ba91b6879b36a426f8021070613bca648ea7079a1a8414b859b25450f366d484df0706008427794c90e1e) (ReplayFast.packedGroup 6 0x17e4054843f074211342af92a30f220d8c5b893091a16500cb28856b0bce092417381c30a6d23fe57b8b71186209d468f8d190daa0a5cb3b80391076157c152867a80e707840ee8d1900e630c457b8f93061e0a1418b9721314623fa039c1e11a3213c457b8f9318621b54142807291ff0a5c75b4869877e488cc5047d1999e33c468d8ca686c30d8404f41e183ba07843e88ccb188218e418b97211ee21aa440b925919da1194985955918d91f460ee81e1062e55643e846ff81c21bfa3e8c1dd03c20c5cb908e67052e3dc4c518bf31c0a0c3c75b80ab237a51a45a0445dae3e0b3a1e6c3c712210e0e193832b92e24ebc32187f283c3077434480210706332c667893715b20c5465c8c8d111e2034644873f0f9207845ab832b286e48d406b84c702aa07c41e6970b176a0a7c279982d00fe1dd421a82c526bd07866678ad9062a332c2db8277040a32ac116855f03c23a049b882e7198e5bac60743838c720e0c68b8c4115e2171418a8ced08ca4ef4c82438383ba00843e894372e42055418086d528220b9c959845d261e0e0a22ec6390c5224d4659977f08b91f460ee832700424cec3e898150daa0a5ca0890fb05ce0c849c247d1985e174c31c8c1b26224aba3d9c3051c850f8e2dc886887ab0dcc3e841dd87aa00840ee8bd525622e1c5d98639179e174c354881b102e1f2492c8fdd26ca1b5c9b68a9687ab0f8c0ee86d726ca0f546688c31227233cc63884652e521ed439388ff15ed0f560ee83e30dae4d94173890b1c0a0c2410487b30ba62fcc1ea954d18c5163e341858e90ff32e46759859192d182e5b08b571696055c68d45438c9a470ca4c91cd0eea0eac970838488e71194c2a43e383ba0f8c18083052ab230c4988860a87c70774342802108e625bc3bc8d1918625e4c839855f08d611a489c887f16e20cc4b6c9505039e075401b8d132cc6034410885431e2a17bc4a4818904d602941f18e3090ff1f2c3b087c919562bda2a1ccd119e611946548a85077e205498d84ec88e711cc19880212f265b642af81c303aa3e442a18c0f19920c7c666454390fe496c18f85d31852150c91688191636306a43fc87f199a391c675487f985630a4616923c88e700847b8887f2f26157c4a28ccb181e2d5c10584730d5648f43f28f912fa215bc2da8cc6928b21fc7b886392476205c92c8473165e39045b04473903e1dc440b91e924b221fc6f581571836399423948e78c3a366a41fc1c315e511769e18cea86e30c6457d41dd804207741b88d1f17aa0c3422e8d13066234642e88d1f16e253cc61882e704fa195e2b3919488bb0cc468f8d1917aa0c6c5b8820b08ba342c6d482e70c5223c4679445db17a30c21b8c1dd06360dc45e78bb317a6174c31c923b102e1b8c9c48c8c86e3077418d83711a2e333c31c923d102e49646178e4119e10dc61b88ccb13060c341b8845d12be1dd42394371861a077418d85b7051a0cc45ab95030c72640440241dd928a0b9c485883f19a225a44b68bd51a3e346431485b7061a1a3c406880b0fa61f243db88e71a26159c2e898592ee64004bb485410bee195c65481c303ba09c409e837101ce605ca39967716e1239e41f8d1f17aa0c344a282e711ce267441f8a8512de1dd24cec83f1a3e2514173862917aa0c3468c85b70d1e20148ec8b7122721f2c618483f990e20fc6658bcf13071b7c2ec8aad19d920fe643894505ce20fc5e982430ace32cc5c349358b6e18a42e9990d2226203440587d30f6e3a8241fcc87128a0b9c485883f199e34449c48567133a329c4c1984510361f4c3e497730fd6070c1b68e2116de17bc06b96d7302e16bc1388437126310fc2ff483f990e2514173890b0c5216dc186868f101a202c3e987c90f6e3da449889351992159cbb4977320021facc39865703be04f41ca883e9ed30c3431485b70d1e202c3db880d0fa6174c88993b318523a862b387eb0922195a643cc8712be345c5e7830d08e61dd422e4c87928a0b9c6438bd3271216dc2e992b1232d321e4a282e7190e4e24667890b261a611440c879d0f6e38845b791c32dde5d841b68607023e1282710d1cb19e1321e4a282e7061a16dc2e991970c9a0a3448586292766321c2f3977d0eea3882643c5b70ba6321c8cb4e818c862ce26d4c63f0ade2ce24a2c6d50042504229ac63f2a69068e68f8ea11951008629a802b004229420ced51f1499008629a819d00423e540d1892d8c9225c449441a38a6a00ac6658021033a33b423282e70c6a09b42648155034613cc0c4850f19460efc27687af0f3a126c1b683731a1a1794322855d0aaa251469841a3833a00847ca897b0a6a00ac7ea8ced199609b40d196450d0e2684324949f194601942808860833b14d4015819d0a1e328c665802105ce18d427984c919da11945e78157077e13b43d7879d09360dcc686864506da17942ae826d0aaa251495b811f1b523da45b586bd23a9067629a80211faa24b40d1802b19da2f3c0ab833500560b9c0ce8751028a533c68684e3075e3a04ae28fee925b008417385350056332c31a8155006633b44d08ccb08ca1324651964f077e14042768da90f5e2dac3ce849b238624b27eac535005600841738d059996345c6768af10c525dec4029299314234126cfcbcf19da055c6cf4f9d99e214046534f89977e14045d44f759836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ed451f84f30d1f11942f9c63b2db26324a82454394aa16dc4e6820b2a0a047c48e8a3e833b01cc19a80730c8a17940af8a2114a217544f28a3100424b6c3a884f3147e0efc0ce86cd05ce17cc2a189fb14a21a0c4e6820b04fa0c744d982972faa4fcc6fb90f30eda5e9cc6345f389de62843958a0e833b057c51f8a5113ca28845188a550b6e27ec4c788ca82bf01cc0ce815f065e17ccabb424991920922305c799200117ce039819d02be17cc197968e8be70cbc34d82edab0e0926197864912e24a24aa887f3053507763228525034655420afc07313420bb40ce80730042057c6658bb31972332464486830a4217441df85f305ce159c607991115b1057e039819d05da192419a802103ba057cb9994130d9a0b9c124860b179e090c5d485d10ace616491687e92a7a2a5a305c46505ce18d427981570c16328c68683bf06e613b43d887af0fa61e7415f460b82ae119417384f30c160efc2ea84ed0f621ed43e992d930b22404577460b82ae13cc65085d10ace139c3d887c92a7a2b32124cced19d621fc2e88567245a1fa4a9e8ae282bf192439d815f179e090c5d482490c160b9c22698588c170efc23286cd0ce613942af975e82bf1cec324830502ae17cc173815f08ca2dac651831d04161404b9c415f82be1a3c5b48b4b0a02616498d860a8e772efc6768ceb192e2d8418e85f305ce61643ea87710e6f240c57145f38d9a50420eec5f32826306c6158b8717fe30a40ee86cd08ca055c1df82e709da4c6cc2c45f3983630ac5c38bff18520774597846502be055c1df8373041613b43d8878f0fa63e3c20b85f310290bb603982ed19962ecc65c89a1191217540398c0f0c8a149419a868f0e762d5a347c305063a082cbb1827d2e810bb603989a100e60cd40ce80730ea213cc32285e50a4a0084347873705da1ceeb7091c306a654aa39bc3011c1a0c145d495591fba2e6c395c3e30f610bb62f286450ea213cc347872b05da2c645b58b4b0c16055c2ea83bf0f621ed496c890115050bb623285e50c8a1d4427992db0d9a0b9c3478737179e2ea42eb827d31421ec43e483e3173613bcaac82ed2a263bd42fc473782ae0c741059763244a1d842c383bf194609f445b42ed8abe15ac176472b977e33b45b0831d04fa542c9f98ae28d1f30ac5c38c1b17fe11940ab85d5077e13b43d887b525b224045554537b00a0902226d31b3141068e944832f1a3a19140d142eb85d65d52120c15703c2161c274419d80e609041738d0504820674226853700e6344457a8ccf0d0e268432489710c4e329c36c8c2f24d211a41b98285071a441229bc44d04820b9c039819d0c520cbc4d086492a0e18a4406880b0fa61edcb9f8736889b0904039819d065e60a20d1c92d03460a6a120c19d00e618f48fc8241199633b465198a10f621ebc3e9879d19da18f48fc8ca30a0211944af832f12e24a241c195510536068cbcb8d0c857f5e545794241833a01cc31e91f9065e1a1c4b8928907061fcc3138155053623240d1815f057e34446678cf116de1134653873b06e61a041df87b10f1e1f4ca048417102a2bcc12085f32eb50afe039863d033a0cbc3f992890d0e25c4313829b11920e0c4ac96d5060247e42db96d92a0a0b6c14b81ab02e214dc99684790035068e3a881d303120b3a0cec073033a2f4c0d182e719e2055c68b8ccf066a2684653873b0f621f4cc2c98291a21068e039938917a633c40ab8ccf066a2684b6c8ca70e76068c0e181d50f62595468841e18d1e201494c815709d2139c2c886170eb906760ce82e70c5201cc15f830d17662f3c5df85b71102078215fc2bf05ce18a419a89a11b3e16dc347880d100a1e3c3e992992c3a1b6496d872a8e6f16dc314887f19922204650419d80e64e240ce82bf97662f3c5df85b7132207864d08ba8833b4e24039863d00421a1c19a89a12f265b64a8287f30abe070c08f81e10bda5ccc46481d509e6064c15f907308c60a6c108826b04e206746658ced194634340ab873706e6176cb7c419d8b6e1a4c40687c9033a17e215fd58d057d07860f08b6b19da356461541e18b6e14dc0f0827d063a5f442eb924124551cee22687d0834711340d1472b89e61cacb498cb902ae3cfa395c5b70e5622046758373102a62fc432855f19d24dc4631472b992e16b60ab95ac8a6f303c60d899117fd11367ce8cce84933e245d941e196ae2d844c88b4a83bb3dd460741a3999e2f4c6788b6f185e329c0ab8465077e341a0cec5d50ba232820afc5d70ba22da2039c19d02be01cc52b8a310c7229442e983172e42273471686a9103626cc3a387c90b7609dc2fe89fb06422f8c05e843f062e29442e9873b2ab24f843c38f3b15f9067603989e51462295c52889fb1c5a16b44d9415f80e6295452b8a3114a2174c7168a3f1716086c40d8817141e1f2437189fb13664ceca9e9341033902a619187ac80e7077405483172ab201ca054c07307a6078466881dd004233cc0548af7286e2dc41028d1f062a171468c918d0bae32344c8864b101a1cfc3a387c9045a4fecc6a8cab014e06cc1d0844d0f261e4439593092ca20924b07856b11fe0b9a054c1e119a20774039816102be055467984651a3e2bdc18a85c507a625bc68c8c8d034626444068805078e415439f87470f924a6402484e70b22162c279822d0bfa) (ReplayFast.packedGroup 6 0xe649339417026242f441398a49bb70fb473249838c52260a6bad1f3207651ca5b5d0a516d62642689d05f20da42147d7898b1fd52506737805d157e41c4740854f858e153c1ce8d7528e50d7e1e983e92c8e0e8c1af90948eaf15e465b858312820ed46ed42d38c9a5dd41584291847a0a42128c59d0332094427884271a250a460f482910eae0b4a768d81105952cde7758b3720593b369a3939f21793b1e2168d9e858306540cb82c105693a8e84c934c9d434f3486642b5856a003a74ed70920ad3a6e36b93329d2b13345624e81826a04f47d64e7f9a8a36e40b58d7e88bb11741654e65883e109468348a583ca229272ac3d92011367e9cc8d9e90fb05bc6098c2b251e21f2723c6b50d72478a710d3651c4134fe83f8d3f1ed9390e2db8dbc9c833aa40b786551de640dc0b28f9e9c4f0b1cac481d68a9f153c2bc4c7198e2415a710d39d27493836082802a9c0b3fa483b4d719ae241fa6f5c64f059936fe1da96ac9b530a6c6924d1389065fba5f0c05b17c1259e689896685f70bec0b080369b3f425c7b68f1d1f664e8c45790a08adb03742b6435fa08a42f40f1835e9b3755e49994d7583ca07b48654d71b09e3fc25f6cbed23cd154682785509ab33f2c12c4d3f82ce3fc212cc25920fd1b769dd8eaa83bf45647748169205503968388fb31fe233a485590951d56414c081804101ca077c36e4d2586d2122236ec1350db9346e88791051e5643fc86890029a27344c0b4816b1ea9344e73f81671d1d15462a894d49a2348fc4aa83409a1b44ac80681691d95342e10a8b9c981f41dc607907a856b3bb415a4d078d125fc25e9cbd319513416449816e83ef40fc0fb84349853144c6144bf39da62fcc80a4ceb80ee0b7c18f8c4883ff27040ff87c6838f03bc0e34ccf8a2641721d1d0ed279e04dc7a3439d999e0e8c8d1839d2309152e2a5889c98e331c47f04c6d98da41d2674cce921460e6c8464ce9873e0e648474ccf873e333a09cce550271335e80d81691dad33460978ae4827341ac09c8f64999f0e641d0918a87470e6c1d1918697a719a45e985131d4605ac7b244438a4a110a664c04d00963bea663c39f0732453265ccc891ee63d340b38e9499533a745be4ca382ae615c2228aca9913404c7c181651da1321e36a869b2ab131c60b38f5c85bf0b7c8d84c6d9fce059c7b14c6989ee3e62631c4f71fa131269dc8f59185530a61cf8142981f144c83a4b31966235d25f9c1651f092fae7bf900f02ca3b325f0c3e509192f56632844119312d8603b831d16c12f4e5be843f26b21a6c83d851320ed2df6852869b20e92dae22b90a5215a13347b04b6988ae26448554b3d80ee0c7459e8b61a88e5f2a42ac85520c92d5e9a792f69697143c9009648968301ac7134b3782ca3e5a597cbeb063a2df228ec3050a392cae660851d17712c6e633879917412bf627a84491a7d2bee2e683cc95b30a142dd8ad895eb112456c4801888a14643dd87b924b22002577cd7125ed2b76224928295b3435c28c42bf88c60dcc31d879d245a0afa556c3df0b1635ba541c4fd08de2f7a507ca0f215651442514a0f82ee42aa4dacad70156315a4ced7cf234926464c88c4d0892323a4c8c4452889263e27d844530c1260e2b39507248e397a4bec4450f5525c696e86fd0ff2161cc4a46198abe0db430c824292df1104c36496d8d3640c239dc55f0e7525a6318862911ad24de266893692bf13344a2d15b236a1a6c8d9493789fa18e42328935a77a4d12496ca81183d22263148888923b1b5c350490b989230646128bf9105a3112254c5d7095120fe41f8aea920715d41b3485182fa2142480c46519ad0fee235962c87974eb41fd83cb06a201fc05a48ff9e4a466c76348cba27a447a440cb43158521fe13a8adc90cb3a347fe83d91ffd21460bc8438907f02ac63448158c9a5e74b1b838120451cee9b8873a8bb7634cb67441d8a021a042ed841c8fab0c8495f47d1a86e05844be875d20791f3e2af87b38bd25e1a239c5bb0412055c23983bd015636fa3d6c3bd136a0c2422647998a061eca3c9c30506122aa23c8c277165516fe2df8b368f0f16ec13b820504591dd62dd82850e6640042af98dc8edb5044a8284c92fb11d7619897648a87177c18285428e93470cb7083531e01150e1df850502ae150a226c6050899074610681d08e772f84692457382ea46620e6c63f0ae60732347c61f0911054e23c82b2825304a408e82d902a514863268520802b18e42818465002915062e885672ee621442a0458f8402509a290d1cd0ee910761b9852108ca4c0420e88690f6202f410187d3107e09ba2a1d82131d23a6a275c31f18391136309860d0c2a163c27541dd8626223a0eac7e30e9251020d1c3052ec506760ea96d880e7205c3719502804301cc4d0815f146201cc010819d144229442ea81a313f607742268a4e834729445108a550346293c34782e730b218a43e786e30a851a3e1b985d5147e1404197868e83470cbc96d81a30db1150e99d990c834714940d19554833b057c5108a3100e6008452885d5033a293c19a854313f6113622682e730b2159c91687e92a7a26ca226c6cd0c7a19cc51f855f089a20522a1c15f14a229542db819d149e27945108a3113f64b542a182e730b2557cb0d454380e618f40af8a211462293c1b985d50a86)) (q (ReplayFast.packedGroup 6 0x17448584d301d224cc19e86e11e563ee44c4900281d33cbc80796991f79036600795ef292e16045a081472c46060c5da815f0dae52e40bb817d054a02e458582a90302075c01a8963063248dc9b28e212bda144420380d101d213747eb8d3315b604dc9ec80d91e5503a65bd890b26c22cba068cabf025a034476e409d801e1b5ca4b8bb5030606040be817701d250dc02f83190d3e1444af79497285a16045da82650dae52e42f7826b0422596c076809d20de0af49af40eda92e03e457783e925e6482c15840e98a22003c0bb815f0dae525c0be818301ca604497980f909462ed441d8b7b112a52e40c08b4101da0c5c26e8a810be2224c22484c5099a03a4277893c81db0c6454f85a50b5e10dc49493a910b61222072c2cb05a60b1a063cc3d1cfa0fdc73c8b3720523b8c446823d018e07cc1c987030dde078c7578fb527b23fca04ec09d017103664c58f2e81a301747e791831e6e431c8979169026e19542b640b9a05e3f648bc91371316445a04ece4117d5003e007802f8d0a4bba007c00f005e02e435a9538805f0274029802f001e039435a86bd01a21a6c18c93a92aa1034600780e50d7a1ad404e9625005e25cc15282a90c4e064c2878d13052e03b4bfb80d101b1039604e9625005e003c36983170d32251c1528193032e4624288409d916a003c04e83170db1027600783190d321a6c01780b90d721ad435e97e90a1e611c08680e51f4e2584bd09633079602d47a8807f04da544c2c98cb7216a4e7c04e82a50035027682f90851dc212348528be1115606bc04e40e5801e02e435a802f2fd2043435e98470a1e0c640af86990d36251c154800500ca14ec072927d01f9039607280fd87fa2daa072c457080616bc1e496e70af2344205cc6d7001d02768569041207241347b3813b073e1bd201ec0312dfd00be0178317001e1a6472386d6805f1b64007c03d001e065cb12802f26660a94917402f801e589401e9333216e0a94241847908fe00bc18b869d013a54ac288409dac4a065c0c98427085e10ac9cc809d01c900beb129333054a064c0cb90b708fe42c477682a909062afc838811b02be014c18c8a9f04a250dc2d78215268e03f446f93ab06b635d2007c00f025e003c01e802f02520c5c9b280b90c9204c205cc50f02be065485b933321121a74b9396bd2f42418c7f88a0f0bda381c5b0928e805f057c007819500aa00f418084f3005e0c5c9b28511080e05140c682a50552046c12780b92e4e02ec85b802d0132025c9a3807f00fa1a74241847912a616c443e853b0c4e17bc2c085bf18660b141eb424fa16e42c4838848308f204f455f8627058a42fc12784cb09a24eac5958ce4849f1b7402e86e126123a2c78e418da16e4ccc844869d2e4e02ecb5e97a120c601fc03e85ef0bce2dec2c0882709b9051613680bb17963a6a017c00f032a015401e8319153e50dc2d285af12b2506c288802f1b360a941548f0123da15e414b8ecc805f05146c19647086d003e01e800f03324d940c6400f807a0664007850d065e1b0418c8131005d003e45a830105ae00bc152824f01725c9c05d802d0132025c03e826d216e228483885b11d0214442f785e703ae003a127c2d7005e0aa4152805d007a42dc838869d08fe3a042418511080e093c7378ff11e3a3aac8558ce9208a518c0f2930929b1093e85b8199083e10942d884790c4e093c14b82c0849f093c12f82b4805f00f485b93330d3a02e4b9380bb2d7a5e840178ee100fe09b46cf842d07090b5e01e8199031b0c9c18c41318c4e11e485b4129807a50fc18c40fd86322a7c4b18d0a807b22d401e8107025203f418b8f2708f21a7431386bf307903f607e8129831a063c01e8189020e0aa41528129062e4d94b7a90b708fe120c23c869d0a2214ec55f8627307a109421685ef20e239bc7d582971d024d1c2a74129831a063c01e818905520a9418c82f50a2242dc23c847f090613c431383d323da376c0948fc32c8a0fe4a709347196e4144216939f1fbd04a68388e810a22101c02e8941268e0a5c7558f1d208a33a411988a481fb00f40c482a51a620c6201ed0b7007a143407e96f507ea0624b22826d00fe5c64b128fc31dc25bd49b2848918ee187c96d935f1b3d03f601e80fd062e4d94019818f031a143c0af92db071a115c8448a0f00ee26446249171063a133485893a31c1a504c5a740fd807a42dc18c8c7709e24b6c0c6818900ba0924698941f2a560a5c15182d908ee3c44831840527160d7a01ec03d264e22d401e9365216e1444203818f0d3a0c5c0c4818d01fa39bc7b68fb31e3a04cc07f8117298e1c2207ec407211200c49678925083e10947889063074616c4b1a8d95307a085c07e823304ca0af409488090ea61d54984870b018e045c77b41299e26031c381870d0e2e045c0908f48807b06240c690b7063213c417a803d2c8a5c641fa94e101b63a8c288826d1d8d00f685b84f10312063401e84b721324d341f48e6f1b3d00f685b818d09e20c642888ddb007a0a5c300829f079a424c03f826d07e6122430f8dd326bd00f628884f1031206340c7803d07460c6491a9063215639bc20383d300ba04a409882a305ae39f48f68757217a209c0f593f482630ac4ac48d4d058d00f683190ab1cde0f1c20383d300ba11f498e98b9007a0ffc84a84370b96) (q (ReplayFast.packedGroup 6 0x6429292c714b2293c51a8a670a2a18e431693be8033205c40e86e30dca1454c0140018032001c30e80010cea136c34d83010992013c291801f0056294452d8a6d146e16f43169341101e1b940208bdd148a2484513404189e6145a00fc61d000200648ee8674803304a40034001800e013c30e85230a4a149c33781510ce20a8c00f80410766000426d8def17b60e4400c8fcb0ce20a8c337805b80060d6429180c68083007c0038671054619bc027800306b2169c29185970a4a14a429384db01522f6c0208a5914b637c4714971f08a23f0cb5783ff18a2392a020c0032656379200fc0070ce21494293804109b62f6c1c883b3054605440008def0cde013c30e852300b6006600f8055109a211c00c8da30a7e1c8c6c3405b800e19c4020805b0546000c1ac85231ba902a633882a30cde013c054405b8c4a5762020c5250a4e001c26d8bdb0ce219bc151804f00060d6429180411382016c6f895cd14b102a600183590a4657345264041800e19c4337804f00060d642918e292b7e296a003c2db272a06bc31088e705b64e54003890f03ea187433b869b0632010c36a400785b64e54ac682db1a8e0aa4098804f000604b40208d45000e3702020c2db1a8e0aa40968185015204c43288003008258946b3804b25761d6416a8db683f336c4adf821f0681022600185230111078e00185231a9e37645768e1683b321ac475418d865e14420c5c00306b2165c29481f92d6d06166e080e71b6904b609693dd03c6375a098c1311b8502a60018399073638ea02dc61d0c42015c22882bb210d013e02d80a9009e148c294818b0cde034606882ac80b7016c0c280a9009e062c9a4866f00d603ac08d8573129d062e02780a90c3a0b6c33a8c0b2691016e0c6818b00b5063605496ab009d062e0c2800306b2169c2cb83ff1c36013c30e85230a4a0b6c2c78674830b02a4a4e804e82cf06249ae40a98152063402740fd8dd61cc41ae40a982ce02a473f8caf01f902a602d85250a4e013c26d8bdb0602167c2d381d9263205540ff8dc9030a1a6c9bb877902be0c5c27e84f9150a12ec65e988f0c6e02a45aa418583fe372402784db0c3a167c0c2866b02be549c27883d30a4a149c5ed80030a461de463a84fd09fe13e4b0f8cbf197a158471b418583b207fc6e493190a4a149c02784db17b618742cf85a70a524ddc542843d311e06140c5845c83ff0764833931883b31cb40b3c04f02ce063623f8dc482cf013c26d800306b2169c2cb81671cfe37141ff8e1b00060d642d3859702ce0ffc0c68dc9009e2f740af859f26ee1de427e8b6882cf013c291852903fe02540ec816683ff013c0c68bdd0c3a167c07e8dc902ce2a1493d86cd0631076633781c599760ac20c6c04f0c3a148c0b3866f17920ac20b3cdff009e04a63358dce809f351c0278b0b0c3a5e4400183590c3a169c3108597025219dc0b383ff11ce13c4291852918f9059e02795e51a8d04a602780d3a5e601fcac9404f9a8e000c1ac861d0b2e059c069804f0f460b6c33b93950252243c1da806f00fa07ec41a82ad12f61bc2094c61d0c4a57549738d35097a057a044cdb11b7235141128dcc809f034c0b38d470ca216a46e18dc501da063434d84f121aa0a949ca890f03b252940fa804f26960222027c0030736187431285250a4e130400c804f2cc63664094418d9a8e1874152867681a7059c6a38621038a4e54069818d11cd034e30e86252baa057c25e84c11a6a022406992e6838b07146a382a7281d07161528d4682cf0b6c9ca8167035f148c2948c3e82cf0b6c9ca8d470c3a19dc0b38cad00060d6429185970a4a06bc1da8c0b08be2dd441a84ef031e5f8c36a41af85b6351c30e867702ce32b400183590b4e18842cb83ff1c36239a094c003008204a43d341678c3a0b6c33b81671b8a03b434d85a90daa1af454f41678c42239c16d93950c3a19dc291852918fa059a0c6c3ef3181059e16d93950c3a19dc6a3859f0b52046c0e281670d7a07fc1358cb128e9059e16d861d280d05164bc86ca826304f46db412da7ba37ca094c1371b19013e027804d1b1d03f66dc8da702ce35fa076cdb91a8a05a46d340e98bde266206cc07100d6118205cc2cb055a0b1c3269808805f02e40be802e818f57346918340805f02e40c1802f0c3a3b4406340d1a92e0702063c02f017205dc063861d03060a9416540c78c3a18943108b410302254205cc02f09b212b405c861d0b3e371434d81950d8902e601784d9095a167c05c869b2fe502e605c82a500b600ba05cc02f09b23d0401784d90c3a38acad882ca813b000c1ac85a70b2e0ffc278405d80e201bca3d402f805e22d4007c00f292e2ed40c1818102fa2d040bb805d0a1e495c324952b25e60b3c04e81cf0bda032c14d409da4ae4bcc06d8649059e604415282a32bde06d4a4b8bb502be52e404e86d9062e1a6434d902901720d3c1c2888d018e39e42058ee2817302e41fb888d1c0e2d8205ccc49111902760af943f2fe61bec18c85950a9600d491b869f1d5257b4202889509462d84624405d801e525c5da94b9030606040be95ef168205dc04e82a505522c2c0a382cb058e0694b11861f0c9a070c06d858101b250dc288805f0466057c36b80b909e6101c837836d24865fbc55f839d01a201742a286df04862b6c0ab84ea80bb) (ReplayFast.packedGroup 6 0x23c19c82e50a4e2e0c5c784cd1d79012e071804b1d2639b474b8e8d067204f4148404b81c600ec0258f091e163be47818339027a4eac0268938809700ec025814b19ae3fec7d1901d073e0cfc09a89388297022c0b583390a4e3d4c24188650295149e11e81e90e951496a28896709b223fc0a381a50a4e1494747900b1fee088c19d84831caa2a8a292c1690a4a3ad438c823d0e0a5822293cf0502d239ca292c2e502d23ad47418ec90676040c82c80d48a4704f409a8fc689d73ae47438e7721523aca26ccec502d2401a26bd0fd1c31134e0c1817d2a0913462ea87d8897b02bc0d993e8897716542e4869930d60aca15aca07056a27e225bd6d91a9a503a004c373001112d6183828c895b24b4540977889572d0c8e98880894716e42e38aae88e71ed496c81a288bb356469f445988f20b62228c63b07a9003e89a89de80030004007443d8002341a217c001207910b6000907288570004974442780024d6a20fc0011f4d101600092aa87ff0004ac143f980025e821fac0012c690fce0008f7a87d30004c1e43e5800230da1ebc00111690f3600083e48797000446243a3800224ba032c00100c90e66000896087230004c4c435f800236521aec001254d098e0008262800b0004002435b800255421a7c0012c650bee00096868573000415c42f5800212d2176c0012a710436000810c85b30004a9542d78002484a169c00121310b2e00085b08587000431342c18b6e61ca15bd13500410ad650092d713e9072e0e5920684d3055c06841e1861a078212fc0012a41094635492c70c7228d2127c6032a0d08ee0ab87ac844b0c7c4f1421fab0e0bea0ffd3f1101907e631985670c1663920f1c2b70ea1074679e8242835f0c34535418bae4e4cca0c2d0470f222a9a0a2c001058504c60009554825b0c8419189da82530ca4176410b8a062402076c30908e5034e81f8d3681a30c1c3af4045860e0112003c5d7000d031e1818d62815317a40e8409d89ee3f02044c5b91cb50206085819e80bb18ecb7c401fa322458a00cc6b9264500262808f44800f0c7490d40038c7622f2000c007000202a472e80092afa00242918529292e52740e08002801300046e240038002000c1ac95e7018d001e3e180018002001c03592f325fd0006003806d00d6008c038800100ba04a400484e309de02d400f850b08b20062004c00700ba01ac01180b5003e002202ec00100ba016402b80550c3a18942928b771f2a366471c893a803f001c036806b00de01c400085a9005e03b45f68a988013365c000805d00b201542918525107a215c423884d0ac6002200cc05300b2394c000805d0a46149442b8847109a20e42b184d6800f006400f95eb000e00646e78001009f395c14b4019809e00642cb86a1000e0004ae94019803e0224040804f0d362c2c15280188113013c6e7869b011202a400183590b2e14a40c296b7010a01f4ade4089810202a400380012baa12ac6e6408188fe007a027c01f02522c2c04e801f2bca04a200fc04f0efa007a02dd2f3055d007e098804f00b61a6c04080a9003d020634d98110e5a527400c405b809e001c000861d0b3e016c044801f028a584200fc01f010236246af81651bce36ba044cc39009d016e00380010c3a167c2918525302231ac61c812d0d8638a400c877902de1b7c26485d91cd2570c262856319e9013e027805b2735013e02d80a9009e016c054818480b703446e7400780b6001c0be92f51c11001e00380a900b604a4a7f80892ab25c9a003c001005e02a40c5800100b653fc01780a90db20004790800680b7165c05480d303c6051c02d81af0d420004ad89497034a57bcaf2817701d6261c4ad41e381a6016c05481af0002148c2928185054e5a049cf8dcc835f0004017818b8d36573a02dc12d01a604a4585818b01a604a423f80011c5205bc70782a72bca016a0c5cc390251061600183590a4607e2069c0d30263000429185250af2013c159412d80021b62094c00109b1034e0548001005e007c068c0010e2102a600095b281030a8c02d404f83160aba020c31f13d9007e00095ce8033000429185250af238a4707816e800300645a080008033000400f96ab0031007e00f8019272a243c04092f70001007e00092f90033007c00c80010082148c29480d08083000497a86710cde38a4000804f0a4614a4a4b81c1000d006602080192729010631088e700820004336801f009e000c1ac85a70a46165c97992f501d603c49f5818b1a96078c27886c70152034c97392711cc6356c1128de081a700040bb92ec8153007c15940418c3a19cc0698000803f000400f96ab0081007e02080010c3a02a40948675293a435470d8001293a435429284db009e167c2d493492afa525c075964b1ad209a400f89d0825302a4020866f05460004a4e957d00b502a602085230a4a509ca4b80008083000430e804101f202a464940c78a46377c1a040a980020104a4b890e8083000430e8621003219e49ab88e70d36604404e401f9c0237b411d8d72803330e4000400780060d6429195cd14b500066e280071b9e11fc33782af1b8a001c23f8dcf0d36001c00084db087e0c0400c801f009e00ac5288a3709ea291200fc301087e136c34d8019009e38b200cc4c9009e148c00c87790056294452d8a6d0a2a201c9a040198a46)))) (q (q (ReplayFast.packedGroup 6 0x824c8582ef24c263aa000cc591416077c62e823118c2000459f863d17e20a44bf297b50d9a04d42798c5f18b6264472142319572077c62e8bf118b223ec118831f06422e5c3e88b3e84632fc4505823d18b608c4c61423d861e205c40f86e30ee21f743ea8c5f167e08f4b9b8c5a847b0c7c69c8b9683bf077c630833f0c622fc4505823d09e20c5cb908b3f0642606440f877112fe2ae211ec6511bd2318462c8bf10ca2317c369831322c200bc8dc823189f2315a0efc1df046213c20efc1df047a42da0efcc5915de08f40ef899123550cfe5f88c5914162e5c1638c568673235484442c789f214720efc001047a143ca5a8b3e813b13e449a4001846631645f88c5b000218f419f8c5f058e0d6c231833923f2315c04e8c4c800331740ef800106ca077c36c96e286cb077c62e8c5b0bae2fc413e8c5906020c5c62f86d90c523e6ca10899083bf31740ef8a0b005e08f4a4f41df97e2316c5cb831d046609f40ef8297066a438a000c23d0d0a527cb71800114150cfe36682908673317c5f8929115710bfe0159410858f317c5cb82c718ba18a45f88b3f063a082c50588f118ad0b1e5f88b3f05fe0c1c16d82c685ff0c1c2af96cb18b50b968f486e31aae2572163cbd7058e318414685b718b50b1e0158c5a8523487c5f88c590c7a1fd459f8c5b08ae2644015827d221e52fc07b8b68847b194436c823184622e5c094c317025108c65f88c5918b608c459f831d04fa268419a845713224204a5090f0846331643288bf113425ccc22b899114160c14017801320e9077e1828a0a826b0c3c55c40c79386272c0ef89c90c9e031c17f80e313b20c7c4e68a5324c201144eb813508c60e4209ac0e313b22734c2d813483bf031c17f80e313b20c7c4e68a5324c201144eb9375026b4d944e240c7826a271c0ef89d513a6031c4e4822188ce190426d850b23f9031e07189d9139a13e417f831f3186206c3e485d314a6498402289d726ea27144d285bb050a031c2fe80a71a91077e0718bd082d7119c0b5413585fe038c4ec89cd026a2724022803913ad05ae32082c282a70db426498ba826b0bfc07189d9063e273452992613141038e4e682ff0ca6038c4e5813509e626844e383bf0a1a272423289c302a6275c36689d513a620b4015888b138a273caac84ef2a25054e183936f09c904d6bed80e3026a275c36689d513a627344e584450d0e1eac1eb89c8826b272c17f86530d16270c1838691100a4a644d0961d138e628447689c881c7274c5b689cb139200ac071941113a9038e4e6882d138a4d944eb85b72ac21bf2058c5b71241022e5ea8449088a313a025cc491c0e399c440844115a609d45a740398d0a0f5a009c04b030605dc93f8aef292e05f40c09451176a00e400980b101c63c940a98ceb080e022c86e8f231ff23edc09a93d8811733240458d931f763e8477d81e902ca08f48628f4b1f9211fc291408b807605ac8028f07067a07a409a808b1aa2111ca39416b807605944c58f791a1a3cb423f84832ca244a466391250e061c1c1ec96b90f2e5234140844e82a7449c80990e513163f12058c18302fa012c01c80b12a8a1442058c183030205f40bb927f009643f40ef8039058e2bbc28580b124fe43f43428220802700e40c1817724fe525c5da945100962bbcaf7817d0302054c00990fd19ae05ac19f850b0162407c110c29524fe43f4a4b8bb52bde309c118805f085a2472058c8e52a0a2472009ccc91d9e3efc8088f311f02438c8a29149224600ec7928103026a11fc24181e9228e331c4c291412d7e1bbc0098d0f0e2602c48a183492cfa03520efd505303500e60c1817d2a0a00e20a9c68521fa38420a5c47907fd00e6a28804b030605dc93f8aef292e57bc0be81810dae077c0a584070a1652e40a990fd23fe160c01c4153a0323f347998ed522be04dc9ec414b99d60cfc8a54039a8a21a842cd859d014a525c5da805f23fe1a145778b412bde49fc580851106ca51b440a935f07120af401a81c100720d047178b7b047212b453c8a7f0f3229da025c18302ee49fc577949702fa0604279850d0a1e057ca288bb5044213c40a5833f19ae012c979815305b2192416782a708c611a423581ef1ee6446c19d80cb0a3212b43dd93552741012e36394b9292e2ed4a28868715de49fc2928295009632e40a38483034a036c148889d0c8a0b0a148c39d1dbe0a440f481ed22190a4666b83390522441c812898b1fa50a4646f8d5c8297525c5da94510296054e0a982d882970a4414a868705861ad40a5429588f20aba148caef2bde49fc15382d90c920b3c7c08c8908d211ac23b81ef05220e149524221a8a249fc92b8221054e0b6430f829521fa2fca14ad691213e0b3a110d497176a51445778b412bde49fc11086c70d4a5a442c182d90b36167402f80a505365b9c14a82e5067f3124182807685cb335c8d4939f0676442214ad14922aa0a4659e8c48844343f48aa901521d23b4c86180770442328a0b5c4d909d605a47fd8fa31e1242a47fa414ba032452c7e6912d131643ba071d49728a23b3c7428e751d223b0c081898b011e031475b8719241e03dc14a8705028e08ccb0480c901c2101c5ab8c888097514493f8525009605a40718e771cd6262c73840e3811e038c2758eb903d20cfc3a5823301730ab40d580b881c7) (q (ReplayFast.packedGroup 6 0x430401f81d317b6441406180d5aa0a138a061c08f07660ebc88790ff2cfe0d2c9bf40bda20a443c87f834b06ed027e00e911f02ee400c23e8fb9020604dcb378067091e11f47dc8495220a007488f8177200606042948705017a57bc0c1809f0df6144205ecf2b080e1084a31913b221d027e01a81d30711019e00e911f02ee400c0c08f2b011e11f47dc8103030643ec033911701aa1c64382809f221e44ecb3f96312c12030c88290cf0466101c05e80e50aa2007488f8177200611f47dc810300ce445c06a87190e0a0604795809f221e59fc882913b030643ec0479631219e582411980bd0966382c890944321823c046a640e587560df48908d4d2886430205ec01d223e05dc801847d1f72040c033911701aa1c5404f910f0aca060479587190e0a023c89d80c30882101cb3f91050e621474af790ff222e0e141a48234813f007488f81772006019c1ba911680cf007488f8177030643ec0c08f2b0a52053c08b809f01f2021c90390cf04ca019a04fc01d223e05dc0c081172006060c23e8fb90a52443c05e8059094e599c76080e521fe0f64000809f26ca493454f90fd21dd0396253851d09021c0c7c68f76817b007488f8181221e44ec23e8fb902ee3cac8828d1b08120e4c45784d8803b11f47dc8529003a445c0a780e52006040c05e8f2b00a603ac4c08975010e443c88283af093243fcb26877f0e3a049a05ec0e52006007488b814f08fa3ee429480bd091e12648828059075225d4b3380db004213d427d911d0e4211fc41d40bd817a039400e911701fe045e1d983af0752346a07fc47d1f720394801801d222e053c29480ff010e5aac06d910f081a518c381911d0e2e1fb423b40ff81ca11f47dc9003020601640359105082a03fc38c853f25e6438207fc7050eee5944b3f89090a4e3b02072c01d222e03947bb847f223903960b98f2b01ca443c206913b003a445c23e8fb90a5204cc07f88f3220a01641d496671d82517cb2840e582ea43ec0b98f2b003a445c0a7847d1f7214a407c83b312ea481c0439105219e099424c8067848a49e444c401d88fa3ee424984d5200605cc0ba8f2b00ce051c0a68f770fda007438c910f0e0a039425e8ec081cb14a4482823301c9019eaf78b4109aa400c23e8fb9092604dc0268529022e019c0d296231616036c760910f007630a226ac47d1f72124c092910f06eb11f47dc810301aa1c5438581552bde2c2c1ba84ea824b124c289856480cf019c23e8fb9092604dc08b81250e3a1ea458594b109a9045e0ba90fb02e63cac23e8fb90926132427985291eee03fc00e910f01f2045c043920706ca433c1328245113114fe23e80c51f7110268828eb10812060488f4529a92e418a293d10f2b3243fa23bc47f1eed0dd623b883a822f3ddc1c783b3075a0e9c88b90ff220a04ec1a5841509220dd43bd870b022d11f60bc8f2b028206942938f7702e2400c0be911f01b603c407c8ec11076443c206965328c6447487f870308fa1c3488b813b291d149e0b890030282447423f8483222e05f487f8179223e0e6c79581a5161603c48878ec1081a0f6428986fe8a4b36ac0614523876a36ea1cbc1ed072d1476b0593ad1e5644ecb5344ed85f65d42275d4911eed13662408f76897b020c23bd4c52239113e46c8efe888f081413b88b685e3055c3a08a530c1e185c93096d10b22162c178441b942e2fdc182844f18ba111c20d8817132a319a227cbf705c62c6a223c4f918cd106e18f86af24de4a4c2f08c7b18a64a545a243c198de0ac21d1c30d060e20ba096c12d13e20c8c18e8a06873b17b436243919a2e13340b7436580aa4d4a19fc46707450a4623182d884d31434010423189e6142c0ea823104d2306c676831f3186207c3b88a3f183633b418f873684d36124173884504d21abc40b91e90bba2b342a18aaa84d309a4342816b05cd09a6c248a5513f632944d9423d8b760a1439f87c9097908c628681d5025e30c4173950505b60cc49818b71038608c468f8cd31a3108c6a82831b05b61a1421382d329fa157c68c91bf15ed075601c82310a1a13cc0ea8d1f19e630c4183853714ad075628584f303aa325c6538bff04d228820eac6510a1a13cc1eb86d303aa00bc70c83051d4d075652a89fb060e0752118c50b0a1a18a401c8ca719e2347c617854314a903068ff834081230a140488ac913420a1455e827d14f6024456480c102aa50dc54797b300022adc1188ac71a420c1c66c8aba81830a1413e8a7b01222b24bd98001066e17b413880c1151e48c491a8abb017a2adc23285d50a020efc27687b10f1e10642228abc81830304118c28504fa29ec0488ac92f66000419b887304e25ccc4d0941309e62adc3668abb157a0efc2228ac51116226c1a08ac112ee5392060c28504fa29ec0488ac92f6600045638d21060e268455b8abb19b22af2048c28513560a140608a8f0122000413e8a7b10e62aec2a1837b156d0306048913500010246048848f00410246048828504fa29ec13889ab246a2a3c3cc8aba81232f7c40e86e509fa0a1455b84450a360a1455b844505160a2413e8e9509fe174c436887114f62f7c26784cb10361b843c787c92612024420c841b0b0e0db41b998730f9e2b02048c5d30cfe29ec06083c1012238fc6848ac12d2a0d020efc6290c62601a09ac30d0d2a) (ReplayFast.packedGroup 6 0x1bc03580b700eb0a6403a81d9002d02de01a8057065a131c2884075859e0d7201ac8e116820094011805300aa00d403a80b702c65fa205bc3d900eb1b5c01ac0d9003a01640128023004e014c01a802f03ee0d940828497123d00d606c805300b22d0403a913525ca0074036806b00de01c40ea8035016e2a6469f403580a6007401a80d900b2265c467891f061a4564205915083ab03640298059226a4b94173891503aa125a05bc0d900a6016403a92e5016e249c2228e4f07ad02de00e9135016e104423f830d22c102de23380d900a601645a08075226a4b9400e8055097e0e94261907f09e60c340cd82431306234a03ac02700de47fc0e080b700ea512402c86a300aa11fcabb818f097d02de011801d00d64da405b8b411ae201b4035806f00e22a620cdc0250046009c0148927160e24ac4b4892281b3066c036806b01b206940f4c06d00d6014c02a806f00e22a640cc40d9833607a4c8780d883d301ac038845f134201ac0cd805700a601bc36a829f04ca005c11c886b1145066e00e806d00d6016403780710636066c0aa821708be03641e3818f311e07a454c82f3053a118436a801708ba42dc23c835b074e2a2473384ad0c5e1f0222ec45d216d1186035806f01b201c40cd806d15320bccaac435d87461b5a10bc17503372d04011801d06ba57840cd832700d601c422f80d9042e0c646b8435d833601ac038845f01b242dc10bc05900a61b5435e90d883370c9c0358023004e014c02a80710d0a066c22f80d9078e10942e68217059504d60ab813483b30d740ec442180ca0aba20ac05900aa42747d890af11a24c4a206cead1fc5085e19882168813174c78643eba3a21aa21aec867110a09d445142cf80ae01543248335059d0cb6196835c874b191c1d243d98c920ca43f9435d87d62b3c1ae43a588ce36020eac1d5118d0daeb0c87e50e65098646d9192803b01b403581a5074a0f64429882f04c201ac037807110860074418846108920cc414e82db244d007600e885f09de007442f8853105e01ac011802900de01c435296910b9a209405a829f10620dac230893e87b309841ec832710550f6641783d9060620921ecc26107b20cd443143d990ae20bc31883d905a210246c880c688130cc413043d984c20f64198882887b318c441783a5003a217c02b80553032205c92c8deb107a5564418884126ea210a1d2c82f04c20c6c18083a510560cd41988863018e1784105876b0faa20921d2c32704c10e8e02b80550c860b6c166426184c200940118b4102c6611a130c06d00d60694417801d10be01ac02c806f00e25c44c2381551082098442b83a310c63474286850f0d9a4cfc426885308be0a74421883d10720dd420643a389e60e8c41c85df2d9e498440e86a90c7244d441e426184c2218c31883a30bb620e21d1c057098e142c06389171079098668e850d0a1e2134421883d107218ec2668008803b0f64429868b105e098406386d5003909861308155074620ac42088530b6e0f644318057098e497441c43a3905e214c2db83d910c601b4035806f00e212d406883a5105109861ec886310a6174c2db806d00d6015c029805500de01c4417826110560e8c18f84b510520cc493b83a504ca0b444244261905e0f644319437018e098441243d990a60f6442b86291a3a21342b3882f1b5a20921ecc82f0c7a1a2c036806b034a10241ec80c704fa1054669882a882b01ac037806d034a0f6414e832f00da01ac0d288431a3a213402c805300aa01c45a592c10a1a20e422f883d081b11141b9910087b3015c02985ed24220f62204c01d0fea20a200ec06b00de08cc13e801c87d3177c65243d980da01ac029805500de01c454c97e8851b171414680c687671754c3b43af89ee4c021d6c63d0d9a19da1d4c63d0d9a19ca1d3c29716f6005a1c2d2c9070a0c341898b8e870b311c1828be886fb09d44dc4377982621fc5ac4375a66a031a11ac893030a12b411a8279164d0d2e2899118869327cc50189f7105a27e213cc893030a09dc93184ac848b5cb4a849874846b12b4416809083d3014c02c903f21b203620edcd0501a907262e59704834f13d42d6419d820e0fa20a7c4450baa2b620a6c5b90bae09f457a41338ba21114bac9274824f1d8440d8610822f13e43d8881b04f2139207fc1e903da17e2072c34f00f1032e22b83ad08be35f4065938e81ab0a5c00b40c98c9e0b0a062c0390041030e26d802a817b17b495a832d31561b6204fc42708e25042033c31f25f5018e199819c806b2d0478e401d853a005e831847d1f72007488f81770302060c8018f2b21f6040c01a90cf048a005c38187170e6a0314aff81db21c23ddc15390c0802f11f47dc801d223e06040bb9003030643ec0338035219e005c88b8f2b048a023cb0480c901b644ec20393c9221d005e7958245091e04dc24a9467220a1c6c38c87390e0a5824031913b0392443c29e8016806b00d404f80c3222d00d601a823300ce11f47dc801d223e05dc801810303023cac05e9117026e125488283a7221e44ecb3440bd80fe4d2201ac01d223e06047958177200614a404f9117006a075c29e80c307660ebc1d480bc8187053c033848f003a447c0c1847d01a900d604f9117029e019c247847d1f72007488f81772006040c0c08f2b0306013401a81a70356))) (q (ReplayFast.packedGroup 6 0x13ae2e98445301a27da26cc78f0ba61a9c5178e2d0a42470c50e836d2aad111e3e485d3089260344d742e5946e16e422285d509b218f4bda89f701c6527c13e97bf0d9a1f9c51d82e50c962784180844724f51366bdc8a35146e175451c8567088a16e42fb87ef0dca28bc26ac4f70a3113464fa837313fd130e34083bf09a112f636a83a687870f0c1e286da896f11ac16144b3865e097e130825e894f1ec440d925109cd125618b84878dae47fa20ec4450c6e13fc5e64027ae665ecca098027090e1254279841d176e2f0c26693d0892b05bc3668be4890f121c20e8027092a2f1cbd98afd1775125620e94130d9a2f1457e97b31771121e20e8487170a20b42868b82890f504c20e86b5089216e42798687090e143428c87bf0f0a1f2424a882d152a02ac5564495889216e45498c8b1761121e4f1882d05da278220ed7b30041009e20e80272f662eca20ec41d004e1106bd98b82883b5edc1e9841d00ee009c22097b3176d1106bd98027174e17545d88d2d0fce6034549441d804e5ccc2848bb7176211240e8c5191a5a1eea013c5c3004e074420e831319ba5edc6de8449178510760e889eb15fa278a0e8c68b28261b645e7863d0b8617b419b89a12f6a2efc5d484f303a1009e0138b8f0c7a504c5c685c30bda5ccc27986bd13422e145c081d1883a62843958242804f2e1c0e88026851f11043fe928b0a29074631484cd09f64c82039cb1703a22c5458c84f508ca01cc26686350a2e02743dd8b2524b20ebc24a41d183a200e459141d196322c7c2db80730c52119c58b868d101a202c40287d30f921edc8e78659164a0a3c589850903a2614c3c6428f8c5231a44c186191cbd0746323850930a60742039cb1f162e2c842438b25163201cc58a84f9051e2c8c2db925d1626142c23384db018e556ca8196f304850a3e0398039162901ce5908487164a2c6458f8bdf103a1b9440d873f0ba601cc5918b0f09fa2a0c28c8b11087e11145898a872ab22c5c05383012dee29dc2c8828e80e7031c5908487164a2c6458f807317bd126614280d4890f121c24ac9a11625121e58c8b1f088a175458b84f7077e121c286889f1ac20db4591841718d21e2c3039570890f2c7c58a8d9d162d121622289de8903090c18f89fe88fb229c9378a6488ef11e42164461abea0eca22ed5650fdd116e05690d2889f310467f84f519c1111e2d286bb23cd10be36686c721550dae2e9836a882b0ef42248f1a882300bcb9942e5860e0b921edc1ef0d950f6625680d48793066c06343a58abe0e8ea4c80c686f71784c664365888a14621b1c42706bb0b6c14a432d87a611241ed84f117810c3e31489708197201494c83ae803b0074065421f803a087a16ec01d11710b3e00e929e807b007401e429d803a36a214dc01d085d0a6600e857684c300749d44245803a121a0a4c01d0291085e00e938e83ef007424241f5803a5bfa0f4c01d1739076600e8f5083ab007472c41b1803a25da0cdc01d06f5046600e8362819b007406640e9803a588a06cc01d2ce102de00e8958810f00744ab4075803a254a038c01d129501be00e82dc80db00744a4406b803a0f2202cc01d053500de00e803680af00740434055803a120c08d8f56806b191c1764025899e145a00cd7332f72006401286d905b2192419a92d30d0e5b6425b82db1a9a38345eb82b1000a07d423c853b0afa57bcb5d801a804b26846d08c0918062ca40128b810db216dc60183351b425414b6c84b705b604bc0e18e0d17ae54045fd855f101a18ecb644025a26a5c0c0158301154a09dc81086570abe5e4c6034019af720062011c5bb088d0066b9986cd004600944d098f7052e29f400c803515222ebc1878054806b1b34182803516a201562b38d40806b0c1432483350ba21b34105831d2e8243e40d185671935006601286cd134229f414b889d1ca21b34029889d238200d434d8e0d26b20064097815e80a7525caf78580806b0b6436685790b92227435284ef052a11e405d92f30ecd00a68308ccf20b50096c7b8025004f26845c04025803a008c2e886cd1342301c5ff92d3066a1924b9982d90ace2ca41058aa50b760c2413b8cab048a1fa43f38bef245a1cf4bb987871026070c05381b3059213bc23581b123da0b441ac81191801008e36698f7048626845688ca1180616ec1848285066a5ccc0278b4d25d60c7434d8e0d21e60d2c63f401d859e00d400e805300b2036403584351286116c01a805300b203640358435121a2d04468401d80a6016406c806b086a0154495805300b2036403584350052009c0118025160e007401a845b00ae00d4029805901b201ac21a80b680af00d4029805901b201ac21a806d00ae01c4271866b0cc6156c5a088c312350076037805300b203640358435006a00740af845b235e4d9447b405581d2266c00e803502be01d402a40e9a496205c92c80e931422532074c50700ab00d400e806d00e2057c0ea805480df007401a815f059e01ba05bcb410829015603580d900b2014c02a844504c2113a037c07500a6016406c806b086a01bc1d1819a80df01ac06c805900a601bc24b407580a6016406c806b086a00d422d894309f624aa037c3a30d9d01ae5a0806b00de01d405b803501b201ac02c805700a601bc19b8511053e03a205bc0b703d107561d184e2816f) (q (ReplayFast.packedGroup 6 0x1b5cb6c9343039507b676e86d72a0a05f474f40ad81ae17bc1198e1d1e6a4a8c056841f1db5077e0cd9270821717dcbdf83a480cf174c033810b004618e4112410b8ba6042c0f686af03be13cc23641ed86420f220efc1df24de290c27c8a4e83bf630c96384808217003c08598c303730c7c4d3410b8d4e49c2033c5d300ce4aa489a84d880cf44d45178b8b17be388a007c00f102e042a007c36b0c72003c033983f2496606406384eb143d042e1b5800f07a1019e03386e3278a181c188873d13464d040ef836b0c72003c2af81ad0b760a142e9881b1032207c3e987c90f3a1dc4c0683450642031c08581b9068e4b8c27e8020837306e40f6834683730e841a382d50eaa1d643ad8729257622a4c6a8227040e06e2085d7672932212a033c00f0042003c2238413021608ac03389ee8457003c01085bb050a18e427e840908922f7c40d873f0456111424a843f056608b49b242b3801e00842dd82850c7213f420484492ab208aa116c5cd0d0a0f1c2dd83010d36122c053822d0f0e080c063823d8bde0b2a115c06713b9042e007802117be206c3a3873f0b760a1431c84fd0812112422281df0abe174c35386890216031c14b8499064208145f186d70daa5224116822b060206cc91b955914220ab415998a30a5a19940028eba8217003c01085bb050a18e427e840908921114353810b01ae131c91a81f10af61f1c9078d390daa4832085c47d001e00845ef85bb050a18e427e8409088a206c0ef855f0ba63dac51585cd09de1a7c3528301293250dc51281550ac2042c5118591047911f6007802117be206c3a3873f0b760a1431c84fd08121124222841308fa031c2948a49141a2bec50f452980ce278a24ac06713bd11f60078021089211142dd82850ba61a9c1198321040a2f8c24c94890daa08b4180955914190896c1f82252475104e0078769239e0dac1e8cbdf00410dae284800f87a2207c3b881ad00ce003c668913513d9003e1e8881f0ee2019c1b5850b001d0f461b5847d018e0f4418f841287a311f4063836b091e0a1424a82090606174c1e8447d86d6077c2af81ad0642505423e85290d4e08cc24c86d5018a0c842dd8c7f0a2614fa294c1df0abe0dac19083030a525064007453f8d4e08cc24c86d5052e0a1426d98f488fb28a4a0c847c86d70dac063853f09321a9c06286d48a7f16ec14284ff07664914a0a436b86621c040d685bb226a27b4523830304120efca9b41df8b760a143fd87e5239e077c29f854106d606b489a812f066254144f64541a496142229fc1df0b760a143fd87e5239e0dac20984eb143a60fc50f44eb8ba614842758250892b1364209c19b001d092e0628a5483bf16ec14287fb092a1f948e780c7064260648df81c30e86174c102824b282a19fc30698c708260dac0ef8529a4de44d412144958fca473c06398190c7213620efd26d001d06b62dd82850c6206b41b591f5064214a406341ad8ca2157c0d684950602077c8ff85590931125632886a7092a1b5c24c44958abe19442ac81ad0ace157c31885bb050a174c91b81b3092a150491d881b0e7e1f2411482090ee912560d686510d4e12520efc65125a106b629f86a70ca21b4424c85670abe06b42a081df2932299a2a0d499090114fe29f86a70ca21b4419284988a7f1a9c32886d10932479418086a70ca21b4424c85670abe16ec2e9949914ce465c29ed1351c5914a62dd82850ff632cc3f291cf308a14a44f791351492140c28445298b760a143fd87e5239e611427986310fd247d4916831b0d0a14a429382430a825dcc4ef81c30a0e49e401145298b760a1431891f50636609a293cf012932470c67d852106a65b7a287c4cd091e143c180944110161edc2938a6110de29ba293c4cd091e143c180944110161edc31492dd0abe149c9b88a1a8a4f1334247850f06023374525450f940e143c18889be8a1f1a2c32886d322be52e483f4023804628da10fc5b709ee541cab7880d0c26244a011c023043e27844fb850f018e334c51d450f947616dc51e89f7060e5ccc51889af04120a144d0850f143a28bc30995328047087c51e802314721b3451b94130a3b27dc063840f84fa0352011c21f147a27844fb8a37004626ba10fca31088e28da011c01d004507e66c2821e80471924063820b063a1a0c1818297093207e42078a3500463452207c3030b7609f4be2900083f316ec13e85d70bd6179435d86b9143a28d46fb90f70ace07e420798c68a1f143c50e8a2f08030ecc26187e4803b00742ea89a114390076518973309e6147419985ed00560a142dd953d0fce1cf4bf082d913c211ac5178209060602241168001014e143c46485cd00d613bc201801d080114762af8567293228d2284ca31088f27dc2238285135d111e26c881b0a12031c2238a3b0d4e1b542db87c90ba661d43fd80010abe4dc4a4c8dff2571142626c881b0e8e174c35382330a12278419389af13ee126419093250dae070cb6c450993ee136440f877100ce26ba26cc6a709b238b4c6144d989b2031c19089f689b3174c275825109b2148451d8a1d0b6e497451744eb8d4e38b226cc6850a421d22223c4d9146a1f242e9851d0abe15845199393248627dc2238001135e13ac284980c8a3b1f243e985d32a4a1fac000836d135e16ec27585f70a13287421f83c71c61) (ReplayFast.packedGroup 6 0x37c406857f2122298206fc63f0baa16e43e485f70abe2ce2006c117000e081c0a6848f004216e428386390812492c40d87c9058207ac1dd85d50f1e106406f841706de01443c283dd102e1b8c1f5857f001a133c07e414d800e053451884ff08de13620a6c11708ce001c00e806124be0eec2dc9271147e0cb456e8785239e203412792ac822f007403083d308ae001c1038a750daa092c33f8e4907422812030c117003a001c2ea8207140a01843c487e51ade26f2030c11700c2053c12580c30d0e007400385d5040e053453387fd02d628ea0a6c63d0cf20eec2f2978706da105c279814d03c62b920a7c5b9000e157cba3811700c200744768a3b0fce496412593751491045e00e8007040e045c0a7814d87a6115c27891a7029a00820a7c8ed00c1053627d82e4822f081c003801d07a6115c279867d09e238f4134821d285d018608b801d00c2081c53884f305ce0744523411787a6115c030801d000e081c08b82690cfa13cc1e993ed101a350c10e411780c20074134850d147620b45244061ac3a007603080070d16081c00e824b022e222c2b5833f05ca13cc1d440e3af66038a08bc68b0496045c416868b049613dc0a789fd14665ecc0a680c6829f1a2c12585d5082a1efc34584d50495045e345824b077617545208f1b0f7e263c19f8a2e80c3007408b868b000e0eec2ea82070496018452e8f1b0f621efc52384f7075e4dd428a846314721324323850d23f9018650185d50b7214ac03087c90bee5efc2af92b92932038a030c68b0496280c3d880612f66031c52384f70299018651c9375148d007608b801d07aa280a00ec01d022e121c003868b0496053c93880070d16092c44597490fca473c0308a3d08ce16e41dd82070f1217542b58d6b02a6105a0a7cf2914c1007600e814f0d36045c3458007040e0f4c22b824b0432527c7268e490a1a291c2798007040e28e49ba821d0f610866539867f1c920e84501401d829e1a6c003820707a6007422b821907a6115c103868b049639247268007140e4b2c159806084331a2c125869b060238344ce84cd13ee27e427b91af18e608da00ec14f040e0f4c22b801d04310e8603384ff0567087440d401d8d16092c34d83011c1a527c4ce84cd046e31cc28e801d135d08de2868022829f045c00385d5040e0f4c11b84570566053c1d08e0d0d16092c8cf833f1e2d053e2ea83a11c1a1a2c1258285029e4d64a4b8bb52211053e345824b09e6053a1d0c3e30dae4e7453089bf09720a141ac83a087c71a9c36b91aa856708dc08b82b307ab29cc00789ba8567045c15983d5041226ea1eac6830d16092c1e98457022e001c2ea82070b72291c71e886909ee28e428691a685670c5c4f64237822e001c10383d3056608dc22b91a6846f08dc1e9868b049614341a442b3800e27e427b89fa846f281c9398a03140e18c42dc87e30812206c1ba87c930e6157c2b3949913fd08ae342816a843b0eec2ea85b90f0a1e3c3e487d707be434c11b83b284331a2c159824a822f08ac938868b049608ac08b80070776175410385b904320874007806710361e143c7845b07bd0876063868b04961a1410e8a6114960ea42b08a690c7e17a41f187b126ea0f460b58a3c875316e422e9886843b0eec345824b0baa3c6ca174219822e1a2c0a6824a822f27ec10e80070776175410383d308ae08644fe83a9140e3c6c08b43a98d9a1b1c3508e0d075237e42af856f13fe22fc28689f684330f4c22b821d000e0eec2ea82070b72086436686c70d4238341d48df90abe13cc4fc868107a21ec43c2878f0f920f7c86985fb046e34221e8c50d209108660038207140e19fc1dd85d50b72045c3c287c91a120f7c1d982191351045e08b89f8868f4874063421d843a0d1c96583d3040e115c1e8868502d614421e8d1af0d2e469a1a3c6cd068e25ac1ba8016868f1b34a60421d840e0f4c10e8457085d08761a3869d0d2e17242ca868b000e0eec2ea82070b720f4c22b824b1c9a39248ac83d1050a2c7400b87e72e4e1f6c10e8ee887a326fc27f83a4879315841ea43a58baa26fc033881b0f1e1f2420b987306da157cbc3865e87430f4c79c9727221d0d1e345824b03da0ace0039271044a20040a789be844b26c40078a4a83db1b3436390b6800f001c5148225145607b4516822b8d8e1b3410383d308ae42aa0f6c34713e9001e10385b9000e28b411589df03da031c19188a710361f24bdf89f483db001c51682070b720acc0f69872800f001c115c225145644d450f8a1d105a0312003c9f50456031c4ef82070b725efc3f28743000e070c18e83d3066a49e450e802b08ae2884266916a84572884bd98a1d105a287a112c9f5044a0d1c516822b0bae5ccc071422b93ea081c1158a290c525a7c4d6436b8f92042a1a3c00f13590ace2af8567293228920f6c1ed0fc908ae34583d309e20f4c22b8a2104561a2c36a88f4845723b4112868b040e0f4c22b8a2109e228748d3822789ea287a112c4f3040e287c0e88a20840f0f4c7b541eda39e019c4fa41cb94122bcc50940ad8336142400785d31362269c2818465015a0ee4b7b40ad863e148400789b701ae066c2f7833100ce205c92c86a7015a00849858045135626f434281cb2d5e48a4921855f2ed6197a0e5c0d70bde0cc4119841f08a611540f6837f1e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x42cc24981230e2a1be405583d3216e3a9435b808d150a035c15490412c2a0a5c82f40ab807e187c0058dc7028a3ebc081906d012642b409e90b30172124c09190a50e3a02fc3d4909b097e15a400090b71d4a02ac35b8ae0820342d4924839681733ebc09290b281270384005803f1b8e019485b86b70cc61b5a01fc17f001704540bc80e10172045415282a90126371c8428101208241b401f8193216607ac856813d0242123c17a93a721360d64bfb8051072a417c924801b247e1bb40a187a700160a4c3978513047e12e40dd412183d6064c09f82c5000a0b0c234802126b203bc29196790a72255485a8bd7213619542488cd482030404152906c822b02e407082a5012603dc7d790852fee417c4c5906c82030794154904081ef040407040dd8c36188c26040b9a0d205e407b809301ba095405c40f7870e41a206ecd0d01ee03740b4933d2291024e07080930203051c170409381c241a4152809328ea038483482a52a321b5a049c0e1216e3bbc0b48093054a05e47ed8147023e483c81940f79d1205a47e440e192e605e407580f701c24d2459b81f31e9e040c0bf818102423e2c6fd871b0eb6040425f80210a26069497995ef111a3df440483f72872035c6be410192e605e407580f701c24d2459b81f31e9e040c090871b0eb606046fd817f1f164bccaf781251efa223440484231afa0fda070c97302f203dc075816526922cdc0708e8881ef25cc0758e991eb605e47d280f726922cda07bc113014e25cc070c1811bf6124c8c740dd9d123afc74c8ed913163b2a047c0931f0e023c5988fcc81b70384b044093a0fe087406e907f011e3f340809019022a036c07b80eb01e2005c7998ed50432457c09b839f0276101c2059151275a453c0ad87150e321be438280932c4e09ccb04415b8202406410c915f011e3f3409b94668277023c8458fcc822b57a483f4101a2c241fc06e847f22be05dc010851322c9037670c83d6811f41fc0978171203203748af820722ca05e479982231f0e45841189159011e1cb4813408f9f0e04048af813b011e0454384871f02b60b8c0ae42318a260082111c20722ca03748af80210a260876585915881bb04bc103817102f203747c3821988fe458206ed49d20320404799808f05f2459476a902701ba054c01184fb09ea14920aec15d02a613d4011420782fa41fa07ec06b2f1903662998c6e81071a1c34286d50d121a1418c84d680f74dc410c836900f6188c2448689040e13bca51899280f7086410384ef0b960da4ac2937123da0f1c06c808300f606f42c0806f09c2349414e829501fa17ac1658215063103f606c808300f64dc42e583692b0a16040378207043213846438e1e81b30da42e593712b0a04e4bf796250432081c27791ed078e06f406c82a3043a01fc1c783b7075615d49e596450f0210d4b57843701fa0bf42f58f1f0d9e57bc00b8ee11a7e41fc063936b04723dbc13d819521da482210ec3690b964dc4ac281392fde086402b80b3053a19c40e44139876a115402b40d9a3da06f410c820709de172c1b4958526e20f1cbf79625027203a49f580d9075615d49e587811342349421a96af01fa1b3c14a8183002e00bc11c80c682730da42e597ef2c4a47b40de8219040e13bcac29371078e087403f838f076e0eac2ba93cb0f0204e469284352d5e10dc07e8ee1052a17ac78f802f0d9e031c00b8ea124123dba10ec3690b965fbc8f681bd2b0a015c0598059085a072210cc5cb06d256149b88219076a115408e80568433081c23f847909de172c1b4958526e247b4bf7811d05520a9c10c889d043a1a1c2158a8a843b0da4103847f23da172cac297ef023a4dc427782a9043253cc44e4219ac4a0f1cad293cb2c8a31e42ba82fd086e17ac367805321fa41fa103c5cb06d256149b883c708064af407a83b52b4a1604270811d091907ae162806483c7180414f415382a6077e19f802083a31a1c176415382a6031c0628a57056e2794010833103be1b544fd82311bc5054e5288a57056e279412585b7096a27ea0a7c1df1c590536aac84ef1c1a544a060c11702ae128c1de814f061229e40608b7b2d520c8c30986050c1a1854b9d40c1822e053c1848aaf14f2175c17190fd0602128c1e98157029a03041a086cd1cce105413c87b10a1a627400c414f822e053c11d81530bae174c07685d50ba22cec0c28b291ada2cca0a9c117029e08ec0ab8b35047e26320a7c3bd02ae11342518aaf095229e20a6c20b0bae0ef40ab851f052235ea08bc3751401042e1bd8765306903f693283fb00e901869b284ef06d2237436b401d8abe15ac9ea400d865202dc8f340078b72081c00385d5003a018400680fd021629cc503862926e612bc406836b14d1042e92f80de81fb17542dc8a7514e22924318926b10361f242fb856714ce042c50240df844a27e2006c061000e17541038117001a132426d80df004213fc1f586032641037e33e83bb0baa16e452b8a3d09f60a3c07e93210a2a35ac534836d0c0a1efc2af863f27621f5c3c787c9068d003608b83d308ae018400e8007040e003452b80df09e613ec21983d081bf295c1dd85b901fa037c51e864108ce0d6c0a6880d161a1a4a0a6c4670b721e1419640fd877617542dc84170f161e243c186e30fca0f7c34985fd044626fa06fc37314d2) (q (ReplayFast.packedGroup 6 0x4adc08f9204804b5564353801100c2544a00ec011148a0094523804514961a1c00e8a490b9a031419f8a2f0c6a13340a68a41111623f450f804386b20f1c2f592bd006b107c201401d808a292c343801d006a28ba00eca45004a291c31489b102a600743fc86e3120e27e2012ca45136200940218a4a804b02bc9b289b113f200940478143267e0c62057c9b1148a00440578a1f01be175406186cd13f2054c5248025050a11147cd862d14820da48f681bd091a51b408e81d4815f01144d08a4a808b29144d88043801e27e2012c30106225564524401da5ba21bc2af93711481004600e84ef004a004405e8a4a804b00740088a4b0d0e13bc21682db08f20a541588319065212cc0218bab03de06ac2e580710879007600884ef004a0114057801d02620b6c23886d52d3900760a98a7314de1a2400e830f02e70f5c51e40af89de02bc05ec6d9008102be012863d06b602dc05783012da902be2778025008a18f41ad8463015e11c405e82050b8a08cc09f847928aa203439f81a1045102f6119813f1372175cbcc9020815f031cbdd9435017a0c040aa84f309ce49844078190801b0034098404589de26f40088a7502a60cfc5028a6d14760a149b389a114561184c5040258022054c277802514ea011401180af14e22684515897d14d902be00884ef004a29d4022802313de26f410489a1145662843d88a6d077e1a049b385d51a123e3c52f93c714cd0116277802500220cfc53a40258022054c277804502e600940578b0d137e29cc51685c504125104a9988050c26130c53740af804a05cc0228153015e17141858197004613d40d29441099a4f5a0d2c02302a63364514419784120c2c2e284672f66031c0cb8c631451065ebd980c70a1a191c3149441101a202c3e999030f6e5fb42e785e5144a3cf451340af804a05cc0228153137626b431480af135e065c4dc40af8c520c3c490855f26e25032012c02511da02ba0cbc21f01c502be0b980450d0200440a984ef161a26fc51685c504120efc53785d528aa07fca99402582e601140a984ef07a6008c27a8465032e2034402880f0e7e1f2494c86e5075e1f7c4d685910b0e162c1e2830b106620dc4d689f5004a635c5138285015e54f4c06970103ce112ca424197a1fa06420b9c0450022269c4f889df067e008cc509261101e1f744ed408381c6008a022c011008a054c4d08a730a1e28f404183d682b326844df414f934227c2022c4ef002205944d08045066212f2022c2db0c860dc4164401182b200440a9804513c626c489a8a2f029e2dcc522414f862227e2022c0450d4e13bc36a8142808b053c0ac8011008a269c2e2925d13be05944f3862d2786066c0114045829e05640a984f9226a5c841928301008a060451b414f82b200440a98173034a031c0a784f9032e27b4a1b815504b605ba0cbc5c524ba13e431886291176065c9fc85d902aa50dc4ef874d0045053e0d280c70d4e278c52383250c6218a49fe880b100a1edc8e796ef1486053c96341a582a61a9c2f081a513c6291c318862927fa20148e7853d0d5106962f084f9032e27b40d28603318a485a0d2c5e1032e4f0c89a8a38832f18a47d487fe82e726c44dd89a7117605a689a89ae82b313bc53684ef137a003c50240458ba644d41959789088d00460a984ef008a292427c89bd0412216442e82e30d4e0f4c0b481730022294c093881724c21b9439f91e905d60ba40ac8617054213941e185870dee635cb2c822f03660c64047940f0da505ce2778045063e28120b4c4ef05c643f2022c16902e6054c02284f902d20b8c27790fd05c606040118191100a473c1bd80c7033627d20c8d455191a26e20c0c63908ca4ef440286930b0a161cb7b41738d4e26c450f830b051a515440291cf0336148471692c7148505a6277816913620fa44fc416985c643f44474165a78e01ea0aec4ef2541056e50c800714d905162ae96df0aad0106a098142807700ec34f85950d46051402083330c920a5c3618017005e04fa0a2d39d0d0a190c16d941100ca4cb484f82cd02f642da020c03b0d460104017833102870a5c09f8016808300ec1988297074e005c73391b909f212b201dc69f0b2a4de49ce8685026e5b34020803b142e27cc50a89ab035a286a020c68507ae3c9c01d80c50d0a4e7409b86a3062e008c9bc814306920894416917d008229ca0a1c6a3062e280453789eb063e45f209fc0c706ea0df408b413b853e4d1a01dd0b71e4e1a7c351831726f2166c577859522fa46ac09d8ceb1e76214401d413b82e6002a09bc643282201945d54125830a0dda091c3072f3d00fe01f936a8243066c44140e586be039208ac4f905e1040e34484b682031a14474403d8b9a00f207bc5051001038630f82be817f0c3412040b9862614da055c2d322f5024e26f84e100ad0236ac397211c4d0216c428a72807f00fc1868309161100fe54e831517c9002eb12800b01ee3faa01dd505005d002e070803f20d20a9401d8197001500ee046803f20da024c856813d01c2002c6e381911f5e040c85980b90926048c85287191d4a00ec0e3909b015602141da95d7020102ae077819108be101c002843a811b00fc04990ad1b8e002c30f8145032e02e4852808d038e12fa046c03f01c2187c0058dc7028a3ebc081906d012642b409e9069032e) (ReplayFast.packedGroup 6 0x285c142802b099a43cc14b857b259e5f84907826b13ba1a6c1819146809b054c27a937525321ee402693c102dd013657e81528007054c001828f26ea49845298afd14dd000e08b815309ea085c31c86ad103e1dc4aac8301068a085c0a980032ab20c042328a53022e18e40c184f50d5a014400e84cb099e207c3b887a1009a0a0c13f86ed0eb61b5c32882d50685000e10b86390306054c27a86ad103e1dc42328a530f42013437283d30dae045c022848f09360db400e800f2ab201441808e33045e04fc141827f0a360e4c97884070006144436f91750cd61eca117d1f10d59085e4df811714de0a140228011040743d42bd920f2109060e9b28041051e045c020804502a64dd49308a5314de26fc2248285045e45ca093c58b0fbd045e022812702a6280408b820313e64dd49308a531342281a093c9a9041208144ed9827018d045e4d48a010b761a040228153022e1d8c5298a070c925564180831713b65e6cbf189f5077e17543794117b16e011409389db1a720c5c08b981c824f1e842e68a01008a054c2478011024e281c01581ed029a280c4fe8635099a51bc47e856b31160db41ac917713ea36fc95e412780224d942e689a9140216ec0a984f5008a1a1435386390ba6049c36b947f0e8e190c16d95052db24d0c1dc83bf05ae047c0e1829913ea4adc3e6909f0992031cb7481a1042d01160a9818309fa0114529926126ea0a444d489f30b9a0044aac93e10602276c09382090e7e1d1c3e48331018e280408b85bb2d2e1e1c1d994888523054c022818314a649849ba82930306054c0228a5324c24dd40078a150522173435283010c7213f4356881f0ee20cc43ea80c6852700744d540519042003c427404d80a20134250424f82a64d9412742918306054c0228a5324c24dd43538011051f07fc50a4045808a060e0c183351495060e19a83310306281c4df80c704ea0a5c11d4183866a281c4df8331018e09d4102815309ea0e9c53782970bae022450d832713e2626c1258a2d030643ac34d9118830709d40c190570c8616ec2eb827505b64c140e193250e8a1b9c39e87f1045a10fcbdf428da82211c4216427baab206e213cc68508ed09ce27d84f7198109ae84295b126b107060e09162811701dc04582df18920b1c0dc42698a4e0492131c2630d3663d428990ea84c70d2c888425b8ac221ea127c41b190906ee03b830315f206ec55b84451585092e18185d5088a0a141f8980c848328dc11fc5091479079601d868503ca07da11ec2971a0a08ee36b801684731a942e68456846f00bc85d4231a3861e24c26422fa59e005a114c52119f61442113cbdf258e3042111c27700e5087e5478a910b9a4af210ec4cd0249086642a9070842b1b5c0474213a8260f62108c31f064201ca103ca45001e26c2101c00713e507fe50d89f3001e26aa0f9c4f7214d074ec1582d70796084401b40c3a1fa030a023c6910d26181c3048589008e0bba0bcc4350b56190c16d842d059a4d7c0e9855308720f3c02c406d828205e40bd896502fa10d42d581f30c8604acb6c935f03a6154c03641f385ea4b920f7c125002d009e013807283d727d400c8c0483d300645a7400b80163c620e6c39f2d7105460a886712cc101b60e6806d00ae03ac21c41e786ba10b20f2c66303ab19bc21041c782ae25b481a41c19cf60fbc63641bb889238920dccfed02a506ce5068007148906b68ff81c0827301a409c92a0834b38b44d084fb044d06862f780e4832f0ffc321842b0cf1064600884f0804b327c08282750049056619d907680b703e4585805a820b2ef460684f918310096a38802481ff16bc10a821303d1039e2f085d9018e149c4ff40df837226a2061c319011d02f627b8364816308441f9826304d502be56a8c54815b085414d4067a57256dc0b7406180c2326427a8c8e80c313ec27b8cbe804b2d9c27a8b5e803b26e401289bf003a01840a98067135a175422280ad068202bc1ac84b9137602c4b6e89bc81630d04316852f18d2157cc6f865e815f26b40a9801d002202bc4de862d28ba02c426493a7135d02be0a98025137e00449b295590d9a38344dd93a7111626ba056c067135a054c0308025137e0074008836926e2157c0a689bd26ce397c6b587e7099249649d398a1135d01a69b883690b964a8420183b52985019e012815880c300944df801d02a613dcbf34025803a009427c8152804b26e400e8011004a26f49b3806100ce26ec0b2925d1359019e9b8855f23da174c31898450c52206c40c87c90f6e17dc9da843f08d64a840de806a80c326e401289bd26ce174c1a08061137618c4c22856b232e0c0429840618682054c01289bd0c5a26e49b3801d2ada49744d788d7135a119c26d863730ce26da012c9b90ba61a9c00886850b9a556418080250682018430186090c561aa44dd881b102e4f843e491e9134e26a40a9831f28fa0ba406382030b22019c4d683c70479019e77a9887088a197c2f483a480c3004400e89b926ca556401280611dea0d042e9882110460f4c03389bb308a1f142b5945b1a52206c1ac813d07361f249d385f70bf203fc4d78f1701ce2a6c034406793723bd42e6801102a626a4033881b0f924f84bc9855f2fa2621c06380ad135901861a0868509920414a2d8153135e26ec5ef86390cc619bc40c80650f3a))) (q (ReplayFast.packedGroup 6 0x494c6954079800602ec184807881771b5c0588003128e2e4c5c684f904ee01cc5c686850c860b6c19885272eba5b640328bd7044e090c0e1855f185901e6058800300f23114c3f81151b66013c26e82290dbd01e636b80b10d0a01e405d846707fd01e600181570dae1a14082804f132a144440b807926c609a4113407980061a145bd8c1900f217bc0768bf90b9a0f1c165820d019d02ee05880bb2eba2dea05dc003022a0c6c91740b18006077c0af8e6711c61b5a044cd71000501c634280bb016a17341a74067a6ca5c9a02ec6850339014601980310d0a5894b7a80952ea244fc040810f057254540e2404f8006055c0e39016809b05d49464003809a000c3428173000600e401183172ab2000451b89a1000d0136353800300720902022c6d7074d010e14b81ee80831f2449885c080131e6c3ce925910321f7c2c5874e8007123c342815300060c6c027804113f211940218a070012280c50085d317be205c92c904913e61734aac8317025a031ca82842d05b65b643218527023e11a40e189ff00ba074c2f784d08013010c5e88008808700240208153091e1a143668a0114060d2431a84cd0b9a00440a689fd311623f402189f4801301044fc80030636054c247804525b627fc31d804d1406133400489f50bd65b32026c2ff140101160208003063655dc5038685025a031c29380e713b618e44fc8465009e054c24796f704a20ef440c881d0f3a53dc3b684cd049d010602780030636123c022804d0082050c00b8067246a144402890ba80cf02c414280cc80a3050c1198153119660449798ef101f2477c07591af1e862bfc1bf4041808201360268045009e000c18d8153091e0144038812d018e02c40668225050a003c4f8820900ce035c290970714d2174406f8089051d037e09680c70bde1a142e680e5019f016421640cd94de0c7c4f540b181be26fa038c051009a011402780030636054c24786851a72031c09f8321137e292c53785bb040a175c0448a1b0b9a019c1e380710bfa10fc05891e7250e0404165869b29665c94b2280cd2486033a066c17720bd02c605b813080e3123c0278045009a014469c813f0006031c1908a6f137e081403381530bae292c0448a1b02620c6c3f3873d00e202dc1e385cd0d0a479c1658425045901c63f3873d02a6031c53785d7009e292c09f89bf040a022450d848f00ce0f1c20385cd00060c6c0988685016e479c1658301045a10a4133970080cf26fc2dd8a4b02a614445168e030801014636b804d809e01340a986cd02de291c4dd84650b760a144d08a292ae60eca027c153091e0692026c153099a19440228003091e01442e485cd0d321b5c02780670af201c40158a45009a2852038d11506764572027c6d70d3217243428645240612ec032804f08d257bc4d0888680a3000c022831b091e2f44028920300e20334238968e80e32f4400180512406118c32285e502a6011418d80b12d1e01c2058c4cd0c6a1a6c9e087bd0f3a1edc24d836d0aaa157cb86865c80e3000c0a984cd008a1a140388527008a054c266813f20b901c64d092030636054caf781b500e2031c09f831d220e12144f540718d0a02c4a73805880a32f44028831705b211a42478003008a03340a984cd06361a144d0838d022e02c40384117808a000c063813f063a440c121837313bd02c62f680b0819b0c6c342802b13d60c7406385ed01620b64038c8c900b101465e886a500a211c416c405182a6000c02284cd17a2013c02d89a100a20cec13d915280a309ec883404f82b24172022c48f009e011400186d70af6483cb5a829706361a1432185272a0a10b4b6c82db0eba4d7c126812b03e2095412b970b059e144406680510d321a5c0f2405184ae073c03882ca809f0a5cbf080450d9a0a5c13881530d0a2684027816f148e26ec4f68a290b760824099852714c9013e02286cd0af6483cb5a8649052e17b4001831b0d0a149c962804f00a20fd42e4869700ce42d2027c2d908c60114b5a86cd0d0a000c18d82970a4e054c26686351192268402784f30c92123c2bd84e3241e17b408f8193093a1e7c3ca87d30fee045c1269519272e070c34c83cb036601340e541178bda0b4415d865d04de06c40334051a4ae07f4bf4404580060c6c02296cd00a24d949674051852e123c02880032d6a01142bd920f022e0c6c06b84370b5e5b5c24781cf059e04aca8284e32731045e02881830702045a0c1d6b5052e14841c44117a48615ec907868506a60de421692c52192019c85e40519c5a144493e91af26ca06e2022c57b241e0a5c001831b091e17b42f485ef2d6a0974288927d0716125c0cf8a1f145a289c0aa93628007000c4fc8045040e292a022c00313f226c40228153091e2914015828500a21b3452384cd042e43ca028c48f000629140158153008a0f648bc839d099a18f45234003808a123c0c180030d9a014408b94b90022421208bc18300061b342478045022e0134028820302de054c26682170306000c366848f008a045c0268051040605bc342815309ea13348ba86b505861ae44dc85cd21e604fc05897e113d60c0c8a3869b1342289c02c951329ce296c48c8a6284071b340a9802b045e3c5c0088285040508be10b90f3050a0a4a10bc57b241e420a028c1170306000c366804d008a054c24789ab142a) (q (ReplayFast.packedGroup 6 0x17e002800b0006017c4b996c32659017e002800b0006006e34d80672665001600582a5000a006c0f6847f0759006e0728296800b002c00180050dae00bc01d847f1bf213bc9674005854a0aa4b5a80050d3611fc33b867b0c7e4c1c24197c0800b0a94154803b0d3203ac213822b2d6a0a5c342861f021253f400288ef08d214ec9ac93070a225cd40d080368017002c00b88750035013e0b580208037002c82f800b00360d8c11d401b8016005c00d80030d0a21d474e8c71009e00ac3238064809f077c027905f0e5a00a2027c6850d72417c34b84ef07f1006e00d8027800650ec5c68309155d006e0059057001621d400b400b809e017c001943b0016006c2068157095a009c047807912d600bca5a4079800650ec03c4027804e013c02f8003003650ec005840d02ae12b434d808900f333fc18f80788113589419b97e904ca0aec6b2401b809e017c54e827500e6000ca1d801b00f30cc419c401b804e013c02f8a9d04ea01cc001943b2c4a0c6c19e826503320aec10c400b8006013c013805f2876589401d8079153a23345e18bcf050609fc13a8d5300e6002cb0480910e061b345f38089063609940cc82bb0035022627c90b3210a294c0ca86e51f5e145c0e6851880f300ec027802700be589406684ad00f20cc48424079863e33fc4b5809080bf000c9478feb00062e349478003155e0c24206404f8006013c03c8089014e02c40ab8b870202037c0018079004e029c02780892c4a0cc40cf809f005e017c35040b1804e000c053872d009e01e404496250d0a2e143c980b1011e0a34001802f1df902c655485bb00061e4c60d80b10abe037c19b896b13425ecc0cf8c2117fa303427984cd1ad502c634d907c814f013c03c8089004e02ec01d8003004e589402780790112024436680b10d0a055c5468b930b76029c20f96bd01ea17bc2f494c31ca22e04121836717121072053c04f000601e401d80b1004e589404480910d9a055c5c984f9151a0a1c14088b1115a08cc07b90b31af2033c5c0866b0602142c0fb4089800612b40ab8223151901e67f580db004e013c0019625014e1cb47f880b10d36022406f80e700f1037e34d868503ce1b5a044c69b01be02c454685bb02022e4c2e984f9094e03b43c285f52fa60222080c96b13425ecc5c78b8112fa2e0a076ca8d0b76174c27c93631bba129c5c18b7f0f92621c5c0850b19dd037e00180df14f201cc073c3091fc5037e0588277151a01e455a92cd0215036e013804f000612b45c28793081a02ee60d96250d0a00ec04886cd184a174c16d83310a4e5d743ae8643085a0b5c0cf8c1d020a303423185110be617bc1b6841f059d024601d800301be1b5a044c4ef16fd013e013804f050a000cb128ff101120c140668fe3095a024457586cd066e00bc0cf4091863e0cc47f24089850a02247f8827d01ce01cc6a98feb06020cec34b8fe501760cdc550404f84fa0a1401386850112013c20f809101ce01cc2f785ed152203dc5504091800603d4b5e8685083e10fc1428157095a17bc2f685e9298639445658aeb15ce0d9c27f831f1dea096c1a0404f850a000c04480272c4a013c01d809102ae12b406d86cd01bf0cdc02f819f005e1a9206dc2850006055c43c8877060a00ec145827d05121b5c067c03b0006002c6bc90a501b619ac336844b04321c0c3b990ac812300ec13e82852c4a1a140398d79214a11142248a91151e087c4d085ef0b9a424c1e6834d07621b5c1a7820d2c7a19ac0028244809f0a14044827d009e1a6c34b809101ce01cc05d8aa113425ecc5488d9d152502ee34280f7152217bcaac83f88123000c142830502ae2df42249559157502267338ae3152e077c05d404fa1560a140278a9708924d94547404f850a000c0ab80cf08924d9455d4027809e000c0448027266635c415293471fe2055c19883d88113013c01380030112055c7f840898112024455440c1895a03046fa404f804e000c6b8804f151a009c048404f804e000c0278d710123000c99982a92465013e0018a9d04fa01cc9998d71054a0cc43d2402780061a144a3804f01be03b454e827d020241a408b84ef0296024401386d6822f013c06f80ed153a09f4080807306623592080c0730006251c34d82a50662006a076c003128e03b434d82a9247d03b602780df050a000c8e49559173d039e54a82851785037e0278003128e037c36680cd095a039422c906881cb104400140df809e000c4a386d7019a037c575831f01ca1a6c15482a501d6039c82040eb8d0a198c03240e7a0da12b43288685215a04f40db852717ae06a4573855f1999039618f8003095a0c14bd540df800612b44a3828519fe0c7c06f91c92ab2319206fc2a906621f82067cae3050a33b2066cd55000502ee001815f15ee150c0cd8acc809f000c058804f155e2a34554815700f21b5c55a84f902164d8c53c88e3154d01e65548aaf0d9a26845588aa512fa0cfc553404f816201e436689a1009e2e3c5c68b85170209dc4be844100e5013e3668003061202ec06689a1009e13dc0f540cd8d9a000c4a38685005e1ad48348479058502ee4d08003095a308460f8bfd2f6600ac60684fb099a3814017894480f302c400189470d0a1b5c03c84ad184a307c2e9864305b60cc4293975d2db201945eb8c1d020a30340e1855f258e) (ReplayFast.packedGroup 6 0x2ae0018bba8153000c52440a7800626f2051c0031475028600189ee813f000c502409b8006299a04cc003145502460018a6c8117000c5e340898006330a040c00314e901f60018d3c80f3000c5c8407580062dba038c003181101b60018b5280cf000c673405f8006305a02ec00319bd01460018cb4809f000c5bc404d8006312a025c0031a7501160018c42807b000c5f2403b8006340a01cc00319f900ce0018c228063000c697402d80063202014c0031745009e0018a5e803f000c278401b800643f2009d507101a1f243c785b709ee1114ab7921d0c2623e2005c003018500160018b83061a305a001c005064e000a002c00500060c5cabb91e72b0e02b436b40058252000e01c8005292e57bc34280130036002c0a0817101d2000c014842c8017002ca8280128037007c005c01b000a004c00595ef02f605fc0bc8013004e109c014c005292e57bc0a380e900261b1c542801b0042002c23c847b07fa022c8d34027800a05d4009800b00065144b2d80f1293a00b404c92f32af205741e094fc8007001400986c7150a006c001802100163b9c6fd84ef0115007e0028013292e57bc03695048037001426980138006001400d802f2ab2004a00dc01b000a57bca57801f0dae00a4018802702de5ccc0028021292e2ed4019826312be0492019c0050042002ca4b8bb52342087488540318036007c36b802900060014010800b292e2ed400c844522165ccc038402980060084030801909ee13ec56b8c0d1762092c18e973316a9007ea4f801b0042002c54291af26ca022a00dc003000a00840059497176a57bc34289a104761b5c00f803b0036035c2f7803125463cec8f780290b5e02a408d80748063000c0179369002500a6951983307ca013200dc6d7047a01141ec89370249002e00295ef15de06d44d096d3000a03e497994972bde259458596ab265a541432182cd0356427c198853503ad0016005801b03da2684025800b003626840ef86cd000a37e426d802b00c242ea002c00503124c54005401b80160014342803d0006006c002803b009e00c4019800b018a0144961805f0d3200a402e803b0d0a13cc9ac84db0cc62f6c54282fb01a50146002971900a2017e027801b007603140058003000a0a5c82f8b7b095a13e402ed06710c1014600d804f00a2417c300970a80a3006c00280c500a20624859812f003d01466fe800a809f006c062800502aa041c0b1809b009e01742d985cd00a210fc967905f19ee12ac5bd84ad077a13e427487b124c21e1452997d3042203044594051800a013c02e8051003600ec34c85c9020e058c04d80a30016059c21c4051803600ec002804f00ba1a642e680c50472022c852404f800a041c0b180a3227e006c01d800b01d60144027859508ae100c23d842680a3006c00585cf000a05542f782970456417c5bd84ad30860492027c01b018a002c002906726b1006e0058279003500f632184ec8037006c005803d08e2109a025c4ef08ad00f634d9411001500a600580050d0a18fc221401ba84a002e002801b0dae4c9c062801b0dae000c005802f000a00ec014847f21761a7401980310d0a4d9401e83a7009613dc27a8eab1eda02bc8c781a101ae3ecc0c380808097000c41f8eaa807b006c36b8003001600bc002802921761a1427c84fd07b200f4855808b1d56035c05589b4807b1b5c1ec8003005e00cc44b812108ad00a6005801b000600bc06286d721764d943428df9259e08ec1eb801f820a327c142844e8037000c005802f00361a6ca4f401b8006077c005802f000a00c401d80510d32006c706801f13421a1485290b300c2191cbd982fb052e07d4025905e803f006c4d093c92c7e0b6200dc00b00761a64002800303be00bc02880312382000c85989a126b249f482f94a508ae00ec2d185ed0d761dbc46084ad210a3c3c27b81e88017000c002800b0036077c4d0805f00520a5c2bd96b524fa17b4bd984e3009e007c8529079020e00f40dd8c48809f001400186850d2e0fd402e80668053017c0018005003626840ef800b009e417c3b3869708fe017435c95670051013eaac804e80e312b4682812512fa4a12027c05f0006001400d89a103be002c3428071004e01e4030807d0bda013c0b1810705f61ad4430407d88ae012c5be40799342115c001850d2f66303c0258ca908fe4292038c0030036268422b805f03be01c428697b30032012c0f984ac80e3000c002801b1342115c0ef805f00161a1401582350bda013c0b1810705f6019e35a8bd280bf3b9400d404f866e028200dc0050016000c01886850dae1a849b4825920fe046c01381630136006c027823b07ae33dc11a8020809f47fcb5a94a702920ab200dc0050006002c36b82593036046c0b1809b20fe009c23c86a10b3a16549b4803100fa06b4156868505720f5c16182bd004209bc14b82350475002eb7a975126d2043c16c86d6800b002c14b8005009e017c2f6801b01e601c200dc0050006002c00d804f20d2116402fc0030dae4da4b938d70809f002c002804f000641a435285cd2e4d013e005800504f2006e0018e7b05561f1a002c00b0d0a001402796b50006077c17386d726ca00ec0c5847f0d3a120c15482a5216214ec83886552d8242f2002c00b0006001402f801b052e000c342803b12e61a6436b85ed0731)))) (q (q (ReplayFast.packedGroup 6 0x21a01cc689005a4dc42e580390ae200f42a683510a920d6c05b82ca807b00e4016816f23da06f49b8855f06d2172c004803d008a046ca368151055d011600485cb23da0da49b8855f005a06f40b78039007a03fc0ec816105f900f63448301019e00f403580ff059617942f483a707b222ec021403d820651b431784c913d100e601691ed037a4dc40fd83690b0248e403d83b5075651b407e80ff03b202549268061031a014c06790ba805b4dec1eb868700521a1c02d4009815a00e40048091008a00b402582c7226a00f2016c02d001200c63238100805b011404880ad0072002401e89a12f6601440278473313d00260488009007a00b4022803913420084163804a801300e402e8465005a2684193804b0c72140c15b8009013a03143b680f0805b00b40aa805d00a200c4025850726fa00e2018c03900a2017403180ad09f6024419486490d1200b40aa98a10f5e1ed494c87270f724f040b7813f0962145c07384c9001a065c18080e108d205b401881130bca4f1c448814480c701440168155008a017401e80390a020efcabd87af24c22074031804b066a00b402e82d901c200c43a8931f01f1018e31c85df063e1ac2016c0ad007202f402583351342018c09f92db0059018e05e804b01ca00f406780911342014419a805d09ea0114c5082d90f5e1ed407092d90062068c031804e81cb02f4259804a817b024402e8639015a13f405e86ad103a1b9401c81150a2e00f41c180f0817b1a9c022831f026100b602e80f10062014405684fb007200b423280e51ebd011e02380bc827f504431e839d25b61a1c1618dff05b65b6423a8201037e509a05ec7bb017904c60989437007904f673d801a82770594288413388e20b0a098c04b008a0c84027412d982630146158c3b183e10c45fa412b819e005a094c01d021e1292092c6430199045e0678043099a076a00ec117024a007418982b7062226ac4d889bb27da201494c937502d1007618883130039049608b8301023f1a2417b80b70859045e1898000808f496437198b3075d008e90c80468037006c01140278b6e16d401340e38002281a065c5030301006e065800113f2281c24791bb013e006c0c040cb800226844fa81530142000450085b713f2006c66c40a1813e0006000809b819e002a02dc0cd0015000600580c5066a000402d80230136001c054809102a6595c04c84f7088a5ecc28680c722de09f4a4d90f681370c74071405b800e00040488153134203dc04c84fb088a175405483bf0026009c2da805b018e028404d80cb0abe17dc11887e4819702444d0809902a613ec22280a9077e03dc00980270142026c02d83a2814318ec1e44013a6e215bc2af801280b7147c2da9042800f020c0a9805b0186000418380cb2f66000418380c30106008c4d080a1000e000c149828521d215ec90790788197031c09f82972e890286041800102a60c1c4d089b9144e171466c8a4481070314005405b8016031400580c300021a1c35b86bd0666033c183813f052e43ac0ea905721ce016c28990e48027114404d400182a6004c000814e802700044f889eb014216dc4ef89e30026181c00d9532802716dc49080130105000605089eb0b6e032c4f6800113be49744f140cb814218a408b40018142032c121863713c6049440180008197047c4f385d3278e15bc4ee94190196008a08fc11f13c5049605089e309f227ac4b489ed023e05944f3411f814213e44b489ed0c5a55b41108022822f18c44f1810b8216054a065c21b13c500963648021286e49fc18094a1002e0094a50801701e603541ec8181024902be51c82e7019602bcb90802f19825c7467284f9022d02be5ad80af19ca045c27c8cc0815f02bc4d08adf192233041398fd0819702bc5dc8021061a032c5ad811f100a4a640908ce513423244c4f8cc08243082c19185e10d55032e0108121022e268464882d908c63304065811e82432ee4057802109e65ccc67284ff1922148466d85d90c6e267c60a4117815e339408b8bb90242201494c98d11981045e0578129102e1b8c08b41298d1233949638cdb0252149c5ad4129a82a3052090ca39023f02bc08bd45715bd043e92c86e306a9042686f818501a612b4a9895ae8093033c0ed4043819e010a014c4db018a504200ac3bd0e1e0122000cb9f13ba043c0848ba500522e6496b8b95044200040148109174a00545bf410f805204245d28ba10c6218a45cc8b9b021713e446b410997322e7c0148b9b16fe16dc4ee8b03101e1b9405e89a11729041e6e883d68077041c062803b15d5041e57580c5020d00ee612803b19e604243ee8d010016374440586290f6e0c9c1eb8cc50c6a1334858865b263a09b4168813a8213041c084800a820f309467f8285020d0426344828d216d041ebef801680c30184676849f1995035606980d4820b00f45d68bb7178618b42de8920805b02b401c802d00ba014421880308203119c1ad4005800a0c4c18280aa8007000c0c840f9800660a207bc00302b503ce00184bc81e3000c1c840ed80060e12075c0031939039e001896e81cb000c39d40df80064cea01fc003007d036e001926881af000c58640d380062a22067c0030db1033600186ce818b000c36a40c380060c62060c003156502ee0018b648163000c5ae40af8006338a056c0031a2d) (q (ReplayFast.packedGroup 6 0x280c4fc86310c52042a018c029000e0282014c029010100b60628007067e006a011c0cf004600c4016806701ae085401790bb09ea00ea018c0cf015e01f407684fd046e0852016c0cf0ba618c4016800501560c7c844923b0662207cbe180b0805b174c27e84cd21761314017808f060a022a011c05f009a01e45ef881724b2069c0194021866a008c19880c5064e0a5c00b8073004209dc5464029814e003c04f4023866a0b8c0414019850a00749a0880d0c5a01042c6956a8013192409240078492268400380c70052077c001800700122cb45a4801d0baa1114540864a8013000c2db80070012011c594400980060074016800909e60064a4f40098006002440786e50a2e1324001801d005a00244029299000e19240189285022e2d1c0938022805b16dc22284f71b7900a60038075000e02ec03680031b3a00c405840078006001c11980d30b6e399c13b827d155226840238aa4804f000c06985b70211004e1f0801e800f004c00380030bae033c018802b2f26047c2af83012041008e00e8009204220442af8771253619e2009c0131342000c0ef864906b6118c0388033018213dc98085bb08c1004e0018013226a00aa009c007019e268400181df226a004cbc9855f004e111401180eb09ee0222013c32f2a0a00640c4832a8047077c22e85fe802744d400180f7013202a4051844509ee0efc1c1801302aa009cbd7957a800f001c194813e800f31cc119942100060124021800701aa005c2db86291cce4a1449083d8804308cc207400d89a600ba004c01d1919001e32480da8007000c19f8003001a001c0668467091e04bc0648da51cc2463c23f8d8a800f000c89a800d019a000c2338009000e193c09784c1035e00bc04740078006119c004812f019203742858007056900360148003807e002401080351342008c197802d18263014c509261101e4f4c61a800317ea04b466e80f906020032016c009004600d41978649007e2684030801d00721a4c4029299005a05540274039801200e4a064023807e00d44d080610012008400d81af0096043c3dd8519004604140228076804702e40ab86070046139a025c009035e00fc0108c13171a4a3c01181a6808b000c5ec4035804200fc2278009006a29bc6708c45003a337402285bd0c5a4f4c0f0880517ce4a64ad7977701e500d6010803f089e002401a8181003a280418a8aae806b008401f844f0012304c51b801d025207743748321258e00d436f40459906000c693403f807e00243278c1f003a44d45e1804503a233fa022cced009620148e7812116c633ec0cd8cf9235a326201fccbf007e05bc0678009183e0074676804b101e1b94109986f19fd00fe0048c1f003a00fc0aa804b101e1c9416d8051178629140b68113055e0bcc5748bab238e0112028c009183e007401f815519da012c40291d90f962d8c028978503122c12028c00919fe113c068403f8012307c00e804b101a1d1c405803f0c92307c65f89a1066a3264030825f17860b6423480e119f21794b70814516c6070c2f1820b063a12b4123404f84c20d6a01fc009183e33b400e8cff018a113c0258805239e4764091803f1785012e0049341285633d4022c00318c900fea1b83d88073000c9fb403596b21484647402d89d256b41df8c8e800700b48f68039006a00f401f800308f20aa41618687042a059409d80611c29000e01c803d007e000c01a802d26e2157c004804500960f9cb12804f02ca01ec2f3843909e60142027c039007a00fc001802d26e2157c0048061009e01460288ced179e04d45784051801205bc3149441101620143db929925ba32fc05f8bb6809f013c0169371278e52ec0308039006a011402596250d0e38d409d84331c8a4ffc6bb404f807200d4022804b0586240c01e803923da06f402c80b300de030c14a404ba3da06f41b485cb080a03f42cc846b021a0442022c03d006a00e401693710b960ed41f7804500c206d4025805100aa0fd402740558d0e04ec6e5405180964dc41da803d008a117c07781b5005a01841f783e10072000c01a85a1026616948f681bd053a02940288511031e1ae409f4051818619a2025d371076a00f402281b51c2600b403083ef007247b40de81fb0b961604b238d25053a188c02885e5009501461af804f818604f2022d371076a00d4016836902ca011424494af058647840668dd0808b01ec2f3803d26e210fc00180350072172c31183f501860a5416e81c0807b47b40de937103f60da42e5803d29e21234311846b00b20edc03592a1080603d404b809300ae48e48288e12807b47b40de937103f6046c08e806b027100d61b485cb0c3601142d285af007a00d4950403d808a187c01c836926e247b401f804f055200f48f682a9037a0da49b885cb042a480c0e4889d076a4f2c02a404f8c5e157c004868f0992199c4f4816e808b187c8f681bd005a0da49b88045078e01ac08d946d076e199c8f08061295e012e06685112175011630d802d06d24dc48f685cb0596151c02282a90d1e199ca674045807200fc01e82150d7e1acca4f403da6e2198404740398072190c01c93c7005a4dc40b294bb0d1247b40de83690b96040c1ad806b01fe0764165803d054601a4238969d018a1aec0b0924c807b47b40de8039278e00b49b881652976040c0ec835b02c2) (ReplayFast.packedGroup 4 0x9c91a8c94801b000c0058007226a0c9c002868900120c04af7800d292e00945da815502e2005ca8280270a4e48d40298a85036a47da005c0c30009002600280c5000e030a002c005284a000c00a809a800b002c002864305b6503c00880c50d0e0b6419a80652a0a0024b6c8bd703ce1ae40c481ab20d2016406c834e8023190ca088dd100c9001600180150016033c008808f01da006c0028019099a00ac858401b819e002c083401981ae03b400288890045005617c811f2e4244d40038155019a0f64021936301e5002e00c82ad002a05f40b8817b24fe002c004c0c500120f6ca8c40198006051caf7949701d2483c16d8b0b019e04ac010808f0016037c17b91e5226a07e41b08234802b005494080c4802b000ca4b8021011a002a008c1df00b5003e5e58df88003000c000801b064e000400d80070052000400789f70036001c503802d028647941808034801f00c4000801b000e0074019820f047e49340aa8225002a07fc00789bf0022006401e8a60806700b40a14031805a050c000801b286e05840aa8253007200cc18080310abe001c344802d047e089400a81ff0232003c09b8084801f003c149403980660c0401880010036001c4fb8a07006b032c4fc40338002006c01691e5028500060169351226a0cfc07180010062))) (q (ReplayFast.packedGroup 2 0x190c03294108023002c94483270d1200240088137053606f49964011801a002c0039289226a00140048301005e005403f80b503c64cdc00840158016000c0038005005e003415b91350012006400b8015286e4b3485d40198af6078c27180fb1bf100560058155000a0c040069135000e00240178011802e) (q (ReplayFast.packedGroup 1 0x2c34491352512001c15b800d00220aa400a802f001e046c85b801f08f2004c1f68f01002e5ba4488803703b20d5c1c54017808603545b980f2802b) (ReplayFast.packedGroup 0 0x2001418080030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38637 : (runProg 6 (evenMask 217) (s38637,get4 s38637 0) p38637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h46 h64 h78 h79 h86 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s38637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7339 u46 46),(R u1 Z4 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4834 u78 78) u96 96) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1974,(R Z5602 u96 96),Z1974,Z1974⟩,⟨(R Z2885 u64 64),(R Z6478 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4174 u86 86) u120 120),(R Z7455 u16 16),(R u68 Z171 68)⟩,⟨Z1195,(R (R Z5065 u86 86) u109 109),Z1195,Z1195⟩,⟨(R u106 Z2177 106),(R Z5703 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6740,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4494,Z7667,(R u1 Z392 1)⟩,⟨Z1500,(R Z5182 u86 86),Z1500,Z1500⟩,⟨Z2412,(R Z5836 u109 109),Z2412,Z2412⟩,⟨Z3384,(R Z6916 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z740 79),(R Z4694 u120 120),(R Z7795 u64 64),(R u79 Z740 79)⟩,⟨Z1803,(R Z5510 u96 96),Z1803,Z1803⟩,⟨(R Z2717 u120 120),Z6138,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3671,Z7128,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z3977 u78 78) u86 86),(R Z7369 u64 64),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z4852 u78 78) u112 112),Z1088,Z1088⟩,⟨Z2008,(R (R Z5629 u96 96) u109 109),Z2008,Z2008⟩,⟨(R u121 Z2939 121),Z6606,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4238 u120 120),(R (R Z7473 u16 16) u64 64),(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),(R Z5114 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2215,(R Z5733 u112 112),Z2215,Z2215⟩,⟨(R Z3206 u122 122),(R Z6787 u16 16),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4542,(R Z7687 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨Z1562,Z5232,Z1562,Z1562⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5855,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R Z6970 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z756 79),Z4727,Z7834,(R u79 Z756 79)⟩,⟨(R u4 Z1837 4),Z5529,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),Z6222,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3722,Z7178,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4020 u78 78) u109 109),(R (R Z7407 u16 16) u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1141,(R (R Z4877 u78 78) u109 109),Z1141,Z1141⟩,⟨Z2032,(R (R Z5647 u96 96) u120 120),Z2032,Z2032⟩,⟨(R u121 Z3028 121),Z6661,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4390 u109 109),(R Z7511 u64 64),(R Z302 u15 15)⟩,⟨(R u91 Z1385 91),(R Z5133 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2238,(R Z5793 u109 109),Z2238,Z2238⟩,⟨Z3256,(R Z6828 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u68 Z577 68),Z4614,Z7733,(R u68 Z577 68)⟩,⟨(R Z1628 u64 64),(R Z5251 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2634,Z5958,Z2634,Z2634⟩,⟨Z3534,(R (R Z7033 u46 46) u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z913 u86 86),(R Z4770 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1887 53),(R Z5561 u109 109),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),(R Z6326 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3762,Z7249,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4046 u78 78),(R Z7431 u16 16),(R u4 Z152 4)⟩,⟨Z1167,(R Z4893 u78 78),Z1167,Z1167⟩,⟨(R (R Z2082 u112 112) u120 120),Z5679,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3083,(R (R Z6700 u46 46) u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4438 u96 96) u109 109),(R Z7642 u64 64),(R u4 Z341 4)⟩,⟨(R u90 Z1435 90),(R Z5164 u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u106 Z2284 106),(R Z5813 u120 120),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3327,Z6861,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z639 79),(R Z4662 u112 112),(R (R Z7765 u46 46) u64 64),(R u79 Z639 79)⟩,⟨(R u106 Z1743 106),(R (R Z5285 u109 109) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2667,Z6030,Z2667,Z2667⟩,⟨Z3594,(R Z7072 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z980 4),(R Z4817 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,Z5580,Z1952,Z1952⟩,⟨(R u53 Z2821 53),Z6390,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,(R Z7295 u16 16),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,Z7345,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z4838 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1982,(R Z5606 u96 96),Z1982,Z1982⟩,⟨(R u57 Z2918 57),(R Z6490 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z175,(R Z4182 u86 86),(R (R Z7460 u16 16) u64 64),Z175⟩,⟨Z1200,(R Z5071 u86 86),Z1200,Z1200⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5718 u112 112),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6760 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4510,(R Z7674 u46 46),(R u65 Z422 65)⟩,⟨Z1508,(R (R Z5188 u86 86) u120 120),Z1508,Z1508⟩,⟨Z2444,(R Z5840 u112 112),Z2444,Z2444⟩,⟨Z3412,Z6923,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),Z4702,(R Z7807 u64 64),(R u79 Z744 79)⟩,⟨Z1815,(R Z5515 u96 96),Z1815,Z1815⟩,⟨(R u53 Z2725 53),(R Z6166 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,Z7139,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3984 u78 78),Z7385,(R u65 Z27 65)⟩,⟨Z1098,(R Z4856 u78 78),Z1098,Z1098⟩,⟨Z2013,(R (R Z5633 u96 96) u112 112),Z2013,Z2013⟩,⟨(R u57 Z2947 57),Z6622,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z242,Z4246,(R Z7477 u16 16),Z242⟩,⟨(R u90 Z1331 90),(R (R (R Z5119 u86 86) u96 96) u109 109),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2221,(R Z5737 u112 112),Z2221,Z2221⟩,⟨(R Z3232 u64 64),(R Z6791 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4550,Z7692,(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1592 91),(R Z5236 u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5860,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z6980,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4755 u78 78) u86 86) u96 96),(R Z7838 u46 46),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z5535 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),Z6246,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3732,(R Z7192 u16 16),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4030 u78 78),(R Z7417 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1152,(R (R Z4881 u78 78) u109 109),Z1152,Z1152⟩,⟨Z2044,(R Z5651 u96 96),Z2044,Z2044⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6669 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z307 u15 15),Z4398,(R Z7556 u64 64),(R Z307 u15 15)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5137 u86 86),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2242,(R Z5797 u112 112),Z2242,Z2242⟩,⟨Z3261,Z6834,Z3261,Z3261⟩⟩,⟨⟨(R u68 Z586 68),(R Z4626 u109 109),(R Z7737 u46 46),(R u68 Z586 68)⟩,⟨Z1659,(R Z5260 u109 109),Z1659,Z1659⟩,⟨Z2645,Z5978,Z2645,Z2645⟩,⟨Z3543,Z7042,Z3543,Z3543⟩⟩,⟨⟨(R Z942 u27 27),(R Z4775 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1903 117),(R Z5565 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2784 117),(R Z6338 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3778,(R Z7253 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4138 u86 86) u96 96),(R Z7438 u16 16),(R u4 Z158 4)⟩,⟨Z1178,(R Z4897 u78 78),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5686 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3088,(R Z6710 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4454 u96 96) u120 120),(R Z7648 u46 46),(R u68 Z361 68)⟩,⟨Z1469,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1469,Z1469⟩,⟨(R Z2319 u46 46),(R (R Z5817 u109 109) u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3341,(R Z6873 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z660,(R Z4669 u112 112),(R Z7775 u64 64),Z660⟩,⟨(R u106 Z1755 106),(R Z5293 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2675,Z6050,Z2675,Z2675⟩,⟨Z3614,(R Z7079 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,Z5584,Z1961,Z1961⟩,⟨(R u117 Z2845 117),Z6422,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3828,(R Z7302 u16 16),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,Z7353,(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R Z4843 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1990,(R Z5620 u96 96),Z1990,Z1990⟩,⟨(R u57 Z2922 57),Z6536,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4202 u96 96),(R (R Z7464 u16 16) u46 46),(R u1 Z187 1)⟩,⟨Z1207,(R Z5104 u86 86),Z1207,Z1207⟩,⟨Z2194,Z5722,Z2194,Z2194⟩,⟨(R (R Z3181 u46 46) u64 64),Z6769,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4524 u109 109),(R Z7678 u46 46),(R Z436 u89 89)⟩,⟨Z1515,Z5223,Z1515,Z1515⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z5845 u112 112),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3418,(R Z6934 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z748 79),(R Z4711 u120 120),(R Z7817 u64 64),(R u79 Z748 79)⟩,⟨(R u4 Z1822 4),(R Z5519 u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3689,(R Z7159 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4004 u78 78),(R Z7392 u46 46),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z4869 u78 78) u112 112),Z1102,Z1102⟩,⟨Z2023,(R (R Z5637 u96 96) u112 112),Z2023,Z2023⟩,⟨(R u57 Z3000 57),Z6634,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z251,(R Z4371 u96 96),(R (R Z7482 u16 16) u64 64),Z251⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5124 u86 86) u96 96),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2225,Z5746,Z2225,Z2225⟩,⟨Z3237,(R Z6805 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z546,(R Z4593 u112 112),(R Z7719 u46 46),Z546⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z5241 u96 96),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2582,(R Z5865 u120 120),Z2582,Z2582⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩,⟨⟨(R Z859 u89 89),(R (R (R Z4760 u78 78) u86 86) u109 109),(R Z7842 u64 64),(R Z859 u89 89)⟩,⟨(R u68 Z1860 68),(R Z5551 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R Z6294 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3738,(R Z7199 u16 16),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4034 u78 78) u120 120),(R Z7421 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1158,Z1158⟩,⟨Z2055,Z5657,Z2055,Z2055⟩,⟨Z3052,(R Z6674 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R u79 Z321 79),Z4410,(R Z7587 u64 64),(R u79 Z321 79)⟩,⟨Z1394,(R Z5143 u86 86),Z1394,Z1394⟩,⟨Z2259,(R Z5801 u112 112),Z2259,Z2259⟩,⟨(R (R Z3312 u96 96) u120 120),Z6842,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4642 u109 109),(R Z7753 u64 64),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z5265,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z5998,Z2649,Z2649⟩,⟨Z3550,(R Z7053 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z956,(R Z4779 u78 78),Z956,Z956⟩,⟨(R Z1919 u109 109),(R Z5569 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2807 53),(R (R Z6348 u16 16) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3787,Z7275,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4143 u86 86),(R (R Z7443 u16 16) u64 64),(R u68 Z163 68)⟩,⟨Z1182,(R Z4901 u78 78),Z1182,Z1182⟩,⟨(R u106 Z2163 106),(R Z5692 u112 112),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3098,Z6719,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z371 68),(R Z4462 u96 96),Z7654,(R u68 Z371 68)⟩,⟨Z1473,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1473,Z1473⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5821 u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3355,(R Z6882 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z732 79),Z4674,Z7785,(R u79 Z732 79)⟩,⟨Z1773,(R Z5297 u112 112),Z1773,Z1773⟩,⟨Z2695,Z6078,Z2695,Z2695⟩,⟨Z3619,Z7109,Z3619,Z3619⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4825 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5589 u96 96),Z1966,Z1966⟩,⟨Z2869,(R Z6446 u64 64),Z2869,Z2869⟩,⟨Z3832,(R (R Z7306 u16 16) u64 64),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7361 u64 64),(R u1 Z18 1)⟩,⟨Z1079,(R Z4847 u78 78),Z1079,Z1079⟩,⟨Z2001,(R Z5624 u96 96),Z2001,Z2001⟩,⟨(R u57 Z2929 57),(R Z6568 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4220,(R Z7469 u16 16),(R u65 Z208 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5109 u86 86),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2207,(R (R Z5728 u109 109) u120 120),Z2207,Z2207⟩,⟨Z3199,(R Z6775 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z4534,(R Z7682 u46 46),(R (R Z466 u26 26) u42 42)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5228 u112 112),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z5849 u112 112) u120 120),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3427,(R (R Z6942 u16 16) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z752 79),(R Z4718 u120 120),(R (R Z7829 u46 46) u64 64),(R u79 Z752 79)⟩,⟨(R u4 Z1831 4),(R Z5524 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6206,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3716,(R Z7167 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,(R Z4008 u78 78),(R Z7398 u16 16),Z35⟩,⟨Z1134,(R Z4873 u78 78),Z1134,Z1134⟩,⟨Z2027,(R Z5642 u96 96),Z2027,Z2027⟩,⟨(R u57 Z3011 57),(R Z6650 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4378,(R Z7486 u16 16),(R (R Z279 u78 78) u86 86)⟩,⟨(R u91 Z1374 91),(R Z5129 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2233,(R (R Z5789 u109 109) u112 112),Z2233,Z2233⟩,⟨Z3245,Z6820,Z3245,Z3245⟩⟩,⟨⟨(R u4 Z560 4),Z4598,(R (R Z7729 u46 46) u64 64),(R u4 Z560 4)⟩,⟨Z1607,(R Z5245 u96 96),Z1607,Z1607⟩,⟨(R Z2610 u122 122),(R Z5870 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3505,(R Z7021 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4764 u78 78) u86 86) u120 120),(R (R Z7850 u46 46) u64 64),(R Z888 u26 26)⟩,⟨Z1871,Z5556,Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z6310 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3758,(R Z7237 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4041 u78 78),(R Z7425 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1163,(R Z4889 u78 78),Z1163,Z1163⟩,⟨(R Z2078 u112 112),(R Z5673 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3074 u64 64),(R Z6688 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z330,Z4420,(R Z7622 u64 64),Z330⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z5158 u86 86) u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u106 Z2270 106),(R Z5807 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6852 u46 46),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z618,(R Z4652 u112 112),(R Z7758 u64 64),Z618⟩,⟨Z1712,(R Z5281 u120 120),Z1712,Z1712⟩,⟨Z2662,(R Z6014 u46 46),Z2662,Z2662⟩,⟨Z3585,Z7062,Z3585,Z3585⟩⟩,⟨⟨Z970,(R Z4783 u78 78),Z970,Z970⟩,⟨Z1937,(R Z5573 u120 120),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z6362,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R Z7286 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4159 u86 86) u109 109),(R (R Z7449 u16 16) u46 46),(R u68 Z167 68)⟩,⟨Z1187,(R (R Z5060 u86 86) u96 96),Z1187,Z1187⟩,⟨(R u106 Z2169 106),(R Z5698 u120 120),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3102 u122 122),(R Z6727 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u68 Z378 68),Z4478,Z7658,(R u68 Z378 68)⟩,⟨(R Z1496 u89 89),(R Z5178 u86 86),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2404,(R (R Z5828 u109 109) u120 120),Z2404,Z2404⟩,⟨Z3373,Z6901,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z736 79),Z4686,(R Z7790 u64 64),(R u79 Z736 79)⟩,⟨Z1792,(R Z5308 u120 120),Z1792,Z1792⟩,⟨(R Z2713 u120 120),Z6094,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3641,Z7118,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1970,(R Z5597 u96 96),Z1970,Z1970⟩,⟨(R Z2881 u64 64),Z6462,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3859,Z7333,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7342 u64 64),(R u1 Z5 1)⟩,⟨Z1023,(R (R Z4835 u78 78) u96 96),Z1023,Z1023⟩,⟨Z1975,(R Z5603 u96 96),Z1975,Z1975⟩,⟨(R u57 Z2914 57),Z6481,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4175 u86 86) u120 120),(R Z7456 u16 16),(R u68 Z172 68)⟩,⟨Z1196,(R (R Z5066 u86 86) u112 112),Z1196,Z1196⟩,⟨(R u106 Z2180 106),(R Z5704 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6753,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u120 120),Z7668,(R u1 Z398 1)⟩,⟨Z1502,(R (R Z5183 u86 86) u120 120),Z1502,Z1502⟩,⟨Z2413,(R Z5837 u109 109),Z2413,Z2413⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z741 79),(R Z4695 u120 120),(R Z7796 u64 64),(R u79 Z741 79)⟩,⟨Z1808,(R Z5512 u96 96),Z1808,Z1808⟩,⟨(R Z2718 u120 120),Z6140,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3672,Z7131,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3979 u78 78) u86 86),(R Z7379 u46 46),(R u65 Z24 65)⟩,⟨Z1090,(R Z4853 u78 78),Z1090,Z1090⟩,⟨Z2010,(R (R Z5630 u96 96) u109 109),Z2010,Z2010⟩,⟨(R u121 Z2940 121),Z6610,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4240 u120 120),(R Z7474 u16 16),(R u65 Z219 65)⟩,⟨(R u90 Z1325 90),(R (R Z5115 u86 86) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2216,(R (R Z5734 u112 112) u120 120),Z2216,Z2216⟩,⟨(R Z3207 u122 122),(R Z6788 u16 16),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R Z515 u15 15),Z4544,Z7688,(R Z515 u15 15)⟩,⟨Z1568,Z5233,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5856,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3451,Z6972,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),Z4730,Z7835,(R u79 Z757 79)⟩,⟨(R u4 Z1838 4),Z5530,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6226,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3725,Z7179,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4024 u78 78) u112 112),(R Z7409 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1143,(R (R Z4878 u78 78) u109 109),Z1143,Z1143⟩,⟨Z2033,(R (R Z5648 u96 96) u120 120),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6662,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4392 u109 109),(R Z7527 u46 46),(R Z303 u15 15)⟩,⟨(R u91 Z1386 91),(R (R Z5134 u86 86) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2239,(R Z5794 u109 109),Z2239,Z2239⟩,⟨Z3258,Z6829,Z3258,Z3258⟩⟩,⟨⟨(R u68 Z580 68),Z4620,Z7734,(R u68 Z580 68)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5254 u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2635,Z5962,Z2635,Z2635⟩,⟨Z3536,(R Z7035 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z917,(R (R Z4771 u78 78) u96 96),Z917,Z917⟩,⟨(R u53 Z1888 53),(R (R Z5562 u109 109) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),(R Z6330 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,Z7250,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4048 u78 78),(R (R Z7433 u16 16) u64 64),(R u4 Z153 4)⟩,⟨Z1174,(R (R Z4894 u78 78) u120 120),Z1174,Z1174⟩,⟨Z2083,(R (R Z5680 u109 109) u112 112),Z2083,Z2083⟩,⟨Z3084,Z6702,Z3084,Z3084⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4442 u96 96) u112 112),Z7643,(R u4 Z346 4)⟩,⟨Z1447,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1447,Z1447⟩,⟨(R Z2293 u112 112),Z5814,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3331,(R Z6865 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4664 u112 112),Z7766,(R (R Z650 u78 78) u109 109)⟩,⟨Z1744,(R (R Z5288 u109 109) u120 120),Z1744,Z1744⟩,⟨Z2668,Z6034,Z2668,Z2668⟩,⟨Z3595,(R Z7076 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4818 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z5581 u120 120),Z1954,Z1954⟩,⟨(R u53 Z2822 53),Z6394,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3823,(R Z7297 u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3876,Z7347,(R u1 Z10 1)⟩,⟨(R u53 Z1038 53),(R Z4840 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1984,(R Z5607 u96 96),Z1984,Z1984⟩,⟨(R u57 Z2919 57),(R Z6492 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4186 u86 86),(R Z7461 u16 16),(R u1 Z176 1)⟩,⟨Z1202,(R Z5072 u86 86),Z1202,Z1202⟩,⟨(R (R u106 Z2187 106) u122 122),Z5719,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3158,(R Z6764 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z424 65),Z4518,Z7675,(R u65 Z424 65)⟩,⟨Z1509,(R (R Z5189 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u79 Z2445 79),(R Z5842 u112 112),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3413,Z6927,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z745 79),Z4706,Z7810,(R u79 Z745 79)⟩,⟨Z1816,(R Z5516 u96 96),Z1816,Z1816⟩,⟨(R u53 Z2728 53),(R Z6168 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3682,(R Z7141 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u78 78),(R Z7387 u64 64),(R u65 Z28 65)⟩,⟨Z1099,(R Z4857 u78 78),Z1099,Z1099⟩,⟨Z2018,(R (R (R Z5634 u96 96) u112 112) u120 120),Z2018,Z2018⟩,⟨(R u57 Z2948 57),(R Z6626 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z248,Z4250,(R (R Z7478 u16 16) u64 64),Z248⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R (R Z5120 u86 86) u96 96) u112 112),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2222,(R Z5739 u120 120),Z2222,Z2222⟩,⟨(R Z3233 u64 64),(R (R Z6792 u16 16) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4552,(R Z7693 u46 46),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u79 Z1593 79),(R Z5238 u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2560,Z5861,Z2560,Z2560⟩,⟨Z3491,(R Z6981 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4756 u78 78) u86 86),(R (R Z7839 u46 46) u64 64),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z5537,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6262,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3733,(R Z7195 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4031 u78 78),(R Z7418 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R (R Z4882 u78 78) u109 109),Z1153,Z1153⟩,⟨Z2047,(R Z5652 u96 96),Z2047,Z2047⟩,⟨(R u121 Z3039 121),(R Z6670 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z310,Z4400,(R Z7566 u64 64),Z310⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5140 u86 86) u109 109),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2247,(R (R Z5798 u112 112) u120 120),Z2247,Z2247⟩,⟨Z3263,(R Z6835 u46 46),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4634 u109 109) u120 120),(R Z7740 u64 64),(R u68 Z587 68)⟩,⟨(R u1 Z1663 1),(R Z5261 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z5982,Z2646,Z2646⟩,⟨Z3545,Z7043,Z3545,Z3545⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4776 u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),(R Z5566 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z6340 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3780,Z7255,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4140 u86 86) u96 96),(R Z7439 u16 16),(R u68 Z160 68)⟩,⟨Z1179,(R (R Z4898 u78 78) u120 120),Z1179,Z1179⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5687 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3095,Z6714,Z3095,Z3095⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4456 u96 96) u120 120),Z7649,(R u68 Z365 68)⟩,⟨Z1470,(R (R Z5171 u86 86) u109 109),Z1470,Z1470⟩,⟨(R Z2320 u46 46),(R (R Z5818 u109 109) u112 112),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3351,(R Z6874 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4670 u112 112),Z7782,Z669⟩,⟨Z1761,(R (R Z5294 u112 112) u120 120),Z1761,Z1761⟩,⟨Z2677,Z6054,Z2677,Z2677⟩,⟨Z3615,(R Z7080 u16 16),Z3615,Z3615⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4822 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z5585,Z1963,Z1963⟩,⟨(R u117 Z2846 117),Z6426,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3829,(R (R Z7303 u16 16) u46 46),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,Z7356,(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R Z4844 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1992,(R (R Z5621 u96 96) u120 120),Z1992,Z1992⟩,⟨(R u57 Z2926 57),Z6538,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4204 u96 96),(R Z7466 u16 16),(R u65 Z202 65)⟩,⟨Z1208,(R Z5106 u86 86),Z1208,Z1208⟩,⟨Z2196,Z5723,Z2196,Z2196⟩,⟨(R (R Z3182 u46 46) u64 64),Z6770,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z440,(R Z4526 u112 112),Z7679,Z440⟩,⟨Z1516,Z5224,Z1516,Z1516⟩,⟨Z2459,(R Z5846 u112 112),Z2459,Z2459⟩,⟨Z3422,(R Z6935 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z749 79),(R Z4712 u120 120),Z7820,(R u79 Z749 79)⟩,⟨(R u4 Z1825 4),(R Z5520 u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z6194,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3691,Z7160,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4005 u78 78),(R (R Z7394 u46 46) u64 64),(R u65 Z32 65)⟩,⟨Z1129,(R Z4870 u78 78),Z1129,Z1129⟩,⟨Z2024,(R Z5638 u96 96),Z2024,Z2024⟩,⟨(R u57 Z3001 57),Z6642,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z258,(R Z4372 u96 96),(R (R Z7483 u16 16) u46 46),Z258⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z5125 u86 86) u96 96),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2226,(R Z5747 u120 120),Z2226,Z2226⟩,⟨Z3242,Z6809,Z3242,Z3242⟩⟩,⟨⟨(R u4 Z548 4),(R Z4594 u112 112),Z7720,(R u4 Z548 4)⟩,⟨(R u91 Z1597 91),(R Z5242 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2599,Z5866,Z2599,Z2599⟩,⟨Z3500,(R Z7000 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R (R Z4761 u78 78) u86 86) u112 112),(R Z7843 u46 46),Z864⟩,⟨(R u68 Z1862 68),(R Z5552 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z6298 u16 16),Z2753,Z2753⟩,⟨Z3739,(R (R Z7201 u16 16) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4036 u78 78) u120 120),(R (R Z7422 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R (R Z4886 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2057,Z5660,Z2057,Z2057⟩,⟨Z3066,Z6678,Z3066,Z3066⟩⟩,⟨⟨(R u79 Z322 79),Z4412,(R Z7604 u64 64),(R u79 Z322 79)⟩,⟨(R (R Z1415 u26 26) u27 27),(R (R Z5144 u86 86) u120 120),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨Z2261,Z5802,Z2261,Z2261⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6844 u46 46),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z595,(R Z4646 u109 109),Z7754,Z595⟩,⟨(R u65 Z1700 65),Z5266,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6002,Z2658,Z2658⟩,⟨Z3581,Z7056,Z3581,Z3581⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4780 u78 78) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,(R Z5570 u112 112),Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6350,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3789,Z7278,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4144 u86 86),(R Z7444 u16 16),(R u68 Z164 68)⟩,⟨Z1183,(R Z4902 u78 78),Z1183,Z1183⟩,⟨(R u106 Z2164 106),Z5693,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3099 u122 122),Z6720,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4466 u96 96),Z7655,(R u68 Z372 68)⟩,⟨Z1476,(R (R Z5175 u86 86) u112 112),Z1476,Z1476⟩,⟨Z2401,(R (R Z5822 u109 109) u112 112),Z2401,Z2401⟩,⟨Z3357,(R Z6883 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z733 79),Z4676,(R Z7786 u64 64),(R u79 Z733 79)⟩,⟨Z1782,(R Z5303 u120 120),Z1782,Z1782⟩,⟨Z2701,(R Z6086 u46 46),Z2701,Z2701⟩,⟨Z3620,Z7112,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4826 u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1967,(R (R Z5591 u96 96) u112 112),Z1967,Z1967⟩,⟨Z2871,Z6450,Z2871,Z2871⟩,⟨Z3837,(R Z7316 u46 46),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7364,(R u65 Z20 65)⟩,⟨Z1082,(R Z4848 u78 78),Z1082,Z1082⟩,⟨Z2002,(R (R (R Z5625 u96 96) u109 109) u112 112),Z2002,Z2002⟩,⟨(R u121 Z2935 121),Z6570,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4222 u109 109),(R (R Z7470 u16 16) u46 46),(R u65 Z212 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5110 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2210,(R Z5729 u109 109),Z2210,Z2210⟩,⟨Z3200,(R Z6781 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4536,(R Z7683 u46 46),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1553,Z5229,Z1553,Z1553⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5850 u112 112),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3428,(R Z6943 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u120 120),(R Z7831 u64 64),(R u79 Z753 79)⟩,⟨(R u4 Z1833 4),(R Z5525 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z6210,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3718,(R (R Z7169 u46 46) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4014 u78 78),(R Z7399 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R Z4874 u78 78),Z1135,Z1135⟩,⟨Z2028,(R (R Z5643 u96 96) u120 120),Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z6654,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4380,(R (R Z7487 u16 16) u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨(R u91 Z1375 91),(R (R Z5130 u86 86) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2235,(R Z5790 u109 109),Z2235,Z2235⟩,⟨Z3246,Z6821,Z3246,Z3246⟩⟩,⟨⟨(R u4 Z561 4),Z4604,Z7730,(R u4 Z561 4)⟩,⟨Z1608,(R Z5246 u96 96),Z1608,Z1608⟩,⟨(R Z2611 u122 122),(R Z5871 u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3527,(R Z7026 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R Z890 u26 26),(R (R Z4765 u78 78) u86 86),(R (R Z7851 u46 46) u64 64),(R Z890 u26 26)⟩,⟨(R u53 Z1874 53),Z5557,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z6314 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3759,Z7238,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4042 u78 78),(R Z7428 u16 16),(R u4 Z144 4)⟩,⟨Z1164,(R (R Z4890 u78 78) u120 120),Z1164,Z1164⟩,⟨(R Z2079 u120 120),(R Z5676 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3075 u64 64),(R Z6690 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z334,(R Z4422 u96 96),(R Z7632 u64 64),Z334⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z5159 u86 86),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u106 Z2271 106),Z5808,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3317,Z6853,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u15 15),(R Z4654 u112 112),Z7760,(R Z620 u15 15)⟩,⟨(R Z1734 u42 42),Z5282,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2663,Z6018,Z2663,Z2663⟩,⟨Z3586,(R Z7064 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4813 u78 78) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R Z5577 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),Z6370,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,(R (R Z7289 u46 46) u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4162 u86 86) u112 112),(R Z7450 u16 16),(R u68 Z168 68)⟩,⟨Z1189,(R Z5061 u86 86),Z1189,Z1189⟩,⟨(R u106 Z2171 106),Z5699,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3104 u122 122),(R Z6733 u16 16),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u68 Z379 68),Z4480,(R Z7659 u64 64),(R u68 Z379 68)⟩,⟨Z1497,(R (R Z5179 u86 86) u120 120),Z1497,Z1497⟩,⟨Z2406,(R (R Z5832 u109 109) u120 120),Z2406,Z2406⟩,⟨Z3375,Z6907,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z737 79),Z4690,(R Z7791 u46 46),(R u79 Z737 79)⟩,⟨Z1796,(R Z5309 u120 120),Z1796,Z1796⟩,⟨(R Z2714 u120 120),(R Z6098 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3644,Z7122,Z3644,Z3644⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,(R Z5599 u96 96),Z1971,Z1971⟩,⟨Z2882,Z6466,Z2882,Z2882⟩,⟨Z3860,Z7334,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,Z7343,(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R (R Z4836 u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,(R (R Z5604 u96 96) u120 120),Z1976,Z1976⟩,⟨(R u57 Z2916 57),Z6482,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4176 u86 86) u120 120),(R (R Z7457 u16 16) u46 46),(R u68 Z173 68)⟩,⟨Z1197,(R Z5067 u86 86),Z1197,Z1197⟩,⟨(R (R u106 Z2183 106) u122 122),Z5706,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6754,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4502,(R Z7672 u64 64),(R u65 Z415 65)⟩,⟨Z1503,(R Z5186 u86 86),Z1503,Z1503⟩,⟨Z2415,(R Z5838 u112 112),Z2415,Z2415⟩,⟨Z3386,Z6921,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z742 79),(R Z4696 u120 120),Z7803,(R u79 Z742 79)⟩,⟨Z1813,(R (R Z5513 u96 96) u109 109),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z6158,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R Z7133 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3980 u78 78) u86 86),Z7383,(R u65 Z25 65)⟩,⟨Z1093,(R Z4854 u78 78),Z1093,Z1093⟩,⟨Z2011,(R (R Z5631 u96 96) u109 109),Z2011,Z2011⟩,⟨(R u121 Z2942 121),(R Z6614 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,Z4242,(R (R Z7475 u16 16) u46 46),Z225⟩,⟨(R u90 Z1326 90),(R (R Z5116 u86 86) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2217,(R Z5735 u112 112),Z2217,Z2217⟩,⟨(R Z3209 u122 122),(R (R Z6789 u16 16) u46 46),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4546,Z7689,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1590 91),Z5234,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5858 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4751 u78 78) u86 86),(R Z7836 u64 64),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),Z5531,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z6232 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3727,(R Z7184 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4026 u78 78),(R (R Z7410 u16 16) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1146,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1146,Z1146⟩,⟨Z2038,(R (R Z5649 u96 96) u120 120),Z2038,Z2038⟩,⟨(R u121 Z3036 121),Z6664,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z304,(R Z4394 u112 112),(R Z7530 u64 64),Z304⟩,⟨(R u91 Z1387 91),(R Z5135 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2240,(R Z5795 u109 109),Z2240,Z2240⟩,⟨Z3259,Z6830,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4622 u109 109) u112 112),Z7735,(R u68 Z581 68)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5255,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2639,(R Z5970 u16 16),Z2639,Z2639⟩,⟨Z3538,(R Z7036 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R Z938 u27 27),(R Z4772 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1891 53),(R Z5563 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2762 53),(R (R Z6334 u16 16) u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7251,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4122 u86 86),(R Z7434 u16 16),(R u4 Z154 4)⟩,⟨Z1176,(R Z4895 u78 78),Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R (R Z5683 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3085,(R Z6706 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u4 Z347 4),(R Z4446 u96 96),Z7646,(R u4 Z347 4)⟩,⟨Z1450,(R (R Z5166 u86 86) u109 109),Z1450,Z1450⟩,⟨(R Z2316 u46 46),Z5815,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3337,(R Z6870 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4666 u112 112),(R Z7767 u64 64),Z657⟩,⟨(R u106 Z1749 106),(R Z5290 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z6038,Z2670,Z2670⟩,⟨Z3596,(R Z7077 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4819 u78 78) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5582 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2843 117),(R Z6398 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3826,(R Z7298 u16 16),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3877,(R Z7349 u46 46),(R u1 Z11 1)⟩,⟨(R u117 Z1062 117),(R (R Z4841 u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,(R (R Z5617 u96 96) u109 109),Z1986,Z1986⟩,⟨(R u57 Z2920 57),Z6502,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4198,(R Z7462 u16 16),(R u1 Z180 1)⟩,⟨Z1203,(R (R Z5102 u86 86) u96 96),Z1203,Z1203⟩,⟨(R (R u106 Z2188 106) u122 122),Z5720,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6767,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4520,Z7676,(R u65 Z428 65)⟩,⟨Z1510,(R Z5192 u86 86),Z1510,Z1510⟩,⟨(R u79 Z2446 79),(R (R Z5843 u112 112) u120 120),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3415,(R Z6928 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z746 79),(R Z4709 u120 120),(R Z7812 u46 46),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5517 u96 96) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R Z6174 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3683,(R Z7144 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3998 u78 78) u96 96),(R Z7388 u46 46),(R u65 Z29 65)⟩,⟨Z1100,(R Z4858 u78 78),Z1100,Z1100⟩,⟨Z2020,(R (R Z5635 u96 96) u112 112),Z2020,Z2020⟩,⟨(R u57 Z2951 57),(R Z6628 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z249,(R Z4369 u96 96),(R (R Z7479 u16 16) u46 46),Z249⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R Z5121 u86 86) u96 96),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2223,Z5742,Z2223,Z2223⟩,⟨(R Z3234 u64 64),Z6798,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4590 u109 109),(R Z7696 u64 64),(R u79 Z532 79)⟩,⟨Z1594,(R (R Z5239 u96 96) u109 109),Z1594,Z1594⟩,⟨Z2576,(R Z5863 u120 120),Z2576,Z2576⟩,⟨Z3493,Z6982,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4757 u78 78) u86 86),Z7840,(R u65 Z843 65)⟩,⟨(R u68 Z1857 68),(R Z5538 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z6278 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3735,(R Z7197 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4032 u78 78),(R (R Z7419 u16 16) u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R (R Z4883 u78 78) u112 112),Z1156,Z1156⟩,⟨Z2052,Z5654,Z2052,Z2052⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6671 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4405 u120 120),Z7576,(R u79 Z315 79)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5141 u86 86) u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2248,(R Z5799 u112 112),Z2248,Z2248⟩,⟨Z3291,(R Z6838 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4636 u109 109) u120 120),Z7743,(R u68 Z589 68)⟩,⟨(R u65 Z1689 65),Z5263,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z5986,Z2647,Z2647⟩,⟨Z3546,Z7047,Z3546,Z3546⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4777 u78 78) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1909 117),(R Z5567 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),(R Z6342 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3784,(R Z7256 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4141 u86 86),(R (R Z7440 u16 16) u46 46),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z4899 u78 78) u120 120),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R (R Z5689 u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3096,Z6715,Z3096,Z3096⟩⟩,⟨⟨(R u68 Z366 68),(R Z4458 u96 96),Z7650,(R u68 Z366 68)⟩,⟨Z1471,(R (R Z5172 u86 86) u112 112),Z1471,Z1471⟩,⟨Z2321,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2321,Z2321⟩,⟨Z3352,(R Z6878 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4671 u112 112),(R Z7783 u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1765,(R Z5295 u112 112),Z1765,Z1765⟩,⟨Z2692,Z6070,Z2692,Z2692⟩,⟨Z3617,(R (R Z7081 u16 16) u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z990 4),(R Z4823 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,Z5586,Z1964,Z1964⟩,⟨(R u117 Z2847 117),(R Z6434 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3830,(R Z7304 u16 16),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7358 u46 46),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R (R Z4845 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z5622 u96 96),Z1995,Z1995⟩,⟨(R u57 Z2927 57),Z6560,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4206,(R (R Z7467 u16 16) u64 64),(R u65 Z206 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5107 u86 86) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2198,Z5724,Z2198,Z2198⟩,⟨(R Z3183 u46 46),Z6773,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4528 u112 112),Z7680,(R Z462 u42 42)⟩,⟨Z1520,Z5226,Z1520,Z1520⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5847 u112 112) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3424,(R Z6940 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z750 79),(R Z4714 u120 120),(R Z7822 u64 64),(R u79 Z750 79)⟩,⟨(R u4 Z1827 4),Z5521,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z6196,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3692,(R Z7162 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4006 u78 78),(R Z7396 u64 64),(R u65 Z33 65)⟩,⟨Z1131,(R Z4871 u78 78),Z1131,Z1131⟩,⟨Z2025,(R (R Z5639 u96 96) u120 120),Z2025,Z2025⟩,⟨(R u57 Z3002 57),Z6644,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4374,(R (R Z7484 u16 16) u46 46),(R (R Z275 u78 78) u86 86)⟩,⟨(R u91 Z1372 91),(R (R Z5126 u86 86) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2230,(R Z5748 u120 120),Z2230,Z2230⟩,⟨Z3243,Z6818,Z3243,Z3243⟩⟩,⟨⟨(R u4 Z554 4),(R Z4595 u112 112),Z7721,(R u4 Z554 4)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5243 u96 96) u120 120),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z2607 u122 122),Z5867,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3501,Z7006,Z3501,Z3501⟩⟩,⟨⟨Z877,(R (R Z4762 u78 78) u86 86),(R Z7847 u64 64),Z877⟩,⟨(R u68 Z1863 68),Z5554,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z6302 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3741,(R Z7211 u46 46),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4038 u78 78),(R Z7423 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R (R Z4887 u78 78) u112 112),Z1161,Z1161⟩,⟨Z2060,Z5662,Z2060,Z2060⟩,⟨Z3072,Z6682,Z3072,Z3072⟩⟩,⟨⟨Z323,Z4416,Z7620,Z323⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5147 u86 86),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2264 u42 42),Z5804,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6847 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z599,(R Z4648 u109 109),(R Z7755 u46 46),Z599⟩,⟨(R u65 Z1703 65),(R Z5277 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6006,Z2660,Z2660⟩,⟨Z3582,Z7057,Z3582,Z3582⟩⟩,⟨⟨(R u91 Z961 91),(R Z4781 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,(R Z5571 u112 112),Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z6354,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3792,Z7280,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4146 u86 86),(R Z7447 u16 16),(R u68 Z165 68)⟩,⟨Z1184,(R Z4903 u78 78),Z1184,Z1184⟩,⟨(R u106 Z2166 106),Z5695,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3100 u122 122),Z6721,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u68 Z373 68),Z4470,(R Z7656 u46 46),(R u68 Z373 68)⟩,⟨Z1481,(R (R Z5176 u86 86) u112 112),Z1481,Z1481⟩,⟨Z2402,(R (R Z5824 u109 109) u120 120),Z2402,Z2402⟩,⟨Z3359,(R Z6897 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z734 79),(R Z4678 u120 120),Z7788,(R u79 Z734 79)⟩,⟨Z1787,Z5306,Z1787,Z1787⟩,⟨Z2706,Z6090,Z2706,Z2706⟩,⟨Z3633,(R Z7114 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4827 u78 78) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1968,(R (R Z5594 u96 96) u120 120),Z1968,Z1968⟩,⟨Z2878,Z6454,Z2878,Z2878⟩,⟨Z3854,Z7323,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7365,(R u65 Z21 65)⟩,⟨Z1084,(R Z4850 u78 78),Z1084,Z1084⟩,⟨Z2003,(R (R Z5627 u96 96) u109 109),Z2003,Z2003⟩,⟨(R u121 Z2936 121),Z6592,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4226 u112 112),(R Z7471 u16 16),(R u65 Z213 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5111 u86 86) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2212,(R Z5730 u109 109),Z2212,Z2212⟩,⟨Z3204,(R Z6783 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4538 u120 120),(R (R Z7684 u46 46) u64 64),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1555,Z5230,Z1555,Z1555⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5851 u112 112),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3430,(R (R Z6945 u16 16) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z754 79),Z4722,(R Z7832 u64 64),(R u79 Z754 79)⟩,⟨(R u4 Z1834 4),Z5527,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6214,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3719,(R Z7171 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4016 u78 78),(R Z7400 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R Z4875 u78 78),Z1137,Z1137⟩,⟨Z2029,(R Z5644 u96 96),Z2029,Z2029⟩,⟨(R u121 Z3026 121),(R Z6657 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z281,Z4386,(R (R Z7488 u16 16) u64 64),Z281⟩,⟨(R u91 Z1376 91),(R (R Z5131 u86 86) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,(R Z5791 u109 109),Z2236,Z2236⟩,⟨Z3247,Z6824,Z3247,Z3247⟩⟩,⟨⟨(R u4 Z566 4),(R Z4606 u120 120),(R Z7731 u64 64),(R u4 Z566 4)⟩,⟨Z1611,Z5247,Z1611,Z1611⟩,⟨Z2613,Z5872,Z2613,Z2613⟩,⟨Z3528,Z7028,Z3528,Z3528⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4766 u78 78) u86 86),(R Z7852 u64 64),(R u90 Z899 90)⟩,⟨(R u53 Z1879 53),Z5558,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6318 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3760,(R Z7247 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4043 u78 78),(R Z7429 u16 16),(R u4 Z145 4)⟩,⟨Z1165,(R Z4891 u78 78),Z1165,Z1165⟩,⟨(R (R Z2080 u112 112) u120 120),Z5677,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3077 u64 64),(R Z6694 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4434 u96 96),Z7633,(R u4 Z335 4)⟩,⟨(R u91 Z1429 91),(R (R Z5161 u86 86) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2272 106),(R Z5811 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3319,(R Z6855 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4658 u112 112) u120 120),Z7761,(R Z621 u15 15)⟩,⟨(R Z1736 u42 42),Z5283,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2665,Z6022,Z2665,Z2665⟩,⟨Z3589,(R Z7070 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z976 4),(R Z4814 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1947,Z5578,Z1947,Z1947⟩,⟨(R u53 Z2819 53),Z6374,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3806,(R Z7291 u64 64),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4166 u86 86),(R Z7451 u16 16),(R u68 Z169 68)⟩,⟨Z1191,(R Z5062 u86 86),Z1191,Z1191⟩,⟨(R u106 Z2173 106),Z5701,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6734,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z387,(R Z4486 u112 112),(R Z7663 u46 46),Z387⟩,⟨(R Z1498 u89 89),(R Z5180 u86 86),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2407,(R (R Z5833 u109 109) u120 120),Z2407,Z2407⟩,⟨Z3376,Z6910,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z738 79),Z4692,(R (R Z7793 u46 46) u64 64),(R u79 Z738 79)⟩,⟨Z1799,Z5311,Z1799,Z1799⟩,⟨(R Z2715 u120 120),(R Z6100 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3647,(R Z7124 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4832 u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1972,(R (R Z5600 u96 96) u109 109),Z1972,Z1972⟩,⟨(R Z2883 u64 64),Z6470,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3861,Z7335,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,Z7344,(R u1 Z8 1)⟩,⟨(R u53 Z1030 53),(R (R Z4837 u78 78) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1977,(R Z5605 u96 96),Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z6486,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4178 u86 86),(R Z7458 u16 16),(R u68 Z174 68)⟩,⟨Z1198,(R Z5070 u86 86),Z1198,Z1198⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5717 u109 109),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6755,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4506,Z7673,(R u65 Z418 65)⟩,⟨Z1504,(R (R Z5187 u86 86) u120 120),Z1504,Z1504⟩,⟨Z2418,(R (R Z5839 u112 112) u120 120),Z2418,Z2418⟩,⟨Z3390,Z6922,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z743 79),Z4698,Z7806,(R u79 Z743 79)⟩,⟨Z1814,(R (R Z5514 u96 96) u112 112),Z1814,Z1814⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,(R Z7136 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3982 u78 78),(R Z7384 u46 46),(R u65 Z26 65)⟩,⟨Z1097,(R (R Z4855 u78 78) u120 120),Z1097,Z1097⟩,⟨Z2012,(R (R Z5632 u96 96) u112 112),Z2012,Z2012⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),Z6618,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨Z228,Z4243,(R Z7476 u16 16),Z228⟩,⟨(R u90 Z1328 90),(R (R Z5118 u86 86) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,(R Z5736 u112 112),Z2220,Z2220⟩,⟨Z3211,(R Z6790 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4548,Z7691,(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5235 u96 96),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5859 u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,Z6979,Z3458,Z3458⟩⟩,⟨⟨Z811,(R (R Z4754 u78 78) u86 86),(R Z7837 u46 46),Z811⟩,⟨(R u68 Z1851 68),Z5533,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R Z6234 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3729,(R Z7191 u16 16),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4028 u78 78),(R Z7411 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R (R Z4880 u78 78) u109 109),Z1151,Z1151⟩,⟨Z2042,(R Z5650 u96 96),Z2042,Z2042⟩,⟨(R u121 Z3037 121),Z6666,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4396 u112 112),(R Z7538 u64 64),(R Z306 u15 15)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5136 u86 86),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2241,(R Z5796 u112 112),Z2241,Z2241⟩,⟨Z3260,Z6833,Z3260,Z3260⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4624 u109 109) u112 112),Z7736,(R u68 Z583 68)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5259,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2644,Z5974,Z2644,Z2644⟩,⟨Z3540,(R Z7038 u16 16),Z3540,Z3540⟩⟩,⟨⟨Z940,(R Z4773 u78 78),Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z5564 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R (R Z6336 u16 16) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3776,Z7252,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4124 u86 86),(R Z7435 u16 16),(R u4 Z157 4)⟩,⟨Z1177,(R Z4896 u78 78),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5684 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3086,(R Z6708 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z353 4),(R Z4450 u96 96),Z7647,(R u4 Z353 4)⟩,⟨Z1458,(R (R Z5167 u86 86) u109 109),Z1458,Z1458⟩,⟨(R Z2318 u46 46),Z5816,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3339,Z6871,Z3339,Z3339⟩⟩,⟨⟨Z658,(R Z4668 u112 112),(R Z7768 u64 64),Z658⟩,⟨Z1750,(R Z5291 u109 109),Z1750,Z1750⟩,⟨Z2671,(R Z6042 u16 16),Z2671,Z2671⟩,⟨Z3613,(R (R Z7078 u16 16) u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z986 4),(R Z4820 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z5583 u120 120),Z1959,Z1959⟩,⟨(R u117 Z2844 117),Z6418,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3827,(R Z7301 u16 16),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R (R Z4842 u78 78) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1988,(R (R Z5618 u96 96) u112 112),Z1988,Z1988⟩,⟨(R u57 Z2921 57),(R Z6530 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4200,(R Z7463 u16 16),(R u1 Z186 1)⟩,⟨Z1205,(R Z5103 u86 86),Z1205,Z1205⟩,⟨Z2189,(R Z5721 u120 120),Z2189,Z2189⟩,⟨(R Z3180 u64 64),Z6768,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4522 u109 109),(R Z7677 u64 64),(R u65 Z431 65)⟩,⟨Z1514,(R Z5222 u96 96),Z1514,Z1514⟩,⟨(R u79 Z2447 79),(R Z5844 u112 112),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3417,(R Z6933 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z747 79),(R Z4710 u120 120),(R (R Z7814 u46 46) u64 64),(R u79 Z747 79)⟩,⟨Z1818,(R Z5518 u96 96),Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6182,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3684,(R Z7154 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4000 u78 78) u96 96),(R Z7391 u64 64),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4868 u78 78) u109 109),Z1101,Z1101⟩,⟨Z2021,(R (R Z5636 u96 96) u112 112),Z2021,Z2021⟩,⟨Z2999,Z6630,Z2999,Z2999⟩⟩,⟨⟨Z250,(R Z4370 u96 96),(R Z7480 u16 16),Z250⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R (R Z5123 u86 86) u96 96) u120 120),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2224,(R Z5743 u120 120),Z2224,Z2224⟩,⟨(R Z3235 u64 64),(R Z6802 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4592 u109 109),(R Z7704 u64 64),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u79 Z1595 79),(R (R Z5240 u96 96) u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2581,(R Z5864 u120 120),Z2581,Z2581⟩,⟨Z3495,(R Z6991 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4759 u78 78) u86 86),(R Z7841 u64 64),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z5539,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R Z6290 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3737,(R (R Z7198 u16 16) u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4033 u78 78) u120 120),(R Z7420 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,(R (R Z4884 u78 78) u112 112),Z1157,Z1157⟩,⟨Z2053,(R Z5655 u109 109),Z2053,Z2053⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6672 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4408 u120 120),(R Z7577 u64 64),(R u79 Z316 79)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5142 u86 86),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2249,(R Z5800 u112 112),Z2249,Z2249⟩,⟨(R (R Z3311 u112 112) u120 120),Z6839,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4638 u109 109),(R Z7747 u64 64),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),(R Z5264 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,Z5990,Z2648,Z2648⟩,⟨Z3547,(R Z7049 u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z954 91),(R Z4778 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R (R Z6346 u16 16) u64 64),Z2806,Z2806⟩,⟨Z3786,(R Z7264 u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4142 u86 86),(R Z7441 u16 16),(R u68 Z162 68)⟩,⟨Z1181,(R (R Z4900 u78 78) u120 120),Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z5690 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3097,(R Z6716 u16 16),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z367 68),(R Z4459 u96 96),(R Z7651 u64 64),(R u68 Z367 68)⟩,⟨Z1472,(R (R Z5173 u86 86) u112 112),Z1472,Z1472⟩,⟨(R u106 Z2391 106),(R (R Z5820 u109 109) u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3353,(R (R Z6880 u46 46) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4672 u112 112),Z7784,(R (R Z676 u16 16) u46 46)⟩,⟨Z1770,(R Z5296 u112 112),Z1770,Z1770⟩,⟨Z2694,Z6074,Z2694,Z2694⟩,⟨Z3618,(R Z7106 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z5587 u96 96),Z1965,Z1965⟩,⟨(R u117 Z2848 117),Z6442,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3831,(R Z7305 u16 16),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,Z7359,(R u1 Z16 1)⟩,⟨(R Z1070 u86 86),(R Z4846 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1998,(R Z5623 u96 96),Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z6562,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4218,(R Z7468 u16 16),(R u65 Z207 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R Z5108 u86 86) u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2204,(R (R Z5725 u109 109) u112 112),Z2204,Z2204⟩,⟨Z3198,Z6774,Z3198,Z3198⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4530,(R Z7681 u64 64),(R (R Z464 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),(R Z5227 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5848 u112 112) u120 120),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3425,(R Z6941 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z751 79),(R Z4716 u120 120),Z7824,(R u79 Z751 79)⟩,⟨(R u4 Z1828 4),Z5523,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6202,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3696,(R Z7163 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4007 u78 78),(R Z7397 u64 64),(R u65 Z34 65)⟩,⟨Z1132,(R (R Z4872 u78 78) u120 120),Z1132,Z1132⟩,⟨Z2026,(R Z5640 u96 96),Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z6646,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4376,(R (R (R Z7485 u16 16) u46 46) u64 64),(R Z277 u86 86)⟩,⟨(R u91 Z1373 91),(R Z5127 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2232,(R Z5749 u120 120),Z2232,Z2232⟩,⟨Z3244,Z6819,Z3244,Z3244⟩⟩,⟨⟨(R u4 Z555 4),(R Z4596 u112 112),(R Z7726 u64 64),(R u4 Z555 4)⟩,⟨(R u79 Z1599 79),(R Z5244 u96 96),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2608 u122 122),(R Z5869 u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3503,(R Z7008 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4763 u78 78) u86 86),(R Z7849 u46 46),(R Z885 u26 26)⟩,⟨(R u68 Z1864 68),(R Z5555 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6306 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3756,Z7228,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4040 u78 78),(R Z7424 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1162,(R (R Z4888 u78 78) u112 112),Z1162,Z1162⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5672 u109 109),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R Z3073 u64 64),(R Z6686 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z327 79),Z4418,Z7621,(R u79 Z327 79)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5157 u86 86) u109 109),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R Z2266 u42 42),Z5806,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z6850,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z609,(R Z4650 u112 112),Z7756,Z609⟩,⟨Z1706,(R Z5278 u112 112),Z1706,Z1706⟩,⟨Z2661,Z6010,Z2661,Z2661⟩,⟨Z3583,Z7058,Z3583,Z3583⟩⟩,⟨⟨Z966,(R Z4782 u78 78),Z966,Z966⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z6358,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3799,(R Z7282 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4157 u86 86) u109 109),(R Z7448 u16 16),(R u68 Z166 68)⟩,⟨Z1186,(R Z5059 u86 86),Z1186,Z1186⟩,⟨(R u106 Z2167 106),Z5697,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3101 u122 122),Z6722,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z4472,Z7657,(R u68 Z377 68)⟩,⟨(R Z1495 u89 89),(R (R Z5177 u86 86) u112 112),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2403,(R Z5827 u109 109),Z2403,Z2403⟩,⟨Z3372,(R Z6900 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z735 79),Z4682,Z7789,(R u79 Z735 79)⟩,⟨Z1788,(R Z5307 u120 120),Z1788,Z1788⟩,⟨Z2707,Z6092,Z2707,Z2707⟩,⟨Z3635,(R Z7117 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4829 u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z5595 u96 96),Z1969,Z1969⟩,⟨(R Z2880 u64 64),Z6457,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3858,Z7332,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7366 u46 46),(R u65 Z22 65)⟩,⟨Z1087,(R (R Z4851 u78 78) u109 109),Z1087,Z1087⟩,⟨Z2005,(R (R (R Z5628 u96 96) u109 109) u120 120),Z2005,Z2005⟩,⟨(R u121 Z2937 121),Z6602,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R Z7472 u16 16),(R u65 Z214 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5113 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2214,(R Z5731 u109 109),Z2214,Z2214⟩,⟨(R Z3205 u122 122),(R Z6784 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z493,(R Z4540 u120 120),(R Z7686 u64 64),Z493⟩,⟨Z1557,(R Z5231 u120 120),Z1557,Z1557⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5852 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3441,Z6964,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z755 79),Z4726,(R Z7833 u46 46),(R u79 Z755 79)⟩,⟨(R u4 Z1836 4),(R Z5528 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R Z6218 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3721,(R Z7172 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4018 u78 78) u109 109),(R Z7402 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1138,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1138,Z1138⟩,⟨Z2030,(R Z5646 u96 96),Z2030,Z2030⟩,⟨(R u121 Z3027 121),(R Z6658 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z291,Z4388,(R Z7500 u64 64),Z291⟩,⟨(R u91 Z1384 91),(R Z5132 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2237,(R (R Z5792 u109 109) u120 120),Z2237,Z2237⟩,⟨Z3254,(R Z6825 u46 46),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z574 68),Z4610,(R Z7732 u64 64),(R u68 Z574 68)⟩,⟨Z1617,Z5249,Z1617,Z1617⟩,⟨Z2623,Z5954,Z2623,Z2623⟩,⟨Z3531,(R Z7030 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u90 Z905 90),(R (R Z4767 u78 78) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1885 53),(R (R Z5559 u109 109) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z6322 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3761,Z7248,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4044 u78 78),(R (R Z7430 u16 16) u46 46),(R u4 Z146 4)⟩,⟨Z1166,(R Z4892 u78 78),Z1166,Z1166⟩,⟨(R (R Z2081 u112 112) u120 120),Z5678,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3078 u64 64),(R (R Z6698 u46 46) u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4435 u96 96),Z7640,(R u4 Z340 4)⟩,⟨(R u91 Z1430 91),(R Z5162 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2282 106),(R Z5812 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4660 u112 112) u120 120),(R Z7762 u64 64),(R u79 Z637 79)⟩,⟨(R Z1738 u42 42),Z5284,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2666,(R Z6026 u64 64),Z2666,Z2666⟩,⟨Z3591,(R Z7071 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z978 4),(R Z4815 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),Z5579,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6386 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3808,(R Z7292 u64 64),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4168 u86 86),(R (R Z7452 u16 16) u64 64),(R u68 Z170 68)⟩,⟨Z1193,(R Z5064 u86 86),Z1193,Z1193⟩,⟨(R u106 Z2175 106),(R Z5702 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6737,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4490,(R Z7666 u64 64),(R u1 Z389 1)⟩,⟨(R Z1499 u89 89),(R Z5181 u86 86),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2409,(R (R Z5834 u109 109) u120 120),Z2409,Z2409⟩,⟨Z3382,Z6914,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z739 79),(R Z4693 u120 120),Z7794,(R u79 Z739 79)⟩,⟨Z1802,(R Z5509 u96 96),Z1802,Z1802⟩,⟨Z2716,(R Z6110 u16 16),Z2716,Z2716⟩,⟨Z3651,(R Z7127 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z4833 u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,(R (R Z5601 u96 96) u112 112),Z1973,Z1973⟩,⟨(R Z2884 u64 64),Z6474,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3862,Z7337,Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38637 ok38637)
