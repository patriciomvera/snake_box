import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s27828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 1135033558861054054) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 9372026978707803340900) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 127553281785876) (lf 892971) (lf 892971))) (node (node (lf 1646737) (lf 3219847) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 117658348077134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 1022413882771505178) (lf 6107619411) (lf 6107619411)) (node (lf 132507192074417) (lf 7010609514903689986084) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 138547525812268) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 131953073193006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1022431477239513148) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 127556100358206) (lf 16577781975) (lf 16577781975))) (node (node (lf 120407194820755) (lf 102263641718842) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 136354743648356) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 122055186694156) (lf 1876069) (lf 1876069)) (lf 3211529))) (node (node (node (lf 1597575) (lf 3260753) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 131951999451180) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 1022421578413490188) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859787) (lf 103364159832086) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 9060057093) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 1144034162723766362) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564237461) (lf 1022408385884373028) (lf 14564237461) (lf 14564237461)) (node (lf 974931) (lf 7674701309857208188966) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 1080959577006932014) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 136901614297241) (lf 8043744282121173909550) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905947) (lf 16845930564) (lf 52232909905947) (lf 52232909905947)) (node (lf 9187586568371679461560) (lf 127556637229126) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87421577519247) (lf 1117004866834595916) (lf 87421577519247) (lf 87421577519247)) (node (lf 4765294659) (lf 963870381587415094) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 90169483231246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326229))) (node (node (node (lf 1613957) (lf 3342685) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 1294414) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697860) (lf 1022425976594284558) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315497005) (lf 107762474844186) (lf 7315497005) (lf 7315497005))) (node (node (lf 96216999387275) (lf 117658348462166) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686353) (lf 819750793317302316) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151174) (lf 1022421580158320678) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056371) (lf 108863462883376) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 15301910628) (lf 1677910037) (lf 1677910037)) (node (lf 102816351084699) (lf 117660227125306) (lf 102816351084699) (lf 102816351084699)) (node (lf 191323345494092) (lf 15235530846) (lf 191323345494092) (lf 191323345494092)) (lf 14020088513050138345532)) (node (node (lf 158331889188880) (lf 139646433083399) (lf 158331889188880) (lf 158331889188880)) (node (lf 8412634141899923931268) (lf 9372026955618059157562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 127552879132686) (lf 66528037642343) (lf 66528037642343)) (lf 3195173))) (node (node (node (lf 598033) (lf 3506539) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1116992773750194230) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 15234924564) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 972885277557686304) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 360453) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 837769590141796396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 1044959919931719728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 122058139484216) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878684850667668) (lf 17046683655) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 69823216705583) (lf 14362001486) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530088606) (lf 1044912086343483404) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1148555360443678910)) (node (node (lf 10773348923201055662084) (lf 1080983766396960858) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4899528773) (lf 1117019159478976590) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803301) (lf 90169885884436) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 1135039056553410672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 9298276032309361573990) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 972859988789952534) (lf 811083) (lf 811083))) (node (node (lf 7379454317793767374980) (lf 3441021) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 136350046027854) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794259) (lf 1044959918455324698) (lf 1794259) (lf 1794259)) (node (lf 132507057660081) (lf 114360215797796) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 819750798753185838) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 819750794927980590) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 12617277500) (lf 2040025) (lf 2040025)) (node (lf 2039929) (lf 7969930296323065118788) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1026922978682372154) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551768223) (lf 136354877866086) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280612) (lf 81373390077966) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326217))) (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 918829992099020846) (lf 11879653543) (lf 11879653543)) (node (lf 51132458639373) (lf 1022439170599796748) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 108861718052886) (lf 1663147) (lf 1663147))) (node (node (lf 1155085) (lf 10604290092) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1135032461027147876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118761350267028) (lf 1022421580024102948) (lf 118761350267028) (lf 118761350267028)) (node (lf 111830139851395718072385586) (lf 114360350015526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 1144009971790233646) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 9371981913024715604014) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 13288366150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 127557308317776) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076303) (lf 117656804573262) (lf 122606218076303) (lf 122606218076303)) (node (lf 14161600707) (lf 8486466144289054965814) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 96766553096206) (lf 128108608413863) (lf 128108608413863)) (lf 3277079))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 15436333158) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027648652) (lf 1130525561790906382) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484325) (lf 11006148640) (lf 16980484325) (lf 16980484325))) (node (node (lf 783705509597364358) (lf 125354929872996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550856883) (lf 12214255660) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1022435873809694758) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056518695862450) (lf 11811913776) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 131953878499386) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 6493893502061884063756) (lf 69825364451407) (lf 69825364451407)) (lf 139105000128700)) (node (node (lf 158331889188880) (lf 1026938371710943318) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630687948871) (lf 9150611993433217990732) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 7969669061156398088212) (lf 66527500738633) (lf 66527500738633)) (lf 3162407))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59927477723149) (lf 963872585442574394) (lf 59927477723149) (lf 59927477723149)) (node (lf 101553901283135817486237712) (lf 1130494776001740822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114734831) (lf 13959299104) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 100064484048940) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091751) (lf 1144026463994478636) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 16845766704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 108864268189756) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270046982567772170) (lf 100064484245558) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819325087) (lf 16912449614) (lf 12819325087) (lf 12819325087)) (node (lf 1818832) (lf 91268860657676) (lf 1818832) (lf 1818832)) (lf 3162371)) (node (node (lf 125355399856260) (lf 1144034161180262490) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436416069) (lf 8486484176279750525014) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 8560117993903508357140) (lf 136905372803273) (lf 136905372803273)) (lf 3277113)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1144052852877934716) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 1022398488668962828) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 90170020102166) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 1035945572643422294) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 124807320944672) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919390896) (lf 8560081975002093977638) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7748434236364146507923) (lf 95666571952174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058262908968) (lf 837765193437495342) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 16711885001) (lf 1022435875420307518) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466033208) (lf 13154091076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684845197) (lf 1144016568994218042) (lf 12684845197) (lf 12684845197)) (node (lf 12819308721) (lf 138554572243056) (lf 12819308721) (lf 12819308721)) (node (lf 130307497435301) (lf 7674521152677973508110) (lf 130307497435301) (lf 130307497435301)) (lf 3260685))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 1035923582410866734) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 1022399588314824718) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389533805) (lf 127553416003606) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758472331) (lf 1294343) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688749) (lf 1135033560538775654) (lf 62125695688749) (lf 62125695688749)) (node (lf 134154915709076) (lf 1044959919126413348) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007251) (lf 7010591507102250238000) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 12482723847) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665754) (lf 112162400469046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868874) (lf 1044959922079203408) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2089211) (lf 14898937948) (lf 2089211) (lf 2089211))) (node (node (lf 122608365592727) (lf 126452763508814) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681079912863791333380) (lf 9372026953419035902006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 7674701296663068655630) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244315))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 17046945918) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232238784527) (lf 1022399588717477908) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 936849882931986464) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 138549069316101) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 14362001452) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 16845684774) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566565) (lf 103366441533496) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 16643981319) (lf 5972959257) (lf 5972959257)) (node (lf 173726931304492) (lf 13690847308) (lf 173726931304492) (lf 173726931304492)) (node (lf 14967070879) (lf 6051198665889813790732) (lf 14967070879) (lf 14967070879)) (lf 14093884496544902529118)) (node (node (lf 11208532131) (lf 1135024762902249558) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1035945568885194830) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 936830091722489876) (lf 132506789404901) (lf 132506789404901)) (lf 3309863))) (node (node (node (lf 1384583) (lf 3424627) (lf 1384583) (lf 1384583)) (node (lf 34637904994347) (lf 1135009371282964538) (lf 34637904994347) (lf 34637904994347)) (node (lf 132505178579145) (lf 1130512368188047382) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718383) (lf 14898937888) (lf 17114718383) (lf 17114718383))) (node (node (lf 936845489248256140) (lf 117656670355500) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015642841255) (lf 1135026961187029036) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248486510616) (lf 1022431476971077688) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986667575) (lf 122058407919676) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579283) (lf 1026920779659116598) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 827491) (lf 103363488743436) (lf 827491) (lf 827491)) (lf 3318163)) (node (node (lf 56628540203047) (lf 1117018060839911524) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 9371981935014948159574) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 104463537258516) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 10603839532) (lf 7046766631) (lf 7046766631)) (node (lf 981896882577490058) (lf 1022408384273760268) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1958115) (lf 96767089967126) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1144031963700510806) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564352197) (lf 811040) (lf 14564352197) (lf 14564352197)) (node (lf 958563) (lf 101166210285606) (lf 958563) (lf 958563))) (node (node (lf 1253525) (lf 981880385338818606) (lf 1253525) (lf 1253525)) (node (lf 12416639145) (lf 1035923578652573742) (lf 12416639145) (lf 12416639145)) (node (lf 52233044189211) (lf 16845881406) (lf 52233044189211) (lf 52233044189211)) (node (lf 136904835801273) (lf 114362497499206) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12617728148) (lf 1026932874152804428) (lf 12617728148) (lf 12617728148)) (node (lf 12752224432) (lf 139654889193596) (lf 12752224432) (lf 12752224432)) (node (lf 9003074083391570215076) (lf 828740400520101902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195157))) (node (node (node (lf 565253) (lf 3473755) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1144009973467955246) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 1130494775464869902) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 96767358402586) (lf 7315693645) (lf 7315693645))) (node (node (lf 43433863553039) (lf 112160790339660) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 1135043456143425656) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 16845668388) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8560145030894435418160) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 1105998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559963) (lf 138550679928886) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956382669815962) (lf 16846094424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 999903581552459926) (lf 136348368306254) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15369543875) (lf 8043744288718243676218) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 114358739402766) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244321))) (node (node (node (lf 335879) (lf 3342697) (lf 335879) (lf 335879)) (node (lf 33538124898317) (lf 963870386419318838) (lf 33538124898317) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 1022425976996937748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 936853181466918944) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 139648580960263) (lf 2214731789) (lf 2214731789)) (node (lf 34638441930791) (lf 16107044908) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 1130512369932877872) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072821) (lf 108863999754296) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 16912449543) (lf 14563877015) (lf 14563877015)) (node (lf 2072765) (lf 131955086458956) (lf 2072765) (lf 2072765)) (node (lf 140202699612375) (lf 84671790792716) (lf 140202699612375) (lf 140202699612375)) (lf 115457101795695841518534718)) (node (node (lf 12013854883) (lf 1144031962157006934) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1035947767908483150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 9932374036) (lf 136905372803303) (lf 136905372803303)) (lf 3408175))) (node (node (node (lf 1384581) (lf 3424633) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 1080976071359070284) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948553) (lf 1044959918186889238) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 7010555471708161441828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422724115) (lf 131950321729580) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 102266258800686) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 15235219512) (lf 16711885015) (lf 16711885015)) (node (lf 16712130743) (lf 114361960628286) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 1135007170716205110) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309487) (lf 138553095848026) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 107761535320076) (lf 1876195) (lf 1876195)) (lf 3482023)) (node (node (lf 88859811120685952419553286) (lf 1135032459483644004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270279) (lf 9371981937213971415130) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 108861583835156) (lf 909421) (lf 909421)) (lf 3195197))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1135033558995271782) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 9298276031209849946212) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 84672461881366) (lf 909411) (lf 909411))) (node (node (lf 1384601) (lf 3375485) (lf 1384601) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 119857371365454) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6107586627) (lf 1022425977399590938) (lf 6107586627) (lf 6107586627)) (node (lf 132507191877809) (lf 103365099356196) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013707411) (lf 139646903238700) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 136351119769646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 1022435875286089788) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781943) (lf 7674737355146901635140) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008776331) (lf 963872583764852794) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015642808479) (lf 138553766936676) (lf 105015642808479) (lf 105015642808479)) (node (lf 57731139018789) (lf 127552744914956) (lf 57731139018789) (lf 57731139018789)) (lf 3227913))) (node (node (node (lf 1204363) (lf 3342673) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 138549069316140) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1022425976460066828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859755) (lf 7674701301061115166742) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 95666571689989) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1035953269224816740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443449493) (lf 1022413883442593828) (lf 16443449493) (lf 16443449493)) (node (lf 974899) (lf 104464745218086) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1080959577141149742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16711622825) (lf 8855401021365870575662) (lf 16711622825) (lf 16711622825)) (node (lf 50033349713947) (lf 1022431477910601798) (lf 50033349713947) (lf 50033349713947)) (node (lf 1121531562716496056) (lf 8560262142076933308496) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 105014032031895) (lf 1135019265209892940) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 981884780365332534) (lf 13356277955) (lf 13356277955)) (node (lf 108202919607636519910162470) (lf 91268994875406) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 14362591318) (lf 3959775267) (lf 3959775267)) (node (lf 936861435992506508) (lf 1130512367651176462) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177957) (lf 114359544709146) (lf 16175177957) (lf 16175177957))) (node (node (lf 96217938911371) (lf 117658348077063) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961229026295952) (lf 837765192095219756) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 1022425978204897318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 114361021104176) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 15301640199) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 119859250413626) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 15571116136) (lf 1826911) (lf 1826911)) (lf 114852565098911132447113276)) (node (node (lf 19327623192) (lf 139647037456462) (lf 19327623192) (lf 19327623192)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 675621310113693716) (lf 66527500755017) (lf 66527500755017)) (lf 3227941))) (node (node (node (lf 335897) (lf 3539307) (lf 335897) (lf 335897)) (node (lf 59927477755949) (lf 1135007172259708982) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434513) (lf 1022401787874983958) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 13153894432) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 1089580) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 1144014369366392876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 11811971120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 127555697705016) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 14630469710) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967054545) (lf 9395503116) (lf 14967054545) (lf 14967054545)) (lf 1148555360443547838)) (node (node (lf 92370051022980) (lf 1117012563415990362) (lf 92370051022980) (lf 92370051022980)) (node (lf 5436416071) (lf 1135033558256894030) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 7674593213570546450452) (lf 132506789388489) (lf 132506789388489)) (lf 3473719)))) (node (node (node (node (lf 286731) (lf 3227975) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 1144046255808168048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 9372063008604333998182) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 82469546360854) (lf 811051) (lf 811051))) (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 138549069316174) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728707) (lf 15234973722) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 122056797306916) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 837765197262700590) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 8043600166933097791534) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777817) (lf 12617474108) (lf 1777817) (lf 1777817)) (node (lf 66527500640313) (lf 8560226106682844512324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618172539877081226) (lf 1080966174210916410) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371806279240076607646) (lf 138553901154406) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 130307766132933) (lf 675618011578810382) (lf 130307766132933) (lf 130307766132933)) (lf 3178765))) (node (node (node (lf 1597587) (lf 3178841) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 95668115456046) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 1044959917515800588) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023323630321834) (lf 114359276273686) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887652990688889487364) (lf 10604306476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 1144039660281905252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134154915823764) (lf 1022424878559035428) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023669) (lf 118758396592166) (lf 2023669) (lf 2023669))) (node (node (lf 118209782161559) (lf 1144009971924451374) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638710399003) (lf 9372026949020989390894) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 15235334214) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 14496268376) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592731) (lf 119855693643854) (lf 122608365592731) (lf 122608365592731)) (node (lf 8338874188302428700867) (lf 9298122883533751631926) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7674674275065304383502) (lf 135805726941351) (lf 135805726941351)) (lf 3293463))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 16107421808) (lf 11745452171) (lf 11745452171)) (node (lf 44535523139599) (lf 1044959917650018318) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676941) (lf 11140382752) (lf 15906676941) (lf 15906676941))) (node (node (lf 783713206245908614) (lf 126454441500774) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388643) (lf 12482723884) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1130525563401519142) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 8560289146082511536176) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 16107233392) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 136351925076026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 7674485122781442850828) (lf 69825364418639) (lf 69825364418639)) (lf 139105000063164)) (node (node (lf 1335331) (lf 1080981567239487574) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 8855473095452583051340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 82473304375316) (lf 66528037642313) (lf 66528037642313)) (lf 3211559))) (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 981886983952089146) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226540187664) (lf 1022413882503069718) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194287) (lf 14496235552) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 102263507337260) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 138546787237932) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1022421581366280248) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 114361826410556) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574753816586) (lf 100064618463286) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 17046683726) (lf 17114325179) (lf 17114325179)) (node (lf 14899937488) (lf 7231916387398939181068) (lf 14899937488) (lf 14899937488)) (lf 3195139)) (node (node (lf 125355601207428) (lf 1035953267547095140) (lf 125355601207428) (lf 125355601207428)) (node (lf 5973286981) (lf 8855419057754612645974) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 101165002326036) (lf 136905372803241) (lf 136905372803241)) (lf 3309881)))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 95668115193900) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1022399588180606988) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 7674593214670058078230) (lf 2056429) (lf 2056429))) (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (node (lf 105015240155279) (lf 1080981568917209174) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 124808529051680) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367650955440) (lf 96768163708966) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1243006692703223812) (lf 963865986695086126) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11511308765289750265880) (lf 9297996778346138517550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 1044959920871243838) (lf 16711884953) (lf 16711884953)) (node (lf 113643491687329514818043960) (lf 122058944790596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12684796045) (lf 112159246368844) (lf 12684796045) (lf 12684796045)) (node (lf 12685090993) (lf 139654083887216) (lf 12685090993) (lf 12685090993)) (node (lf 9003074085041039229124) (lf 82472901722126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162383))) (node (node (node (lf 106501) (lf 3293529) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 1080959578684653614) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 1130485979371716622) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194637) (lf 10335027226) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 1294471) (lf 13758505101) (lf 13758505101)) (node (lf 62125695688745) (lf 1144040759793533030) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761367) (lf 11006664740) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 8560118009296671146032) (lf 2007219) (lf 2007219))) (node (node (lf 118209782210711) (lf 13691297868) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558541550600218) (lf 119858981978166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868826) (lf 15235416144) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056411) (lf 15570108508) (lf 2056411) (lf 2056411))) (node (node (lf 122608365592719) (lf 126452897726542) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940561512800755716) (lf 9372080996614564446262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266394278) (lf 104463134605326) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277083))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 837769596852715574) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 1022407285298987028) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 101161244229664) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 138549069316103) (lf 2214731791) (lf 2214731791)) (node (lf 837769598262853778) (lf 14630469676) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122609976631447) (lf 1022418282294476848) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 7674701319752812838968) (lf 16712114405) (lf 16712114405))) (node (node (lf 5973155865) (lf 16644104312) (lf 5973155865) (lf 5973155865)) (node (lf 1548475) (lf 117661435084876) (lf 1548475) (lf 1548475)) (node (lf 17114587351) (lf 81373255860236) (lf 17114587351) (lf 17114587351)) (lf 14093884496544902529086)) (node (node (lf 11476967587) (lf 1144031961552699397) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1080981565829988430) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835916005) (lf 972858889278324756) (lf 136904835916005) (lf 136904835916005)) (lf 3457325))) (node (node (node (lf 1646727) (lf 3473779) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 112160789872716) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948557) (lf 1022431474689376278) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 15570108448) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 119855693643820) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1135032458745249836) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691900403601495359512) (lf 1022435875017654328) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17114800375) (lf 127555966140476) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671579275) (lf 1035927978913873974) (lf 10671579275) (lf 10671579275)) (node (lf 12819226783) (lf 139652339056726) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 104463000387596) (lf 843875) (lf 843875)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 1117018059967332359) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 7305793440084505690132) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 117658348077100) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1022413881831981068) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 7674674279463350894614) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 1035947771666677850) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564352149) (lf 1859616) (lf 14564352149) (lf 14564352149)) (node (lf 958547) (lf 7010609516003201613862) (lf 958547) (lf 958547))) (node (node (lf 1237015) (lf 1026916381478387758) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 1116988373153202222) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 1022431477776384068) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 118760544075846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12617728140) (lf 1035940073541779532) (lf 12617728140) (lf 12617728140)) (node (lf 12752191664) (lf 837769591484006454) (lf 12752191664) (lf 12752191664)) (node (lf 1892455) (lf 936826793187606542) (lf 1892455) (lf 1892455)) (lf 3227925))) (node (node (node (lf 1155205) (lf 3490139) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 12215107638) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1022413881966198798) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 101165404979226) (lf 7315693613) (lf 7315693613))) (node (node (lf 9961448974183116652550) (lf 10604290126) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 1144050655398183032) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 1022413883576811558) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 104465416306736) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551489900678) (lf 14362386518) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916399583387) (lf 139650191573046) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 811100) (lf 68725718605901) (lf 68725718605901)) (lf 14020088513050675347548)) (node (node (lf 999903581552459918) (lf 136348502523982) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758963909) (lf 9298122885732774887482) (lf 13758963909) (lf 13758963909)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841)) (lf 3277089))) (node (node (node (lf 598023) (lf 3359083) (lf 598023) (lf 598023)) (node (lf 33538393350181) (lf 981884784928833590) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 1022431474555158548) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735143) (lf 12751192096) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 139648581034110) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 16643981356) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804653068439) (lf 1022431476434206768) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007269) (lf 114361557975096) (lf 2007269) (lf 2007269))) (node (node (lf 12416393365) (lf 16912539772) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (node (lf 122610245099679) (lf 792710503452639244) (lf 122610245099679) (lf 122610245099679)) (lf 140204310257855)) (node (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 1080983764853276750) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404873) (lf 6789140490831622602772) (lf 132506789404873) (lf 132506789404873)) (lf 3440943))) (node (node (node (lf 1646725) (lf 3449251) (lf 1646725) (lf 1646725)) (node (lf 25841409253391) (lf 1117004868378099788) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 10067140630) (lf 16174948497) (lf 16174948497)) (node (lf 111225344864161882050265136) (lf 7969786163542802956324) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812127763) (lf 131950455947308) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 112161863598126) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 16845832248) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 118760007204926) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1144014369970962486) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 139652607492186) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892579) (lf 108861046964236) (lf 1892579) (lf 1892579)) (lf 3514795)) (node (node (lf 100617059377319) (lf 1144039658604183652) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 9372081016405773746266) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 8560226080294565445652) (lf 893027) (lf 893027)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1144040758250029158) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 9372063007504822370404) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 828744798566613014) (lf 909387) (lf 909387))) (node (node (lf 1646745) (lf 3391869) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 125354929586254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 1022431474957811738) (lf 6107586579) (lf 6107586579)) (node (lf 132507057856721) (lf 104464611000356) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 139647037456428) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 138550143057966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762043033) (lf 1022439173821022268) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577650871) (lf 8560181070686570725444) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194820747) (lf 963872583899070522) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (node (lf 64328745918533) (lf 666610812324053006) (lf 64328745918533) (lf 64328745918533)) (lf 3260681))) (node (node (node (lf 1335435) (lf 3408215) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 11678236718) (lf 7046897705) (lf 7046897705)) (node (lf 59929625501773) (lf 1022431474018287628) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056395) (lf 104463671476246) (lf 2056395) (lf 2056395))) (node (node (lf 13624369291) (lf 100064618266629) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 1080989265498603620) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443285653) (lf 1022418281489170468) (lf 16443285653) (lf 16443285653)) (node (lf 811091) (lf 107763280150566) (lf 811091) (lf 811091))) (node (node (lf 10256777044238889312262) (lf 1116988374160179246) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16711622809) (lf 8486529190285791756334) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 1022435875957178438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121530463204868280) (lf 13959397456) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 122606218076311) (lf 1135019265344110668) (lf 122606218076311) (lf 122606218076311)) (node (lf 13624713411) (lf 1035927976699084854) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7674638246268285353998) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211543))) (node (node (node (lf 122887) (lf 3514795) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 14631026778) (lf 3959775243) (lf 3959775243)) (node (lf 1062963875027697804) (lf 1022431474152505358) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980517101) (lf 118757591285786) (lf 16980517101) (lf 16980517101))) (node (node (lf 6420178585566483398790) (lf 117658348478550) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1135002771930857516) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 1130512369261789222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859763) (lf 118759067680816) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 15436128358) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 125356808634426) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 16846225512) (lf 52232909938767) (lf 52232909938767)) (lf 139105000128748)) (node (node (lf 19327623184) (lf 981902375437156438) (lf 19327623184) (lf 19327623184)) (node (lf 47834058006599) (lf 8486529206778466173004) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 6789077440436839301140) (lf 66528037642341) (lf 66528037642341)) (lf 3260709))) (node (node (node (lf 598041) (lf 3285391) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 1144014371514466358) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1022407285433204758) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449731119) (lf 936857579513495584) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 360455) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 1144016568389681196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 15235153968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 104466221613116) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 837769595309211702) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325111) (lf 16107044942) (lf 12819325111) (lf 12819325111)) (node (lf 14899937488) (lf 90169349013516) (lf 14899937488) (lf 14899937488)) (lf 1148555359906676926)) (node (node (lf 1026913085091496068) (lf 1135026961925505114) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286983) (lf 1144040757645852750) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 91269397528596) (lf 136904835899593) (lf 136904835899593)) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 8486322024707362447494) (lf 1135043454599921784) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107553867) (lf 9372063014101892137072) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1044917583901622294) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 139648580960334) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728659) (lf 16845586458) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 127554355527716) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 918829990555516974) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 8855256906177794457646) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885001) (lf 16845865020) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 114362363281476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094669) (lf 1116994971229945914) (lf 10403094669) (lf 10403094669)) (node (lf 12819341497) (lf 139653412798566) (lf 12819341497) (lf 12819341497)) (node (lf 134705812644037) (lf 6124994650483552600078) (lf 134705812644037) (lf 134705812644037)) (lf 3195149))) (node (node (node (lf 1597603) (lf 3211609) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 963865988372807726) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 15234859020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 118757322850326) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 95668115922990) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 1080990365010231398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098997070428668052) (lf 1022425978070679588) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056437) (lf 122056931524646) (lf 2056437) (lf 2056437))) (node (node (lf 100615985488019) (lf 12214902838) (lf 100615985488019) (lf 100615985488019)) (node (lf 33539064422427) (lf 9372080992216517935150) (lf 33539064422427) (lf 33539064422427)) (node (lf 104576584825607806998102042) (lf 16845946950) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 122060286967896) (lf 1007675) (lf 1007675))) (node (node (lf 105014031999119) (lf 119855827861582) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 8486484158687564480566) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 101164599672846) (lf 131407143297191) (lf 131407143297191)) (lf 3326231))) (node (node (node (lf 1171591) (lf 3457381) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 16644292728) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784583) (lf 15234875406) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484301) (lf 936845484885409824) (lf 16980484301) (lf 16980484301))) (node (node (lf 783713206178758790) (lf 131951999639664) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 13690830892) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 122057602613296) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 16643981317) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 14967070935) (lf 78074720927756) (lf 14967070935) (lf 14967070935)) (lf 1139548161054703804)) (node (node (lf 2617548835) (lf 1080981567373705302) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150621000632472748108) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 84672327663636) (lf 66528037642281) (lf 66528037642281)) (lf 3227943))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 90673421238057828838834188) (lf 1080966175754420282) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716465226405969936) (lf 1130500273559961622) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718439) (lf 127550328897568) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 8926117932) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 1135024762163740716) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 1022425979412856888) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 118759872987196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265106) (lf 963870384875814966) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 1769680) (lf 96766418878476) (lf 1769680) (lf 1769680)) (lf 3219847)) (node (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 9298140915524447191126) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 103364025614356) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326265)))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1294380) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 1022401787203895308) (lf 14698504387) (lf 14698504387)) (node (lf 1941707) (lf 91269531746326) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 1117010365936238678) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569923) (lf 6644531232) (lf 14698569923) (lf 14698569923)) (node (lf 1085497268139327664) (lf 7674674288259443916838) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 151734215417860) (lf 963865986829303854) (lf 151734215417860) (lf 151734215417860)) (node (lf 11511308765289750265880) (lf 963865983540903982) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 12751495230) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 127556503011396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103364428988556) (lf 963882479369502796) (lf 103364428988556) (lf 103364428988556)) (node (lf 104466222612656) (lf 138555109113976) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074085041039229092) (lf 84671925010446) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 1116988375703683118) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 1022407284896333838) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 90170288537626) (lf 7584194605) (lf 7584194605))) (node (node (lf 918813498284261508) (lf 100066162434102) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91882494582086001678942224) (lf 1135039058096914544) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 15235055652) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 101166881374256) (lf 2056439) (lf 2056439))) (node (node (lf 6715326495144419672198) (lf 13691314252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94905178115550791936065562) (lf 131953610063926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331803290) (lf 16846028880) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056379) (lf 127558247841886) (lf 2056379) (lf 2056379))) (node (node (lf 855771350710796430) (lf 131950321729614) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13758931139) (lf 963872580610670650) (lf 13758931139) (lf 13758931139)) (node (lf 8781695141208057757862) (lf 107761669537806) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178785))) (node (node (node (lf 139271) (lf 3457383) (lf 139271) (lf 139271)) (node (lf 33538393350187) (lf 918834390145531958) (lf 33538393350187) (lf 33538393350187)) (node (lf 52232104501263) (lf 1022408384810631188) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 12348489760) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 138549069406332) (lf 3288473615) (lf 3288473615)) (node (lf 1499191) (lf 15301640236) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1022421580829409328) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040053) (lf 104465953177656) (lf 2040053) (lf 2040053))) (node (node (lf 10268893333) (lf 16912449541) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 119860458373196) (lf 16980091067) (lf 16980091067)) (node (lf 14967038111) (lf 675616912067182604) (lf 14967038111) (lf 14967038111)) (lf 14093884496544902398014)) (node (node (lf 12013838499) (lf 1144031962022789206) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 1135024762163740750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108608659657) (lf 81370034733076) (lf 128108608659657) (lf 128108608659657)) (lf 3522861))) (node (node (node (lf 1187973) (lf 3252619) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 981896879556739148) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432081) (lf 1022435872735952918) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 7010510435711887654948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 125353251864620) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1135033558256893996) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549304248486395928) (lf 1130525564609478712) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712130791) (lf 107764890763326) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550660251) (lf 1080963975187660854) (lf 12550660251) (lf 12550660251)) (node (lf 17114325167) (lf 131956025983066) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 7674728317161321299980) (lf 811075) (lf 811075)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 1117018060974129252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 8486529214475047567450) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 107762072190996) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 119857371365420) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 1022418279878557708) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958091) (lf 8560117995003019984918) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746023) (lf 1080983767940464730) (lf 131404458746023) (lf 131404458746023)) (node (lf 14161584277) (lf 1007648) (lf 14161584277) (lf 14161584277)) (node (lf 958515) (lf 103365233573926) (lf 958515) (lf 958515))) (node (node (lf 47832447000599) (lf 1026916381612605486) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 1135002771931119662) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278171) (lf 1044959921273897028) (lf 51133398278171) (lf 51133398278171)) (node (lf 1121531563521933496) (lf 13288308806) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 103364428988556) (lf 1080976069681348684) (lf 103364428988556) (lf 103364428988556)) (node (lf 12617973936) (lf 8043618185729653817398) (lf 12617973936) (lf 12617973936)) (node (lf 57731273252903) (lf 1044913185855111182) (lf 57731273252903) (lf 57731273252903)) (lf 3277077))) (node (node (node (lf 1220741) (lf 3539291) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 12483543098) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1022418280012775438) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 103364428267546) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 10604306510) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 1144052854421438588) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 1022418281623388198) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056419) (lf 107763951239216) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 191321265094732) (lf 1859676) (lf 191321265094732) (lf 191321265094732)) (lf 14020088513050675347516)) (node (node (lf 999903581552427150) (lf 138547525812302) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125907840344261) (lf 9298140900131284402234) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 9530212366) (lf 62129454243941) (lf 62129454243941)) (lf 3293473))) (node (node (node (lf 204817) (lf 3391851) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 1035927980457377846) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022439171136667668) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 891820483057057824) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 95666437472300) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 16912449580) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1022435874480783408) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 118759604551736) (lf 2023543) (lf 2023543))) (node (node (lf 14563877013) (lf 17046683653) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 138552156323916) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612319) (lf 828739301008474124) (lf 140202699612319) (lf 140202699612319)) (lf 140203773386943)) (node (node (lf 10773096719422698307588) (lf 1035947770123173978) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035945575395639430) (lf 1135026961187029070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 7231862348601457147924) (lf 132506789404841) (lf 132506789404841)) (lf 3457327))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 1135019266887614540) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823225868432) (lf 10067337238) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510795824) (lf 96768029491236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422740499) (lf 136348502523948) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 11677581358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 1022421581634715708) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 12751437886) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698373275) (lf 918836587625283642) (lf 14698373275) (lf 14698373275)) (node (lf 105015911243935) (lf 126459138850916) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 114358605185036) (lf 1859779) (lf 1859779)) (lf 3383707)) (node (node (lf 127005338443943) (lf 1144039658738401380) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 1007725) (lf 114359142055956) (lf 1007725) (lf 1007725)) (lf 3277117))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 6715398561535624495238) (lf 1135039056419192944) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638143177) (lf 9372026979807314968678) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 936831191234117654) (lf 909355) (lf 909355))) (node (node (lf 1646761) (lf 3416479) (lf 1646761) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 131951999451214) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761491) (lf 84669039869978) (lf 1761491) (lf 1761491)) (node (lf 132507057856689) (lf 108862657576996) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 11678031918) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 139649654702126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777865) (lf 1044959920737026108) (lf 1777865) (lf 1777865)) (node (lf 9372063017957162926262) (lf 108864805060676) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 120409073901723) (lf 981886982408585274) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833759) (lf 131956831289446) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076773038304280644) (lf 7674512145478718750734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293449))) (node (node (node (lf 1597579) (lf 3424599) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 819750800296689710) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140365) (lf 1022435872064864268) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 107762206408726) (lf 2056363) (lf 2056363))) (node (node (lf 7453250302387237781643) (lf 136348502523909) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 1117018062517633124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134154915823812) (lf 1022420480512458788) (lf 134154915823812) (lf 134154915823812)) (node (lf 811059) (lf 108862791794726) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 1135002772669693998) (lf 100615985504407) (lf 100615985504407)) (node (lf 1116994424628641944) (lf 9371972905825460846638) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 104576584825608357357961242) (lf 1044959921408114758) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024123) (lf 122059750096976) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031887) (lf 117656670355534) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 8043744286519220420662) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8560081961807954444302) (lf 131407277777095) (lf 131407277777095)) (lf 3227927))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 15302115428) (lf 11745452195) (lf 11745452195)) (node (lf 1062962225558880396) (lf 1022435872199081998) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177933) (lf 127553684439066) (lf 16175177933) (lf 16175177933))) (node (node (lf 711647915559436422) (lf 119857371734106) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3959873587) (lf 1144009971319816236) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 1022431475763118118) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 999895880608481328) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 15436144742) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 126456320278586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 639588115048153100) (lf 69825364451415) (lf 69825364451415)) (lf 1139548161054703804)) (node (node (lf 158331889188880) (lf 981902375571374166) (lf 158331889188880) (lf 158331889188880)) (node (lf 56630151028807) (lf 8855464088253328293964) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454227497) (lf 7305586274501646270484) (lf 62129454227497) (lf 62129454227497)) (lf 3309861))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 59927477723173) (lf 102265185222714) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396576851988690042896) (lf 1022408384944848918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175194343) (lf 13288128544) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 1105964) (lf 11879456911) (lf 11879456911)) (node (lf 101717107957911) (lf 1135019264605519916) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 11812167728) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 107764756545596) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707979) (lf 918834388602028086) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325103) (lf 16643981390) (lf 12819325103) (lf 12819325103)) (node (lf 1818840) (lf 7010510422517748121612) (lf 1818840) (lf 1818840)) (lf 9408965512754617893054)) (node (node (lf 1026913085091496068) (lf 1144034161046044762) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 1144046255204073550) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 96766955749396) (lf 136904835899561) (lf 136904835899561)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1144050653854679160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 1022395190134030348) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 10066591766) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 981902377114878038) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698602707) (lf 124807186710560) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 6789194543922755797030) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161240211) (lf 95666437734446) (lf 14161240211) (lf 14161240211)) (node (lf 1405154423445192728) (lf 9297978763947629002798) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 16711884953) (lf 1022425979815510078) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 8560262135479863541828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684845205) (lf 1135009369739460666) (lf 12684845205) (lf 12684845205)) (node (lf 12819341489) (lf 136355548954736) (lf 12819341489) (lf 12819341489)) (node (lf 128108474179749) (lf 7305586271203111387150) (lf 128108474179749) (lf 128108474179749)) (lf 3244301))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 981880386882322478) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947084) (lf 1022398488803180558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 122055857782806) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797121270329483268) (lf 1294469) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 1117019162029260902) (lf 1450033) (lf 1450033)) (node (lf 134154513055892) (lf 1022435873675477028) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007267) (lf 127554489745446) (lf 2007267) (lf 2007267))) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558541550665770) (lf 102266795671606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245001371) (lf 1022435876628267088) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072827) (lf 127557845188696) (lf 2072827) (lf 2072827))) (node (node (lf 122606218043535) (lf 125353251864654) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 8486529194683838267446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 103363622961166) (lf 135805189808295) (lf 135805189808295)) (lf 3162395))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 16912728188) (lf 12550758539) (lf 12550758539)) (node (lf 44535523106831) (lf 16845488142) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399366860) (lf 11811553312) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1187857) (lf 136350046150776) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 639020) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 15235072038) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 127555160834096) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 16644087928) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 139650460008506) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587355) (lf 666609712812425228) (lf 17114587355) (lf 17114587355)) (lf 2089087)) (node (node (lf 3422855203) (lf 1117010364258517078) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821732469624815622) (lf 1026938369496236110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 828743699054985236) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260711))) (node (node (node (lf 1253511) (lf 3391859) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1116994972773449786) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 1022425977131155478) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 753696) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 9060335660) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 1144031961552699436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549287205854838808) (lf 1130512370469748792) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986798647) (lf 12617220156) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064576834265098) (lf 981884783385329718) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12819292319) (lf 136353804124246) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 101164465455116) (lf 1859683) (lf 1859683)) (lf 3260675)) (node (node (lf 30239724216359) (lf 1080989263820882020) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 9371927891819419615318) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 7674701299961603538964) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 112160789856300) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1022407284762116108) (lf 14698504331) (lf 14698504331)) (node (lf 1941675) (lf 6789194535126662774806) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 1135024764445753430) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 127558583386144) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 8560118003799113007142) (lf 974965) (lf 974965))) (node (node (lf 1220755) (lf 981880385204600878) (lf 1220755) (lf 1220755)) (node (lf 1405189058262794264) (lf 981880382318821422) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 52233044189259) (lf 15235268670) (lf 52233044189259) (lf 52233044189259)) (node (lf 136905641107641) (lf 8560226107782356140102) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10335977612) (lf 981896877879017548) (lf 10335977612) (lf 10335977612)) (node (lf 12752224440) (lf 139654620758136) (lf 12752224440) (lf 12752224440)) (node (lf 9003056068993060733092) (lf 792711602964267022) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178773))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1135002774213197870) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 1022408384407977998) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 91269800181786) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 102265185689658) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1144046257351671920) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 11006861348) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023651) (lf 103365904662576) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 1089614) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124557991190806554) (lf 136351656640566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020317460381850) (lf 1044959922616074328) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 68727329235005)) (node (node (lf 999886538786652302) (lf 131950455947342) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907840311491) (lf 981886979388588090) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 108861181181966) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211553))) (node (node (node (lf 204807) (lf 3260777) (lf 204807) (lf 204807)) (node (lf 33538124898341) (lf 100066161967158) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465414) (lf 1022418280415428628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 12616957984) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 139648581017726) (lf 5435957263) (lf 5435957263)) (node (lf 31339772796967) (lf 15435874348) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068487) (lf 1022425978875985968) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 107764488110136) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393367) (lf 16912523388) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 126457528238156) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 82472767504396) (lf 17114587295) (lf 17114587295)) (lf 14093884496544365527102)) (node (node (lf 11476983971) (lf 1144031961552699399) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 1144031961552699470) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108608659625) (lf 1044916484389994516) (lf 128108608659625) (lf 128108608659625)) (lf 3359023))) (node (node (node (lf 1253509) (lf 3375481) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 1035940075085283404) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178579089) (lf 1130525562327777302) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 91270471270436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 126452763508780) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1144052852273938476) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777879) (lf 1044959920468590648) (lf 1777879) (lf 1777879)) (node (lf 16712130775) (lf 108864402407486) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698143899) (lf 1116992772206690358) (lf 14698143899) (lf 14698143899)) (node (lf 17114325151) (lf 136354072559706) (lf 17114325151) (lf 17114325151)) (node (lf 811043) (lf 8560172032700990390284) (lf 811043) (lf 811043)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 1135032459349426276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 9371972930014716657754) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 7674737328758622568468) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 126454441230380) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 1022420478901846028) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958059) (lf 101165136543766) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 10604306437) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 1135026963469008986) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443449541) (lf 2056224) (lf 16443449541) (lf 16443449541)) (node (lf 974947) (lf 7231979452087373643814) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 1035923580867362862) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614297257) (lf 1144009971320078382) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398212635) (lf 15235317828) (lf 51133398212635) (lf 51133398212635)) (node (lf 1121531563521802424) (lf 122059079008326) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12617678988) (lf 1117004866700378188) (lf 12617678988) (lf 12617678988)) (node (lf 1597507) (lf 9297996782744185028662) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 9529720846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293461))) (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 13691502668) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 1022420479036063758) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 104463939911706) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593105863934074886) (lf 117658348077061) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16174686377) (lf 11677319212) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 1022420480646676518) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056403) (lf 8560181059691454447664) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 14630821978) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 12482887738) (lf 105015911211163) (lf 105015911211163)) (node (lf 191323345494106) (lf 14898978910) (lf 191323345494106) (lf 191323345494106)) (lf 14020088513050675216444)) (node (node (lf 158331889188880) (lf 139646903238734) (lf 158331889188880) (lf 158331889188880)) (node (lf 15369609413) (lf 8855464078357723643962) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 122055320911886) (lf 66527500755045) (lf 66527500755045)) (lf 3326241))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 59926672416805) (lf 1080963976731164726) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 1044959918052671508) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927727) (lf 936856480001851424) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 95666571690028) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 17046683692) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1130525564072607792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 12348784696) (lf 8523817079) (lf 8523817079))) (node (node (lf 14564139161) (lf 17046741118) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 139651667968076) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699579551) (lf 936825693675978764) (lf 140202699579551) (lf 140202699579551)) (lf 1148555360443678942)) (node (node (lf 10773348921001831055364) (lf 1080983766262743130) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1144034160575987790) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 8560027921910960783380) (lf 136904835915977) (lf 136904835915977)) (lf 3309873))) (node (node (node (lf 1384593) (lf 3187075) (lf 1384593) (lf 1384593)) (node (lf 61026049777679) (lf 1144026466142371916) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 16845553686) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 101166076067876) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 138547391594540) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 119858445107246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 1022425979681292348) (lf 16711885015) (lf 16711885015)) (node (lf 17114783927) (lf 122058542137406) (lf 17114783927) (lf 17114783927))) (node (node (lf 102815008776339) (lf 102263507501114) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866543) (lf 131956697071716) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 9395994636) (lf 1859747) (lf 1859747)) (lf 3178761)) (node (node (lf 127005875314855) (lf 1117019160485757030) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 122055723565076) (lf 893003) (lf 893003)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x112c14141fb960607ec59b4fa78fb63d4643d88528b5708f4158828084bf07b47d381d10b562ddc12f8b03040219ac3388b67172e15247a84fbd9f7a16827a8cb8f17121b9c2b986510ea2225c3bb88530b4216f45c086db1ea1097e2d58b7703da097c5cb8fd91fa93d1e7a3860c9fb319b45c4857316ce10343348b8f0e5619447e08fd90eea2174306863515b53f662b98851149a157c5b786ed1faf0f242d24fd584be2e5c13789530cda083437f861b06e21d8a7e9c85510da20a212fc5ab16ee097c131c54916cd097e5b38fa71fa209bc2d58b770e5607640e881ed12a610341318fd3171208342b9825f15b53f4e2d58b77081a3e9c7e882630e560764328861f0c3607b43338203171e2cdc1b1875911321de43ee8fb1050209045a58a4d06d20d0a7e8c6e70dd62e241018b3684c70d342d58b770e5619441a98b4b04820d843ac88950eea1fc419786a704c62b6a7e5c35316953f163ac8faf9f5e0a027ddc60d10723a06436885e84c708f439583610eb222543ba885d0c1a18fc1ac8b9484bf08f4328884716960d843ac8895113229343ba877910ba1f74306828104c6097c1b78e80908f187c30d8365068516ae7d381d9108e2e242d685ab0cde19b41018b0316ce2e5c7dd855114993efe163832e9f773eec2a58b6f091e13dc26f4fbb966e1bac3948fbb0ca21d6444a87750fe2122459b861d0c3614e40b18fad1696061c5264fad84820b1c19b48479f4e00b44a9859b108e1b7437786e70dda2cdc5cb8b6f091e15647d686ed16de1bbc7e28b369f5b0f5c1fc8fad09c5211e2cd8fa7005a254c7e58543108e2e3c3358669041a2e5c5b3854b16de2934382848f02663efc27183f907ad211e7e48b950b363e9c0e886731fa2211c36586d11ea22e027e8c59b1f96150c33985731f4e0744328861d0c3607b4441877d109e16842de8b811f9e3d42423c59b1f922e547e585430c6219cc2b98fa703a219440f68fd31ea22e042de85a1109e1df442388671fa13f4e30e861b1f9f1ac42984f518c32183c7a84fcb8b363e9c0e886190c1e3f2c7e98b811f9e17d420086db0b313f4e7e48b951f962e3c31885730ca207b42de86d10b42213c3be884710ce220c7e8c5890c621c9c328873d0cf2096c56d4fcf9f4e074430c860f1f9b1b6c2ca4fcb9f922e54393859b0ae63e9c0ec865103da254c3358669160608345cb8b671f761d6444b877710a616941e183c916de3f165268fbf891e1c142ad813309d13eee30f861b06b60d845268b4b030e0d2a7d5cb970ea31ca43a84f518b2a3d442cc4fa792a63ea47df8b6f1f4e3f1417a8fbb1f5619bc5c48671172e1b9c39485730cd62e3c328861b0c3207b424386c90ea2225c3bb88530b4216f436d8b809f7f3eec7d5866f171219c45cb86e70e5215cc5b3865103da0f247df4fbd8e523ef27e4c61b0c1e3f1a7e2cfbb1f5619c45cb866f171207b42438fc49f8f1b643a24fc58dce1ca42b986510ea2225c3bb88530b4a0f0c27b84e49f87149421788351126203a7dfc5a51f7b214c3bb88970ea13eee7d58671172e2d9c14e829f12a63ea42a1854b149a2dbc09981bc9f57254c7d482090b5a1c0c3368b67172e3eec7d585430a92152c5bb8b6f091e13a27d5c66d172e199c5c78b0303da3ef4526861f0c363eac1b08b4b05923ee27d5c7290ca23f047d586511f7d3f0611e8ada9f7b0dbc5264fbb8cda2e5c3948b670cce2e3c581865103da0bdc17a8fad16de1ba42a58a4d1f761d6444a88990eea1de441b87dd1f7a2d2c1208fbf9f620a027decb670cda2e5c2a587290c3e186c1a5818702c62ddc240840d0a593eee30f861b06c22d2c7dcc17506953ede41a8fb59126220a7d9c86d0fb93ec61588ada9f5f1f7443688989f5b04cc5264fab8fba1de444c87569f53081c337820a9f4f014438285ab04153e9618a80690fd23e8e43287849f430e8c1eb41e5807e089c0f24f9f80a208a414782069f3b1e640b7c8810f6d05b62478532820b05bc004816c8207041408186c89f3704d438281369e6f1c0c79b4f9987ee11f2732c03d02b6022272fc5a907f63e420f2c1d103c9397672e83e307c2397a72ece6507d239727cbc3f507ee11027c8c0511f213e56028822b011100060058001043a07727c9c4110c553e46105802d07b13e3e02983fb01113e3673986751cd13e2e2bd87310df61b227c4c8810f813e1e113805103a2082a7c2c0510456082c00b80889f070144114820c9f031cc43798f7a9eff11bc0444f7d8aae159a7bdc67106ea1d827bcc323064a02227bbc405011106162fd86010d520cbc438887b0fe506060c08185005d3dd644987ee9ee71ca416386eb066e3d643a94f718eea22527b7c6c70a713db609984e29ed715e42c94f69868a0d1c35986170e993d9e3d388750f293d9638286c89ec705d41a24f61826606e27afc7290cc210343a886a10a493d762bc8f5b877e16627acc8951eaf221c3f84f558e6a3d4e1a983429ea310042fa4f4f8e5220d441b877d0eea220c44a873b0bf21d427a6c48f0a713d2e3948663047a1d4c7a4c60d112a3d1e443885c9e8b1cc41bb87649e870b1c19a4f4185920b3c1054f3f9126224279ec6d90e99226e3bd889a9e7714dc36383489e7314dc24a8497005d3cde2bd866f040a16e22f7c6ff0ecd17b62f680870bdd) (q (ReplayFast.packedGroup 6 0x2d9c3b68a4c9eb71ca4373865b0ea516962b985a49e9b13dc2b24189882a105c2a1873512a6253c0c4802f092e14ca73dc37f0ec120ee1c287608fb308b411385948e9b15ec2bf82088e7f3d243a847398efa216c30642838c1a0a0442e88870fb1097e30688831126216a0e7cb7704be2b6c1418b8f0e6a073c39f8739172a191431586af0e991cfe1a98283171e1cd430b873f1e7a2e523bdc77b10751cfe0e78953129e3ac45ad8473088a1104348856d01660eec114850b01111ce61418b8f0e6a073c4a9894f1d623d345ad86470c563f5423980b10889097e5bb8549081a198439486150c523d6c0ec8fd10ea2224444a877d0eea220c41b885d1ebe2e5439f83530e6a0d241a181630a5a1a6c3528adb04be18fc39e425f8e72183411e825e8e7f152420687290e6a39ec294873f02c60d341a44f5f8db21d3639a874c9eb7185439a8f5b16b63ac45ca86d90e993ac631e853b1d613d6e3148953129e15bc56d8f4d172a0b44314873502f20d5c1a44f4d8c7e0b442a486610e521cd40f68179022e12341a4834b02220d341ad811b05ee1d5c59b8891112e1bac3be877711061f8439e869d05c93ac62a487291cf61cec441877d106a22447af4e7b8a92103433087290d2e1a6c3a883550a49253644388368507253c14181d1044e078a3a5c4170e95062605281890e971054017456f8826103c017445386ce0d0a1aacf71106d0a0e0f68b670ade08ec30b86230c52092456d8b0305062e544a68b5b0e6a0d543a54283856218d432a8729129a2d6c7a68283112222643be877910ce220c3ee86790b5616ec1ad836308a62cdc526873d059239ea141c2b10c6a195439487570ea20d6c1b186970d3e2cdc52682c91cf61cf444188850efa1dd43eb885b10d20a0c306844b0cf939ee39a834d1ec5253615886350caa1ca439a8461081219f4433877d10b62244306869f149a1db43a8456f95b62d9c32a87290e6a073c0f68953129e25345ad8f4d1f922ddc7ee856f0c56104c2078e7b0ea21d5c7e8835b005e0b441a5817f149939ee0f68b67129a2d6c7a6856f1f922ddc7ee840d0c6a195439488950eea21747ad860d1cf608f437386eb1d613d6e2b88f5a9cf72d9c4a68b5b1f922ddc7ee8735039e07b47a6856f0c56103c209840d1cf63d6e5c086db1eb539ee32a88950eea217431a87290c1a08f458188970eee214c448877d11061cd40f68953129e3ef45c48201005e0b440bc8349069a0d5c73d8b949f7b16f42d0456f8caa15bc2bc857b17022e2437385bd1f793d467a888969fbb10345ad8f4d0c6a195439487351fb63f743a887570dd60d6c59b82c906953f763258b810ae21cd444888950efa1dd4441885d1f9a18341a6823d04be0d1a7edc17514993f6635087509fab15f42bf802e9f9b19343258b951cf62e027e4ca4d0e6a061c7e0c3691f630d4c1a34f4d8e6a15245bb8a4d08221db24a6c1cf12993ac67588b889d731ba42a58750929b0d4c4a6481190da20424a6c735129a15245bb8a4d06d2061c1a3494d88c218d432a87290e6a3ae433e88670efa22443a887570dd60d6c4a68b369d73102423086550e6a0abc1588b0306ce0aa41a180b70592116459b88170dd61de444c87508e9719343a54eb19606081459b4e7b8da21cf273cc885110e21a24a6c2c906851fc61b48a4c8fb73cfc43347c19126219a3a6c3550e991dc644a8775106e22443be88830a761cec34d85248623195414ec7290ea5097e1b38b0283f70ac433e41cf8c36187c0e78b97053a0d6c0fd8b4b04be2c0c1b18b3705923d4a12fc1fb1696097c0e78b971faa089c11686510c3a186c0f681fd0cd62e245b38b8f149a1db43a888970eee214c188476d8a8615242a58b7716de061c7a641fb853a073c5cb825f06be0d840fd429d9f922e5414e863f15b513c67da8890853b183c30c825f045a089c7e48b9508a6073c5cb8fd50e4e08a410886510c3a186c0f687531122225444b877d0eea1ddc441885d10de1f8439e873b15b60d3c5a58fcd170215c414e82c50d8e0b243548b3705c20b940a283170fd61dc441984f116ee05f429b44f18e4e146c240860d16de13c412a825709ee39ea14ec60f0c32186c30f825f045a089c7e48b950e4e114c32881cf172e3f543a988910efa220c39e834d15b60d3c5a58fcd170215c41a18349053a05f45818b771e96168e2068b6688a71b2c368859517010c4632886190c1e15cc2d185a0839f3f245ca825f044e08b411582290422194430f861b03da254c33486710cda2d9c5c78b03171218c40e78b37041e0764188845316960dac3348b8f0ce22c0c7d88eba88a71bbc3938241058e07841978287869e2b6a0f0c5730fe21fd43ba87790fb2214442f828703c21692188c35b06ba3d4c5a541cf839e29343388b031f820d6c3348b8f0c6219b45c48b670e4e194430c860f08a60c442d1c5bd1f9a2e02188c5730fb60c42229c669171e19c47d88b0286231bfc2b985a10b461bb41e18b6f0266157c18086c709d1073e16a866d171219a45c78671160619444a683711f82211c5a58fb1039d0786229860c839f1c9c75c8eb11cf20a042de83110fb21f943ba876d0fe21f040f081df069e073c197484785920d4c4234fd58dce1bac5c481ff166d1f6e427885110a61df43ba877710ce21743ed867b0c1a) (ReplayFast.packedGroup 6 0x20f23e0c7310df619b43b047778e5a0d7c3bb41cf8e5e3f1a0c3c187039e3f2a0c3c1cf1696061c5cb86170c26183c1b587759fca1d822aec87b104d073e0e78b950c9a2d6c3ba855d16ee185430987dd0a861f023eec1cf172a19145c78649170219345ad8b6708c2195c316857115b608fc396860d10b6224c43386770b7a2e242dd885f10da2264308860f108a0f0c2d886dd0df63eaa3e0c4890a6115765b387c116de15742a181cf172a19345ad840b15b608fc3248b810ae219145c7872d0c5a1844307865708c2211430683c310b6224c43386770b7616f45c487010b611f060e78b950c9a2d6c2058adb047e19245c085710c8a2e3c396862d0fba2e5c42a8b670cae118430686770f82216a42ac55d0a86073c5ca864d16b6102c56d823f0c922e042b88645171e1cb431686110c1e16ec2de8b890df616c41e18b67108b195c230860d1fd2115a41ac845103115760e78b950c9a2d6c2058adb047e19245c085710c8a2e3c396862d0c26183c2ae85bd171220d45b787dd172e1bec3af4835839e2e543228b8f0c922e042ae85bd171216ec32686130c22183c4a78fd90e022e5c2d985b103ca0f4c1e88b67078215243a9cf130b063a2a2aec1cf172a19345ad840b15b608fc3248b810ae219145c7872d0c5a184c307855d16de3f645cb86550c1a216c44988670ea619da2aec1cf172a19345ad840b15b608fc3248b810ae219145c7872d0c5a1f742ae8b968fbb19542a386e90e7d1df607780888eaf20043fb41cf839e2b6a2aec6130c1e1d941bb8a4c86af21b442a42878aae3d120e7ca4d050e224c441834f0e5a18b40e78fcd16b614ec5bb855106ad0b8e3068e810fe90a1e526834f0fde0b8c5bb8287172e22442ae855b1f7a1d5c5b7455d85c60d5c5bb43798e5a0d7c7df4287847e29342ae8379050e2cda171ca4d0fde08fc1a7872d0c26183c1718b970aae1d94143835b1f7e2cda171c23f0e5a3ef442d862d05c62d6c3258b810ae2168c306477588122d9a3a9c46116cd1a8e44887ef0e521d4c351832e8eaf3ae45b345299eea220a293c679055e0a921bcc2c70e5a1854309860f1e860cbc0b1835b0a721ae43b343578c2a184c0bb8534850f184c30783870bdd073e396862d050e1d020c4c3c91a55061e7de87dd160606241bc88370eea225434d8b890cde15ec0e788350efa220c1ab8b950492061c39a85270ea214bc34b862b0a523fd2229c5731fad073e5b38661039e0de441b8775112a1f7458182490e52061c0c489530d361d5c2938b8906b619bc15682a501ce06a404e80c686f30de43ee8b0306a63f021bcc357172a06240b1837908a51a6e373865b0ea10de61bc85298c2a1f74581836706ae2e5412481870e6a254c4a7835302f205f40bd834316ee1acc36382cf0a7600bc5ad83b51ff612bc2b1818d08850de61a983788a4f1f74581824903121d443758ff7166d139e1e4859e88a7139c34d852686f30de40b18357172a1f7458182490e52062439a8953129e05e40be817b16ee168c294852d0a7611fc2408b5b16de13dc2298ffb8d660b3c25383b5005d0de61ab8b950fba2c0c124874f0e52061c0c4873512a6253c1a3834906b60df41bc86b30d8a1b1c16782d1166e1ddc3a58b770ee22d6c2b7862b0542158427b84a7076a00bc05880a686af0d5c7ed8ffa9ffb039c0634ffb8fba3f045814ff98c8a1d1a7fbc73505920d941a54ff58e5218b439d4f7189ee158279dc40101111f763ee8a4c9e73104424485368e971cd479c83491e760b3c168874a90bb1ed43d7c87f0f5d1f7639486631ee206247b78b370dd61d6444a877510ba20dc0c3855116ee15545b7848116ce103429681630fb93fce0e083e51fe31eec7f7cfa300d11f760c3855116ee2d9c206836915b608f41a987dd172a18fc68a860c9e731cd4314824d049e3ce27f6c7b90fcf21d43f34f6f86a63dba7f5c2330be93fa642e888710253dc61a98f70906720cc3f5c8430fd53f9e24084c29fcb1aec1a14fe38caa1d427f0c66b0d213f7e42f860c9fbb19a43af4fcf9f9e1d227ecc6fd0ebd22163ba88849fa3118433e47718e56102c31e87709f931df4441873c9f831cd41248367068d3ef63308b669f7309243154fb1877e11027b8c363149a2cdc7b7c1750fe13da644988348a4f1cac29485270c0a3f627b1c6d90e913d7e33087568fbb1cd47b447798cd21d920c3c18714991dde37587548d371c9c44888950efa1dd444188370a52149c2ff869b0e751db6083813c85c73ac45b3418786d2061c314873502ea3ec20c3c18702ea1cd47e0418782ea0924581818716ee1cac0c4876d172e198c1a987f1166e1bac1b18759112e22643bb87790fc21f741b4824916061db45cb87f1166e0d8c375866304761cd41a282c5037206ec08d80b705c60a1418482af07291fc639a82c906f60d123b6c61f0e6a0e043b2448d8916123401741878e6a061c29a418983121fc45cb86290ed91fc60c4861f0e6a0dac2a1876483131fc40c48b970a861cd452683810ece1aec7dc47f18fe22dbc0c48b970a861cd430e8b670a8a2ddc526818707023dbc1a547f1949a06245cb86fd0a861cd41c087628313062452644e782fa2dda0c4c7350fe206247dc44e189ce1ae427042638cc61ca437583630ea50626167876d0312098c5bb476d8e6a))) (q (q (ReplayFast.packedGroup 6 0x188c31080a71fa940062a784189f4f067c0cc80970169226e32d85a090331ca433084590eb2226c40c4f6d81d202840634f53809a01441534bbd8e561cb45de4f419516152c54b4e9f8da6178438d4bfb8e561ca45fd4e9b80a613824fec6d513f939d62aa8f6c864336cc13b8ea2863f0c8418f47258dee1b5427c871e8e471c8c35587249acf15b44d4c51113510c7e18f8088928b01c400f81e68b27013c028830680d71b54286871a802f189c03c806b12ae005c66285d91ace39d42c947ef8e4e1fba2c9c627002e255c020859311c63a6c4a08079198a17640358d671f0224bc4af892d06be251274dc017057a3a6a4a2c63f0da224bc11f895f128a196c3514e9b863a0db41cd4d67857a19ac1248367054a3d047a948dd8ae6197c3778e9a802f189c4ab88dd0082164c73a80172012241c4a0892f12be18dc3688d35848207861b08d34802f255c31388dd1cea1c9c020859300d6005c03c835b1ace0b541039001120e250449789450c6e0904163832f03e21bbc32f81e1126d3a6e0f885a09ceb3a044974d6786b62374020859311c618fc4838941125a24bc11e86d106e2257c69ac6630d471c9c3514903807a010480348dd80d601e400b807b003234d41039001007e00ec0208593201a402449688dd11c6241c4af894506c607c473a82651acd23760358079002e081c01d803f008223744af86eb120e25044a28663047a0d8c2b881f11d3e39d46b3858304ba16847d3828091bb237448188f706c607c41a98e9aa01b0da4457500b8da218dc39ec7270e7940062bd90009a6b1be418e82c906ca34d4180874d0412176433387230b6213341ea50098de634623e9c86d0fa5401e28484a8a00b00ec02084730891400e1e48ea6a003176437a8cde9fff199c3474fb5844a3e92351c73d1f6a1a8a40bc86d102d3f262a387508fdf3f243f74ffb85a61b227fbc72d04820d741974ff59f661fd23ebc8930fad3fa61098ccc9887310c0344fcb851a0a4c1a54f4580d2310c0574d35863a0d9417f4d198cd21d8267ac31d19df0dbc1cd4cdf8cce16ca66cc6f7199713fc38d4cc58cd60af43474c77863a1be438e45938af2164a429c85310f620522c9c6d30bc2164a5e7c4f909bd2136436884c8c4f189c01e80410d7e1ab428484ac9047196c2cf478390ea1e0c03447bf904607043ff87be923711ac425cf4500d11b06425887b11111ad60ab80888c4f246c5e786270d82186c3488d190d6a1ab416088551ef227f2638c28f041120ae41587a390fe1e8a4d4c51301111b062ec85bb0ae2013402986c10e3231c463b89a890df221c43786a898ef34d4696844f189d26a635f804f00a61ad427289a91a7212ec6964c71809e31fa360c051009e1ccc39886c10d6a1ab438f830318e231fc63b82dd19f531de0288cd098e313ac4bd896f12e625ac32d854909fe25b424083c91f0930e663f82dd19a1189e5e78d191872189a4e3c34f11cd189e35a86ad138e1c7c34586271ef11e163c2806898db0704634cfcb0f4d189e69c8ce90d7e1ad4313861b009e0134028805318fe313c66882a71a5a139413b84bb12291e664408798987334645e789c70bb21c2403680cf187131261f584f4987330e464f4c4397ba1e0261ccd3902a21afc35684a71f4234b41f28fcd09e930ce3dc81c8938f11ec38c868b0bd6189c30d85130ac613fc5cf8f8f009e013402882a71872271c6368c77186631c413b84551221271e0268c691886271c6244c699872013c35a86c100a20c0c30d8627009a0a9c63489c719ea3fa466f49c7897e271a634c04f0d6a1b0402883030c36189c02682a719b23fa467749c78e661cc44d489d90a92271a61cc051009a013c61c8c69198a332c25f845513513fa616e827712113f9607a81209767056409a478d837e05be0b7878c973f144c7a14b1386c62c4a587cb9f161e2eca7ebc8970fc321ec3f0487190f621c4354482f90ea20ba7e9c7b50f2721fc3c94fcd838220bc7e5c8750f713f1e1ab87f49f7f0d745d94f858dda13047e9859e9a8b20745eec8810f19216e5ee854710b52f765f6854b17b934861af8b0f86c22c3a5e7c91b1a32186c347868d179e00fc0208d451972160c6904e81869e238a5e7c0ef0d5a1ad438e8235179e1af430d80891f2a014c2d989471a8a33442ce8d2c9237346435e86b50c361ab4740891b0bc21a3c34685930e3a165411a80ef0082022400f823503c5346635a861b0d5a17a434684030e35246e48d87351a313d0e23d80889d03246c39a8bcf0bc234666868b83168a0d3c56a4bcf8d6a1ab438d815f0e39246e48d86b50d5a142438f49fd8a261c7a48ec5470a922f3a3dec7df0392210c3de491b9e8617642f482391d02189c30d838d07260c9418e8d190d2233a423d8f85123a3344152827512352476398832513f61cd47bc89fd13120d8448e47858f0a044c432879c9f4701a47d188309e8b3d143c14fbd87de054427a846d1f5720bc7a2c875103d3d0e30d8f3d87261a3a4fec6270c363e54044804d05591f0e43a87c293f727ec4fe80889d031ad430d86ad0bc21a3c1c9871c9cf703a4044489182be022242fc2bd0735216e2a48bd490ab0b0415f8088908b19ac15447dd8e5e3cf2258c3330fba14b2254c4a90d6212c2413c3a90746129a3fbc7310ce239ea3eec7f71002) (ReplayFast.packedGroup 6 0xdac1a99099868a0d1c35d861f0ec1425e3c8879c8eab1b7c3aa477586fe1dd284ac205060d424e0838136a123187c1a548878cc6221a847c2c906ca0d0a846c353072d20ee37f86711075422e1658208a113036405750878a121c6a842c40d0cca116a278c73b09e21d52841c57b0e021b223ecc6d30fb118263048524a10316ec46e507f8de61d8a838c67120e14176369905c981b1bac3728c0c9f6f18f47db507d82aa04d273ac6651ce941ee1278346a0f31fec3cd81129fe33fc40df507782b204ea83ac22b04191dd633882490ee941ce24384aaa0e30dd43b3474b82fa1d2a425c84b08d117fe36f86cd0bfd41be44a88850e7541b620885308fb31bd43ec50158ba64052835c6fb0cda1d7a7a7c5bb0b6118161b3903a8bff3d3c29285ff0c0a1cec27887508fb3174c3ec506986a60d12833ced90976387a82dc4110c960efc819856308811f662d885b70c1e19bc3ec905b040d4196275870ca0c713c439e506183aa078a82fc17d06a61d2a82ec6f50ba61c6c38e84eb064613041e185b10b6e183c7d4905b83a2165282cc3a307a90cc639e85290661415e33686fb0b7216c411685f6a0ab121c25340c18496030415450539cd2399c2278d9ea0a308b4103504f820e3e6a826c94d0a4901a61d7880900d1213e4278876a09721042dd870ca09339ac73384bb1c1d0ef632583bd1ed5411e44a894d200d411604e80c48a1b1b54286871ea08708e42f850418d9e16fc387503f847217d281ec2a90556091c105503b84920d0a066c09d019940563259014a07339cc735870b1ca93ede7db8742a06f089410b886ca06b0d647b15033891240c61df84a6a05f1b6c7b5502d877e121c27b86db094d3ec63258fb0a057027406350298ce21bcc3af50278a121c8a812c2bb05720222811c649039d40862448530a03f19c47ec501d86ea406e3388764a03318f439d50178c961b6c80ac3bf1ed5404e36690118c7a14ec8038fb70e75402607480ca8c9b19343a25007890214ec7f2c40b0a493f7e11781ea9f9f08dc2f84fcb881a14927e2c10702693f0e2a6848f0a613ef612083369f5b08bc0f14f85846e17d240ac8151ee715742604f4581ce032a73ac23d10b131c6755859d1e352e7e1d183d891373d1c428489380663d12258c72d0961221e3948fc491031cac7e1487f809a401a43dc5731f0917f623c8b9e830b17f40c2487981c23ef2273c6ed09cd21d63998fce8eeb1cc43ba487386be3dca436c573113521ae3828e7490771cc441d48658e6a3f2a431c0471fc9208e2b9882290c3014463845ab8cb216aa42bc35d1f590cce39683328b0f15c42c3459f8ae6167a0efc03703bd077601b81dc876300e41d843af80720eba055c033015502b601980ac815f00cc0574123808e048a090c047024104960238124823f011c08f40bb808a02ea05ec045017902fe02280be83eb01240fa41f7809207da0f9c04903e5045601a8114876700e41d941f9809207e2089c03502250f3602583cc879f012c1e743cb80960f2a3aac7290ea916862b985a09093221c424484f9126213a3b7c8650edd1f3e43287ce8f8b21943e2479190ca1e42410c86510ad202e4328820900f21d440347cd90ea1f323d3c8750f4d1e6e43a879a900321d440547d590021f5242cc86d1fbd210e436886a908321ec43c47ff8ffe2102404c7ff101120fe3ff8858901b1ffc40647df90861f7a3e8c8430fa11f1e42187c68ed722043b54805910220fa3fcc88110091f2644087f88ed321fc3b4478990fe1f22354c8730d511836431860c8f0f218430640698f1201a23c0c78700d11dfe3c080688ee71dfc03440118ee600423b7c76f00211dae3b58010906f225444388370a593d7e3948f5e865f1cb419743378e5a0cda198c72d06610cd639683348e771c9c39d47438e4e1d0a3a0c7270e811d6639487588a5b1cac29645258e561492295c72b0a5516262b885889767013c5d950058e62402268cc7311a313ff60268ffc99bf15ec66f472f8c8e4012313c72f0c4d1de639887789ff31cbc7fc4fdd8e623f727ecc7311fb13e6e0278f9a9f5301447d44f638e5e3d8a3ecc5790fb13e860298fa08edb013c3b64eb98cc23ae20b6c73302d9397e1168e5e9ef71cc47bd420780a2081a104c0510411082e028820a841f014410743d980a60f621eec05307b90f5e02983d687ab014c1ea43db80a60f6a3b1c7310ec51d8639887608ecb1cc43b2475f8e621d7a3b3c7310ecd17be39885ee841b014410645358e6614d2299c7330a650d2e39a834a8a731ccc29c45318e6614c229bc7330a6d1d263978748875715f41d540c9809a0322066c04d019916e62bd85b8826f013c09b4139809e04e209ec04f027904ee027813a8197013406540c5809a0312063c04d018d02d601d80b4826b013c09a45958af216522cbc5790b2d16de2bd85b68b6b15ec2da45b38af616ca2d8c57b0b61078e01f81e283d700fc0f541e7807e079a0f4c03f03d10f0602083c086871cd41a143458e6a0d121a3c735068d0d2639a83488b3315e42cc47478e5e1d1a3a2c72f0e893db60268f6c977b1c9c5de4bfb8e4e2fea79cc7331e71251601f89448e9b01443a6500f84c2096c6b2500d87923c823b4c7690021401e062809f01430284315449387b215f41d486c889231244249802e814f)) (q (ReplayFast.packedGroup 6 0x47a085c4d3021604da8b2c1071765077e10981cd03bd458e11c82310b29458606f8ff0a2bf027c14680c8a0b30fd482c4f7781de3dda8aec03907d63fba8adc091017521264248850a2b302747ea5157809e01448625109809e041c7ea8173026931160698c449fd3052c0894d1d82822f3607a811e970316f45e64b7d8af215ec5be8b810b822dfa68dcd1b1a3a0fa46984cb1a2123fa4658515581ca025406247e99fde1c2c3f48316a2a7023c05551518af215fc85f4b89907e2e22884c21f04323282655c039006e32aa68dc3f107da346a612c0d901c2309261bc049008a30da86bc095019142f67d18ce1042a33327d1c223043232ea2e7c3f90b9d3e46345904293e721643fa833492a318bc884482b824220ac277483f8b7a2e3a418c5790afe42f2410c14302411fb6025804718dd1dce35b86c30af615f41eb84e48e2b15e42bf823303cd173e2bd857d09920f622d7c3fd0781137601e84dc8b5b082c15244f38f121dca26ec101012e3f5226ac6550dbe0a7202bc04700ae364a249cfa309dd016630786170551015e6278c4d009601246db8da3092616a42d685af09ba015c38d871d099a1c5202bcc4d189e01246d1804b1b6e124c2d784dd220616a426a80571b76453c17a81ff21ca451c2cb405789aa16040248da321f236b46268c4f009636dc24985af09ba440c2d48dc10b36015c02d80590e16173c41f88210fda20c427989f302720b5418a44d58092368c87c8dad009636dc24985a91b8213544a88dba9287076416944d58092368c0f28da1189a313c0258db7092616bc26e91030b5237048a782f509a913760258db70092368c24985a91b8216bc6278c4d0d661b5436d90f903ca36b46d091511b76135687284dd1b69124e0248da3009636dc0278c4f189a3e4417d82f505da36b424984cd09aa1c946dd86db128645446e044938092368c0258db7173e36d424986d50db607946d0894309ba37024a1c22d22a5124e0258db7173e36b40248da3189e124c04383f907f614346dd91471b8236d46d0859712853e460248da3009636dc6278c4d21ae082c01481d922aa13547c88138a2ab012c6db80491b46435c1058029229e36ec36a86db21f236b48a88dc122a70fec2f951518daa25463858950a29f05642668138a1af012c6db80870106435c6dd84cd07b200ac09c50d78092368c1158dad045a3704275870b0e4625424f9c05700b6056427a8dba89e7012c6db805700b612cc26684f31b75250e385858313e513762c1894289ab135426e86c8a1a30dcc1cd41c7838e43443db4f91810a020c1ec8f9107520bec86b514d8456082a8a5c82f09dd45267cd90d70269451e0e881e28c9b1b64326424d859e09341a150518b7241442d851458b3208cc7b551158d9e44528a1c0ef0731450634486830c5544fe2088534a27b1204296510f8dd60a7243bd10f10ed3ede803853b1f6d1a5683187508d271a543078692a277191c239868c89cf15cc27351398052081a89bc48f09bd3f263748fc8a26b11742dd8676a26717143865131912e2104386489d8eae227414e4f5d8db63d72897c54d02d941b62a6906ca25b1c34427859ea2571c042d851298ba2199c34651278cd23f62354c8590d514496853829ca247153c3af5121846607aa245c6b909161c6c20083c0a23f0f2475c854b223b226488dc81708ad44662dd9016a22f074410351098caa1b7c2e29109053944468888898a17342e444b51158b8a161a889cf3f0539179e3258441088e3dac07685e70bca0222888c8430cf1443e79f8750a21b1f6c3a8510b82fa3ce2884c7db0ced441e2f580170111441606981be8e2b055c38c87170e2a16cc17681392207042c08486c8a203091c10090ff8cde0a92224c159099a04da221c4490c2a110a3dfc0e10f7e119a87ec2cf049a0d2287dc1130f3f0c3c3f5879e8f430f841d081130f420eba0fac59d03e943e60ab822b05da0c9a342c58b08720f022d3c5a707ad19fe342867f0c55019e033806300be3f367e684ee9e5f190c2f947ad901a1eb23efc3a1075d0ad63c087df056931c66388f2ea1ef047c00781f2a1eb1e8408950f3891205dc29950f187f60f6a877c411204143b635586b9095543ae33883890ec92026307861d08891e8640487a0a1d31c642fa50e787ce1e0a3e8c7030cde08142d947c7886a10f43154305843a00dc02381451fdd0bf618286bb05f90c4e0e6805d00be1f443f587c703ee0c4c2df81dea1cb126424f86c8a1c70d5c35450bb81ca42ea870c4f720b1437e08686c8a1bb00ac1ea50db81ea044a86cc2ef05ce1b2286bc2f50d91435607b8112a1a713641ea50d18f32044a867c0090159433607a81130f2e1e8c43150cb85ba28ea864c0fb02d604843d387b0a18f025407280c6a18b1b1435b8302a1870a74860cf59065d42fe11781e6a17b08c40f34f3b80823cea48dc3ef01c2246a85dc095016942e6420870e8bff151c2ff50b78bf20a72360c6c10b0d42d607d811e9c9b03540698e4ca167024405e50b181c2035c6cb4ddd806a00e401b8ddc9097084c42550af9a4a33242ce8d36a15b0bac09d44918922138a855c6e71eb63d4441150a984820a125cfc3f5173d429e4208896a14b07340ee50a3878613123d2c1130f321e92850c6630eb1427e10f8feea13b0b241b28344a137) (ReplayFast.packedGroup 6 0x8222d0c6530b821b842d05283817a3f4e7e981c0a503023c06c91caa4ff03dc916527d8b821b8438752678ae6499a7fdc02b005a3fea93dc63b0b0d49e60bb85510a6549de2b9865d10b149d624786c8a4e7197439c4f618aaa3d821dbc02d076e4912938c2cd005d49ae32b926aa4df081417f42e985d20aa2936c62f0b8a19da935c4610ced49a62a88177227d499e37688708bdf19b437d85b2870b19c41c285eea4cb00ac0c55263821e062a7c9c6471f25498607580b4a4bf190442c51d5820e47527e8c6571fa149762e28c08887f2ac453181f1146d10de21b843f0c55496e421867ca4b3183c30e8440a4af196433c52558ba61bd42d95253833e03ac7d352518b8a2ffa927c05307a600ba75fc159026d369e6d384551d7d43fe10290fea12b1c0c84a4bff8b822ffa926c04f009a06f2925c54517e52fc65fc8bf10a8a2f92924d1450bea3daa923c175068949162cc914503c5490e124837d069541367e484810a8e413444a47e384820b1c0f882e185c20a047d987e2a4832134421858904b619e291fc0ff026d407e2a9901ea47b181c14e523b8c6e1b442c444978a6614d424b9239882e00ba24ac495082a14c27bfc4751efd48de2e29235a17213524f9c72d13e5444632a862f09aa171488852338de61d82293c66f0fa208142dd8526a4633cdc8d987d0a0db123c83647498fba1d2430786ab0ec121d63ee861510e9418e831829c9e8711e47a1522f86e60e62252c2370949460e2b99182a2ff05248bf51078bd2441a2f3c6d30bcd488e3949222a0df18c483752218c6248827e6c1511f9901a61f08068a45b05240e3448b8932122a87dc14b21f5246e0a8891a9103102c440489d8dd6227218ac153062948261f9920898db03ec63651c38432470a8efc6df23bd003606c800ca457050c0e0511f8cc2447a870c3fd21c1489e1639226a44b19b4912510f8caa443a908c2372421481e1f99206a453052c08a517581ae45d28bcc0d722f145ce1f69172a2db051c8b641138292044a0fac21903e943a611c90e8a0831b8482044cf82b2133a342c4050d0946560aa9194a37708e48dd517b880245ea852c2132149445631791148b4f0fec2d344e78cba139a894c6432251434e1fb90d29c9b035c72650b181c642c2856c157215940de3739036a02b1b4c80a50338db640ca436c6e710d9218e0a0886290471b9c41148618452218242bc72d10ad445e113911680af011402b50d781ca435a313c6130c4d3e861fa8fa0913b0d7c44e8378a44f08fc1af832ea44b1bec82852238ae63d247ad506fa0de443a910d063221d430e3798fdc8bc7178c1de4ff986b23fe22fcc5f90c02430a7e0c1751f81487e38185b8912308d4448521d8cde16d290dc3c1004e02d290cc2370bed133e2678138a42f1b6c2cb521587ee0f6a252c8550be9127624e84a50d910c5638583148b6f1c042db5213835e40228afc0e70192457c05052118d0e0b0a14fc24b053e0282101c051005e080c09a520f81d240ae0d4902aa41b13fc270520b81ee05340895209844a054c3c1520782a61c2c27a520584ee456a901c67308f9480682b85eca3ff03a406450df81da437a7bbc2371eed028e05280a30c5547f636d8594a3f703bc11b868b058547e601681e6885b18f4205853b085947de37e8d1882f305ec0bc8fd490ff0a34073887ea3eb1ac435c871ea3e715f42bd86c30d6e137c8f8c3f707ad47be54c8a8d0a8a2a828f6c7310ce21d7c35b862aa3d719140e74f67a16603ec7b351e98f261e8c05e82ab8012047a151c2ab0c3e0a8a8f3c659050947962ab855315010b3e7ea86d507461b24167802ea3c7042c8b78536908b0af442251e18d660c028efc6cd0d2947761208872a3b7199c2d851d9879216fc43d4bcd81ea2f328ebc14121b547560ab82eb026916563218594a1bf10ec05a410f821e437a8e9c427239f02348e751d18bda3d763258f5ca38709f48e151cf81a202b28e6c03907d23fba00ac01d002a05742018088a3971e3405651c987f202228bac09122e9471e0d790c6a37f00ac8df51c581d2031a8e1c59d03f1470623b83c0a37f13341ea51bd8f5a0f3a7b3cf67023d46ee0af8719064d46e62d491b787f60f5a8dac3f707a946ce1fd83d4a363037421180aca35f023c056519982924662636c14318da04828d6c239011146ae24485368fd7047c18a87eb0f552f360a087a5179946a604680d10179469e1f4800d2335469688181369fdb06fc7f68314a3471e648cd51a182be3e528cfc2f305f21b228cec3f907a9466e3db81c8a33303d40e35197834245c28cac0ff035a04da8c9c2331f1d00365ee87f90019464637f876291b7122429948d791b6235c044518fa1b204e2006c429075e0034056518d8096439a8c5c015003a02228c4c1d505a54606009801b011106960d29180a30f10a40565185874a0f028c1c86f10a21692034c04b074201a286ac14921a9026604c809b0c5546062659170a2ff00d40e487b70f721e648bec783000e044a8bdc58f078145e622880bca2ef09f405d5147844e451a8bac44f01791e1601a8784a2e70e842ce83cca08b069c822517182b2424a14bc6cd0e790a3614682970c5545be0d29092a2db12ec090516b81da10d404d80b4a2d3056426581368f031e048b3c7eb061d134e0a180fb18da)))) (q (q (ReplayFast.packedGroup 6 0xb1c1af84d5112e182c37288710902120c242823f0486091430087e10e0e175c3b5882d061a16ec473d01715a90c3626a88971082226442186550dca19dc386923507de0c3427748e3858e0d7c26a88951eae0cdc11f934315b91c1e024804705c9148e29185f915a6122493c8a148a4714849a193210e9e1c2419482d511c615e436d88e702c6066c0cc9295022e2de4399848920b644bc93c853721761854314861d082e10542919261016a0e54036838b005e0a9c0ec82010e0e1b22473c35f09aa22547ab82c7066e08fc578848924f2288a471cadd24822e0a2ebc35f09aa225c4208899109a1b94163872d0ae21b3c888923712a24454899887101c60c3418583eb0902124a290c5210bae17e456c485787ce3fc22f1c4ab095e141c1e045d78a42178c16386e506be1b3427885f90bae4c4c56645d7a6421b9455f88e711c62b342eb8473112e15b442084eb0a0e142c38888552615178e2f185208bf705dc0cc45e38bf24c8438485e3260e28522f1c74f06520b54569932307164c141cc82bf263514869a18b910a423d6a291c6db0232148a290c2d5058e1c241af93212686148437285fb112a3d5c56e86db0c864aa411f833702c6066c0cc811912b6148c1ce8ac50bc62152291d163064d14869a193210a4614849838a228a43148c9a186e5247a225c44a8f5706be1b94163872d15e6215c2b886cf10e2288c240851d0a422bb42aa8f308a474d0c9908523260e293a291c35f0dca0b1c396923d1132225c44a8f5710ae2e0c2918b04a47b0d7c58e829c8a4715c4367863b10e2148c99f4f5b9eb648f282dd05b21dd48f69a18af126464d0c5114f5ba6864c84372923d0db6190c954823f06be0b1c2fd88951eae0cdc0b18199033604645bc84891e7214dc562861d22d61a422fdc29d1eb6198458e82bd0bf548f611f934326420d7c37282c7253648f444a8f57066e058c5ae8f3916f14a6e11f934326421b943968641247a22645b48b830cc2102494d523d86be0a743bb8543163a4c9c9838f4089e318f42784be38aea15dc97645fb8c062f8a278c53b09e240642fd852111063cfc7ba923c8bf30d3c2fc52418d9e0d7c26a88951eae226432a863524814d0e9908f62a6831874223533f8e5a198c1208858a67b1a94291933b8e5a08fc31a8858a483490491351338d9e44ca99cc6cf24814cde1ff84aea5674c742a492b2a66b04641934ac5857e0b04930801b23023d0c283856c90af0b1c19b8857047e2b12999c2390d254c8e0bb93228b131b3c31c8588a6630fcc3c1532f857a4342990c34d0bf20d641a68add047e4c8444e531388e64c4a996c4e30e023e82995c37305494ca624384f709c2138c35587011f4212b2993c4f70acd17e637286cd0bf14c962e084e6a647154446d53218cc22da298fc64519894c7633085490eb14b56330854b0eb12c763318b1c8c0f0dcc0dc45f9858e0d7c2fc873d0c0e4b5298dc32700ee057c0ad856d08e6494a98cc6150c3a1a3a98bc7010cde16ca98ac07f00fa0c9a989c6471fc10f4638083d109bd2c763308b1ca47b48f419b5311873a3e7c1cb530f8cce16d2986c5db0e02199c1e885b0a6170c241ce530988e615a2983c2bd245d4c161ce839726070af41c55301836e06e41b990d6a3bb198c8ee52ff82e6030c0dd52fd82e204bc0dc52fb816205cc0cd52978e1a19dc2759296a5f302c42098444a5ef055409c52d58bf2418a303c8830c0e3dd41bc512b8cde44aa889c2c7066d42de3da81c28c07199c96a45fba16e17ec30191130e75488632a9220a483171492052f58c621cea979c2351cc94bc603e82c2a5df013c02681b48baf0d8c95a45d58bae175404441c582ca059c3b781c48c13222444188711ed21822976c76f193207163dd81c3838601740e24fc790ae3f1c46e52eb8cd63314151822d20794b5632192d4a0df195483752e984824b4a973c72d047e497e204925ea5cb08b410650b78e4e21bc4388895111242da971c6df1fc50d561aa8fc8a5c319547e452df9eb2135296ec57b0bda350a96dc36109a93f8615e8fe0a5b319143ee52d784960ab296ac5d10d1d4b4e33284090e714b4618d839aa513103494452cf857a0a8a966c3530c094b2e63481249ee73dcc44b4f6b8c863daa85bd0b70e754b2686b81baa473125491c8530a58f150c8ef52738ae649ca923c353248d07861a7823f0c7e0782962c36125694b0e0be909d86a64272960c62f10b14afe0cc819f012e062a95ec22905854aee37f83711a3149c60ea86c88ab70b2c938416d82ee05b22acc559224d05b62ad816ca5333d5c94c8f46a5730944315523f82aa48fa95bc88d203116960f885a4a56b198c14e4cdf8e06337a889d11311054ace1aa8fcaa56311dc7ca52af837a06e404e80c8a55b435c0db4fb98e6219c47dc455f8abe1d8a81dc6ff0ec10dfe1bf903aa55719b42d852a9808200fc2cc52a78ce20e243b352a588e6191c951c41108894a862b9865d081a216294fcf7525314a7631086c88a4f0e0c293529b8ae2216294cc60b0d4e0cba94bc45d0ac94a5601d803d032d4a4e1f88ff0a5230fc43c1437d84920df41a3528f8dea16c2946c14f1fe14a2e3e681f6a513199442c528780a2014c2dc47cf83e61f3c3d44f6182c63d82217c40b085d16ae0f885aa88cf3514233528583a2) (q (ReplayFast.packedGroup 6 0x4c6c2f64721a7521c8483753a997261c845ff53a7835e45a29d2cb850b7a2e325f2c6530cae2f929d1c0e501114e86116874ca36f15ec2be91b6981741bc5ffc57b17fd30160c781170326029a5ffcbff0b8a16f46054bff8af215ec5ff8c04a73f19d4672528f8d6e1b14149829105fd1c8635b86af0a121c828ecc3ff0955044e0048112a2b31c7c2038fcea24f041c8ac4f6584520e6a798c40521813c9e5cb8b850b7e2e3273dc5530ec525f606c882d829206fa326c4031cf50a5e31f82968bff3b0c744825d1af90dee2aa92ae802705d41bd82c90266490c03a8013019206d22dac55b1ec9125e24085fe871326041c4807309ee47ac4c2849700da014c026864d105a11f44c385451fb90e261c489810b6a22dc27b89850a8a49a44c345b5892e0e244c08f31116e49a42da89868713263c1c4898b12fa01b40398f27130211f42308053009a44666dc84551e313c9e1c4898b12fa125c03680731302118423e8f2687130e244be4fdd9e4e3c7c2278dbe8713013424b8981009e0e244c88eb1130e180445b438980a626040288fdd273a1de489386ff168e26144b283c91d4e07c445b8389121543de204911e9313198487b487b84f63d1a24bc497130e154445b44979302125c2a185b589ee14244c6805300a201c403984eb130a120443d898f204647ac0e789890bee183c8ec85b5168d21ee240853b12fa4a3c4c8939d168e0f2432e91d910f644644c4539d8cda1bec943528f8d9a1b8c240805300a219847e488970aba2104260870d079216ec5a3930f202e262c2798988892f260445b85570aaa15444c889852556261a0c0c4950302125a2ecc5d9251d4d7631f935ca32700fc8c951bf87f246fc8a7539b936e26d4017539984d202aa25cc4b9097638ba8c7c15d01fe132c24d84a3231d41f607f907ca393014c8e45397a62a0e529cac3530d8e0d129c9c1a322c94e460ab916ea71f3cdc41392309feb197c7fa538d869e08fc1b0938b8cc61a8a9c4c3531f814e169c28398a70f08d41615385846a4c5416153838a76406293cc36f24f14e061fb83d8a6ff0dd442f529d8d3a1cf2229c6ed08a514e6399929d0a714df63738758a5833d647fb529f8ae24b02944c72d0e7a222c441929f2511097e2b8863704be402a3f7c7ef066943062bd85790be510be31e853b085d1a8e351937d0d3a43029bec29d0d2e1a8a913c34f244d443e1af910ea6f71f0410453798c621cf29bbc69d06694dd62dc85b3074e46ca7fac35d0c1607c47fa8280a6e708e419344538cba114a9b8c3b924894dbe04b802ea4eb1ccc93a536d86da0a94812812b06360bf2294c5290bad476632e91d8a6d716fc2734b218dc60f2432e8b20a6d305f484d50518cce41429b0c57126c14ba639692e8a6cf104422053658c5211029b1cebd0b0639f2896c3710f81208e2df8822964316fc8964b179642152c58b4b9b84c62e6a8b3d1670f552e961218ba4a6c318ec73a535f87221a4a853c14f269913ce36f92e3214e44ca0fcc4f303f14d7611e8f46a5130904944535b86d634629acc5f30d251e9607a81410f494d5e2a48f5ea6ab16f455751e7847a0ac48f353538b7a139a9a8c0ef08f94d161bb9344a69f0dac3b0526f8d661aac93746878d0e18aa9a6c30f0fce30ca9a5c6692245238e35886ab0a9e238c89153498cc215243a852ab881a4aaa9a3c381268b155c3b153438aae0e1a99eca370562288a85cc6df21724b8a990c7db0539300e2e085bd18054c6e284930b8daa1c7a983c3f907b1498e0519262a60b02740c552ed823212a296ec44f1c554b5628a84b30ac1451636d83bf088645147bf52b786e246428d6c40523594aae330904ca5531ba47f1529b86ee40121c3c387232140462a29010a52b0c7437c871ea4f3049c18d8300a48f14242b652418a8e404287bc6df0ea121ae27f8566851313dc243886a83af08a40eb8289040d1f368538fc88f4f1e9c3e690f6a47b023405d4c69838231a468e471787fe010402680e71121131e38b84c70d9148de3bd92b6a44712042a28fcaa4430fac1f7842ca40b15147db4f9d9f3a045243ac64710e9458e07a8784a1d3102c42c506f8af24b721dbc64b076d3e4e3998f92862b089418a506581aa481282dc6db20b53fde37492d49fa30da49234f5b880e43a2167c053059d30062aa932697c7191c3474af382921e12578c5bf18012b9e2a7901c95af153c3078615158b448c35c853085c70904171860a92a3155c87548e38c3a14c2470c6fb255521d62398690905b0d6443a482b88e615b2324c64925511f861ae8b068e0f2ac42e08ab48abf1bf41bb855e8c170b1c7fb460182ee06da2fcc553224d175e120832e8bab18cc7e8452387460f02290c6550ced13c606c8ff0890b18cc57344838cc2497a19bc6db202e0efc2dd9065094d090e291852126860cdc121869906be135444c865515ba4cec2068b6884870cdc291824302ca059c16386e506be148426a88970fc21c1c44c865526861cb456e8955267a2f8c43843378486058c291835f0a42135444c865526421b94163872d0d9a48842fc863120de13c4196851f10b2488c0cd8199252a15c408c89c715aa2b5c566901701661752186c373072909160a3882a84870b1c1af852109aa22547ab8337047e148c37288e30d9a13c456688e10e5a) (ReplayFast.packedGroup 6 0x12ec65fc21f092530c668f8d1322c6326c06985790afa0ff41e0841b011a473c3c7878b0f061e4c3a6826f017525162bd8d1f0ada0ff43b98b9f0d861abc25581170232344c64d85790afe251459481e91861251664d8d1f1a260ff436186af095615ec3b98b9f18ea4be40208579197e30c44a280a6997f326c06c80330af6347c1fe8773173e1fb4020804d01d202241088cbea5f3303c6138c1318462ca425d8245182948f606f80d9183532fe6208ff098eb32fc69283f31a4d31060a8814318e930c68b187ed1896311c61a8c0f186231041f98151043e03648ecc4bb092547060258049198546de0438071220d33ce0a8814f19e5458e01b8033182d1d36108874d196131160708c44a2c330bc62c8c5b22b3113c3df514b806a00dc629510780821b0c2bc86110afa1abc1e084ab25f2045c7ea4b8998f20f9c6374b7d8af62df45c481890b8a2e1a122c0fb0489432602680410c4215e4308857d07fe057c1e093a3088942de11c8e64971315ec5c48b7ca11f0d7c00b417382e205ca822cfa11a453fe60a091629faf146425f90c89f9f15e42bd868b1f9d3e461a787429ea72cfc5b4834f159d3cf636185790afa1abc8ec83c09cf315ec7d04d379a864e7c6994d1785ba25b2689c5790afa0ff48e04d0786c2005a666c04f020e3332682c7a3216d340e25d8c6c9a03452c3c74cff81fe3f5267ec0ff274d33960d784e4965301345944cd58af615f49c04ccd8afe15f401d936e998b08a4148874c99571edc3cc9228992302340554c3b85264112605c2390e323cc2602c0d124792bc61af8b46907f03840e04721809208643bf417382e63f522dec0d301be30ea172c03d180906262df883e82f33f5c1724017831216f40bc835b002e1c8465581ed18162bc46484cab82f20d6c0c48cab14a21c8430c86230af615fc2be8ccd04161d1c593808700f20aa4061802f07ae3312666c18902f20d6c00b872118162bc46664189831216f2662ca510b7a05e400b857b171a2dac5788cf71a4e0b6c1e48c79025e2dca655c6190c4632a602680510559329e33c8e7926f1302e30c86230af215ec3a382a5057a302c2f64c9199ee0b64666417982f216f63908b3a82f305e42de838f1a2d302e35b85790af61abc8ac871c964f15ec2bf8229041516f60c480170e4215ec2bf857d14a20dcc2de8ceb19aa2c9c1058f87275a021c65483d7006e343c648804b07ce053c8b04b29807a15fc2be809d020200ba593c6190c460a943a38d1295e3005c35b86110d5e16ec662871d15e106260c48b068e8f15ec2bf822d041505e60c481790e8e33f23f1c0d31fa602ea3a3cb0706e62942302c0d31fa6456a0bcc1891816188c36293b30c0a05e41a446ef98ce31e42ce8c6e8b7b1864311932a831315ec0c481f1171906262bd857f0e4209bc1078cce802f06246a181890c3218449d28b2716524e942de83090e42188c362857b055e0e441a18017180e2ec45e086ef0cbe0d743f14017846a33940af8721064e16f435786110e8e062430c868d002e100c4b1885496534e94594823519ca057c390832717261abc30885bd0e8e33940c486190d1a33141608017080624ac7bc4b29a74a18440c48619164f1a3c5c945bd8312350c3908cab1a020e341c981891e7a16f46678ca71a2d16f62bc857b16522cac2de8b2699cb062435b86af0e3633fc6724d018c32188c1c9838d054933fe0c486110c321a3c15f86af0d6e1c6c39086c319fe4cd42564cff8312184430c868d0d1e03bc15f8cc50e4232ac361857b0afa1abc1fe84ab1cca0f5c67f4ce595e2350a5ffc55520f92bc65ff85790af62e3c5788c06997f0f9c1f28d36940b28146a14cab8af615fc8a64a05999e167469549d992f628140f8892a8fab350c68f8583196906263ea87190af215ec0c49043123710142b647e18fc22d3a0c4c7d50e3218443578cbf1956062419282c11a0e246a0c4c6b70d8615ec0278053140a13944e1818913b132fe3ea85e90e3215ec390857f0472082c8db8cbf19ca33fe390857b009e25ec502892b0ee607c44ec8cc918ce12ec6614ce58faa0c9430c86110d2211ec3578745220d32fe30c86110faa1a4423d857b0e4215fc11c820b0c461abc7a982a5064a0e3448d4cab8af215ec2028f90994f09d4672491b8e8e441a3eac57b0e4208e42bc85f3010a0c9a390c72112361abc7fc426d8faa09b2647c3ef08d930fe2038c3e98ef08e47984c3f846e430248dd3ab18ee08e439086730d6e186431186c50af218442bd831d0be63cc4494883101020fec2038cab1a0e423c5cc93b1194e34046818cff00963f8434893a1072232fc1838c8f0426246c227844d187e34140d780ca9a0f186430883930d2131de5cc93ab18ee1c843118f3d1a0e423c9d84f3d8c32184479e53b397324ec656f834f169d24a62bc857b047210042f94179925224ac0bc53af845a08229d6c21d0442328a9d5c7210d6e1b142bd857f27560bfc1cd82bf057a082242fc36d10bd4eae1b78a50856f088406f82b6a38310ec1e04f278af615f426683d8863f01042bc857d07fa470418f4c778af215ec79385bb0d5e31da862c6b70d8a15ec2bf830110c243129d4c1ad014d302e30887dc8e431c8418e857b0af217b460553a58af215ec9d24c0b97261abc63b8c0a8e431adc2bc857b0e42))) (q (q (ReplayFast.packedGroup 6 0x215c0598f951f46212c27b8b9f19ad215e18f8d1f00c60ffc64d8d271e4e306a425c03507e219d4236881f0f3645f2416c06302be184400287ed1a3e128479e8621088a0ffc020857b19b634c411180b31f2a331c024882d07ce348c27b8b9e905b326c68f806309421c5c3088f3d0c42111418f814902e63fe46428ccd18e51fb60318d1f0fda1c6449447ed8e2e347c03183ff0af215ec42585ed0be213e41088b9f0fda326c18f8149039245fc3db83e30f3220b23f6c31f19e232ac3f6484b800a18643088690905b0c7c9148cec8fdb1c5c64d882d063d1c5e0028c9b01c2037c66d431f9a3e018c2508c60800b347c03184a11e7a0ffc02086210c220c7c22280ef1f9e001462f884b18b21c5c112821918ae468462a47179936001468f806309421c5c62b814f063e304406c803307fe184479e8621088a3f3c62f804b10ad1c5e64d831f1a3e018c25080051822036401983ff0c223cf431084451f9e317c077841b00821c5c4488c2f009e010c02991cf18a231643c7814321cd001668f806307fe18442508f3d0c420c7c2228fcf1936001406c8c2b08e614245be4005800a1e3464d40059a3e0c7c2bd8c1d128a00147d08c22800b30744a288791936052468f806307fe18442508f3d0c420c7c2228fcf083601043f680ad01160014004878523322e240278f271faa041c6414b898af63e845c44c1d9a3e018c1ff861109423cf4310831f088a3f3c20d8c9b008230ac3f691cf1912312c02691271837466463c49458096326c0a480350c22347c03184a11e7a188418f844501de106c1ff804107ce21e47fc877f0f0a1e6400480ad1826013c4489229183921e63088d1f00c6128479e8621063e111407783ff0082089410f821910f230748d08c1890f3347c03183ff0c22128479e8621063e11147e7841b239e45446588cc518691e360a4878c909739e468f47ed81b2435484b91ae8f170f8c7f7477387ce3fba3a6c29321ad0c7e18f8c9b029204543a3c7990f6e070a38ad1a302290c7e68f8063094215fc2bc90bf229603ac68983ff1936010462d80e1063e013c0ac8f271122022462c8c570422012c1f1928c863f326c68f80630942344c62d80e10afe15e485f8c5318a20c7c8628c57164e087462a82dd214d0c7e64d81431a3e018c2508d1318b603ac79e841b07fe010438b889100a631641f1916085cb15e42bf90bd217e32c20f9c0e718750796073902a82e703dc3c240c1801607ca057c2391e75029e0278cfe80c7326c68f80410d8615e42bd857d0d5e018c20083c10956046420d8715014e344c0c680b3236e441c86085f11f1e013c026804300a21c243398c41188a02bc6978caf1a4a311c66483e3006e113c42540af90f232146918d0318e5029e03186c30afa347c2bc87150d5e12ac08b811908020f0464d86210c2211148b18fcf247a029c0578cdd194605440b987470182084c65d41739a3e100430885790afa0f0431084450af605cc2399042818310047e78cdd008215ec3a3874d19761dcc6358049173e030466b41739a3e100430885790afa0f0431084451f9e326c91e8117083601042bf9157005e022c8e540af814e326c0318d1f080218442bc857d078218842228fcf247a1b0c35784ab022e106c08c80410afe02bc027874d005e022c0568bdd0f6e05cc67981c882e710042bc857b20860c7c49440af9a3e010403184010af215f41e086c30d5e12ac08c87150c22188422281e5014e326c7e7923d22c6106c2bd877318822e7c0b98caf04ba02ba0f2cfcf0af215ec10893ad043608542f88ca5256232820b9c7ed015e097463280c1195902be3c680ae814f018c68f84010c2215e42be83c10c4211140538c2681830f948ec40a79a3e10047e78c1b0e2a305c10d91631936054468f84011f9e48f42bd8fa11846012c7f940639936347c02086b70d861b142bd86af0ada0ff468984ab0232045c4a2804f01821d3403180cf01be03640448c0f18363e84662823505fe4a3c8ca921309bd018e68f80410ada344c36186af07fa12ac08c8117128a1d3416a857d0afe013c017808b0af20f0420d8c9b0af6029c031815119e6309c41882ed1f4202b46578cc9215e1e3c0e6928a814f347c020856d1a261b0c35783fd0956046408b89450e9a03042be857f009e00bc04585790782106c17280a7165205cc6258c47181e48fc1f980ad09663402053c57d1a3e0104027857907fa0f0420d8d13193615ec05380e91f42022463a82110af21e2c0f291631fe2012c641928118451e2e35b86c505fe20c48b191c11fe11d360279109026a04e405381af23e50b960278d1f022e0464689804105ca44249d4813485cb013c68f83fd022e344c02086b70c321b0c311857b05aa0bac17b82e5014e3e848ca84df26da484a172cb291896311c6078c3d186e0fcc019870b1f69030668f856d07fa1b0c35784ab022e15f42bf8041128a013c017808b0af20f0420d81191a26326c2bd80b705ca029c97d910903d248fc25980c10e9a3e8463a474da2c6034c0228c31239e1e3c3c587830f26054467991d505da34448bb8cc88183013c30c821119621d3404482f701de0302618d1631856309c60b8151197d25162b685790afe25140f48c9b01a615ec68f83fd0ee62e7c63a8c410fda344c8b18c311856309c6098c23182e) (ReplayFast.packedGroup 6 0x95435992cc84ab40d44ab82550912253c233893f0c461b3436f803d00824e0c3a0888884ab1dac24484670ea61904311894f0dbe1ca401f80410b76485c37786cd0ece1b5c4ed89c5057a15c49b189ab0a72198475c86951132095492f47678c463ac429d8497134d1bbe020803f0b76485c3b59035129e006403d89f70ece16fc33586ef07aa14dc2d8476b807a0104256c48709ee12b23b3c9f70b8a281a3a9d0350c46253c36f803d0032010403d87530cd6166447f88f50d9a23b425485370a4613ac47883d51d722c843b38f4f11ed1d4e81a84670c461dac36d88ff09121d4c4794489807a010424484ae8ed7188c4a786df11f223d42e2876711da148c75c88f08ea73ac44764583881614ec82644678c4600f401d803f008201e403d8467133e3d742c189f088cf188c01f80410ea61dac4cc8467242e1b6c2cc89a30b76267436686550f5b1b7c01e80410952148c25784eb132a122438687cd132d1dae3a7807700ea00f401d8031003200fc020807900f63d7425484430e5e148c2b185f713de27241ea85bd1b0239c479a8dff1e263c7c0a480d90b9a01a23a9c623007a00ec01f804100f201ec2c089330b0712a4221872f0a46158c2fb90ef0a721d4c79a45398e9e14e42c147678d9e00f402088970e83210438684eb09511c5e36c89568ddf01e403d85f3263e280236bc9df0b8a276a311c62312bd166601f80410db6190c2cc46498c621d02311cf7b0a6f00f402083cf8d561ae425743858a6e0f3c044803d0a860e140999328870b188c29b83cf0112150c1c285390b06150c87946238a6e0f3c0448543070a188c29c932313cd188e14485368b7b27ec2a589ae8b0727142a589aa8a73160c2a385388b0727542a489a68a7315144df4537879e02242a1838511ae22ec2a588c10a4700f402084f70951119e36b8648879f150c1c283cf009a013c23388d689d3014402686290c3a0ab21e7c04d009e150c1e783f508cf0e0c0de43f5918a152c45e43cf80a6014402785430e0a13a4363848f060e0e0c45e8549118d0f2e8e7844f08cd0ece07392bc8697039c16142cd81d211f2105c3f50a4507d60bf82d12485073606b91cc8223126c25186c8814f0b340884055800a0eb436186af095d005e1fc83d6802b018400280d901a6082c00a8c25181e0f2c6628c2b1832017461183a10b3a005c6098055182a03ec05383cf0f5a2082053c05d184612fc25d8c290ac6309a02ac00500ba308c1d08b29241e304461484bf237a218a00bc0d9002a082c61283cb1856034c6078cc518320174611859d00aa0134893801680ab00142bc857b007e029c4f54017802a036410580d3181e331460c8c25079630ac02e8c230b3a013400286b70d86188c36285790af6305400b803d02aa015460f8349168e0cac6108293035a465490984df0c9a08bc55180a78b06305a02ac017007a029c00a80d90416034c6078cc5183230941e58c2b00ba308c2ce800522a2305c2c1838f0d6e186431186c50af215ec610834b168e2a8c0d780c30ece341c592401781b2005460a820b01a6303c6628c19184a0f2c615805d1846167402680cf000a1adc30c86230d8a15e42bd9151182e160c00b89eb0e2e3f54610834b168e2a8c0d7812d0ece423c5d74017802a036410580d3181e331460c8c17039a001461283cb1856160c60880f700ba308c2ce83a100aa018401c85790af6022c008876f154620343d981af22e60f3c0b58545185100560678015188a025400283ad0c42184422080b4802b034c62680150416013401d80951faa05c47fe4015809a00ec04a8fd5041633141e5857f0af242fc02a80cf0d8a0054064826f10ca1dac02e81f5002e32d20fac0f3000a1884361857b18c631946338c6f0dde07341d081f5168e14dc2de87ca80bb15ec2be91f0802f00143b58583012a033c064820b1ffa013401d8fd5198a1adc36186c50af215ec35780a7238e04bc29c92a719aa005c02e8c5d18aa316448e859d17e901760028583009a00ec04a8fd501e6017403080cf016a106c87a83b300091dae10583cb1a851c5e0d68293018916f600280390af215ec0e685830ed6059c5fa43cb880a3f3a00ac095019e0054064431f87420f2a00ac20b012a013401d8fd50d861b1408d811105263414079820b198a013402e80cf1042047c2598cd5002a0b7c16e8d0f19d645b411a815b0c9a344200ac0f31982330c16d916d197a332411a801485d31f3c08f420ba47a16f4026803b012a3f5400283ad0d861abc08b84ae80c71d1c86a40059936347c0318d13000a48f418f81492336326c18f81490f320452089d19b17ba1e6408980ac80c7001468f806309423cf43108611088a1c5c3f6820b105a34c467082e9044233da416c20b000a212c41682250446334a425cd1f0af60fc41f39044905b1c5c18f917f1935082e30887ed0e2e347c03184a11e7a1884222882d0416212c174c85700960f8c43c420b800a018c68f86190c4615ec2bf8211217a432410582e9041121e664d831f029205cc7fc8c89199a31e2425c82d10f20f8c025806302be184400287ed0e2e347c2508f3d0c42111464d831f0292106c1ff804101663e5417281731ff2212c6408ccd18d521e6416806302be184400287ed0e2e347c2508f3d0c42111464d831f0292106c1ff80410af6)) (q (ReplayFast.packedGroup 6 0x7a24f7c23f222527ae32c86570ca62c624f3c081010e0b0a4efce391c8619d472349db8c2e183c65449c995860d8c57049c5938a27224eac6f3200a0e3438f49cf804e00b41284607836e181c06449cb85363db431549c995c60d7456349c586c20d7c56049bf8aaa159a4dcc47b08f21eb4391868b0735197e336934e866709041b08332868b1b2425383ad00090b4688d883882ff0b440bf83448b4b197c2d249b5a4b622624d8cad3069e2d0a4d7c5bb03da21b21e9c3d319e926ae99b84aa935306c483e47e18fc20d7c1b18af88f971f2c61949a781ea3fa23d3c03301b63fba174c0fb02d5002e10a87a70f2a02ec004800b05d1268e0688fd31809267e1b090a08bbf09241b382a880d71bd42ef806a933b0dbc1cb45dd8cb64df2113c2272509026604c80b48ab707fc2ee8cde87a749e442a4133870604cc79b82050cde42541e9855b01864b5a4ccc2b124ad265e39590e8932b0b7426945e18bc21a324c1c6f709fe3a7a218c63d086125fe7468e870b3a39da4b4c6d50a121bcc38f495f87fa255e076847c929f0ff423e494988f615b24a2c4e71ea23ae24a0c0eb058523d61b188f4886300cc01c840b0a7610c249fc325064624742b6493b8de64d121cac36f072924de0be91aa915309e4454481585ba2f323e2d0a50f8a1e748eb464d8dda0f2432e8545081a120440a84568027004c3264933802647222dac0130b6906060098180925f004c8a2455b8026156a496c013247124a6009924e9243004c929491d80263dfa3a5c0130e95245e0098f428407004c101489180262242252c01309490b3e00982ce9227004c82f490f80263dda2f3c0130bcd12460098490920f004c812490380263e9a47fc0131acd23e600989a88bfb004c2fe4855802621522b7c0130add1236009848c91ef004c7ca402f802600ba044c013011123d60f888f484bb35c412e8e82814b029420c48f588a63d447fb48f390764dea3bec01308061df2478c145023d23b60739396898f1bdc263463b8c764ce23c5c04b0f151f3e31f87ce8f970b7c3e548eb81b248aa474c72726b9097e393825e91831b3c590448980961222295c4610a55073602281cc917718fc7c848af8c3a4dd21d9c0f71fd10c7e1f0831e85230a441d948a981a6456a43cc6fd1cf51826395860889071ca424148658dbe48d2034c03900d1122e358848a90c70e8c8da48579fa645e23c5c0e10f15214e38092869097121c27c85828f4303d40a087a0909325ac8ee8910905b05440a787108fdb287c50c83c914351f3e11f834f26ee1cf23e6c1b1026d1f2e13a82150f4d04ee0a881c88217055c08590d9026a04ec26d91028f6717747ff47ad80263de23b5c013235912261f384888e5f034c93f46cb8e061c1435c86ab173e0f6c1fc84a68d6b121c37b8bce8c47020403f85f48c1b1b8c32b83c90b82167c2dec85308ad0c0617e908b060116662a58a8e8b071b54255453987d20fc47824537806a00cc6a7452b8812195c22b45239092139a279c6f70daa332a249c1a323a9122601b909e883f0c044308302883b004c02786b4870b0b6c68e42718bb61a3212ac01324a60e6203dcdc11e0209f475740798c1e4d02009c5370026257c9a288ae80ef120429540758dfe0dc43b040419d6e35b41328e7c807f09047fa403d86ae00ee0f884528027004c7b183590027004c4ab40318dbe418a00cc3610f95004e0098673007a00ec0188019007e010403c807b04aa01d43b584890952240c29c80771eba110c2fb85631ce20f5479a8e8b1b0237fc78981491e3e087c06c806880ef00f402084a909d6095403a84890ed614e448180130caa00fc4cf86cd0f5a13cc2dd9217133101d636d86d5002600f402084a90a4613ac138888300ea3cfc03b42558026095420e82718d96188c9bc42559116210c00986310caa00fc0208271242e1b6c2dd876b091219e412a82b1070a23c2138c271083b1dac244893b070b004c32a8583127d0956009865504aa244c2c1891684e3220c79f888b1086213400986310caa1ca412a86d5120e25044a785c5222a135433c8677083a09c494f4077939e3ae44dc407591063cfc444884100261d3c03b807500f201ec36f92e3226616f2136c1530925004e009826d0a46272a136c25500262484331872f0e52160c4ef84890db626d44f784091d7223e49b0889883c3107c214826d0c19004e2cc87cd0e5e09540f08013070a245c758890e870b00f401d817d06a60672009c7cd03c21ecc47a86232016220c79f838504c623a400988a88f671f340f087b3047a198c397863d0e5215c43f68f4710b22254445826327061f3a3f6c409126d1f3e49f92c312590786397863d0f9e1fb40f088ea8fdb3a0469a41e183c224ba3e7c255120d1f3636887b28bb3199c2ec47cb84824e2a351c34f0d451cbe4a4872f12651ece2cc89408c470d3431147678da6165a3a9c56308851d0632a86788e2f1b447db46ef86a60e6236bc6f9063a4c6a34dc0471ff116f62de89c88c4700f401d819e84ab240c12a44678daa421a1c2c8f11d7223b212ac2550e2e1d4c233864104aa1b2c4a786d70c46220c79f86db0a460e12311c73d069e24ba1c2c6230e520e1433084091d72260c4e4823f1d02097a1c2c62300ee01d400c807900f625fc1218969070a48c434d89b08daf) (ReplayFast.packedGroup 6 0x155c6788ced218e065a1d3c55700aa14240cb90c7074e45a483b8cbf01e644b436d8cdc874f426c7bd8557032e431c283850b0a121cc43398ced19e21d741c68371074e086e2578ced00aa1cc43398ae119c216e491289f1222e076406790e50f0a070c3da879318aa1c5410d8dfc8f0b052c7078dd91caa397407a82210f0933862fa822d19c133c63e0903f073533b64ef8ccd184e49fc5708ceb9c0219d46fe4ce199be309c6698ac18e2a2b0266fce0f1bb2395440a8e4a99bb19cc2f68ccd184e2a9c9168e0099b73c9476486751e65335e1bb839a90bb21740b54cd584664182669ce691c56390c75489951db533367c68e4e9997025c05a4cc99eba3ec48a388ae8adf41641df9056874f01541d4919d0db6009c01683a70c9e4ae2220c6110c4211021dac6110c42111a1d5c56f076a0eaa609c24d02fe304a663c0ff25ed12be02384ae995f14e46578ff098d700e40198c6a998b05646124cc382be0c9a65fc159197d33060a78068997f1cc409b90770dfe440a626c5c50b822f120a5cc4d029532f61fc83da9977108403449f3847e27ca5f2c65517c9097e11f834f04bd16b68c591810315027e0638025013e16b2658c6712079328624d811719410eae017848d075532be1f683e71e0532b66d38eca980745940cc44858c6218d42424bfd980649745fe4173829205ca655c14f1fd932160128c8498eb101c7f54c2f9e2e0f84785469b819e40ac62c44af809612ba10dcc4d037e1edc3cc91d718ea088410d8dda8297052c6e181451b9d0e1691483851c350ffe24f83ff094230ba29bc69b0a6d32066408143029e385c33a8e1c98d731ac6b54ca9806a00dc0198d50994f009c9324ca18bde3e2c178c1d905e20b4a553cca1154e17045514ca58352431a651cca31da6388c16e8ea09947328c70d82d91c25328e16d82df1d2932862e29354991303ac93080251f5a279c0418c730b2d3216014818a9907185c9b24c818286053c70d43018dfe0c0263cc091250530ce2be8ffa918301c49ce88c11866405a63acddd189a07043db87bb0f321e2c63a804723ae47346f94c758e2a371a022c0470089319607092928a7303840e087b90f761e0c3c58538919300e40708c649183232c46288cf117a23044644c2781be309a1a0c35306820662071c0e3184d0e168eb87970f321e8c3db81bf01c2034c1c24c4d8292313261ac143259606fa5e6ce07179a3742071c0e3186931ce11b8c3298df02748e24c6b9aee19d46ba4c67814600ba632c3e91fe127264e4818a808b01240228d8c98874544117927103c5308602882290111087e6108de9043e376a610c21d044a377a29bcc211baa14dc6c28dc31a9e373c6218dd69843035c0708d848d37117462c8c2123ae1e743c88c650d36394c6ae91d31b3131967368d9d23a63582610c45d18b230846c54c639d8212cc82c497d9b0638044be8e728fd308943f44c619bb2383c7258c231cb5317e0469178988f0384623414b829605240a08e04958701345614c5da30202d262dcc5b1e520f9c78c4c5b87e20f8c790469b87e2089434d4c45988a365c0688d5a98b3316462d80dd01ae351a62dcd5f01a2366a62cc0d901c2034c6a54ac184ba2b0262ace031c56364c8ba8e2888cb11942318a729843011401a8d551c1a382c70291d3029630821c2cdab1b220e146d84c43a3a60fc40238145044a310a629c0570e2a383c7398e691caa050407a822507e21e12628c143134531360a781431b89312e83890d6988f034c6dc4c279c9a42c46d243fd87fa309a622c0d901a63522620c6310d9a329a570cda91c9e379c3978e388a4319542908ae12641309e0768c26987b10041d1820b0ba60f5a61dc6310c6a2402360d00b0da21b0261bc7c10ec217b43079248829b05240a640a1849602841534c3581aa366a619c5f5273a0222617c4c90751055e0ab8c2e986306a49824c2f85da04e23e5c1430f9512be0228d8e81b7035406d8d46824703d409143a9a0b20f541d484ae98570fcc78d414d829a05047044c29828605446e44c27a302437a4bec1491f3a25f23b9c04b0ee5309608381388fd30fcc3f4471582921c52611c2df17991e7e0a5879f0229308660b878e96170d7c1b08b0a983f307c6108223042a3a5a610cc1f1d1e08647594c1f842e08941108e90983b3a6410a8eb483a307447cf4c1b8f8e02d260cc1591265305e1129290982b08a41034c13a0f600ba608c70109c9002e13b800a981f303c6088d7f084235e2608c423084e3c42607cf0d1afa10a47924c059b52113c7604bcf9fba11442268db6975f35342278d7a84bb36242278df880830104807825c958337ac6c48dcd1b9637940a28ac0876b0ed401745ab8b562d1a4fbc51113ed2ea6075938693730d3c11f863f253a0cba2fec9b908f211ec2fe87ad057e0e6a351c23f0d45097e206865704bd2b1631f938c913b08fc1a7889c8c5318a430f854f1589004e02680129713074c0f14b7d8d661b1c2534b298b1e47e48bd4b2581d201340af876a964303bc345840508f92c6607a88208107020c97849f78a26241c86849c9804a27da4e2c9c513912b8e1638b3a95c31bac37386e9175127264e48ae49587039c0444ac185ba3d9a503c58f22412806073839a93f7013c02882fc93ef008c16949f180a208b404441e983aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9a01ac1c90f7200d419e917e870338641a1d1991bcd0cf68c685cb1db2043c5304339a322330c1cd42318ad2087e283935083d33c5479984291b050756022838721d619cc1bb87630d561ae44d581d5198a05ce9578173037907560dd82cd0ad105ce074856882270e049a387650d764242087c3ab1d4d036e06d8c4481c705240a78dea808b05cc071818d008a038c2508752808b05cc071818d02e6038c0808045035203342a78c31031e1dd2022c54f01c6128433985090ac601142bf857b0af2186435b85cf043e1d8469b8861021e454469b40458ce6142402286fb0eb6230402286fb197a1d6c37f86bb01c6128c25085090ac605cc0d281130aae07542cb81e883ab3e1c0f4902f0c2e0d0c64281e31f5a08c423240f1864e0e5a022c0e30936128c25086730a1205cc39886c90aae141c02281d5186d01160b980e309361cc4251818f0aae3d8c2508673008a165c19c864f0eba03c219cc0e3094612842cb85090ac6155c3e08cbd03d3303c1e541d5867a0dc40f4404582e6038c251849b0942158c0d287310d921a6c8a381d51886078c02285ef199a31ac1088231197a320429c411382e6063c071410f981e1f545028bc481e31b2419e926281c705cc0788ca50ce605cc28480e30aae03c402a811305661f0437d810f0322153c1b592be821f101c398802b021e1b6c1ea821e822705cc078809724c219cc284817301c603c404b80b5032201fc31187c106e2044a071c339202e141c28585630aae05cc0788509034a038c0758c210bde079219cc56302e603c404b81a524c2038e0718ccd074e466461941e5954e37047398e311c02034c8cc411399860e72078c50902e619cc078833902260acc3e082b3080e483c0d48443094a126482c833d20ae16347c5411382e60ce490781a901e2106c28481a520560794066807f019e20ec66183a90296333408983a6867303c428481730ce6155c24f82b30f82067c19c8563094b0acc37d866d0af61cc422184a520b2087a252c4430c9616349519262893f158c28480f10836155c24f844320b223841e5cc5918b62a9c7948d831b820f2c790449fa02e03c2232cccd0752307c01984a4843f101c90040f182e6142407885572056033403f883b06ea330c50040f180aa141c285819f02e61e142a78557194e467433985090ac6069439880f12402272436d875b0eba498c2c5846481e33214078838f07263eb410f853713bd087e0a584af18b232a424f8c53043d16465c485910c5503c662c8ccd01e216b41088c5b22fe0e9a4efce59199a2f34703839305b639424e4c7c11183101c7c28cf08fdb358c73784271cd1127e62d849e8f0b0d4c0cf456f81a603646a643ab85ba38a2169cebb1c323a4c6118de6843706441cb41e9821a2722005ce4f1b3e0ab4707800b1c9505ce33982d30aae158c0b9815d04361d6c3ae850903d2101c159856f273a110c5608193016642dc1ce41e98942110c39884410946126c36480b30162064c0818507247e05740f4934f194107a680b81e90886431c3398cbd154e1fb4610878500e2084411a83ab059628ec1568f15007212923f6cecf1de63a343f68f208a7314e47f88caf185d12962578c5b18aa127e6238ff0855b395470782dd1c95086e2ab81730ac60b4c10d90c71945086e24f867302ba141c2508443190649640758c21055a064c10d449f8942110c0c983988567101c2fa823323a1086e5d4839682e7065c16980b3033214242ab90c70ac605cc3ad875d06ea0dc41c7838d20ee052c071805709d619cc2858507118233b457089f10112086c6448cd30422416466f87b511921e4c7208db520ca3a920b9c19705a602cc28485570ac60acc86380570f8232f427586730a16141c02a8c7311823084252849f077e022462d8cbf154e29041088c611c023ca4723846302e50ace3e08cbd0aae065c863805705a6158c20d867301c60e6c7ad8c5b199a0e9c4ef803502923fc41598da91d86456476049df93be33341d381490c0a36e46758da899631f0441d8cb099d719d46e04ce1949e337650a834f1479309e6138ece99b7194c32c8a309947128422140db81be036a644c14b037e337a639d259079e1d8262ac143029e387a619ce311c3219d47154c279d26167476047698166066a071cc2701c50e1616f82dd1da90b667128e1505b2387a178c31d06e20c02169d09b070a06642ab923f0336431c28381170936128c250815d0a12158c3988c550eb61d741b88375186646741698c731f160bc42dc42d380ae39a46998e2b1e1a3c647218db903861b2407d8039074202443da82d303961da2639c199094612840ae819b0ce632241ce8f5b064e08c466d9217154e31ca644c6731582322455386d918e728fc2108f1498ab0e641cb80eb046a46049304ac181d631ca3f6c25b0fd91e161ba82c28db32a9c7994385870a158c2ab84a1032611966078a3e875335b46c186751af90c0641d8300874f33ac6f343858a0e142c2ab86730a120e9c2b1819701d60e4c93090bb18e6308401380230bde4c1c75f838f029631840e187b50f6e1e243cc83a9070a328c6f18dfb1bde361c8e18df68753119456043a78a120e9c36c902300aa19cc2b185570a0e0ea465f90572402065c8638aa719ba380407a8e30874f19cc2848563074e1aac35c875b1356) (q (ReplayFast.packedGroup 6 0x1b4e65e88268bcb1ca4331823d0e7d178632185e0877b1b4c2f283bc86ab12041aa48e391c615242a38bd291c72f6c2a58bea90732c5c2a3854916290f6601683d8904f209c1ee469f847a1034395869f0d421a947a4931c8d3f10343958fcb256620e434f8e7491c31b3497a45f18c7e39d2237d3130a121b54470856d08ea11bc3d6839b0e4647d415c90310be1238637a8509127e4c6a460ceb9174509ae31a82b1047a09aa153c247054d21fe690830090ef06f461281ba906f1b3438647b39e6e20dc84a451384862e82288c27d21090f4e1e9831d19ea0dbc289851113f62152370cb3904862e522d0c6df2569167e04488550f65118e58f8b1b04862c22136c6310d9a170437093791882222c4448357108621042d0859f0cee49f43868215078e118c1364861974a2f8242bc66f040216e237cc64b0df121162068fbb24451be61df86f8906f046c85146f98db649121e9c6f906de0c7438f872313f61acc2f483d2868b1adc1a247efa0161cf431f8ad48c9b1704620433386c24b7c19943b9877219323f4d04b112d1f6e37882c710e11f5e3d6839c8bcf0efc2f346498ef62234324466d933e3d6433647bd8fe20c9a3d3c6150c3a1a323c2c21b029a374a3bac21704423a4a068c56f01a2367a1a2c6af0d8a1b0c1a24765811e02446a6475f9eda1a24341887e8ea7006c00f82510f8d1d06930871d804a3eb204cc0eb01311c3e0dd81b706de331a383c80b191d1b66112918c8d8303d4579469b8d72129a336c3611f79193e85d81b48c9b185c922462f81a64a0a0a9c1530fd118b60768cca849309241b38844870f18fc1c342a784020a9a312c68b0739188e18d83190111173e36f88770e1d16ae367870e8a6f14dc55c43558caa0d5429645999eae22144dc447188ee11c404441d383a63eb22cbc0d318f1163607680988b17103441b931c8a73185430e86908a6f29c41218a62895f00141d68cb5199e1f540ef4301965a3efc5e142b7856e037c3de42fd86e21f041808f6505f912961d59358893f03b460d44999c5238c42ce8e1488cb3214653810718cd110e31f823f0fdd0f2e6c982771c290eae20384030d250ea61b7831907350e9e2eb832f047e284a1c3c63715a90e0650289ec8643034c2694275864209d413c8da2867b1c1c55c43398f6a1edc3d18bdd219e0482188c0fb10410ba607088568227155c08942cf8e564a82166c6370d810ace5718b4e854b18d44cc42318a921662091c1410245086e0a48c2883d308cc59441e58e6a0b3a0f0c6130c4a111a0edc6cd26f1075675d8e1905b63ad2001c003104105ce04882e8821303849164035989a00d206dc3110fb61d02066c60f0c2e0a9203cd10d0cf90116317863515a900d65c08bc8801719cc022906b0a1200d4084800b03aa01e406680db21de405c0c686d9154e291472385191e69036e02280350ce608c2066c18d019901e600584a10ce601148358035055e1cc42758117046215a406d90ef076a01e422e875f0eca1bfc1ad901d071e0dac0cd818b02c6028c31689eb0cfa05cc0f2833d1475075691f8387198d036e250823100f20a1a066d0eb255900d6284804520d6002c2758673006a036c0c688db03aa0acc80b80cd08ba40740ed41d5806a011433981d50ad1036e01a800b008a43ac1c390d7198e036a01ac00b09421424022906b09d619cc166901d006a0acc8779017088611740edcaa704363b3a01ad035008a407400582cd09461284284906b09d619cc066845d080611f401a807f06720dc41b58cc3073a0d340c788db03c2076c2cb8a3f154e07a20f0cbbd090a27ac0b98a3f03ca086c11e8ec91d7a338c0f042cd80161284022867321d60e1c66383770eca183c0de856901d20b340648413088d0b3620182cc843f10ec4a7421b83ca0ac40b940db831a06da005c00b01b6011410f821b008a002c06d8377043f464480d9077198a4b2210dc37120ed075620189568213101c7c240db83aa002c06d82af0212011483584eb0ce6087c159838102c615a422e8435087a0e9c4f58ba90436408480b835b06d60dc451d817303ca2a9c19e86350cf50e0610f804501b6002c066843b070206621d3d01b051647b21c0c38f079e1d8a10fc0450ce608c406d41d5808a41ac0ea80db08ba1bcc81489eb20fe0d6c157810909d6087c0b1836b06e20e448fd871d11c628ec0b981e50c6a19f419ec86910ce3d5c3eb89ef0b55087e06d804520fe0e3c0cc40db808a002c284810920d613ac3398cbd218e036c15980cd08ba10d480e9021202e07940b98aa7056232b4520417382e628aa0f2ca1b143e28643268a1c81b7011400580db0ce60334201847c83ab011400586f3189641ac65e81091482052e5e791191fb90426005804506ee43ac86b81bc81b703b42b4400b808a1cc400580db029641dc75f86ff02121d7c30c90e500f1052e06d8045070e33140cb40db808a407406d814b201215a20b9ca2f14621934516414b801619cc284804520d60acc80b81e501b70114875837702e5002e02281d500164adc83b400b8ce6002c10f80cd808a15a2005c509008a41ac339800b006b101c311847d0ad1002e022901d20d632f40ea85090ce6065c0cf8569080611f403f833906e20e3410680cd183e052c25780db00160e044be81c90f7600d46a98df907ce) (ReplayFast.packedGroup 6 0xe3c02292d90eb61d7c1c8850d0eba1f1c3df837706ea0dc41b582af06b633841268297055e0b0428681610e6216e498881d7005a009424887cb224620ac20c4161a5b233843988559052e4c342cf811902c211940cc424d808a0e3c96c85530f7e0ddc3e3837506b60dac51286430c8e0b1c67083a70fea3ecc1578241007e19ec0f682810cca2da41268a728cf716e452440458eb61efc3e38391071e0ddc1ba836b06b61f7c2a98a4b058e002c98589e7008917be6d182dd1b25011600582af1ec615b422e80ef23f611f461085ef202e336c0228aa70cf621a47ab8ce1074d201e0698fcc8fbf0dd40414297858e0e9c3ab888f0fbe00fc5578ab1052e287a3efca35146e0a5c50947d78aa64c9a3eac9e726a11f2e285850710a91f1e1bb83711475176e81a8a628b731bec33487310bde16e445785db07aa273c16d47bf86d60ddc51e475f86ee22ca286c9fd0a1a21522e1c3c70b8642aa3a9c9b116f117c639385f089cb013c74d44b5897a12d471644b79e3612dc714413d89ca04f20c2c6ed03091ce642380748e430efc82a42e38e5a0b8a319c63324d51c5e32e8573081a1cb431f823f13e61cfc35488830a3a22ea364c6530c9914462ab907e830b0f242b9872d0902103443791830d52204c288818489b70bec26d46c58dd23f242a384811ee51b0e32b8738831310340c446bf8d5a1afc255443987c61efa219c43908661242280c147219913f627e850110a91af68ce8ee88d6f48fc0ca4205857a3f841b6820501991abe1d586868d47023400a42ff8d660bfa315d1ef0c5647bc118854715011a7e330869e8bfb03647e643558bfa11ec23c83550fad1a5e4608ba6891f2ee475c8bb688474cbc7f0847b08f2188a04ec09d23fd0d56590835487af123c23c8705226e138c1eb812b084519fe2a58a008c5708c454145b5a0120a842da452186b61482312c3e51f9918862a48a8a800b001433f42db800a0b6a04cc0050131186600287528c2300148cf4609800a1d7a2c6c0050b1911960028464893f001424f45ed800a46922c8c0050b21178e0028c1a8143001405045b5800a272a21bc005086d16ce00290d882230014088457f800a463a2bec0050b6915ee0029274898f001426340a3800a028a2bcc0051f71156e0028f92853f001414f449d800a1272298c00522bd0a36002828c8a4b00148a044e5800a440a26ec005229112be00287c6820700140814491800a18aa220c0050d91108e2ad8916883f18fc31e8ae8882f0eb421643b5855e036a098c13109210e06304874286ab0e4439143458c2e187c34642e5881a1832153ca6904862962085c0050dee1c94279810b187a1392083c107209e44dc09b424d8aae153c2a191e5150a1c5c5414183849a060a101c61d082e080c2d9401587d200520c4c54706a9037606f87ca80bb19bc15340558a761dc47f1869708161a8491b8524806b192c49740178c7e1a8a00ac42301ba46c46a2846c800b2994002805100a6286c00b841b19360b9400a88310701005e00b800514ca286c308861900da014c039847d0d7a1a3a002cc9b00ba005c1a28d3d000a184430c868f1122100c42a86b70d8a15ec2bf815d02b2454420f8b27095d001631086110af615f401a89b9006a11d400283ad076a106c2b186210d8614c420185790af6015428584dd123a084400a883111ee35045028c8b0faa1f7a01ac403000a00d42148957185900d6532803520dd017664d801714ca15ec2bc85ed068a30fc02e8f310422186443a8c0b1a7a1b0c002857d0d5e178c00a84290c4a064c6164015802a00146958cc119f1005e1a2857b0afa005c5608d3d000a0eb422086190c221c8464b8c9308421a3401aca650af615e401a8bc703122f2a3efc51917e91c8600a8ac11a7a001454686190c221a3400283ad1a36110453285790af6350c699803514ca00142bc857b08421c845e38bcb103e062440387df1a4d2b061a28a65187e2b02390c42108d9189653286248d7b01442bc857f217e0e02257c0050072326c6a18ccf095e005435e83ed1f121c82448c0ef08062242312cc770c492b0653286190af218442bd86910bd92a362108d32870300141d685790af61f541c04a658a120d1235ec149029e315a1a2c6bd068929860d890ac94af06dc4624a1d97fe331a43fcb0f10fe2c4a500ca891402295a50dc07300e243024bec1b1247d016602c92ea8d0f19a44e442db8d021a1a16cc2d905b625f250cc145029e383a29bc5371579280653382431519136e26d8cc68eeb1dd460e49ef942a0ac451249ed93da1b943758aba93db298436f8a64870b3a8c1c28e2493bf02140438326860f0dc418c86ff060d27263498f2f0d2123ce34986670be5058627d8160860f23cc18343038e0a0c0a4dccf9707ad060e6098183005d26ae36f91250e2126661b7832692fb0b7c74c40d18ade03446b142858cc60a12231c463162109d613a8ebb1d2609f46d447858b524eba277c4ef1f5611aa10dc15b26e5053610d814c8923138402984908d631aac35884e28a0b339426f4003808e1ed43dc87a300061e0a0a6c14d0f0a051c6e143f187e2141479183ed1e11213e1f783e91cc10fc61f783e907e23c3a282c3eb07e63c2a281c5050a060222413c54516cd1cfe11f872d24e504b637184e7109e1c4a053c12d014d))) (q (q (ReplayFast.packedGroup 6 0x3ce0278d9300a636dc25d8dbb00a2368c10b814500ae03cc6dc83e31b7a367c62386c11b12128465d8db481e7013c6c980531b6e12fc6df84bb0ac636ea072c7a50245031e4fd88b481830bcc08840bf85ba02d60a190b4811f0fec3c285a907b1010622a831e804f012c01c83e11fe1004e0a89330801f003c0098ec502a2393a009c4f7001e393c0a78eb5004e38640a48de701fe04fc674813905ce0bbc088400f804e38640208ec51c9e003c71c81a50ad2004c0d180bf0735004e0138e1900823b140078e3902b213dc849400f811e393c0208ec5001e165c0098da8811f010476280271c32023c727800f0b2e02d46d4400f9d920104762808f0ac63b3428c8e4f004e386400780b51b52024488284550f6a3b043d7844901e605aa05ac56301d2031c01193271d7d003e0208ec5001e004e27b80271c320104762808f0ac63b347648519016a06b475d80e9080605640278013027200a4011818123fe25440fa839b0ed623dc613921d175a2bc45f84013804e38640208ec5011e05641d48012816b056400983a9237d003e76480411d8a023c2b18ecd0a32058c72780271c3236a40dd8091220a11543da8ec10f5e1e242668cbd237e05ac2cd82d505ee0bac0078e930eea07da047ce4f00823b1476480271c323b0c2b480e1052e20fc2658d6d0f6a1edc3dd87930ff2202c04780b5036206bc75d8da9180a456c8ce905904de09f4016839f1d7a3a4c21081cd07d20ec43c2846d0b8e3b3a05ac159026e431c015919d1809023e7278ec91d8620fc3da8793052e35b40708569004e3864859860e808313ac0138e191c9e159c2b686270b720bd472780271c3213ac2b3862703821ee43f380411bce287416a856d02aa03fc91f916f0f9a06bc71c8ebb1b52069c3028d6d04fa03b474982ed1d6a0c54767840513e1010608a84eb004e38643cc87b71c9e159c31381c0804f393c013808f0ac601047628ebd020241642498ec11bce12ec280408f811e15b2020c039004e393c0a180471d92158c76283eb008236a4069919903823f347f88de70f6e1ee425d8211018220bc7608d6d1892014c1fb80ed031a399471c8eb50616134a020c0270ac63b14727811b19d2483c0748e39034e09146b684b30976025486390d71d8206cc90a866f00820b4c14c85e28083064c91740279c9e050c0238ec91d9a159c2b48027016a36a407480e51d7a00e40c58de702ba06340c780131ada084406c88eb08523fc43db83ed07c22f747678ec12112464c020418b82861d1c86d40e58cf612840728de70f2e1e8c58c4125a20224a2072c4a123ae379a05ac1431d92034c88287b50f6e1e4c5ee80b51ada02348d4918708aa3af476084f720b102d606980e4811f393c0a18ec91d8615a4070883f0f6e2f740478e39016a36a48e98d6d01cb06341a140b582863b2441f87bb10161edc40280e103520ffc8638d6d084e0ce423684b30016158428a853c811f393c0a18ec91d8615a42a180e102c60a5c269808f1ada147c28e80b501c231b426986f1096603ec0a1883f0f6e1fe43da87af0f2613ac6738ce322ea024430290b31d8213040b4866504820fe482c83d5105220941638ebd073e2164437842107d216141d840b59b52431c16a85690236013407281b31d76075416f8e93045623fc661408f9c9e050c76480271d8620fc3db88050f6a1ebc71c82971ada05cc6d490bb083614f2013ce3901f6393c76485631d9a14640138d6d11d6023c42e40279d9238e42b18ecd0a32393c08d8ce9024a009c89f9309016a2a74005862a816b06e40db90d705360a8425740279c9e38e476485631d9a04940768143016a009c045919d1fae3b02092c4b31a0a0c42080c5550a9a12cc6748e4f02a2127403083f307ca16e40e08ecf1d8238643da83a309ae13442808c6d0f4646e42d386851bce38e40928e930146040416a82dd03163ad40f2821a893b393c24e8d6d218e201c6d4449d8bfa393a249c4931ada063471c90590b3e3b02249c0d920b23b0420ec3e509763f320d3cec902a203640e087b701823af43cc87b50f46482c0478de7034e386407d8c6d22da318a0d3ca1d0b72069c17ac4b31f99069e0aa80ff02a207043da879319d225f409b8ebb035e36a48bb8e9309b60bd424e40c187d6003205fc15f080602fc06780d901a623dc6b68da91d2606340d081a71bce38646118eba817f100c0b8817519d21ad470c8493034a068475d8ecd1b52070c3da8793098e3a4c8bb827d011a02fc6b6845501da3b0420e91bf04220b5406044c782ae0bb487c8943098d1ad60a18343031a12846b68ebd23363b242148bdd001a473c1f68da9164a3b3a33dc4b3097e218c76043ff87de0f8c1f48ec51d820ffc75e462781b2034c6b6860fa38e36a22dcc3eb07ca3af476083a321a5167e1f284e389760912095c12b0e0a13ec2714219842e086477145598d1615b2286c98309fe119431386d5090e1434105810b0d69143636a84ff20a9042e2aa810a88cb1424415441991ea22b21d3c6710ec10a5e213928081831e4c3c480c101750a0607d82df023d093613c87e282c319bc7d040458f8e1efc1c8838f06ee0dd41b582af06b60114835828102c21c947ec860f0fba0932140d06b055e430c96c824d99c20a5a0b0d06b055e3d8c2b38a4919c2002c01f8a32808b) (ReplayFast.packedGroup 6 0x35c0278e25063e19cc1d1837b1dea128477d84bb028e13ba1d1c0d708d2206c40e879317ba42cc8e78e3f031a35ca1bdc4211df9043e1b0810e863f0514026806900a6005c19c827d063e0b4c8f58926868701340348053009e0d0a18fc017063d0d0e96e8e28863f0514026806900a60ce413e814b0a860c7c1698915115a0bdc14c891925de242c206848111be058c296883d0ef61d5c44687ce863f05140268053063e052a19ccef9089e3bda18fc2d323ee0134034806f00da013c03880730a1a0dec2a688d7119e231c45688ab0dbe103413e863f1a2a3d2a0fcc8cb0832031a0f3c5570ad1043e14b898e81e7014c2ec8a030ae6119428689a513a2120c44c8ff6802f005c2a18568802f005c07981f90cd2043c4de864504b5043e00b80f303f24e740388073021e005c07981f90cd2079c323825b808a1a420f3c01701e607e433485e100de01b4039807118ba00841e0801f03ce005c07981f90ce6096c18f91eb12010c7e02285fe84b701340348053089e2ebc3518f0683f347ac50840f3802e01bc036807100e603cc3af88d681e703cc94d80f3002e270c1b9814500a617641b789d8828b0134034805300a23a9c2278ea881e7005c1ad806f00da01c40398145141e1b3446b837305320dbc079414580e201cc9ce810f808a1a1a00bd1eb248e0134034835b00a2013c038807312723d7c44c8897112a0d5c420801704b60c7c0a289f9021e113c7158ea905ba25e40fb85f30686280a087c05300a2013c087882312f207dc50141458dbe22143308729009a01a41ad805300a2013c0388073067207e42dd85f3106e07dc33388530746113c1f78d291d4e043c10b8971114a18dc0a243a380a601440278f191c563aa425d8d1683f3014c028930f128d0516026806900a60144021804f01ae113c2258e291d4e043c7a3814504f607e219cc6cd06ae1ca4026806900a6014403880730b3617cc1a1833907463c6422587ef00a6014400f8071070e079c56a927704ae25fa1d1c44f0b3a3aa219cc33921550d0e2df88230673113c794431fa48e060212dc35b1ebe22544428897108222644268661009a01a4029805105f20c7c50689f520160ce44ff930f0b760e4491d88fd04b6003a19cc07100e6166c2f9935e863f1b7c18f86cd0672173a18fc05300a227e42d590410b764c3c501401792b644a4923801713fe232c14c836f168e090c4b940178c860d6c7af889906ae491c026806900a6005c18f82f91fc22494467839106de1a4c8408976863f491c18f8fe112490c7e1ad8f5f11320d5c81b8309114e1b9c029804d00d2010c02780b920a631547f88cab078e169200bc35b1ebe22641ab86cd0b860d0c18f804d00d202e481b835b00a6013c00b85bb128a42ac46e844f1c5630d48294017809a01a405c83090cc20d6c02980510086013c3498499071e05148298ff1037e227c4508003133a0a6400b88f512c90d0e330804d00d2014c2e782f9067316ec9af431f86b6190c3308fe111be005c4858303853222b217ccedb089e3b62164c2c90b25031e45a831d018d0bde0bb92ee85eb0a6445e42f3930e25bc8ee891885a7014402692ce81e72644495897b120a0b1c31f80f2852f0a5c1b488d4852f0a5c46a42a193d2261c1b0891885371544465429986d20a5e0ba92ee8503279499188d4848b0f24501422b809a013c3004213858a0c0a105c4f709c907de02980510cce487a0fad2bb0cd24e740268071057a0dd481e41e5a1da41cc25484df0db6082a0f1c6df226213520ead33d156903ce1a780f2839f1b3c5c141a98a9e14d4299861d0d72448a0d3c6690ab5062e32b840908c211620c2c2410309061e564834f1671060609b8b95030e073a09bc16b026e2dda0b5c181172e05ac5818951149905ae0c08b9702d629342af882716dd05ae0c08b97149a05ac5a593430aae0ddc59b835d1dfd06060b58b4b03022c0c0c58b3706be069c5ad853b1dfa0dcc52641a782d62d2c9898adb171e195400b418b83022c0c0b58b4b030e254c56d863f069e2934144842316de2e3c2a386e90caa4b8434a88990d32168c99d418182d62d2c5628ada82d70d4c7ed8953149a1fc40cc8369072e0e644ef931525e5044e0ba8112827f0f2477b4137a6462932091c50b25d9045627086b1090e4cb482a40c185f20302079c5290e790396355869a80d301a40798dae80d3367c00f8071022a013c6c9814300a636dc0288da300de01c401b821300d236d407281231b12475c3ce83fd0f1636e2091c0531b6e013c6c9818d024612846ca84e31b7503960348db500a2368c1098037009e364c0a180531b6e015c6a6856f04ca1f146c48123094247646dd406980a2368c109804f1b26050c0298db700ae0f840348d4d0ade099444984291b7901a609b8d89031a01446d1821300de01b4038807318ba013c6ca80531b6e0e841f08d93028603946d680511b46106c03483af01be200c00787a305020e446d94137809e364c0298db700de01b4038807318ba106c3d041018f620412079cd9f01ca36b40288da3009e364c1c683931b66037400740e580a2013c6c985ef01e604040728d88820303cc028804f0bde368c10b8d93028a04040c68d9f1b2a459c188412387c20f946da84a11b7504560f18da08203367c0798051009e17bc6c9856f1869)) (q (ReplayFast.packedGroup 6 0x4a7c0b1807513f206d41b7905d030900860b59035137a006c0878ff71132205c0a2801708ba11cc4d2840908ae04fc03a88d503ee0a640c2401f80d2005c0218473003605ac3748145003e244445e89930cc60dec2a88759208e26b200fc017008611cc49a801700d2158c021847302d6006c029801f004202ec7fb807103ee024c82885af01c902ee034804303ce006c3a780bb0ac222b40fa8363116e4b0c45a40bb80361d3c14c85511d620a82038c409003619840b58145002e117444c8895102e253422b900707920a6c05d4069802e010c239816b028a006c22e805300d21764038835b01fa2444486891f0cc23fdc20483c9223903f602985d9002e11cc00d816b0dd2051433187591132225440b894d01fa051c45c899b07a623d44b3414782d6051400b845d0812401c22b83c9017608ac46540fd82d6051445e89930456401c4d6407180a61764926816b003607e445e4069828a0144026807106b649340348ead04fa22b2038c017008611cc00d816b028a01c44dd89a11fee22544a69007119e08ac4f14071803605ac37481450e52014c028804d009e1b343aa8069028e39c47178ead1e3e34fc44b80d3245613ac25e88410f6a1c4443887a305ba03f447840438086248c0368071036e0b0c0074043803605ac3748145002e1174029804d009e19543188fe31132210c33e8677044601a406a81b71222228c02185631ce238bc78f922b02861dcc3dd404382d6014c021804f2092082c7f883c51855082e0a181511c5906de026806902d6051400b805300a2013c1e582771d5a3a9c2b184bb1d5505ae0f3893c828b079c00d8543028a151c0b588c502c605d4926898506de0dcc4b691dd122905162a1801b009a013c0a288c7053206dc926816306de0dcc1794145828a079e0f3820a83eb006c1ad836105a622b20f3c555116506164bc898f048628320b5c04d009e295a0a3c053009e3cb425c8f1e828b006c2a1822b07e904fe029850d0bb201d44e840f1936a1352063c4b5096d01d612289bc8037006c4b1406f9d3a0b74768401b80363e04027939d00e20bc409f893b00a6014445e88cb116a22b446281f12005006e03a8669050e4aec0fa85f9002e11cc81a939d003601bc2a78ad726d2159c0d4868f0712058c2dd88cb116a3f1c456406fa73a235445e88cb118e22b445588b9118a1c9c32e8573047a190429d8844803701d433492bb03ea005c239873100de006c00f802100e21a24022877920021244128909b067603c203ad39d002e1174036807100ea011443c82c312a240742a1854f117a232c46388cf119a0b94462407580ea031c66b88b2818f159c03892b7198501d6039801700da11f481a939d00de007c02780710a86154c2a78557018e0d341a98145064e20ec03a83070ca20b1446a88c5117a232c46388cf116e22b43668184828b153c039855700da005c23e80c7069a4e7481a839b06ea232c2ab88ab0a9e05144f1816b141905162ab939d119a27ac2e088d518820ac445640c78e62005c037806d00e201cc1cc875d06d60dd42d686190335024e0298051012502ee4ee83c91359024e2e8930e803b15441154017818e005c05d8a0b003a006c00f8021119a4e6c3308092817724e432b88b301270d0c0a280c7028e150c026806900a60a648298c47028606fc3da87930f46079c19c836f06e60aac16e82f90722003c13b9065017624ac485809310e50aae0a181bf0f6a1e8c2698c35023e25ec4b289090dd203f433641e785be0aac8bb414780da014c00d804d009e052c4e188bd05322604926860706de0dcc0b18848818f005c9ce807100e6031c2fa82c905ee3df418181470aa6233c0f388cb0b820bd217bc2c905ee0c0e181855711990c0e0a382c885ef014c026800b0aa6052a164c01d0036007c010939b059213dc00542f580a601440278f2118e212ec24c42c99efa22f2063c0c705920ddc46642c9827e002c2b641e7939a23140058f7c828f014c026814a827f014c02785532419031e0f38879018e4e7402988bd118a04fc46540c7818e051c14c88cc828f051c1ad80c7273a0144026807100e60b242fa829911960bd446742c986b61bcc1648299273a232c45e88b503e205120a3c35b018e0c0c27489db0af1031e9ce8053009a01c40398147018e1c242fa82f71246247c2e080691e423ca4227891085ef01c49ce8073018e1c242fa804d12960bdc034827d0289031e0a3835b018e22b42888924818f0c7c1ad835d03ce031c467431f86b6263483f8557116d0bde9ce82f70b8226ca17bc35b00a2013403d42f58b8201ea0a3c35b273a014c038807313b60e9c35586fd0de617d43a281471412280c4de89d105ee28320a3c071273a01cc1ad83a70de617d437e8053009a014415182af028e0bd44c58b47131a261417bc5c120190bd61ad804d00a20a8c1d386f30dba0abc41d939d05ea079c46742f585ee271c32e82f485ef25cc0a282df06850bd6366835b0c9a25d447d82c7119a1c5c17b89e0828f26dc4d989bb130223bc329834f0c99005e00b831f028e0e8c68c86ff05ea07d44b5891106ba26021d1c9c306f60b4c488437b86c222f414c8980828f005c77c831f028e37c40298ef707c6013403480d70ce60dec40f846a86f7013c712879b23ad051e00b8ef900a63bdc1f1804d00d2) (ReplayFast.packedGroup 6 0x1e1c41a841d08ad00ae72b8095004e38840a18eef00563bac2b684a109ee3b9c2108039073e0e8435e403987d20ebc3fc919a8057395c04a80271c4200e4636802a807300342b18eed01da009c71084b309763ba482c83f71dce00e41f5802b1cae02540138e210286011c09d8ff109a61ee4108882f009a13d41858ed08057063471e400d9cae02540138e211de2050c0e087b50f6e1e8c5ee802b096612fc774800d09a6047c71e8009031a3bbc2b48d71230e218c773400d8ace00ac2598ef1004e388425f8ee900de395c0a1809503821edc0ae804700c63fc4108893309423b9c7778569001a03b46b8406f80723b9c431856880c70b540138e2109423b9c1f68ef31cbe46ec037402b804e388472b8143012a07043db8bdd0f6a1e8c2b38c6d104238f4004818d1dde35c48c384a11dcd009e0d2808f1cae009c6638cc51bda018c71e40279cae025408482fb05de3a747688217029e070c0158ded09423b9c01386cb1dd1042672b808f012a04240e0819d005637b44ce923e80571edc3cc87b50f26023c0158e57245a43540048e3d017a055a0cece57011e025408481c10f6e1e643da87931a1a0bb417382eb1d3a3b940888ded245a43540048e3d22ee055e8cb8dae8213395c686814f02923b446f682e70221025606c80951ae100ae0158ef1035e04240d284cd02ae3ba422a8daf034206620abc1af02ae04240158ef1099a3ba422a8daf218e31bc0ce4157821200ac7788eeb0ad611342668ee8821300ac2b381af021245c40cc41099cae06bc6f6814900563bc408481a303423b946d780d308a211547758ee907ee0f6c88287b50f26159c662922d0012067c8bb80ed1d3a07fc60c41099cae06bc6f68e3d01ee055c0d78ded1c7a03dc72b81091dd5055e0ab922c835f0694251849b1a1a13dc66385b30c220e5a0d2c02b0acd055e68680df01b2034c75b8d711b5e42ec86b8435087a0a32047d32700570c0c72b8d0d034a3ba4015939114c238f4772808f049a36bc0ab81490afe37b20abc60504fa3a7417691be811f395c181802b272238f45308ee505e63bb40a881c10f6a1e4c0478daf01221814454917704de3adc74e823505da44e40ab408f835e431c35b402b8606395c179802b035e48fc183402b834a3ba40158eed1cae3b440a7830305e636bc183815512fa331c8b78ee505aa38f40e086050f7209bc13e87e71d3a0c540478ef280570694774830302b2467401587cd072d09361fc81af21ba45a20d2c279034a38f41268ded01ee395c179922c849b069471e8159060634344be8cfd1dca36bc2bf80911cae3b440a785970fc60934227827d1d6e3bac1728e9c84f30c0c72b82f31dda054418f8155247e25f4663916f035e3b9416a8e3d038236bc3da87b90c0a1e4c3f3827904fa45d475b8e9d1dd60bb40398ed1062a3bca18fce5705e60c1e6f687151cad0c0e72b82f30966132c77684d90c4a3ba2179c0d901a635c48e38dae812b034c6d790bb01a636bc04a80df1d6e038477580cf1a1a10d421e82f285ef47f42d741e9883607a217ac5750ae60f941e642f3851a0322178c43b12bd079624381e485cb08a408740f186c20ac407841839fe205440a18fe682ff05fc0c142df88e61194479887485a711cc34942c98e561034361413d827a41dc83e90ec82f7093c0bd8346858b12ac24584a885573e04155837506b21d22155c2ab203e254453442ab85562b9c16486cd12a20b1453542c992a229ba09bc6cd026d0b168088a668557254453842a38166010a150c11903310a6e27f89be85331aac8f042718cce11e413842978a860d348ef42878aa61bf400e428182b2043a136c2bd1fc21a4c4d780cc8493142437a8245827e4c6a115c2c7065d005e00b87ca8267005c099420b802e0d520fcc01709f907de00b83d68307005c0c141f5802e140a0f3c01708dd06de00b85e6830b005c979416b802e11c20a3c0170c45051600b89f6815f005c057413f802e24fa087c0170ef903f600b90b681e7005c2be4035802e00d205dc0171259024e00b891c8113005c3a54079802e245a03ac017122501ce00b890e80e3005c483406d802e23fa034c01711f1014e00b885480a3005c246404d802e3992017c017005d010e00b80888043005c3d6401f8cae09b200ec36b0ec5006e2dd8fc6802f006c81a801f0042005c0218051141227944c782d3003a07d44de836d1202061411f80f28087005c00f804d0085014600f816b0036014c169835b06e6014496088bc80a7005c01088cd003a2782028c01f00360dcc0344017803e006c0b586e9028a005c22e8051009a19543a888951eae014c318804f055e0a8c1b9836700d30db445b88b5244e22aa029d0350502008600f801b02d61ba481a8145002e1174028804d004222cc1b982a3055e30ec027c65500f1008600f804d0042010e14c8249119900860b58481003e40d40a2801b00420dcc16992ef1412262c0b189b711f61984206863f069e08fc8ef84b1171e0d7c36b8974804305ac240801b0dd240d400b88d5119a22dc23981f5117a22e429d92b2803f40d400d801f124e2c7414b903500422824039801700da11f40b589bd0036043c7fb8895129a225c2ae8899131e090446a8817206a26f400d816b0dd20514394801708ba0134027926913ca1034240913d08ae)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4802810d001e0e6c83a804d04ea044c7338e2901ba3a9a086c017057e15b40d290ec81db29ac5478a9b145e2a0c52d86d307920d7477b402b8056292a03dca9d0a7629e2026c2fb20120adc349402b90f2002c7be8287055e01ec43c800b0f8215b4076819701de066c4f3923f069a06140158f8323f6013439185db14ba1b240c040ed90f2002c2b68879001603b410f807b021a064c254410da13201fe220800c80f721e4005856d05b204343e08879001615b42b3855705f6153c00e8c8513d611740b1822300fe01ec015876c80ff01fc077820904e901ee43c800b05b205342b3854f0aae0bec00e81910f8227ac2b6845d02c6088c64280570056083c14382c323f63eb41c982110e4601ec66f8ca90302172c2b78ff0844728b45188a2f044628aa16cc18f10f2002c2b69143072e4e1c1cc402b90f2002c2b6802b05fa0c6418d80930faa0a1a015c8790016159c2ab86ff0ada1cc491f830305b20664143839313ce020c610802b0bd90c0e849808325a10a1e43c800b1efa289400782b11429044e5168a31079228aa00ec2350cbe0074143800b046a1fdc181401d850e007411a87f702264da45498a33155a2a74543833b09d60c0e1b58353060615b41cb9143270d0cee20683c90dda15cc2408545098220a42f88a20803b044c1d7823502260fd49b483d7081a1fdc1f08665050e0dac00e873907f6002c3e085430bb615b41e0845d033908d61b580d588da1aec1bf86bb1eaa1bfc379833b072e0e6411a8cc3262a277c2b680d5058511b635d906886ff0d4c1bf446b8c2e185430987d105b643fa03bc40b0a76192403b44698daa142438d91350ad902ee05d829e879711048ef42a9976a0a245334255854a2b2a100d2fd25fe08020cfc199033e09540d593090c5a15a212ac39904aa0a8600b882a84ef0d4c15481750541086e1a983691f8247ec1cc4215a6123dc44154003842a003c010808908f611e4239839906d60d9c2b390090ac212cc0018a3907c228bc5148eb11455085623d847901ab11cc0c2839104a9000e481814720fa056c10d88f7042a0f2c234827701aa3aac75780031c9511a66cf8dc11b76037c001c1c307e6000a12dc66904b5043e0ae810e88a3101c0af804287532b241d48343064e23d419c42d1a06a0b42227d0351e81018e81a8062839f40d40e741d5a06a0752226d0350ea5112681a86e0888340d46704141a06a050219ed035067910fe81a8bfc887b40d42424435a06a3d4a215d035276510a681a8b1c884f40d45de4423a06a2fea210d03510b5107681a88d2883340d44684405a06a2552201d03512b10ffe81a8baa87fb40d458243fba06a2a5a1fcd03517a90fd681a8a8a87c740d45b443e1a06a28da1edd03517750f6681a8b4c87af40d454f43d3a06a2fb21e6d03517210f1e81a8a70878340d455843b1a06a30221d7d03515690ea681a8af6874740d459c43a1a06a2e621cfd035149d0e2681a8b70870b40d45bc4381a06a2b721bdd03517150d6681a8a7c86ab40d45ae4343a06a2bb219cd03515d50cbe81a8a22864f40d457a431fa06a2aa2080c78302010c2e37f934a834f18a40d34307890219942a2811f0d321a9c1c0430386d61bba180d0350a6d0bfe81a843e85f740242b64299863a4a541b6829885e720ac00b887485e316ec2b0929685df40d455e41bd998e06d20b8c1590379029e0b88117014d012e02580470989040e081918908810bb61e184eb0d890bae2b9865b132d0b9e76f8edb084e35ba16cc07d01da0b62172ced7085235ba050c609201202848e24279810e01fc23e40bba25e153405d827884034c5c895820112510b7e08c809285b3424c91f819685a32a7c3108abc859743c41ed84790d250ade11c86af1eb50a9e5288a45030227b403a86550d9a18c466e8695053e19fc15342b594f63ac454442aba06a2ae2154c36906a605d43778397046a1ef2086c4a905e2067a05dc6c70596043405d429f8a9a05b4897828d0a9a009a146d1650acd09f606a82b484f31c142bd424d85562be2111c40d07921514168913c83a708bc8b5894103a614920a4c14918d1028633580a0842b088c10a8eae83ef1bd423341e589ee153424a802703ca41f40fb856484174ccc16f40a18496028414f82a8840f081c7d485de83ff05d40cd41eb80d20e6a0e3d07906a106be0d781b78a1200862b6847b08f200820d7c5092636409c87685eb248e069608c807883430ce46d94131804600a43828130833b0f242de803a830f10440db850f206505ae09d87f280df1b5403785090ada2754105406f80d219a4323869108ee2f8c2f480210de617ac4fe816a80d30afc160806f00d1055e07a90fa828321fc180413b8e5a1f6a095c4870255000e0a18002823f1cac4224109829e0ada04ac59103d5023e2f78dac80d301a42ac872280df0afc160806d064a0afc03c4063830e2cba026c2d9070900e670882651aad00ae35582fe804f13dc08a400d804e38840068ded01ea050472b8095038d003600680271c42395c0a180951dde00ac6b880390942158c77391a71dd500e67778e57012a150c0138e2102863bb42b6845d0072483c71e8c6d250212cc25d84291dd241647734039804e388472b81431a1634246d78c51011a07043da87b70f262f7405e91cf01561024332842b047a) (ReplayFast.packedGroup 6 0x614445824d168e00f452941858c7a1cf419888830d4e0b1c9748a26822f006c20d81e5148903f600d841b03020f5c0f283fb00760bbc52086611d72226407e86150c860cbc18f857125ce24dc1e340fd81fa199c1fd803b05de290475c88971082226440b88950cc2102422787330dbe1ca420d8271030a0c7c2b886390d9e3d1c11d8491082a46141ea818b0d1a16ec08b870c831700ec17786610e5215c475c8895081218e47a388971082226440b884d0832107422e847b08ae11641e2818b0d9e1b7c33985bb0d16173c3868589001e0884276825304e609f20c5d31923b64c3c072850b1841061601d82ef0cc244a430185d108ba115c1e191db261e1aac3818595057a445a07ec3fb00760bbc5208eb911320d5c40b88950cc2102422787330e520f042b9894521ee0f242df84530b76117422d831f068a1e9c32184910db61b4c3358f1d07c2109443d401b8302006c1ac83d70c8e11cc836936707f60eb452080fd20b60c7a07ec03b05de3ae444c8357109a1b3c9b583c10cce44ec2dd927b065d006e0c0801b14ea03f40c2818115421b7c23986cd14824c242b6854309d607e416987e91311061623981718ac215a207ec0fd14e9006e36681710036191c2398a4120da4d9c0d38a9908220eb42398fb1155618dc150887505a6199c2dd8ab30a46161a00dc17114fe19a400f934b0a9e0c2c11a86fb14aa2cf453b88db15ae058c01583750d1e006c5144171947e290433086df0d9a191c239841120da4a8c9b390c720b2052c2a18751112a22147d883bb0fde20ac1a68017029a0e720adc1470735053629c8fb10415008638c8020823b20ac490411789d615b201dc03b013a0754026403b80de00ec02c83c680774aec07e83591482045c1eb840b0bf20fec15586e309021cac00f85db058e0dd401583e1048200ec3328603063e15c431c86cf0d5100ee2fc83fb022e0f5c520854508161cac1e085730cba0f2408e8f1d0076067442884251e8d04762fc802b0595045e2fc83fb003e1cc428a830b2696153c0d484950bb61bec1468ad707ba0f045208569079216d47148db71e3a047429f88050f6e441473340fd803e191c239825a815f1f5c02e83af153a29e47588ab680bb02bc3eb814d00b902be3eb8a5080bb0d6416880af08c20172057ca410fae0d641688461022e1c94279848709ee160c0ad86d520aa12cc11c80af01fa15b404980e91a72313c61e880707ca34b208bca4102e2045c37b931b0daa336464f80fc822f060402e811714a2262427b848711321dc440b82a70a561c141e184df0a9a291208bc18100ba18c427b84870cae061452386db205a29fc4c48899102e210c33b85bb0b8229dc83980bb0e0229d420684570232045c1e185b7182216c430d84dc830b18c42e2867710ce3cfc9718a5080bb060432b82ef13122264421805d06b240b4936831e80bb19cc0c082ef131222644218817031614ac2ea8633078616ec19e80b7055e19cc0ea87d1243a017418081fd040d035611f80d482e30e7c086ca410cae04345288171030a290c95486e91132225c4218841049206040c981a18c62477c523863b1429064e366863120b60bc480b41858a8643bc1184171948629440868a4102e2405c2dd8945149105c65288a411d7222641ab8a4726a62922089c123006b0a8c01a410d94a2290c52081131d7222642a58171147e118487b810d149105c609e814d947e3ac4522413d82fa236a089ca4314823ae444c854b0ac228fc23090f7149201d4086c8430c62195c08683cb0301043637a8468814b14bc1d280a482170a3c7cf90fd071503f642586d509ee4154243840101fa159c2b68475021503b64168c6481bf10ac1218062805b00b417b40dd80f23f8206ac35f25820de2066c5090489031e1b48175259207fa050c6731caa36b46b781c318aa15bc04682650f6e18bc73f8bdd045e02b4161846101de3b6a04fc23f0c7e265c29d87f51116175c34e88ba813b0dd400f4081803e0ddc54a401d803a016611a935a809b003c015c045003f007c015895110761f0439882bd0102016402680a1238a4dfc06680252299007e015883b12a2007c52f867124662e3c1d380d50dba406c2a787c1075e2a1c5368a9d155a288436682c7010f0d3c38b401f90f2002c01583a70d5620ec80d87c10da62544398813d01aa153c21386dd0ce248cc0c0801f018e021c53583d715362a0c52d86cd0ae64c9416390e2803f2a4446183fb150222fc220801e810f00ac338923312a206041d386b920361aac43c800b094e0eb43e080d50a86021c1e0901314ee0efc2208aa7059a2a8a043c02b12a2290401586712466406c43c8543081a002c0c0856d08ba1832040c02b12a220ec33887c10102021c04f8cb0809b00ac33892330f821a443438693045a0332015c8790056155c3b193430ace15a4026817110ed013604e91ff0372008c267402b8056346406a86ab0ef2153c334903b0f8221e439880ed027a1b4c0268ef71dfa396c712814301be3d147c18ea305fe037429d84731df2068421c40df809a396c0158d190d561cc43bc88790cd240ec09e8e2502863bf43e086d31dee153c06a80ed001e21d406f81c10f760374751822725ca3a142448f0081bb0bfc29d8a55145207c453b404d8056346435588790f821b4c39886692076)) (q (ReplayFast.packedGroup 6 0x35a46ac82dd017d01060a78e2b1c86010475440b58e9a024606980e3002600541c880d1188e313c048837323f637040858da301fe364c0478815062636243d5818d016a3652085d16b0452075c292894081ff06c46df81a31b2a0da48b5838f001a46ac6de8519089902461c7800d08820344623916b01a6313c06780e300260e3c00a804507220d9c03f91fb1b263704048810b1b2a368c04780bf817e0c4c3d54091989e0cfc29289e7010628ec610808e80ff0d9c8b5838f20fa066419f8fc50a4a020a000cf8917ba099400080aa802b0e3c006806700fe39dc009838f001a02441b480ff0122004c0a7801481ff384416e8062812301fc73b80130122432c708409181fe41f438a8de080ff01fc6598cb70026053c1c7800d06b60abc0f68229051e305404890fd03e63684088894105863594077808d04d20964744862f0fc61994225828282230a3c048836903da01fc022835b00d2060415780f994a228942d0866301f102461c7828f03da01fc009814f001a01141ad82af0856018c375809100d2060406f8af90cc64ad407cc23d1f5d024611481ed055e0a444a082c31b423594077808d04b23a243f182e9110d01fe65c838f001a0114048832901f208a41478121182a083406f81d9030201a40888291128237842b7878d00fd04861c780910652048400640f981220ca41c7800d01f204861b7844081ff034c07f80a11b4103e673b801301220ca40a7804515920b7470880f9071600560d181ad036238d400a8da10e1e3a2c2cb84551d0e13342b340f981220ca41c7800d06e61102048c013008a024473b80e301f20d9c56540f981f20da450a40f995920b74708838b034606b4090801481c70e3c033800c81230e3c006809100cf0dbc033409187220e3c14781ed0026053c006804506b62b2460a80f91bc22b2c87e81f301c60242088c3910dea0444985412193524c9c66340f9838e2afc56f80f501f2098c37581788237172c06d4091801a36841a887fb0f86024485281cb2622368a087c00d1c920d443fd87c3012242940e593111c9503fe72480d91ac903de1a887fb0ffa1f0c3c890a5015635a2071c0d3031a06fc0b7807e812308740ee407f9b4232446b2404185ba459c05f40159c6a36843978de080270e4472a80131ade005402081f3034636b462a8e1f01a606fc3db879901ed010600a836f0722395471d807f1c3e06b40d88dad1dc2034c048810f023618bc85980e30f2a03fc6638801229e12cc76c804109423b5a08dc455237e3b62087c391002a01fc70f80c18362159a03fc3911c76005472a838f001a0d6c157811b008e050c07d807f036636b406986050b2e02440df84d30cca1ed43dd87a30f5e0c440b484b30de20b1c19682e103de06640608edd20ce457482c8ed68183158c2508edb11923b5a03fc3910236005400993011add00561c8807f1c3e395400a80131ade02846d680d3037e1edc3cc87b50f5e1e8c3c980c11dc203dc71d8311216615140b940c1872201fc70f8e55002a004c6b780a11b5a034c0df87b70f321ed43d787a3008a030471d80f7831a475c6f540c186224b540b9407f8722395400a80131ade02846d680d3037e1ed43d7838f018238ec048807f06520d940b4907d01ee37aa060c3911caa004c6b780a11b5a034c0c687151bd50286149915480cf0d9422040138722395406c8013002a07243db8bdd015201141c7819b1dbe07cc6d691cf08360b9c17280ef129e019c1cf401599f605440718c551dba030483e40138722395406c80a9071e00341b9801303863b6c3da87b70f262f740dc82651cfe08bc0908015071e00341c886730696028200ac3911caa004c76d81c30f6a1e4c09087b717ba1e8c1b9838f021e039c6d68c5f2352005477082f9099226fa090c1ad036236b462f8ee0821f003472a80d90372099473f80a9021e002417380ac821f387c72a8c55024212cc00a8dad0e3a032200acedb015202348d4801520b20be2009c39106de0dcc1c7800d1caa03640e187b717ba06e41328e7f222e3a64024822f0f7200cc8fd8ee30432004c76e810f050237ac8cc8e1e8373454c0558e3b011a07cc6d641a9845e250204cc61f0c2e10ec04c41a788663e620d2c8ed019106761c3873a802b35bc00a8ed682e341f46ec4153886e498209ece551cd6054c73940fd9a120b8a040c377003d00ee01d82ee80df05440e087070f75019e0d7806f0d9a006c28a853b203239bc4458889110620444208f691e7e10c45208059202223640408a991fca13dc350856d1e5620b422e922100ce13c42174003827a03f453f86cd035e006c52085490cc205c48ef834d073a0e64184835b135613ac2b68003088105c631f8a16827b290401e81178c7e18f450b40fd835e01bc53d863d007a2902040c5430ace13dc315406f9576020400d806f0a2a05c2040c50d1576045c03784f70ad901be23982b480b315244c4403d8cd200ac43a803d0d9a01bc00d85f91486404451f403d80de016400d801f0bf219a40408a6f06ea0bcc51a8a7b0cca090429d8d3b023d006e5208181003603f408b8a450c7a00f4330819d027a0a5c044419d8cc218f4521854b0795064e03c856c807b290c03a86cd007a29420c5c0170ad906161a78442807b153c0d4816326961bec00f835b061618f480e84410e7a) (ReplayFast.packedGroup 6 0x281c73140379cd2358c6cf80d10066004c60b878f0fda473a00ac047000208bc009839101de47ec1618e73044a005c735903907e63e92004c007052609bc0098a190012383c6c989a31aad0026003829306da0a3c1b9836704de004c50c8001071e00341c88009000a018a004c009011e018a004ca3b0fc60b740468d68800f004c50c8391000e0054137829505160a3c1498039011e034c01b804105ba18143f18e37001206349168de48083015c50c8e151c56085c63f80d3037e1f8c3dd808b239a054c71340379432010463f803680830b7466880378fc6022c24f40158002004c0d4801505aa445c0c58c3903a5005600081a921ae3f7c02b80070026286400a8c7f03a638ac89482271c2a085c4648e27077e1d0200ac0010352001c0098fdf002a025c0c6803723f6074c86f86ad1ed500de50c9129044e311c0238149245630d46c48de51bfa1ed43dd84b3042e47348f48df5173e097200ac1a9002a074c00b8c4709a6390c0d486731c8a1d0420d806e802b313c1908c8c800f004c50c80010722383c00280390352435c01b8d9f002a063471980fb1fbe004c47887a900020e4400387eb2072163c8fd8e63039a39a200ac00103520054009403986e60db451d40378002005c0d440159bb23f7c07a90fb000f089410b8e731c961744113400585aa0744156400180260e3c0228391000e327c724821d002a018403280011ac600e46ec80e3000a010470780f521f60ab4114828f182a075c106810b128200943338e6902a60fa47314005800e0e441c780450026005403080650002358c075805b1c9200dc64f8e6b027a0fbc1f583e51cd2398c733916b23f602640028161034d0106071838f00724e4c0cc4039871e0034033800707220e3c0228013002a018403280011ac603ac1ef8c9f007201041568229051e30540eb820d021630844a080250cce39a40ae8153109d01061c7800d00c60da451d4039800e0e441c780450026005403080650002358c075805b07be392401b8cc702aa010c11b8e73027a0f9c2668e668003392410e800d04ca00043f2830f062e0b5408780238652037a00ac38f001a019c009838f001a001c64c804507220d6c157801507022b7c564810f0dd60ca406f818100d22b6432a8631221e036c44c85bb1f66210c391867d00460dcc55f933f2152112c5674023808a0e441c582bb05720a3c0fa90770559005600a839f071e00340038e49008a0e841d186eb04ce32641ad82af06d20dcc1ec83fd258a11243318f4b113201a47d98843079a42a433e844b07c500560038e49071e003412b804506b60abc1a7801500460da41b9842b00c62be413188991f660a1405c843480470e3c00680071c9209946b18c9f072202846cf80d71cd211041b3807f02160ab451d4015871e00341a780071c92099c009821d006e01141c8835b055e0054215806312621bac7378023089a00e4981838b16920a3c06d82ad0b7641f4601813c807317ec0bb816d198e38cc50c810080470e3c00680450856018c375834f000e39241328d6304ce327c64c835b0a762cf40588f5d168a008c1b98af91e96147c28b8e33035639c2011c04508560d3c075835b055e4c0c1c58b4905720a541459111093e01b40c04015800e39241c7800d04ca358c009804506b60abc1b383690142015c03a8a51001a392412b821d1cde1cdc1338037193a326452280150dd628941318f4b112e146c28b887105ae221a00ac7810f3e05c450c40078072004c1c7800d002a0104071821d029e01141ad82af037e1edc3dc8f890fce0c3c18b86e5000e014c528839f142a1104394863f0d9a095c1b38a2501f2198c13181ed03be0b5c44c8897112a008c2b8858110e22164442817d033a146c52240538dca00341ad8369033e020a003c14f037e1eec10e80371fe20c1400388b100ae48b40d68dca807301040098015043a0e3c0068037029e00e47f88403116223941a78369126100e61ef8013002a0104071821d029e06fc3db87b91f121f243f3830f062e014c37283df00260e3c006804506b60abc08c807101060ca41b4835120fa00e407c40838856037c5658b4904ce046a029c11900a500e638482dd03be16042e492191c61008e1c7800d00460d9c22040238072038c022838b06520104009838f002a008c0ca809120fa1d940428e368047004c1c780e3004638dc041808480470114071838b0026005401192612216108c01c8041043a053c1c8835b055e026c0df8a511476289450a8a450f6e1ee404782631f121f9c2cb8899062e10349b081df01f1026e071838f010741f40cc402380260e3c00a80e3008a0e2c19480410116024404180eb0045020e00980e31c6e020c042d0cb1c05020e02080e320fa1c546e6402380260e3c00a80e3008201141c5832901160244058809b049e0d2435980230072015c39a821d006e053c1c880b500fe04d45d9808501060b6c2ca921b07e23fc205ac1bf14a228ec1cf8a3f0f6a023c3c987af017a3ac40824091801a065407b907d04ca355c6b489951ab100e6071804507160ca40208013071e003400a80e70142031404580f704ca35a46ac8195132a41f401c404181220a4c7a28091052607cc06780e3035a06cc0208c15004a181a020c091035a0a4c0f980d901c2004c00a821d008247ec05a8d831aae))) (q (q (ReplayFast.packedGroup 6 0x7204ec50d0039026e42f801c8133081400e40979392007204ac53900390246252801c811f0eac00e408d8ce6255a045c9490039021e43a801c810b20ac00e40839fc2007203fc603003901e603c801c80fb19ac00e407b8cce007203ac647003901c6321801c80df11cc00e406d8ce617da034c47b0039019e23c801c80cb1a4c00e4063801a1bba030c00d06d21bba02dc36902ea3dbc7e8835302f60d1c02d805f0ed20d0406481bc80bf0d4c1a38fd11ede0d040cd8cc70c9d016e7b7835306d205d40bd85550536015e0d281ba80a705d41a98397213a4e12024c5490b1500562838014808b003467740438d9a073a020c66910e900ee00682d2807308e422840379f36080a01ac6d5058900ce284813e803b00745b2402d8a12159a00ec01d15b100a613b8033248d007600e802914960f3431f8039005a1524330803716461554144886b161a2e3c8ef8243069a2be40ba8034806f198401c854916da0f3431f855510d62e3c8ef9389008500b604083cd17e62cac27b8555051204544358041176204a40978b8f0d9a00b49c48bc0805b0dcc2438039079a0b1c0c2808702c6301c0dd870107a214140618071024900a600e8029005a02045c9402d9466027455b4029803a292c33080390a8a12041e6863f081a00a45c791df13120d3444a894d0a5a058c016803586fa2c02014c5090ada00a4019cfd104361aec2334029879a00b401480d5169100a636b8b34803b00a41e6863f0072103428a803b171e00cc54985450dc6007455b8497006a179200ec03b171e00a40198a930dc608f433283cd0c7e00e42068515003e00741b88a6d14be0d3c1718307006b15c401a807a806700e428a8081006e2e4c5c783cd0c7e00e420686df0bca3ac42b88032807700a401c85150a121b5c0228081006e491c22e8b93166a19941e6863f0072103439386eb06c61a7c3ac88190a76226444a80b726c217c44a68f570d4a14b4913816300760da49ca81b5198e160a022c6d70cca0f3431f8039081a297c0228ab7003e25a400e838d14da00b407e4045807200a428485150e9e15842b340298072103428a83cd0e4e01143eb80af156e00a45529361113201645c780478dee0332022c2890fae15541e6863f007221ac5c780410d9a0114016873d11063cfc7ba93491762182c5a7404584de0d4c0634043805a0f32020cb8f0dbe30345d8403b977e00a459e403994964c8c5ba403580522a92019cb5900522dfa000c39d00020e5a014c03300523d7480b8233077e0f3c25485090a1631d40498cc88067405c0198029006a141c48d40359eba405c11983bf0bea00e4072815d006900e67ae901704660b7c664403791c6492c5f3403380663d7480b8cd5006e3f44510403780663d7480b8cd5030e405401485bb079a2db45ba8b8716ca10342b984e70cba292c4288175248623a458040339692061c80a8029202e16ec1e6872715b218fc11f8b6d16ea2e1c5b285730cba139c206889a805b2d241a78ad8805300a439a8487202e3d7436d872109f231d466a90828053121c36d864b1eba405c1df87210466101c25684f909f631d402187010166111c0f08413081e03cc08140258ba61f6492a9059228e1d9a00bc4290eb100262ee8008801b0af415f800d002e15b4239868b0d121a0c03c8567004a063c1a981230d7e02940518525012a00b41284025857e005c2b680790d061a242398119032e1afc2c6401588f215b2006c0170019004e1d0844907b1003615f82c1001a04640c9400d9056240a004c6df0761001e37483fe800b491c8fd90268003038c0028001002605640048007027100260028001045e004c1408009036206b41b4838f001a13340a58434802700140608009800a0e3c000800927260034220836720fa08bc7e2807d023a0b0a004c001071e003422090fd1f59001e0148fac800b004c00280151c2a085c0248e0f000e355c06c803300122864000822f037e13c43db87b907be2f743cc8025006e364c046862f239e117c71591fb1c62482436c83ed1c5a38a48708e26806f07cc56181b31c060ecc6e5815d0acd00960028009004a3d146c94025800a383c0038d5701b2004c50c81bf0f6e2f7400a8e15042e012401984f118f631f4004838f001a0d6c04687e30c5e473c055939904f609fc969925f0836117c40788991c5647ec3ea8e3100d2006c1f69357085a00ea00ad1470001001600091470026005410b822500be0014004800700023abc6b491fb1d5200946d1922b011a1edc5ee91b1015a07a475240258026005410b8009044a3abc6688001045e039c16192110d0214c200ac0011fbe0014004800700262864000822f002a0b0c06780ef004a48ac3dc87e7061d00960238a1905aa0b7488b8d691d5200cc4648c651d4a163c7574015800a011c004800700262864000822f0582005416a82dd222e35a401980d9245613c43db83df0f32010c4d38de502ba3aac1f783f31d5247ec7574015800a0024003801314320054068934c802b0b04000838f001a07cc7d6802521fa00dc06240058012001c0098a1900020e3c0068391000a005407380cb06d200de1b78062802b00040098015042e451c72540159ac600cc06880151cd2367c04680470002004c0ab8dd9006e39cc01c83ef07d239ac2508e62807300cc3bf8bdd2362) (ReplayFast.packedGroup 6 0xdbc00c83331ec20e22005c00b0033006401580d1003202ec001801b0512006406f8053003202f402980190006006c0118181051200ac00f88830d9a18c403b80c50db6103439f90110186015c1db9230804706043718053003203cc00f88891082222c42187d30d9a18c406980eb01ce042c32c826b054a19f405485cd020e117407687ed00ad007e07981da803700640298181017a006c01181da8037006c00c80e28037222400c805301ee02f4027802b03021b34393801b003e015c02d8077820a02ea02dc6e510821b6c19b90170df20edc23f86b92366037c93388570185007e02d888b102210c400d88890032014c07980df00b614ec00c8053017a0604366848100ee404409d816301de009a00dc1810dca2224420888b1086204402d8003009e0dcc00c86cd0c6215547a684f7022a121c094809301f64a5c2dd801f202e1b6c00d805681274bfc97e87010402137c039812480b7006402cc02b01a1013e00c80e30032014c05e804f0c6200ac06881810d9a0d7406280232511013e069801980a6060436f804f11063cfc26a80192692016c02c80ff06c22e6a02cc04f11063cfc0c080590b764b8c2a184d506b6000c08682010125043602d804f11063cfc00c92e103021b7c9a480530a262ed2049c05b009e220c79f81810dbe00649a480590b82014c4308b4680b7013c4418f3f00324b840c086df269201642e085bb0006016c3e8828917a1016e001804f1106060479f80190dbe4d24970805b25b60a2458a405b809e220c79f801925c2060436f934900a60aa200cc05b009e220c79f8053000600ac144848f00b618c40c08093000600ac144810d009e220c79f92e3003220e2086c05b030201642e085bb009e220c79f802b0fa22fa475c8bd880b7000c015818100b2014c2e085bb009e220c79f92e30a8613541ad805b173a2eb458582010d2d016e0c0804f11063cfc26a805300560d7c5a140598302013c4418f3f25c6150c44488411116210c36f86550d9a18c494b404f80a6060436681db009e0d3c02d85bb0b8a01649c188e700ad016e0c081db009e0d3c121834d00a6000c0868ac900b60cac1448435031202aa086c18103b6024e029805880b70604366800310ca024c0f1404f8302076c4708053009e015c29d805980561132027c05b0302076c36f8053005618c421a844d0a92013c15780590b761714086405b8302076c08782af0cea01661a68053000600ac0c086cd086a113402c8549113242e44218309061a095402d410f8302076c32a8053005618c421a844d00b2226442186790b76171421a846100ae043680b8b44821702ec15880d280a7000c023836900a5041e2dd85c5202e0142082c0d100a2097c062401f803e4942009c01f0025008e00f80228207007c1d44101803e107a07fc01f08c503f600f814081f7007c5f240f9803e271207bc01f056503d600f87e081e7007c21540ef803e2702075c01f12c1039e00f895c81cb007c57240e3803e2cea070c01f17ad037e00f8b7281bb007c4eb40db803e274a06cc01f0ac1034e00f8b0681a3007c5bd40cf803e2fba065c01f17f1032600f8bde818f007c1d040c5803e2daa061c01f171902f600f8b4e8177007c56f40b5803e2b1a058c01f15dd029e00f8bf680a3007c5c2402f8db6092c1239371005e014405340ab87122b441a78b4081472664001408fa02a015a040c3bd1eba405c1df82330225016e02d8af8804b19bc012405f83360e340da40278aee15d464381c51929002e1d087d70016009a02bc00301022d7c047800302ea0da402f8555053605d40268353008e0da40bd8056812f000c0ba86db06a60da487e817f07720d1a047cb3d011e2bec1aa8ac51599024e36f83090e1601141ca86310769023e049802b01562d5203ec36d00fa1b5c006804125a20c6403c85650132023c04b4093800602c45a880930706028c0998f3716a6416424086e91e6e0f0c3308eb90d8a225c275855d16fa1eca051c0930dae060420680930706016444c835705122d4c5ab911f264a11740514093812602c60158b548127024c055c54916a1024e5988b3d06be0d543bb88950b322b32041c289000501d62aa800280db0184001406380ea111202ec07501050106006839a803b0d6c020801c809b3dbc00140418082011c1ad8053000501061ad908d064a0c8c1ad8041008e1bbc284856d012602f2023d3890005010605680aa807b051c0224037a40e20cc18a402ba646000a013cf7d0005007e00f83770007000c013804d003e0dd44f74027800600ac020839f1482045c01e400394a20e7c0018a41021a13dc243804700ba0a7c2a685330dae04ac0988fc3017612540138f4d020e1b6c8f880b107ee01b401b4047873e000c0868a4120da40b4023818100c6152452240638caa0e7c4c481a11131006e27b905500c61592001c0b5073e02bc00d8a411d62003400140b5815e006c28a80b48183174c0fb406388ba105a00ec06300390186030801c80a719cc0294015802a007200dc01b0039000e001801c807b00f400e402180420072006c00d003902fe0a6801c817b19cc3ea40b988d6007205bc0dd003902d610a801c816319cc13c4045808a0072057c1af003902b60db801c815707ac00e404180820072052d2a5003900ee01d801c814709b400e40a188ca)) (q (ReplayFast.packedGroup 6 0x541ad836107322bfc1a692c700f900560048007001600040018013009a06040158eb1026e113400f40138002000c0028007001206040158eb11666090c0368b42801f000431e80028003015c0068009000e002c0028003014200ec037805d0ad2021c0098137030216ec2a1807b1012496400080410dbe173c7d090d7069a0d6c007905320c618fc084400b801219840034009800a000c003800b00020d4c004805700de01745678b3f158a2bf2009c00d000a00ec0378085012a007401c400b801a001400a800900ae01bc05f40098006001c008813700562d8c920801916c1001e062800d000a0054003800b028e002403484090035002e0058567002601d406f4013800a000c005808500ae159c00881370966004c9028058802700141a680f300c2022406c400b800a000c0068007002204dc8dd84f700ca00ec06f845d0ac6015c08080bb005603442408545240a14ec44082611d8d0026001800d000a002400383090022060409b8015028e01a404580bb00ca13ac27b85bb01be04b437180c30e2601fc04c887d00a24d840694007800a0004009800b000e038a009c409081a015c01180d0801700240018005001a01041ad800106a602f405d823f069a08ac3fa863f24ee030c03f805126c2002c0694011800a02ba004c72700070014001809d00120e22001c00d000a000c023801301360db418d8319016e01e403880b9012215b2004c0050006011c1ec80c70dae02b41d1838100020f8c1a680d480070014004806900ce000c030803d015e004a004c00d000a01942b6856900ea0e240048011069a00041cc802102be08e405140098012015c3208380802300142a180c707fa198c00887290dd2000c03083d904820d84012899e8023002402b840907c500260068005018e028401d806f00ba15a404380850b7602542a1807b080e0074008803900120f8c1fe837b0002010444c8895069a0d4c00b83571eae004c1ec84e710da175c1c481ed0425009694c88948047001405281911e71007e31e8030801b0014006401d800a02cc031401b817e015a00bc1590362132c8f180d88013031c0048016803330040014011800a00341ad815b0021002e1b98002800f01140014005800e00140634007800a006c00386d100a1001e002801d0036002c36b8029000e03dc079801f0032009411e80e3017a014406f80f5004608aa012cad5159203940588027004715c4240816a803f001400c80d28037025c00d8005017a002c00e80230a76007a011c00501e6007400c800b004a1a6408580e301a602ec07a8659007e027c0478022804b0014318801901ee03cc00587431116220c7ba8027004a03040114027816a03e42eb40258ca615cc00e8631001608fc4cb801f8102015a00ec02b000a034200cc00b003e001405d8047000a02f402380050006006407b8373005600b407986310e4e08fc01787431116220c7ba833502c6007406d80dd019e038401382c8803b08fc002800b0066032400e85710ae6029c01280ca803b195c005925f003900ce7b4800524460312017c631000a1a6406f80d1018a195c08f402d8056000c002802d00ae14ec068402d86e6079c0054029803e002a011c0050185007e14d8002800b0014015838500161b5c015801f000a1954011889d15a5008e0028b32803f0014003802b1685001e0148002800b000c00f80070c62002c14d86d7248e00b422e854300aa015c0198249204e00142dd85210735007e00383730016079c01680570a86015200ec1e700ad001e003801b8dae002a00cc00b063a05148688723053215b40938072800f002c14d83890032001c02383d8800f002c1b981e7087a015c003835f0745001e005924708ba0a6c0038515084219543ac8899112e22542ae894d0036007411f82eb06f5007619390f70671006600c83fc803712040058509005a491c36a86f500d6092482e871f011a480c02b803501d2102c50e852d02c6017a003c6eb000d006600580190dd61ba414d83fe8033004432a829d1132210c00c800b0536491c081845d0c6a07ea00cc65500220a7444c884300161bd400580cd087a11a2008c01d01f9002e0c080190016014c009400b8036002c36f8083004600bc00f8899112e157401b830900060dbc16a800b0caa00641bd801107fa49bc79b82ed271d004600c840500a60f6401b84810016151c421836107c61034955804902ca059c02185750021010e00c805307b2002c32a933b070100de0158019070900462bb804b003200443b7880d0ffe1ea42a088f10986131401b863305e9007e041802b0016006400f402f810600641c440238106002c36f80190ae6008c1fc801900a60f6c01583d300161954206934911324cec1a140238b82002c4a2801907c5006e00c800300360a241c4401f88424b8a00dc00b000600ac00c838525c2226400d8381005e008c021801e805f006402983d9047e18d4421800300560e1400586550a4e0f8c167837a8047185c017401f8036006400f85bb0fa210fa00fc02b0016006485c85470709006e01580190106006c01183848037007c029801907b602ac00d4023803e000c1b7805300320f6400c800b25c2225c1b084810dbe151c2ae804b1132210c7d98655080a0e0431a80f1054a479c2e585cd01ae060c72d401f80320ff200dc00b0006) (ReplayFast.packedGroup 0 0x8800100120034002800f000e002c00181811d6200ac009804d1686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27828 : (runProg 6 (evenMask 217) (s27828,get4 s27828 0) p27828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h48 h64 h78 h80 h86 h90 h96 h103 h106 h112 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,Z4702,Z956,Z956⟩,⟨(R u68 Z1860 68),Z5859,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3868,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R (R Z5003 u15 15) u103 103),Z1151,Z1151⟩,⟨(R u57 Z2095 57),Z6246,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2892,Z7522,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5204 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u112 Z2275 112),Z6546,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3039 121),(R (R Z7796 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z638,(R Z4380 u103 103),Z638,Z638⟩,⟨Z1595,(R (R Z5405 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2560,(R (R Z6882 u64 64) u128 128),Z2560,Z2560⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R (R Z4917 u15 15) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,Z5994,Z1935,Z1935⟩,⟨(R u117 Z2747 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3902 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R Z5035 u15 15),Z1175,Z1175⟩,⟨(R u106 Z2177 106),Z6350,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2921 57),Z7599,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4238,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1430,Z5277,Z1430,Z1430⟩,⟨Z2308,(R (R Z6628 u64 64) u128 128),Z2308,Z2308⟩,⟨Z3102,(R (R Z7832 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z742,Z4504,Z742,Z742⟩,⟨(R u1 Z1663 1),(R Z5455 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,(R (R Z6958 u64 64) u128 128),Z2635,Z2635⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3749,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4941 u15 15) u26 26) u90 90) u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1971 u110 110),Z6074,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2763 53),(R (R Z7376 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z310,(R Z4086 u15 15),Z310,Z310⟩,⟨(R u96 Z1228 96),(R Z5058 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2210,Z6414,Z2210,Z2210⟩,⟨(R u121 Z2941 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4290 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1490,(R (R Z5331 u26 26) u90 90),Z1490,Z1490⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z6706 u64 64) u128 128),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4551 u103 103),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1761,Z5583,Z1761,Z1761⟩,⟨Z2671,(R (R Z7036 u64 64) u128 128),Z2671,Z2671⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3808,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z4963 u15 15),Z1090,Z1090⟩,⟨Z2033,(R (R Z6166 u64 64) u128 128),Z2033,Z2033⟩,⟨(R u53 Z2820 53),(R Z7463 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4125 u26 26) u86 86) u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,(R Z5088 u86 86),Z1363,Z1363⟩,⟨Z2237,Z6486,Z2237,Z2237⟩,⟨(R u57 Z3001 57),(R (R Z7731 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4311 u26 26) u90 90),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1568,(R (R (R Z5364 u26 26) u90 90) u103 103),Z1568,Z1568⟩,⟨(R Z2453 u103 103),(R Z6791 u80 80),(R Z2453 u103 103),(R Z2453 u103 103)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z890 u26 26),Z4636,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1822 4),(R Z5744 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2703,(R (R Z7094 u64 64) u128 128),Z2703,Z2703⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,Z4716,Z966,Z966⟩,⟨(R u53 Z1874 53),Z5866,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z7197 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1156,(R (R Z5009 u15 15) u103 103),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6286,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2901,(R (R Z7556 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z427 65),Z4196,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R Z5211 u103 103),Z1394,Z1394⟩,⟨(R u112 (R u106 Z2280 106) 112),(R (R Z6565 u64 64) u128 128),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3052,Z7803,Z3052,Z3052⟩⟩,⟨⟨Z644,Z4400,Z644,Z644⟩,⟨Z1599,(R (R Z5409 u26 26) u90 90),Z1599,Z1599⟩,⟨Z2582,(R (R Z6900 u64 64) u128 128),Z2582,Z2582⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4925 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1942,Z6018,Z1942,Z1942⟩,⟨(R u117 Z2751 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z228,(R (R Z4050 u15 15) u86 86),Z228,Z228⟩,⟨Z1179,(R Z5045 u15 15),Z1179,Z1179⟩,⟨(R (R u106 Z2184 106) u110 110),Z6366,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z526,Z4250,Z526,Z526⟩,⟨Z1447,Z5306,Z1447,Z1447⟩,⟨Z2319,(R (R Z6649 u64 64) u128 128),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7842 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z746,(R Z4520 u103 103),Z746,Z746⟩,⟨(R u65 Z1700 65),Z5476,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R (R Z6981 u64 64) u128 128),Z2649,Z2649⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3776,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4947 u15 15) u26 26) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1976 u110 110),Z6092,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2784 117),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4100 u15 15),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1274 121),(R (R (R Z5073 u26 26) u86 86) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6430,Z2220,Z2220⟩,⟨(R u121 Z2945 121),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4298 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,(R (R Z5336 u26 26) u90 90),Z1498,Z1498⟩,⟨Z2415,Z6719,Z2415,Z2415⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4598,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1782,Z5695,Z1782,Z1782⟩,⟨Z2680,Z7048,Z2680,Z2680⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1096,(R Z4970 u15 15),Z1096,Z1096⟩,⟨Z2053,Z6184,Z2053,Z2053⟩,⟨(R u117 Z2834 117),(R (R (R Z7478 u64 64) u80 80) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4130 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1372,(R Z5137 u86 86),Z1372,Z1372⟩,⟨Z2241,(R (R Z6492 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3011 57),(R (R Z7753 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4326 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1582 96),(R (R (R Z5371 u26 26) u90 90) u103 103),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R Z6817 u64 64) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128)⟩,Z3317⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4648,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u4 Z1831 4),Z5791,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,Z7126,Z2709,Z2709⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨(R u117 Z1905 117),Z5958,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R (R Z7214 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,(R Z5024 u15 15),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R Z6314 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2909 u128 128),Z7576,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z436,(R Z4212 u103 103),Z436,Z436⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z5224 u103 103),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨(R u112 Z2285 112),Z6582,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3075 u64 64),(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4420,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1637 96),(R (R Z5413 u26 26) u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2605,Z6911,Z2605,Z2605⟩,Z3376⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u68 Z1010 68),(R Z4932 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z6034,Z1949,Z1949⟩,⟨(R u53 Z2755 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z263 78),(R (R (R Z4059 u15 15) u26 26) u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1186,(R Z5049 u15 15),Z1186,Z1186⟩,⟨(R (R u106 Z2188 106) u110 110),Z6394,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2933 121),Z7634,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z535,(R (R Z4259 u26 26) u90 90),Z535,Z535⟩,⟨Z1470,(R (R Z5315 u26 26) u90 90),Z1470,Z1470⟩,⟨(R Z2342 u110 110),Z6666,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z750,(R Z4534 u103 103),Z750,Z750⟩,⟨Z1735,Z5505,Z1735,Z1735⟩,⟨Z2660,Z7003,Z2660,Z2660⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z4951 u15 15) u26 26) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1986,Z6102,Z1986,Z1986⟩,⟨Z2806,(R Z7438 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),(R Z4113 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5079 u26 26) u86 86) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R (R Z6448 u64 64) u128 128),Z2226,Z2226⟩,⟨(R u57 Z2951 57),(R (R Z7696 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4303 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z5352 u26 26) u90 90) u103 103),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨(R u112 Z2431 112),Z6734,(R u112 Z2431 112),(R u112 Z2431 112)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z840 65),Z4616,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z5720 u103 103),Z1799,Z1799⟩,⟨Z2693,(R Z7076 u80 80),Z2693,Z2693⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1131,(R Z4977 u15 15),Z1131,Z1131⟩,⟨Z2068,Z6208,Z2068,Z2068⟩,⟨(R u117 Z2847 117),(R (R (R Z7487 u64 64) u80 80) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4154 u86 86),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1378,(R Z5170 u86 86),Z1378,Z1378⟩,⟨(R (R Z2265 u42 42) u48 48),Z6510,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3015 57),(R (R Z7767 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4348,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 Z1586 96),(R (R Z5388 u26 26) u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6847 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3326⟩,⟨⟨Z935,Z4682,Z935,Z935⟩,⟨(R u4 Z1837 4),Z5810,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R (R Z7144 u64 64) u128 128),Z2715,Z2715⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1919 u103 103),Z5978,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2742 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1167,(R Z5028 u15 15),Z1167,Z1167⟩,⟨(R u106 Z2164 106),(R (R (R Z6345 u64 64) u80 80) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2916 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4224,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u96 Z1425 96),(R Z5263 u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2299,(R (R Z6600 u64 64) u128 128),Z2299,Z2299⟩,⟨Z3098,(R (R Z7822 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4490,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R Z5417 u26 26) u90 90),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2611,(R Z6935 u80 80),Z2611,Z2611⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4936 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R (R Z7342 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z291,(R Z4076 u15 15),Z291,Z291⟩,⟨(R u96 Z1213 96),(R Z5054 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,(R (R Z6400 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7658,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,(R (R (R Z4272 u26 26) u90 90) u103 103),Z543,Z543⟩,⟨Z1476,(R (R Z5325 u26 26) u90 90),Z1476,Z1476⟩,⟨Z2347,(R (R Z6688 u64 64) u128 128),Z2347,Z2347⟩,Z3178⟩,⟨⟨(R Z754 u80 80),(R Z4542 u103 103),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u106 Z1746 106),Z5551,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2665,(R (R Z7026 u64 64) u128 128),Z2665,Z2665⟩,Z3471⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3800,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1084,(R Z4957 u15 15),Z1084,Z1084⟩,⟨Z2001,Z6142,Z2001,Z2001⟩,⟨(R u53 Z2810 53),(R Z7455 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4119 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1346,(R (R (R Z5084 u26 26) u86 86) u90 90),Z1346,Z1346⟩,⟨Z2233,Z6468,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7717 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4307 u26 26) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5359 u26 26) u90 90),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2439,(R (R Z6778 u64 64) u128 128),Z2439,Z2439⟩,Z3237⟩,⟨⟨(R u65 Z851 65),Z4620,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5727 u103 103),Z1815,Z1815⟩,⟨Z2697,(R (R (R Z7081 u64 64) u80 80) u128 128),Z2697,Z2697⟩,Z3538⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3860,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z4998 u15 15),Z1137,Z1137⟩,⟨(R u112 Z2073 112),Z6226,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2881 u64 64),Z7503,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4174 u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R (R Z5194 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u106 Z2271 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3029 121),(R (R Z7786 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4364,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1590,(R (R Z5395 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3335⟩,⟨⟨Z942,Z4688,Z942,Z942⟩,⟨(R u68 Z1853 68),Z5831,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z4704,Z958,Z958⟩,⟨(R u68 Z1862 68),Z5860,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3873,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1152,(R (R Z5004 u15 15) u103 103),Z1152,Z1152⟩,⟨(R u57 Z2100 57),Z6266,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2895,(R (R Z7530 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5205 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2276,Z6550,Z2276,Z2276⟩,⟨(R u121 Z3040 121),Z7797,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z639,Z4386,Z639,Z639⟩,⟨Z1596,(R (R Z5406 u26 26) u90 90),Z1596,Z1596⟩,⟨Z2576,(R (R Z6883 u64 64) u128 128),Z2576,Z2576⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R (R Z4919 u15 15) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨(R u117 Z2748 117),Z7259,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3906,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5042 u15 15),Z1176,Z1176⟩,⟨(R u106 Z2178 106),Z6354,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2922 57),(R (R Z7604 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4240,Z517,Z517⟩,⟨(R u96 Z1438 96),Z5281,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2313,Z6630,Z2313,Z2313⟩,⟨(R Z3103 u128 128),Z7835,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z743,Z4506,Z743,Z743⟩,⟨(R u65 Z1689 65),(R Z5456 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2636,(R (R Z6970 u64 64) u128 128),Z2636,Z2636⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u53 Z1041 53),(R (R (R Z4943 u15 15) u26 26) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1972 u110 110),Z6076,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2780 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z321,(R Z4087 u15 15),Z321,Z321⟩,⟨(R Z1231 u86 86),(R Z5059 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨(R u121 Z2942 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4291 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,(R (R Z5332 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2401,(R (R Z6710 u64 64) u128 128),Z2401,Z2401⟩,Z3183⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4552 u103 103),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨Z2674,(R Z7038 u80 80),Z2674,Z2674⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3809,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1091,(R Z4964 u15 15),Z1091,Z1091⟩,⟨Z2040,Z6170,Z2040,Z2040⟩,⟨(R u53 Z2821 53),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4126 u26 26) u86 86) u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R Z5101 u86 86),Z1364,Z1364⟩,⟨Z2238,(R (R Z6489 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z3002 57),(R (R Z7732 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z599,(R (R Z4312 u26 26) u90 90),Z599,Z599⟩,⟨Z1571,(R (R (R Z5365 u26 26) u90 90) u103 103),Z1571,Z1571⟩,⟨(R u112 Z2485 112),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4640,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u4 Z1825 4),(R Z5745 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z7101,Z2704,Z2704⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3645,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,Z4720,Z967,Z967⟩,⟨(R u53 Z1879 53),Z5867,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R (R Z7198 u80 80) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z175,Z3877,Z175,Z175⟩,⟨Z1157,(R (R Z5010 u15 15) u103 103),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6290 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2904,(R (R Z7565 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z428 65),Z4200,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1403,Z5214,Z1403,Z1403⟩,⟨(R u112 (R u106 Z2281 106) 112),(R (R Z6567 u64 64) u128 128),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3072,Z7806,Z3072,Z3072⟩⟩,⟨⟨Z651,Z4408,Z651,Z651⟩,⟨Z1605,(R (R Z5410 u26 26) u90 90),Z1605,Z1605⟩,⟨Z2598,(R Z6902 u80 80),Z2598,Z2598⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4926 u15 15) u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1944,Z6022,Z1944,Z1944⟩,⟨(R u117 Z2752 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4052 u15 15) u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,(R Z5046 u15 15),Z1180,Z1180⟩,⟨(R (R u106 Z2185 106) u110 110),Z6370,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2930 121),(R (R Z7626 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z529,Z4252,Z529,Z529⟩,⟨Z1450,Z5309,Z1450,Z1450⟩,⟨Z2320,(R (R Z6650 u64 64) u128 128),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7845 u64 64) u110 110) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z747,(R Z4522 u103 103),Z747,Z747⟩,⟨Z1706,Z5479,Z1706,Z1706⟩,⟨Z2657,Z6986,Z2657,Z2657⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3778,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4948 u15 15) u26 26) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1981,Z6094,Z1981,Z1981⟩,⟨(R u117 Z2785 117),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4104 u15 15),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u121 Z1276 121),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6440,Z2222,Z2222⟩,⟨Z2946,Z7685,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4300 u26 26) u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,(R (R Z5337 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2418,Z6725,Z2418,Z2418⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z811,Z4606,Z811,Z811⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨Z2683,(R (R Z7052 u64 64) u128 128),Z2683,Z2683⟩,Z3500⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3829,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1100,(R Z4971 u15 15),Z1100,Z1100⟩,⟨(R Z2055 u48 48),Z6186,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2836 117),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4134 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1373,(R (R Z5146 u86 86) u103 103),Z1373,Z1373⟩,⟨Z2242,Z6498,Z2242,Z2242⟩,⟨(R u57 Z3012 57),(R (R Z7758 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4328 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1583 96),(R (R (R Z5372 u26 26) u90 90) u103 103),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z6821,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3319⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4674,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u4 Z1833 4),Z5792,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,(R (R Z7127 u64 64) u128 128),Z2710,Z2710⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R (R Z4904 u15 15) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z5962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),Z7221,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3881,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1163,(R Z5025 u15 15),Z1163,Z1163⟩,⟨(R u121 Z2125 121),(R Z6326 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2910 u128 128),(R (R Z7577 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4218,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1418 u26 26),Z5233,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2287 112),Z6594,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3076,(R (R Z7816 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z695 78),(R Z4472 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1643 96),(R (R Z5414 u26 26) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2607,(R (R Z6916 u64 64) u128 128),Z2607,Z2607⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3730,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4933 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R u53 Z2756 53),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4060 u15 15) u26 26) u90 90),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1189,(R Z5050 u15 15),Z1189,Z1189⟩,⟨Z2189,(R (R Z6397 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7641,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z538,(R (R Z4266 u26 26) u90 90),Z538,Z538⟩,⟨Z1471,(R (R Z5319 u26 26) u90 90),Z1471,Z1471⟩,⟨(R Z2344 u110 110),(R (R Z6670 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7851 u64 64) u110 110) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z751,(R Z4536 u103 103),Z751,Z751⟩,⟨(R Z1738 u42 42),Z5508,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2661,(R (R Z7008 u64 64) u128 128),Z2661,Z2661⟩,Z3446⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1077,(R Z4952 u15 15),Z1077,Z1077⟩,⟨Z1990,Z6114,Z1990,Z1990⟩,⟨(R u53 Z2807 53),(R (R Z7440 u80 80) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4115 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u90 90),(R (R (R Z5080 u26 26) u86 86) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2228,Z6450,Z2228,Z2228⟩,⟨(R u121 Z2974 121),Z7699,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4304 u26 26) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5354 u26 26) u90 90),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u112 Z2433 112),(R (R Z6747 u64 64) u128 128),(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z843 65),Z4617,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5721 u103 103),Z1805,Z1805⟩,⟨Z2694,(R Z7077 u80 80),Z2694,Z2694⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,(R (R Z4991 u15 15) u103 103),Z1132,Z1132⟩,⟨(R u112 Z2070 112),Z6210,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2859,(R (R (R Z7488 u64 64) u80 80) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z387,(R Z4158 u86 86),Z387,Z387⟩,⟨Z1379,(R Z5181 u86 86),Z1379,Z1379⟩,⟨(R Z2266 u42 42),Z6514,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3026 121),(R (R Z7768 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4352,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u96 Z1587 96),(R (R Z5389 u26 26) u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6855 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3327⟩,⟨⟨Z938,Z4683,Z938,Z938⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,Z7145,Z2716,Z2716⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R (R Z4912 u15 15) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z5982,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z7242,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1169,(R Z5031 u15 15),Z1169,Z1169⟩,⟨(R u106 Z2166 106),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2917 57),Z7588,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z493,Z4230,Z493,Z493⟩,⟨(R u96 Z1426 96),(R Z5265 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2300,Z6606,Z2300,Z2300⟩,⟨(R Z3099 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4496,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z5420 u103 103),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2613,(R Z6940 u80 80),Z2613,Z2613⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R (R Z4937 u15 15) u26 26) u90 90),Z1023,Z1023⟩,⟨Z1963,Z6054,Z1963,Z1963⟩,⟨(R u53 Z2760 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4078 u15 15) u103 103),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R Z5055 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,Z6402,Z2198,Z2198⟩,⟨(R u121 Z2938 121),(R (R Z7659 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z544,(R (R Z4278 u26 26) u90 90),Z544,Z544⟩,⟨Z1481,(R (R Z5326 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2356,(R (R (R Z6697 u64 64) u110 110) u128 128),Z2356,Z2356⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z755 u80 80),(R Z4544 u103 103),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u106 Z1749 106),Z5557,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2666,(R (R Z7030 u64 64) u128 128),Z2666,Z2666⟩,Z3472⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1087,(R Z4958 u15 15),Z1087,Z1087⟩,⟨Z2003,Z6146,Z2003,Z2003⟩,⟨(R u53 Z2817 53),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4120 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,(R (R (R Z5085 u26 26) u86 86) u90 90),Z1347,Z1347⟩,⟨Z2234,Z6470,Z2234,Z2234⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7722 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4308 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,(R (R Z5360 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2440,(R Z6781 u80 80),Z2440,Z2440⟩,Z3256⟩,⟨⟨Z864,Z4626,Z864,Z864⟩,⟨(R Z1816 u103 103),(R Z5728 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2698,Z7084,Z2698,Z2698⟩,Z3539⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3861,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1141,(R Z4999 u15 15),Z1141,Z1141⟩,⟨(R u112 Z2076 112),(R (R Z6229 u64 64) u128 128),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2882,Z7507,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z398 1),(R Z4176 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R (R Z5196 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u106 Z2272 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3036 121),(R (R Z7790 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4368,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1591,(R (R Z5396 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3337⟩,⟨⟨Z948,Z4690,Z948,Z948⟩,⟨(R u68 Z1854 68),Z5837,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z7161,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨(R u68 Z1863 68),Z5861,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R Z7191 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,(R (R Z5006 u15 15) u103 103),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6270,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2897,(R (R Z7538 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R Z4188 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5206 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2278,Z6558,Z2278,Z2278⟩,⟨(R u121 Z3041 121),Z7801,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z640,Z4388,Z640,Z640⟩,⟨Z1597,(R (R Z5407 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2577,(R Z6886 u80 80),Z2577,Z2577⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4921 u15 15) u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1938,Z6006,Z1938,Z1938⟩,⟨(R u117 Z2749 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3914,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R Z5043 u15 15),Z1177,Z1177⟩,⟨(R u106 Z2182 106),Z6358,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2926 57),(R (R Z7611 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4244,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u96 Z1439 96),Z5298,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2316,Z6634,Z2316,Z2316⟩,⟨(R Z3104 u128 128),(R (R (R Z7839 u64 64) u110 110) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z744,Z4508,Z744,Z744⟩,⟨(R u65 Z1692 65),(R Z5459 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z6976,Z2639,Z2639⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3763,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4944 u15 15) u26 26) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1974 u110 110),Z6078,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2781 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z328,(R Z4088 u15 15),Z328,Z328⟩,⟨Z1235,(R Z5071 u86 86),Z1235,Z1235⟩,⟨Z2215,Z6424,Z2215,Z2215⟩,⟨(R u121 Z2943 121),(R (R Z7681 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4294 u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,(R (R Z5334 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2412,(R (R Z6712 u64 64) u128 128),Z2412,Z2412⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4590,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1770,Z5693,Z1770,Z1770⟩,⟨Z2677,Z7042,Z2677,Z2677⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,(R Z4965 u15 15),Z1093,Z1093⟩,⟨Z2046,Z6178,Z2046,Z2046⟩,⟨(R u53 Z2822 53),(R Z7468 u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4127 u26 26) u86 86) u90 90),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1367,(R Z5114 u86 86),Z1367,Z1367⟩,⟨Z2239,(R (R Z6490 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R (R Z7740 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z618,Z4316,Z618,Z618⟩,⟨(R u96 Z1580 96),(R (R (R Z5369 u26 26) u90 90) u103 103),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R (R Z6805 u64 64) u128 128),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z913 u86 86),Z4644,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1827 4),(R Z5746 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,(R (R Z7106 u64 64) u128 128),Z2706,Z2706⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z968,Z4724,Z968,Z968⟩,⟨(R u53 Z1885 53),Z5870,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z7200 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3878,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R (R Z5011 u15 15) u103 103),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6292 u64 64) u128 128),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2906 u128 128),(R (R Z7566 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4208,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1404,Z5218,Z1404,Z1404⟩,⟨(R u106 Z2282 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3073 u64 64),(R (R Z7807 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4412,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1633 96),(R (R Z5411 u26 26) u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2600,Z6904,Z2600,Z2600⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z4928 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,(R (R Z6026 u64 64) u128 128),Z1945,Z1945⟩,⟨Z2753,(R (R Z7286 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z250 u14 14),(R Z4056 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,(R Z5047 u15 15),Z1181,Z1181⟩,⟨(R u106 Z2186 106),Z6374,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2931 121),(R (R Z7631 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z531,(R (R Z4254 u26 26) u90 90),Z531,Z531⟩,⟨Z1455,Z5312,Z1455,Z1455⟩,⟨Z2321,(R (R Z6652 u64 64) u128 128),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7847 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z748,(R Z4524 u103 103),Z748,Z748⟩,⟨Z1712,Z5483,Z1712,Z1712⟩,⟨Z2658,(R (R Z6991 u64 64) u128 128),Z2658,Z2658⟩,Z3430⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3780,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4949 u15 15) u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1982,(R (R Z6098 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u117 Z2787 117),(R Z7428 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4108 u15 15),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u121 Z1277 121),(R (R (R Z5076 u26 26) u86 86) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u57 Z2947 57),(R (R Z7686 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4301 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,(R (R Z5338 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u112 Z2428 112),(R (R Z6730 u64 64) u128 128),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u1 Z814 1),Z4608,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2684,(R (R Z7067 u64 64) u128 128),Z2684,Z2684⟩,Z3501⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1101,(R Z4975 u15 15),Z1101,Z1101⟩,⟨(R Z2056 u48 48),Z6188,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2843 117),(R (R Z7484 u80 80) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4146 u86 86) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1375,(R Z5163 u86 86),Z1375,Z1375⟩,⟨Z2252,Z6506,Z2252,Z2252⟩,⟨(R u57 Z3013 57),(R (R Z7762 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4336,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1584 96),(R (R Z5386 u26 26) u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R Z6828 u64 64) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128)⟩,Z3320⟩,⟨⟨Z917,Z4676,Z917,Z917⟩,⟨(R u4 Z1834 4),Z5794,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,(R (R Z7136 u64 64) u128 128),Z2713,Z2713⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4905 u15 15) u26 26) u86 86) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z5966,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2740 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R Z5026 u15 15),Z1164,Z1164⟩,⟨(R u121 Z2126 121),(R (R Z6333 u80 80) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2911 u128 128),Z7582,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4220,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1419 u32 32),(R Z5259 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,(R (R Z6597 u64 64) u128 128),Z2295,Z2295⟩,⟨Z3088,(R (R Z7817 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4478,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u96 (R Z1653 u80 80) 96),(R (R Z5415 u26 26) u90 90),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2608,(R (R Z6931 u64 64) u128 128),Z2608,Z2608⟩,Z3385⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4934 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R (R Z7319 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4064 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1205,(R Z5052 u15 15),Z1205,Z1205⟩,⟨Z2191,(R (R Z6398 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2935 121),(R (R Z7642 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z540,(R (R Z4268 u26 26) u90 90),Z540,Z540⟩,⟨Z1472,(R (R Z5323 u26 26) u90 90),Z1472,Z1472⟩,⟨(R Z2345 u110 110),(R (R Z6672 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7852 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z752 u80 80),(R Z4538 u103 103),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u106 Z1743 106),(R Z5533 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2662,(R (R Z7015 u64 64) u128 128),Z2662,Z2662⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1078,(R Z4954 u15 15),Z1078,Z1078⟩,⟨Z1995,Z6118,Z1995,Z1995⟩,⟨(R u53 Z2808 53),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4116 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1341,(R (R (R Z5082 u26 26) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2230,Z6458,Z2230,Z2230⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7704 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4305 u26 26) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1530 96),(R (R Z5355 u26 26) u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u112 Z2434 112),(R Z6749 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z845 65),Z4618,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),(R Z5723 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2695,(R (R Z7078 u80 80) u110 110),Z2695,Z2695⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3854,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z4994 u15 15),Z1134,Z1134⟩,⟨(R u112 Z2071 112),Z6214,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2878,Z7492,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4166 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5185 u86 86),Z1381,Z1381⟩,⟨(R (R Z2268 u42 42) u48 48),Z6524,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3027 121),(R (R Z7775 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4356,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 Z1588 96),(R (R Z5393 u26 26) u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6857,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3331⟩,⟨⟨Z940,Z4684,Z940,Z940⟩,⟨(R u68 Z1848 68),Z5823,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R (R Z7151 u64 64) u128 128),Z2717,Z2717⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R (R Z4913 u15 15) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1925,Z5986,Z1925,Z1925⟩,⟨(R u117 Z2744 117),Z7246,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1173,(R Z5032 u15 15),Z1173,Z1173⟩,⟨(R u106 Z2171 106),(R (R (R Z6347 u64 64) u80 80) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2918 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z503,Z4232,Z503,Z503⟩,⟨(R u96 Z1427 96),(R Z5266 u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2302,Z6622,Z2302,Z2302⟩,⟨(R Z3100 u128 128),(R (R (R Z7829 u64 64) u110 110) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4498,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z5423,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2623,(R Z6944 u80 80),Z2623,Z2623⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4938 u15 15) u26 26) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4080 u15 15) u103 103),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),(R Z5056 u15 15),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨(R u121 Z2939 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z545,(R (R Z4280 u26 26) u90 90),Z545,Z545⟩,⟨Z1485,(R (R Z5328 u26 26) u90 90),Z1485,Z1485⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z756 u80 80),(R Z4548 u103 103),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨Z2667,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2667,Z2667⟩,Z3473⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3803,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R Z4961 u15 15),Z1088,Z1088⟩,⟨Z2030,Z6158,Z2030,Z2030⟩,⟨(R u53 Z2818 53),(R Z7461 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4122 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R (R (R Z5086 u26 26) u86 86) u90 90),Z1349,Z1349⟩,⟨Z2235,Z6474,Z2235,Z2235⟩,⟨Z2999,(R (R Z7726 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4309 u26 26) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R (R Z5361 u26 26) u90 90),Z1564,Z1564⟩,⟨Z2443,(R Z6782 u80 80),Z2443,Z2443⟩,Z3257⟩,⟨⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1817 u103 103),(R Z5730 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2699,Z7087,Z2699,Z2699⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5000 u15 15),Z1146,Z1146⟩,⟨(R Z2079 u103 103),(R (R Z6231 u64 64) u128 128),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R Z2883 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4180 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1388,(R (R (R Z5197 u26 26) u90 90) u103 103),Z1388,Z1388⟩,⟨(R u112 Z2273 112),Z6534,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3037 121),(R (R (R Z7793 u64 64) u110 110) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4376,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1593,(R (R Z5403 u26 26) u90 90),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3341⟩,⟨⟨Z950,Z4692,Z950,Z950⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2723 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z964,Z4714,Z964,Z964⟩,⟨(R u68 Z1864 68),Z5865,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),(R Z7196 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3875,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1155,(R (R Z5008 u15 15) u103 103),Z1155,Z1155⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6277 u110 110),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2898,(R (R Z7551 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4190 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5207 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6562,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3050,(R (R Z7802 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨Z641,Z4392,Z641,Z641⟩,⟨Z1598,(R (R Z5408 u26 26) u90 90),Z1598,Z1598⟩,⟨Z2581,Z6895,Z2581,Z2581⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4922 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1939,Z6010,Z1939,Z1939⟩,⟨(R u117 Z2750 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z225,Z3962,Z225,Z225⟩,⟨Z1178,(R Z5044 u15 15),Z1178,Z1178⟩,⟨(R (R u106 Z2183 106) u110 110),Z6362,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z7617 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z525,Z4248,Z525,Z525⟩,⟨(R Z1444 u90 90),Z5302,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2318,Z6646,Z2318,Z2318⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7841 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z745,(R Z4518 u103 103),Z745,Z745⟩,⟨(R u65 Z1698 65),Z5473,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6980,Z2645,Z2645⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3775,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4946 u15 15) u26 26) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u110 110),Z6082,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2782 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4092 u15 15),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u57 Z1248 57),(R Z5072 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨(R u121 Z2944 121),(R Z7682 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4296 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,(R (R Z5335 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2413,(R Z6716 u80 80),Z2413,Z2413⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4592,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1771,Z5694,Z1771,Z1771⟩,⟨Z2679,Z7046,Z2679,Z2679⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1094,(R (R Z4968 u15 15) u103 103),Z1094,Z1094⟩,⟨(R Z2052 u48 48),Z6182,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2833 117),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4128 u26 26) u86 86) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1370,(R Z5136 u86 86),Z1370,Z1370⟩,⟨Z2240,(R (R Z6491 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3010 57),(R (R Z7747 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z619,Z4324,Z619,Z619⟩,⟨(R u96 Z1581 96),(R (R (R Z5370 u26 26) u90 90) u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6809,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3263⟩,⟨⟨(R Z914 u90 90),Z4646,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),(R Z5749 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R (R Z7117 u64 64) u128 128),Z2707,Z2707⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z4728,Z969,Z969⟩,⟨(R u117 Z1903 117),Z5954,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3879,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R Z5021 u15 15),Z1160,Z1160⟩,⟨(R u121 Z2121 121),(R Z6310 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2907 u128 128),Z7567,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4210 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1415 u26 26) u32 32),Z5220,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u106 Z2284 106),Z6574,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3074 u64 64),Z7810,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4416,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1634 96),(R (R Z5412 u26 26) u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2602,Z6910,Z2602,Z2602⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z4929 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R u53 Z2754 53),(R (R Z7291 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4058 u15 15) u26 26) u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R Z5048 u15 15),Z1182,Z1182⟩,⟨(R (R u106 Z2187 106) u110 110),Z6382,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2932 121),(R (R Z7632 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z532,(R (R Z4258 u26 26) u90 90),Z532,Z532⟩,⟨Z1469,(R (R Z5313 u26 26) u90 90),Z1469,Z1469⟩,⟨Z2336,Z6654,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7848 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z749,(R Z4530 u103 103),Z749,Z749⟩,⟨(R Z1734 u42 42),Z5494,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,(R (R Z7000 u64 64) u128 128),Z2659,Z2659⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4950 u15 15) u26 26) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1984,(R (R Z6100 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2805 u86 86),(R (R (R Z7433 u64 64) u80 80) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z334,(R Z4112 u15 15),Z334,Z334⟩,⟨(R u121 Z1279 121),(R (R (R (R Z5077 u26 26) u86 86) u90 90) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R (R Z6446 u64 64) u128 128),Z2225,Z2225⟩,⟨(R u57 Z2948 57),(R (R Z7687 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4302 u26 26) u90 90),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,(R (R Z5339 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u112 Z2430 112),(R Z6733 u80 80),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3211⟩,⟨⟨(R u1 Z819 1),Z4610,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1789,(R Z5719 u103 103),Z1789,Z1789⟩,⟨Z2690,(R Z7071 u80 80),Z2690,Z2690⟩,Z3503⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z4976 u15 15),Z1129,Z1129⟩,⟨(R u112 Z2067 112),Z6206,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2845 117),(R (R (R (R Z7485 u64 64) u80 80) u110 110) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4148 u86 86) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,(R Z5164 u86 86),Z1377,Z1377⟩,⟨(R (R Z2264 u42 42) u48 48),Z6508,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3014 57),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4340,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1585 96),(R (R Z5387 u26 26) u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2507,(R (R Z6838 u64 64) u128 128),Z2507,Z2507⟩,Z3323⟩,⟨⟨Z922,Z4678,Z922,Z922⟩,⟨(R u4 Z1836 4),Z5795,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,Z7139,Z2714,Z2714⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R (R Z4909 u15 15) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z5974,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2741 117),Z7227,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,(R Z5027 u15 15),Z1165,Z1165⟩,⟨(R u121 Z2128 121),(R Z6342 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z7586,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4222,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5260 u103 103),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2297,(R (R Z6598 u64 64) u128 128),Z2297,Z2297⟩,⟨Z3094,Z7821,Z3094,Z3094⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4482,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z5416 u26 26) u90 90),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2610,(R Z6934 u80 80),Z2610,Z2610⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4935 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨(R u53 Z2758 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,(R Z4068 u15 15),Z281,Z281⟩,⟨(R Z1208 u32 32),(R Z5053 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,(R (R Z6399 u64 64) u128 128),Z2193,Z2193⟩,⟨(R u121 Z2936 121),(R (R Z7651 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z541,(R (R (R Z4270 u26 26) u90 90) u103 103),Z541,Z541⟩,⟨Z1473,(R (R Z5324 u26 26) u90 90),Z1473,Z1473⟩,⟨(R Z2346 u110 110),Z6682,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3177⟩,⟨⟨(R Z753 u80 80),(R Z4540 u103 103),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1744,(R Z5534 u103 103),Z1744,Z1744⟩,⟨Z2663,(R (R Z7021 u64 64) u128 128),Z2663,Z2663⟩,Z3470⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1081,(R (R Z4955 u15 15) u103 103),Z1081,Z1081⟩,⟨Z1998,Z6126,Z1998,Z1998⟩,⟨(R u53 Z2809 53),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4118 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1343,(R (R (R Z5083 u26 26) u86 86) u90 90),Z1343,Z1343⟩,⟨Z2232,Z6466,Z2232,Z2232⟩,⟨(R u121 Z2977 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4306 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1536 78),(R (R Z5358 u26 26) u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2437 112),(R (R Z6763 u64 64) u128 128),(R u112 Z2437 112),(R u112 Z2437 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z849 65),Z4619,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u103 103),(R Z5724 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2696,(R Z7080 u80 80),Z2696,Z2696⟩,Z3536⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3858,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R Z4997 u15 15),Z1135,Z1135⟩,⟨Z2072,Z6224,Z2072,Z2072⟩,⟨(R Z2880 u64 64),(R (R Z7500 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4170 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5192 u86 86),Z1384,Z1384⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6526,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3028 121),(R (R Z7781 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4360,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u96 Z1589 96),(R (R Z5394 u26 26) u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6861,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3333⟩,⟨⟨Z941,Z4686,Z941,Z941⟩,⟨(R u68 Z1851 68),Z5827,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,Z7152,Z2718,Z2718⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R (R Z4916 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,Z5990,Z1929,Z1929⟩,⟨(R u117 Z2745 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3898 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,(R Z5034 u15 15),Z1174,Z1174⟩,⟨(R u106 Z2176 106),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2920 57),Z7597,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4236,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1429,(R Z5267 u103 103),Z1429,Z1429⟩,⟨Z2304,(R (R Z6626 u64 64) u128 128),Z2304,Z2304⟩,⟨(R Z3101 u128 128),(R (R Z7831 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z4502,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨Z2634,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2634,Z2634⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3743,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4940 u15 15) u26 26) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1969,Z6062,Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4085 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1226 96),(R (R (R Z5057 u26 26) u86 86) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,Z6410,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7671,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,(R (R Z4282 u26 26) u90 90),Z546,Z546⟩,⟨Z1487,(R (R (R Z5329 u26 26) u90 90) u103 103),Z1487,Z1487⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R Z6705 u64 64) u128 128),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4550 u103 103),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1755 106),Z5573,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,(R (R Z7035 u64 64) u128 128),Z2668,Z2668⟩,Z3475⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1089,(R Z4962 u15 15),Z1089,Z1089⟩,⟨Z2031,Z6162,Z2031,Z2031⟩,⟨(R u53 Z2819 53),(R Z7462 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4124 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1358,(R (R (R Z5087 u26 26) u86 86) u90 90),Z1358,Z1358⟩,⟨Z2236,Z6484,Z2236,Z2236⟩,⟨(R u57 Z3000 57),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4310 u26 26) u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R (R Z5362 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2446,(R Z6787 u80 80),Z2446,Z2446⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z888 u26 26),Z4634,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,(R Z5731 u103 103),Z1818,Z1818⟩,⟨Z2700,Z7093,Z2700,Z2700⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3866,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1148,(R Z5001 u15 15),Z1148,Z1148⟩,⟨Z2083,(R (R Z6232 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2891,(R (R Z7521 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5200 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u112 Z2274 112),Z6542,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3038 121),(R (R Z7795 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z637,(R Z4378 u103 103),Z637,Z637⟩,⟨Z1594,(R (R Z5404 u26 26) u90 90),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3351⟩,⟨⟨Z952,Z4700,Z952,Z952⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z7171 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27828 ok27828)
