import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s32864 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 936839987327189018) (lf 90117)) (node (lf 88858040197222780681601030) (lf 125353252028516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55530505183301) (lf 125352379449398) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1646745) (lf 3375457) (lf 8191246169420499304480) (lf 1646745)) (node (lf 97318390243469) (lf 15033171996) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 14362001492) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787))) (node (node (lf 10134659219) (lf 1089564) (lf 990899682509619256) (lf 10134659219)) (node (lf 31339638464533) (lf 6862999539014284247086) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544182333624451366932) (lf 9298194966416557129828) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980549861) (lf 7969786150348663422988) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537050976269) (lf 442373) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 112162266251316) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766861) (lf 1022431474555158548) (lf 139103053766861) (lf 139103053766861)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3162431) (lf 972881979022753818) (lf 1335431)) (node (lf 3288670245) (lf 1144052852743716988) (lf 3288670245) (lf 3288670245)) (node (lf 12027736542807803314182) (lf 12482936890) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273252903) (lf 846773493613166640) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3359083) (lf 6936804524210208047140) (lf 80999653353768227677749252)) (node (lf 26941189316623) (lf 8264925065921484406828) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 17046683732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1044959922616074328) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 94566926155820) (lf 8191327249606954909756) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8264979110216524578862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 127558583541864) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 6124985643284297842702) (lf 16577781975) (lf 16577781975))) (node (node (lf 999903581619536014) (lf 12482723847) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 16980091061) (lf 123157382692916) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1022435872735952918) (lf 1843423) (lf 1843423)) (node (lf 3326223) (lf 8560136008302017871892) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1613957) (lf 3342663) (lf 7305658338692754096160) (lf 1613957)) (node (lf 8560118009301034123428) (lf 1035926877187244060) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 9371954898024021098554) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022425979412856888) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11745239183) (lf 3473785) (lf 7010609516003201613862) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 837764094328520748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 1035945570093285462) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974899) (lf 7231790286609372577804) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 981880385338818606) (lf 999920077514719312) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 119858445107246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1022435872064864268) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 990900779202691086) (lf 2072701) (lf 2072701))) (node (node (lf 2617548835) (lf 1106004) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 102260219002934) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 15235514394) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178785) (lf 6125039690877872898070) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335897) (lf 3408215) (lf 8560118000500578123808) (lf 335897)) (node (lf 1417261) (lf 125351037141020) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1144026463994544204) (lf 6107537483) (lf 6107537483)) (node (lf 892971) (lf 124809335242812) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 3539327) (lf 7674692308155511570480) (lf 5436219409)) (node (lf 797232803100295312) (lf 8486484153190006341676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 14630715482) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 6789122472035066576908) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 12080021511) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 9372080992216517935150) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008925627905540248) (lf 1022435872199081998) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 6493974571253223391252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 1026940570868416602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1548449) (lf 138546787287094) (lf 1548449) (lf 1548449)) (node (lf 15101304993) (lf 1022435873407041568) (lf 15101304993) (lf 15101304993)) (node (lf 3522861) (lf 8560136009401529499670) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 120958090608666) (lf 155655)) (node (lf 127005338443943) (lf 15436144742) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 1144040757645852726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 1022413883576811558) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1006739467) (lf 3375461) (lf 8191291205416773091360) (lf 1006739467)) (node (lf 130303739076749) (lf 125352379449372) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 119854821228628) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 1044959921408114758) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 8053293063) (lf 990910677626060856) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 98967723868206) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1144039658134372452) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7231952416195958210572) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966595735) (lf 8926462006) (lf 14966595735) (lf 14966595735)) (node (lf 68723570810925) (lf 12080283700) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 1044959918052671508) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 6936804515414115024916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597579) (lf 3547567) (lf 120960775290906) (lf 1597579)) (node (lf 7046832169) (lf 1035922479140667420) (lf 7046832169) (lf 7046832169)) (node (lf 14430036163) (lf 8265105217603160948794) (lf 14430036163) (lf 14430036163)) (node (lf 131407277777095) (lf 1022421580829409328) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835723) (lf 3482023) (lf 8560118002699601379364) (lf 112711552835723)) (node (lf 25841409253391) (lf 6862999537914772619308) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966988999) (lf 119861129461846) (lf 14966988999) (lf 14966988999)) (node (lf 8523735087) (lf 6051171644292049518604) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238889312262) (lf 11543830572) (lf 990910678028714046) (lf 10256777044238889312262)) (node (lf 9002857885867424645268) (lf 9297996778346138517550) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 124803965206540) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 747675606019424270) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 53328528777233) (lf 1144016568860000314) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 125356405981236) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 124805307432986) (lf 14967070935) (lf 14967070935)) (node (lf 3277077) (lf 8191210134026410508308) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3490125) (lf 7231916398394055458848) (lf 581639)) (node (lf 3959808043) (lf 1144013269854748700) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 9371972912422530613306) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 124809335210040) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745222795) (lf 3391869) (lf 7969849215037097885734) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 9297996777246626889772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 139652339056726) (lf 53331750395921) (lf 53331750395921)) (node (lf 111830139851395718072385586) (lf 7010438364923710062604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972959257) (lf 11678048302) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136309) (lf 9371954891426951331886) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 1022398488803180558) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711436586065690684) (lf 7674521155976508391444) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013838499) (lf 138547391594580) (lf 12013838499) (lf 12013838499)) (node (lf 12819341473) (lf 12482723894) (lf 12819341473) (lf 12819341473)) (node (lf 15101321437) (lf 1022408385615937568) (lf 15101321437) (lf 15101321437)) (node (lf 3326241) (lf 6936723451720333836310) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3211609) (lf 7969840204539308245024) (lf 1187975)) (node (lf 33538124849165) (lf 981902372551442460) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 9371909871923351961676) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 1022431477373730878) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 9060139036) (lf 8560136023695180660784) (lf 14026940559)) (node (lf 3959873587) (lf 9298167914032467279916) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1144034160576233562) (lf 5704933395) (lf 5704933395)) (node (lf 9224480056518695862450) (lf 7969714092754625363980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368996933625331722) (lf 1144013269854748677) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 94905178124558541550600218) (lf 1035926877187260468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 1022399588717477908) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089213) (lf 7231844334202947633172) (lf 2089213) (lf 2089213))) (node (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (node (lf 1450145) (lf 14362001462) (lf 1450145) (lf 1450145)) (node (lf 15101206689) (lf 1022439171941974048) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 828750296124751898) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3440955) (lf 120958627545114) (lf 548875)) (node (lf 1035920284480454790) (lf 16912449541) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840311491) (lf 138546787582006) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 1022424878693253158) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5033385995) (lf 3506533) (lf 8560262115688654241824) (lf 5033385995)) (node (lf 8707655931444491223180) (lf 1144040757645852700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 1144037459110920276) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 124809335406672) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801187861) (lf 139646903238684) (lf 990896384243122236) (lf 46732801187861)) (node (lf 103916265447573) (lf 981880382318624814) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1135033558257041510) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 7969840193544191967244) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819030159) (lf 102263507550266) (lf 12819030159) (lf 12819030159)) (node (lf 11658900734476825231388) (lf 8265105214304626065460) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 53332690034775) (lf 1022413882503069718) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 990893083023835156) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 6789140497428692369440) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 11677319196) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 1022435874480783408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 8191327236412815376420) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 8264952087519248678956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966988943) (lf 8486511197877514797142) (lf 14966988943) (lf 14966988943)) (node (lf 2089199) (lf 666609712409772044) (lf 2089199) (lf 2089199))) (node (node (lf 14429659287) (lf 95666437537838) (lf 8191291225207982391364) (lf 14429659287)) (node (lf 34638441930791) (lf 963865983540953134) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1022413881831981068) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 7674566188674247294990) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455658000) (lf 13691297868) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 69823216672815) (lf 1035926878395613236) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 124806918242330) (lf 17114587351) (lf 17114587351)) (node (lf 3211543) (lf 8191291198819703324692) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3260753) (lf 8191147090228696973344) (lf 1630343)) (node (lf 12550774955) (lf 139646432886812) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 139650460008506) (lf 14027399365) (lf 14027399365)) (node (lf 128108541542568) (lf 1022421581634715708) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2214731791) (lf 3506557) (lf 8191327237512327004198) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 11543412780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513262256791060496) (lf 9298167939321234718810) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2007251) (lf 792710503452590092) (lf 2007251) (lf 2007251))) (node (node (lf 12416393367) (lf 1144009971319816199) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 126455514972206) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 1022407284896333838) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980353213) (lf 828743699054936084) (lf 16980353213) (lf 16980353213))) (node (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564857) (lf 13690830902) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 1130504672277626912) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260709) (lf 7674674279463350894614) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3342681) (lf 990896382364074016) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 14362001436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1026932873280389196) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 999903577525436478) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 8926167068) (lf 8560226095687728234544) (lf 14027071633)) (node (lf 12550824099) (lf 126455380754476) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 126458870415456) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 6936714439023520940044) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 102263641554998) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261234) (lf 1144013269854765108) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610379350227) (lf 1022408384810631188) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162371) (lf 8191075026037589147668) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5570650179) (lf 1135026961187029046) (lf 5570650179) (lf 5570650179)) (node (lf 843875) (lf 1022413883442593828) (lf 843875) (lf 843875)) (node (lf 3375413) (lf 972865486348091418) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 120958896013338) (lf 1204357)) (node (lf 2751782949) (lf 17046757502) (lf 2751782949) (lf 2751782949)) (node (lf 1026932878448541828) (lf 9298077849736501100602) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8707908163813707907236) (lf 124809335062566) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 909820592747806859) (lf 3457383) (lf 7674638258362913259556) (lf 909820592747806859)) (node (lf 1433647) (lf 139646433427484) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 15435874388) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 124809335472216) (lf 15906676941) (lf 15906676941))) (node (node (lf 83572884127876) (lf 810742499852582956) (lf 990906279847919676) (lf 83572884127876)) (node (lf 134702591025301) (lf 95665565122606) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 17046683768) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 990896381021896716) (lf 7986798647) (lf 7986798647))) (node (node (lf 104464343285902) (lf 981886982408585274) (lf 104464343285902) (lf 104464343285902)) (node (lf 103916399665325) (lf 8265123228703135580212) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025195735) (lf 1022421579084578838) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162383) (lf 7674692292762348781588) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3211591) (lf 7674584212968361459744) (lf 565253)) (node (lf 15637749925) (lf 837768490630152220) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 9298140900131284402234) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1022420481854636088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1215980696489771014) (lf 3375481) (lf 6936804525309719674918) (lf 1215980696489771014)) (node (lf 96218744414351) (lf 9371756731943835041836) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 8486529212276024311894) (lf 16040648847) (lf 16040648847)) (node (lf 958547) (lf 6493920523659648335884) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 837765192095219719) (lf 8560289157077627813956) (lf 1677910037)) (node (lf 34638307680295) (lf 963865985822670894) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 1022421578413490188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 7305658328797149446158) (lf 2072827) (lf 2072827))) (node (node (lf 1319057) (lf 119855693643860) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 138550545711156) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 124807857881114) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 8560289130689348747284) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335877) (lf 3424597) (lf 7674674284960909033504) (lf 335877)) (node (lf 11745452171) (lf 1035940071326973980) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 1026932871938080844) (lf 15638077641) (lf 15638077641)) (node (lf 128108407095464) (lf 972880880249536572) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3288473613) (lf 3408255) (lf 8560118009296671146032) (lf 3288473613)) (node (lf 11879702697) (lf 117659287601196) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 1026940569861783642) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 936825693675929612) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 98964972666932) (lf 14563877013) (lf 14563877013)) (node (lf 12416622761) (lf 138550143057966) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687688) (lf 1022420479036063758) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826438225983) (lf 120956211380244) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 55528894308389) (lf 14362386518) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685090977) (lf 123151745450038) (lf 12685090977) (lf 12685090977)) (node (lf 15101305049) (lf 1022424878290599968) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 7674692293861860409366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253521) (lf 3473755) (lf 8191237162221244547104) (lf 1253521)) (node (lf 103915460059301) (lf 1008926169741606940) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 139651667968076) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 1022435875822960708) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 125353386082332) (lf 8191201146618365050936) (lf 1543675923)) (node (lf 33538930286643) (lf 139649520484396) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369429) (lf 139653010145376) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566517) (lf 7010510422517748121612) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 117656670355510) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 837768494790950964) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 1022420479438716948) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326211) (lf 7969732111551181389844) (lf 3326211) (lf 3326211))) (node (node (lf 30239724216359) (lf 15033491552) (lf 30239724216359) (lf 30239724216359)) (node (lf 8338874188302428700867) (lf 1135030259721961526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1022424878559035428) (lf 1892579) (lf 1892579)) (node (lf 3506485) (lf 846766893925957658) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 846773490995822618) (lf 286725)) (node (lf 88859811084653856798556166) (lf 125352379449351) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 1144039658134208566) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 124809335046180) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1646761) (lf 3408225) (lf 8560181050895361425440) (lf 1646761)) (node (lf 103915728511117) (lf 1135030259721961500) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 117655797940308) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859755) (lf 1022435875957178438) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 229383) (lf 8191237175415384080440) (lf 12013707411)) (node (lf 33538661720085) (lf 7896017207143898185774) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623764) (lf 9371981942711529554020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549813) (lf 8191147079233580695564) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478020867438799962124) (lf 1089590) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860077) (lf 918833288083767348) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218701) (lf 1130517865612050452) (lf 139103322218701) (lf 139103322218701)) (node (lf 3383707) (lf 6936768486617095995412) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 3244351) (lf 999903577189629978) (lf 1597575)) (node (lf 3825541157) (lf 810742494416699420) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 102262635135034) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 1022420481317765168) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 7231952429390097743908) (lf 81000833945388945089052676)) (node (lf 61026184060967) (lf 95669054717996) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 138546787582036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 124809469722718) (lf 1957999) (lf 1957999))) (node (node (lf 10256632912558071889926) (lf 981879285692973100) (lf 8560262131081817030716) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 8412553062806469427246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 1022395190134030348) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440164409) (lf 6936642382528994508814) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 122058542596238) (lf 12483354682) (lf 122058542596238) (lf 122058542596238)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 124809334931478) (lf 17114603743) (lf 17114603743)) (node (lf 3178773) (lf 7674701299961603538964) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3375437) (lf 8560036935707285307424) (lf 122887)) (node (lf 1400875) (lf 12080021532) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8486529196882861523002) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 1022431476971077688) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187983) (lf 3187075) (lf 7674692302657953431590) (lf 1187983)) (node (lf 8781442908838841073806) (lf 8043618180232095678508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 9298194958719975735382) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 811091) (lf 7674512144379207122956) (lf 811091) (lf 811091))) (node (node (lf 3825410069) (lf 1026916381478387758) (lf 1044956073788506192) (lf 3825410069)) (node (lf 1515577) (lf 9298140893534214635566) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 124809334849548) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436586065756268) (lf 990906276760911886) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2885984291) (lf 8926462036) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 981886979388424246) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315920) (lf 124809468690458) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211553) (lf 6789122477532624715798) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598041) (lf 3424599) (lf 7231970441589584003104) (lf 598041)) (node (lf 33538393350181) (lf 126450682986524) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996939) (lf 8486466156383682871372) (lf 5167996939) (lf 5167996939)) (node (lf 909411) (lf 1022439173821022268) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 94566925828124) (lf 7969840213335401267248) (lf 9731956877)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 138553095848026) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 6936696424625011425292) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 12080701492) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115739) (lf 837768490630168628) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159866572952) (lf 124809334865934) (lf 123159866572952) (lf 123159866572952)) (node (lf 115457101795695841518534718) (lf 6789122476433113088020) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044227608580) (lf 1035947767908483079) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12416589985) (lf 139646433132598) (lf 12416589985) (lf 12416589985)) (node (lf 15101272273) (lf 1130522264463933472) (lf 15101272273) (lf 15101272273)) (node (lf 3457327) (lf 7674701301061115166742) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548871) (lf 3309881) (lf 846777889042399258) (lf 548871)) (node (lf 127005338427555) (lf 1144040758250029158) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926681115943860034904068) (lf 983094) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076771388835266596) (lf 1022418281623388198) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812045835) (lf 3391845) (lf 8560226086891635212320) (lf 1812045835)) (node (lf 130304812884109) (lf 1144039658134208540) (lf 130304812884109) (lf 130304812884109)) (node (lf 121509793849485) (lf 1144034160575987796) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 972891875365814352) (lf 8389501029) (lf 8389501029))) (node (node (lf 945853788350218387) (lf 9060679708) (lf 7231979464182001549372) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 9371756733043346669614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721043) (lf 15436021862) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147495) (lf 7010609501709550452748) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819112079) (lf 138547391594550) (lf 12819112079) (lf 12819112079)) (node (lf 68723570810909) (lf 98964100251700) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553297944780) (lf 124804636295190) (lf 138553297944780) (lf 138553297944780)) (node (lf 3260681) (lf 7231952420594004721684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335443) (lf 3178821) (lf 999917870841004058) (lf 1335443)) (node (lf 7046897705) (lf 11543085084) (lf 7046897705) (lf 7046897705)) (node (lf 15503777987) (lf 117660227125306) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 1022424879364341808) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552868493) (lf 3359091) (lf 7231970443788607258660) (lf 112711552868493)) (node (lf 34637770711055) (lf 810742496564248620) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730823) (lf 981902374564741206) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 6124958620587021942796) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238822162438) (lf 94566926450732) (lf 999920076306759742) (lf 10256777044238822162438)) (node (lf 34638441930803) (lf 9371783754641110941742) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804250415255) (lf 1022405085738827788) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466033208) (lf 855761998686928910) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297054836503805968) (lf 1144016568994218042) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 34638576148527) (lf 1026919679140855860) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 124805575901210) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 990900779605344276) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3178833) (lf 7674638256163890004000) (lf 1171591)) (node (lf 3959775243) (lf 102258474139676) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 126456320278586) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757233557544) (lf 1022439173552586808) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1433743) (lf 3416479) (lf 8560145025396877279270) (lf 1433743)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060552) (lf 1144031961552978006) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669))) (node (node (lf 5973155865) (lf 95666438078510) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136297) (lf 8486529190285791756334) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 1022399588314824718) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020088513050675347516) (lf 720657306387431444) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 139646903238740) (lf 11476983971) (lf 11476983971)) (node (lf 1564861) (lf 102262634922038) (lf 1564861) (lf 1564861)) (node (lf 123710025212065) (lf 1022413883174158368) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3227993) (lf 990895282852429856) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1008923970718318620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 119860458373196) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 972881979761164350) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 102263507337244) (lf 7674701315354766327856) (lf 10805715085)) (node (lf 12550840499) (lf 9371954890327439704108) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9372081016405773746266) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 990879888347234316) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930962) (lf 1144013270325116980) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 94905178115550791936065562) (lf 12080037940) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002650) (lf 124804502077460) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2089185) (lf 7674566191972782178324) (lf 2089185) (lf 2089185))) (node (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295642878112) (lf 117655797940278) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8302034753247350751392) (lf 1044959918857977888) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244337) (lf 846764694902669338) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3473723) (lf 855787287454646298) (lf 286739)) (node (lf 1035923583082487942) (lf 16912523388) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 918844288368394372) (lf 139646433427510) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 1022425978204897318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3359079) (lf 999920074293493792) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 983068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 15301640276) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 1022439175163199568) (lf 8389500973) (lf 8389500973))) (node (node (lf 83417800140907063963435012) (lf 139646432673799) (lf 8191210156016643063868) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 1008901980485500974) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 1144040757646000230) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 990895281510252556) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966513807) (lf 102263641767994) (lf 14966513807) (lf 14966513807)) (node (lf 12685107381) (lf 117659824472116) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 1022418280549646358) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 8191183112428646236180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3293509) (lf 6936714450018637217824) (lf 106501)) (node (lf 15637749927) (lf 1135002771930857500) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 124809335144496) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891447050372) (lf 3506547) (lf 6789194543922755797030) (lf 918828891447050372)) (node (lf 105015240155303) (lf 98967589650476) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 123159664394326) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 5903624713299868942348) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429642899) (lf 95661135872007) (lf 8560226106682844512324) (lf 14429642899)) (node (lf 34638441930775) (lf 11677630510) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 828739303894351884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 990879888481452046) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 13690830855) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432179320012849198) (lf 9298194940028278063156) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1827031) (lf 124807186710554) (lf 1827031) (lf 1827031)) (node (lf 3227927) (lf 990910675210141716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3342673) (lf 8560081971703559094304) (lf 139271)) (node (lf 11611234443) (lf 12482723868) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1135009369001230394) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1022424880169648188) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3288473615) (lf 3539325) (lf 6936804530807277813808) (lf 3288473615)) (node (lf 1369121227842846736) (lf 94566053740588) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1513262256791027728) (lf 9371954915616207143002) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2007219) (lf 828739301008424972) (lf 2007219) (lf 2007219))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 9298194936729743179822) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297449857048) (lf 1022408384407977998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9335178535360133824700) (lf 846758097832853524) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 1144026463994478646) (lf 1564849) (lf 1564849)) (node (lf 15101321425) (lf 1022420480244023328) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 7010609507207108591638) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3359067) (lf 7305793446681575456800) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 117655797940252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 1044959920871243838) (lf 1941731) (lf 1941731))) (node (node (lf 14027202705) (lf 117656804573212) (lf 7010609525898806263864) (lf 14027202705)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 9298194964217533874272) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 7969732107153134878732) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 112159112134710) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126004373065261226) (lf 7896044232040197341236) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9224371956933029675210) (lf 1022413882368851988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 8560009907512451268628) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 15033171973) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 1144034160575987766) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 1022418281489170468) (lf 811075) (lf 811075)) (node (lf 3391797) (lf 120957016735770) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3244349) (lf 999902477677985818) (lf 1335429)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 1026932878649892996) (lf 9371864826031473524794) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 1022439172344627238) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3539303) (lf 7969786163542802956324) (lf 1155085)) (node (lf 26941189349415) (lf 1144052852273938460) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 126451891093588) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 999917871176597592) (lf 15906676909) (lf 15906676909))) (node (node (lf 810731505810817156) (lf 94566925910060) (lf 8191291220809935880252) (lf 810731505810817156)) (node (lf 103915996881045) (lf 1135002771930923054) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 139654889193596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 8191210129628363997196) (lf 7986667575) (lf 7986667575))) (node (node (lf 122056529330318) (lf 1026922978548154426) (lf 122056529330318) (lf 122056529330318)) (node (lf 139100906021045) (lf 119858847760436) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321435) (lf 1022424877619511318) (lf 15101321435) (lf 15101321435)) (node (lf 3211535) (lf 7969840197942238478356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155205) (lf 3227975) (lf 7969732118148251156512) (lf 1155205)) (node (lf 12416589993) (lf 98961684070428) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 9371927876426256826426) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1022421581366280248) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3408249) (lf 7674674288259443916838) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 837764092583657516) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159878) (lf 125358687682646) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958515) (lf 6789068428839538032652) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 837765197262700590) (lf 990910679236673616) (lf 2214797335)) (node (lf 34638307680279) (lf 9298122879135705120814) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076798002144061472918) (lf 1022424876948422668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 6936768483318561112078) (lf 2089211) (lf 2089211))) (node (node (lf 1843361) (lf 123154228576340) (lf 1843361) (lf 1843361)) (node (lf 1564847) (lf 139650057355316) (lf 1564847) (lf 1564847)) (node (lf 53332690018385) (lf 124808529051674) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162395) (lf 846759197344481302) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3490133) (lf 7969822190140798730272) (lf 204817)) (node (lf 12550758563) (lf 13690830876) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1035940071327039564) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1022435875286089788) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 3441023) (lf 7010609521500759752752) (lf 5435957261)) (node (lf 11879702673) (lf 9298122878036193493036) (lf 11879702673) (lf 11879702673)) (node (lf 15101206729) (lf 9298185953719744233562) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 120955674509324) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 1026919680013271092) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 139649654702126) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1022424877082640398) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 1044916484389945364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894341157) (lf 117655797940229) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548473) (lf 126450682986550) (lf 1548473) (lf 1548473)) (node (lf 123709890961569) (lf 1022425977802244128) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 7969840199041750106134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384593) (lf 3490139) (lf 7674737335355692335136) (lf 1384593)) (node (lf 95119232770189) (lf 14630469660) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1144026463994839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 124809335308356) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 126450682527751) (lf 8560136028093227171896) (lf 1812111379)) (node (lf 31339638579221) (lf 1144008871808794668) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1144037459111116896) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 6936768482219049484300) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888187405) (lf 119855827861558) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504365) (lf 9297996781644673400884) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331868874) (lf 1022421578950361108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3416479) (lf 990882087907393556) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 123154228772960) (lf 56628540153895) (lf 56628540153895)) (node (lf 1613893) (lf 1144037459110920246) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 936838887815544858) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 548869) (lf 3211577) (lf 855780690384781338) (lf 548869)) (node (lf 88859811120682653817520134) (lf 15435874309) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 15435874358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328208785445) (lf 1022439172210409508) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 7969930276531855818784) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1144031961552699476) (lf 114912724082829) (lf 114912724082829)) (node (lf 1663147) (lf 124809335324742) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 1105948) (lf 990906279579484216) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 138553766936676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443547829) (lf 6936804511016068513804) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805764239) (lf 442375) (lf 10805764239) (lf 10805764239)) (node (lf 68723570860061) (lf 9371864822732938641460) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135155916) (lf 1022435872601735188) (lf 123160135155916) (lf 123160135155916)) (node (lf 3178761) (lf 7674638249566820237332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3277119) (lf 120959567183898) (lf 1204363)) (node (lf 7046766629) (lf 963864884028997660) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858438) (lf 1135009369000935482) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108203214782563847118798886) (lf 846773495223779376) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 7969822192339821985828) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 9371729710346070769708) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027415751) (lf 139646433427540) (lf 14027415751) (lf 14027415751)) (node (lf 8523735143) (lf 127558584336488) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 1026915281966759980) (lf 999920076172542012) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 102266258800686) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1022398488668962828) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 7010429358823966933006) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 102263507845178) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9371954894725486215220) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967070935) (lf 1022439171270885398) (lf 14967070935) (lf 14967070935)) (node (lf 3195157) (lf 7969849205141493235732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3440973) (lf 6789194540624220913696) (lf 188423)) (node (lf 3154485291) (lf 98964099989532) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 125356808634426) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 1022435875017654328) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11745222795) (lf 3219847) (lf 8191201136722760400934) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 102266124582956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 14362280022) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 811059) (lf 990873291277369356) (lf 811059) (lf 811059))) (node (node (lf 5972893717) (lf 1035923580733145134) (lf 999920078051590232) (lf 5972893717)) (node (lf 31339772813353) (lf 9371927869829187059758) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 1022439170599796748) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020088513050675347516) (lf 990910674807488526) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 8053751815) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1008908577555300406) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315872) (lf 127558583386138) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 6936696430122569564182) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598057) (lf 3490135) (lf 7305757417884556427296) (lf 598057)) (node (lf 26941055082509) (lf 688156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 117661435084876) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 1044959920737026108) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 98959536390151) (lf 990895283926171696) (lf 10805715087)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 139652607492186) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 98964972961844) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 963869282075590708) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 1022439170734014478) (lf 52232909840411) (lf 52232909840411)) (node (lf 9408965512754617893054) (lf 6936696429023057936404) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (node (lf 1515697) (lf 981902372551442486) (lf 1515697) (lf 1515697)) (node (lf 123709622460577) (lf 120957017284640) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522863) (lf 747685501624123418) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 855785088431357978) (lf 155659)) (node (lf 783718705347707014) (lf 1089656) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 112713432342723) (lf 16912449590) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132901) (lf 1022420480646676518) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812062219) (lf 3424613) (lf 990910676015448096) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 15435874332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301381) (lf 1026943867054456916) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 1022435876628267088) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 138547391594524) (lf 7674701321951836094524) (lf 1220629)) (node (lf 101716973740197) (lf 837765192095285294) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 138553901154406) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 7231970430594467725324) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966595727) (lf 139646903238710) (lf 14966595727) (lf 14966595727)) (node (lf 68723570745373) (lf 1144013269855010868) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 1022405086409916438) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293449) (lf 7674674278363839266836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3195205) (lf 122060555403290) (lf 1597587)) (node (lf 11342766245) (lf 94566053412892) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 963872582892437562) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 1022425978875985968) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3391859) (lf 7969840206738331500580) (lf 774698310208405636)) (node (lf 61026049777679) (lf 7896017206044386557996) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 9371927891819419615318) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 6936615359831718608908) (lf 1958119) (lf 1958119))) (node (node (lf 10268893331) (lf 1144008872278605868) (lf 8560181070686570725444) (lf 10268893331)) (node (lf 31339772796967) (lf 112161863598126) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643491687329514818043960) (lf 6493974567954688507918) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10625756950164750401552) (lf 1026932874152804428) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 9371972909123995729972) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827035) (lf 124805710135322) (lf 1827035) (lf 1827035)) (node (lf 3326229) (lf 8191246162823429537812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3211601) (lf 7969786161343779700768) (lf 1237127)) (node (lf 11745468587) (lf 123151745204252) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 12483231802) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 1044959920468590648) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 3441021) (lf 8191237165519779430438) (lf 1187857)) (node (lf 26941189365777) (lf 112161729380396) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396644407632368042000) (lf 8412724223781565628506) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056437) (lf 720652908340920332) (lf 2056437) (lf 2056437))) (node (node (lf 10268893333) (lf 1144009971319816197) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136281) (lf 125356003328046) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 124804099424270) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549853) (lf 747678904554307604) (lf 16980549853) (lf 16980549853))) (node (node (lf 12013854883) (lf 139647037456468) (lf 12013854883) (lf 12013854883)) (node (lf 12819308721) (lf 1144016568389681206) (lf 12819308721) (lf 12819308721)) (node (lf 123710025179345) (lf 828750299010629664) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195173) (lf 6936768487716607623190) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3277145) (lf 8191201133424225517600) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1026938369496236060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 123158993305676) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 1022435875420307518) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 102258473926663) (lf 7674737344151785357360) (lf 11879456909)) (node (lf 12148170915) (lf 125355869110316) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 125359358771296) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 8191075021639542636556) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426366930954) (lf 1144013269854748679) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 94905178124557991190806554) (lf 98964100005940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844702937114) (lf 1022405086275698708) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072801) (lf 7969714097152671875092) (lf 2072801) (lf 2072801))) (node (node (lf 125906229502117) (lf 119855693889626) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1008926169741606966) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 1130531060557086752) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 855771894291628058) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548899) (lf 3506491) (lf 936852081955274778) (lf 548899)) (node (lf 1035923583015338118) (lf 16912539772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1144052852273938486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 1022431475763118118) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476770955) (lf 3408231) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 16912449564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 125352379449428) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 1044959922079203408) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980732527781374738436) (lf 139647037456412) (lf 8560145037491505184828) (lf 83418980732527781374738436)) (node (lf 101716973625493) (lf 1035923578652377134) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 9372081023002843512934) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800631) (lf 8191201122429109239820) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966841495) (lf 963872583764852794) (lf 14966841495) (lf 14966841495)) (node (lf 12685107373) (lf 963869284357554228) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 1022420479572934678) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260685) (lf 7010609506107596963860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3342661) (lf 7231862355198526914592) (lf 172037)) (node (lf 11879653541) (lf 1144009971319816220) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1044959919931719728) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828891648401540) (lf 3539315) (lf 6936768496512700645414) (lf 918828891648401540)) (node (lf 97318524477583) (lf 810742498980167724) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 9298167937122211463254) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 6051198665889813790732) (lf 1958063) (lf 1958063))) (node (node (lf 963853893275631750) (lf 95666571755566) (lf 8191327254005001420868) (lf 963853893275631750)) (node (lf 65425170178103) (lf 8043744282121173909550) (lf 65425170178103) (lf 65425170178103)) (node (lf 8191327264458147414166) (lf 1022418279878557708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 6936714440123032567822) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 112159112495180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819325103) (lf 9371981916323250487348) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 124807320944666) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 8191327227616722354196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204807) (lf 3375445) (lf 6936804522011184791584) (lf 204807)) (node (lf 11745452195) (lf 1144016568389681180) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 1144016568390189114) (lf 15638012101) (lf 15638012101)) (node (lf 1049465172316979368) (lf 1022425979681292348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435957263) (lf 3359103) (lf 7231952435987167510576) (lf 5435957263)) (node (lf 1369121227708629008) (lf 8043744281021662281772) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632368042000) (lf 8486529214475047567450) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056439) (lf 846753699786342412) (lf 2056439) (lf 2056439))) (node (node (lf 10805780629) (lf 98964972421172) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 9371981913024715604014) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509769) (lf 1022413881966198798) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 855765297221812244) (lf 2089087) (lf 2089087))) (node (node (lf 55528357404707) (lf 1035945570965700694) (lf 55528357404707) (lf 55528357404707)) (node (lf 1564833) (lf 117653516222518) (lf 1564833) (lf 1564833)) (node (lf 123710025113761) (lf 1022421579755667488) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7231970436092025864214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3391835) (lf 7674728328156437577760) (lf 1384581)) (node (lf 90673421238059478307602444) (lf 1135024762163740700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 13691191372) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 1022425980218163268) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 123151744991239) (lf 7231970454783723536440) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 11543707692) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 15033368672) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 990882087370522636) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944730714125) (lf 8926167094) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126003273486450858) (lf 8043618184630142189620) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1126021967399051474) (lf 1022418280415428628) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3260675) (lf 6936714443421567451156) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 15033475168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 1035951066443415606) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 1022420480512458788) (lf 811043) (lf 811043)) (node (lf 3424565) (lf 999887084514967578) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 1044938474622779418) (lf 1138823)) (node (lf 3825541159) (lf 139646903238776) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 963872580610719802) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1044959919260631078) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740957921293) (lf 3260777) (lf 8191147092427720228900) (lf 24740957921293)) (node (lf 34637904994347) (lf 783720896786710572) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 983124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 1022439175700070488) (lf 16980484301) (lf 16980484301))) (node (node (lf 98966046916740) (lf 837764097616855084) (lf 8560226102284798001212) (lf 98966046916740)) (node (lf 134702322458773) (lf 1144009971319881774) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 124805710831654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 990910674673270796) (lf 17114783975) (lf 17114783975))) (node (node (lf 122058542678166) (lf 12482723845) (lf 122058542678166) (lf 122058542678166)) (node (lf 139100906021037) (lf 981883682867068980) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321431) (lf 1022425977131155478) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 990895282047123476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1220741) (lf 3260743) (lf 8191093047033168429088) (lf 1220741)) (node (lf 15637815465) (lf 963869282075574300) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 123157785346106) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 882806688678707256) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1215997189231337478) (lf 3424633) (lf 8191183122324250886182) (lf 1215997189231337478)) (node (lf 131403384938639) (lf 11543167020) (lf 131403384938639) (lf 131403384938639)) (node (lf 999913480043151502) (lf 1026938370838528086) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974947) (lf 6936642381429482881036) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 918829990421299246) (lf 8191327260602071187536) (lf 3825410071)) (node (lf 34638307581975) (lf 9371909855430677545006) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1022425976460066828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 7674638246268285353998) (lf 2056411) (lf 2056411))) (node (node (lf 15100813457) (lf 125353251864660) (lf 15100813457) (lf 15100813457)) (node (lf 17114325167) (lf 1144013269855305780) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 138002668584986) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 855766396733440022) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335889) (lf 3539285) (lf 990893083829141536) (lf 335889)) (node (lf 12550758539) (lf 112158239719452) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 13690896460) (lf 1663051) (lf 1663051)) (node (lf 893027) (lf 972880881860149308) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 3473791) (lf 7231970450385677025328) (lf 3288604689)) (node (lf 11879686313) (lf 9371909854331165917228) (lf 11879686313) (lf 11879686313)) (node (lf 15101206673) (lf 9371972930014716657754) (lf 15101206673) (lf 15101206673)) (node (lf 2056419) (lf 6125039685380314759180) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 12080021509) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 1135002771931463726) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687640) (lf 1022425976594284558) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 6051252713483388846100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 117656804851798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685025441) (lf 688182) (lf 12685025441) (lf 12685025441)) (node (lf 15101305041) (lf 1022431475360464928) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 990895282181341206) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646737) (lf 3539291) (lf 7969885240535582031904) (lf 1646737)) (node (lf 103915460059277) (lf 1144034160575987740) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 1026938369496236116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 1022439174357893188) (lf 1958091) (lf 1958091))) (node (node (lf 1812127763) (lf 126452897726492) (lf 7674701319752812838968) (lf 1812127763)) (node (lf 33538930286629) (lf 9372080991117006307372) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 9372081019704308629600) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 7010555458514021908492) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 125353251864630) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064504349) (lf 9371783757939645825076) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977997) (lf 1022424877485293588) (lf 123709890977997) (lf 123709890977997)) (node (lf 3449251) (lf 6936723450620822208532) (lf 3449251) (lf 3449251))) (node (node (lf 30239724199971) (lf 1035953267681312868) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530505150531) (lf 1035953265466703926) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 1022431475628900388) (lf 1859747) (lf 1859747)) (node (lf 3408183) (lf 120957285203994) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3227961) (lf 936845484885409818) (lf 90119)) (node (lf 88859811120685952419553286) (lf 15436128358) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 126451891093558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 1044959919126413348) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3514795) (lf 990906277968871456) (lf 1138699)) (node (lf 130304812884133) (lf 15301640220) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849541) (lf 14630469716) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444023323630321834) (lf 1022439174492110918) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 8926461980) (lf 8191291218610912624696) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 8412526041208705155118) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486509076) (lf 139653278580836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 7010591487311040937996) (lf 2023543) (lf 2023543))) (node (node (lf 12819112087) (lf 1105974) (lf 12819112087) (lf 12819112087)) (node (lf 33538661785629) (lf 1026919677798547508) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295962) (lf 124809334915092) (lf 138553499295962) (lf 138553499295962)) (node (lf 3211529) (lf 990888684977258516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3350935) (lf 120960238354458) (lf 1335435)) (node (lf 3825606697) (lf 1008900880973791260) (lf 3825606697) (lf 3825606697)) (node (lf 14430052551) (lf 8043744288718243676218) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563297027211302) (lf 1130506872374657072) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 8191183121224739258404) (lf 81000834017453136398098436)) (node (lf 61027123601455) (lf 810742494550982700) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027415695) (lf 8265123247394833252438) (lf 14027415695) (lf 14027415695)) (node (lf 7449927727) (lf 1044959923018727518) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 11543814188) (lf 990906279982137406) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 837765196256067630) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1022399588180606988) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 6936651389728249266190) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53328528777241) (lf 1135009369605242938) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135011022429913260) (lf 8486529193584326639668) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699612375) (lf 1044959918186889238) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 990896381558767636) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3457357) (lf 6936768493214165762080) (lf 319495)) (node (lf 3959791659) (lf 1135006070465789980) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 1026922977675739194) (lf 7047159881) (lf 7047159881)) (node (lf 13282128667113555558440) (lf 120958627897400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171595) (lf 3375485) (lf 7674701309857208188966) (lf 1171595)) (node (lf 8781505959783715618958) (lf 837764096744439852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 138552827412566) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6936651388628737638412) (lf 679987) (lf 679987))) (node (node (lf 3825475609) (lf 11678031918) (lf 3825475609) (lf 3825475609)) (node (lf 31339772813337) (lf 123156980039726) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769429) (lf 1044959917515800588) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756220) (lf 6936651393026784149524) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476967587) (lf 9060679764) (lf 11476967587) (lf 11476967587)) (node (lf 12819341489) (lf 1026922976333217846) (lf 12819341489) (lf 12819341489)) (node (lf 1585320401457250336) (lf 1022407286104293408) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 7674584207470803320854) (lf 3277089) (lf 3277089)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 7674692299359418548256) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 8053751836) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 9298122895628379537484) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 1022424880303865918) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 8925921308) (lf 8191201142220318539824) (lf 11879456911)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 1135026961187274842) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 7674566187574735667212) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707979) (lf 1135006071070359604) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 1026919677798301748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1044959917650018318) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114833121) (lf 7010483405318030360596) (lf 17114833121) (lf 17114833121))) (node (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (node (lf 1515681) (lf 1035945568885194806) (lf 1515681) (lf 1515681)) (node (lf 15101272225) (lf 124809335013408) (lf 15101272225) (lf 15101272225)) (node (lf 3178801) (lf 792721498568917018) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286731) (lf 3391803) (lf 936849882931986458) (lf 286731)) (node (lf 8486285992611741450374) (lf 1106040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907571876035) (lf 17046683702) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644037) (lf 1022421580158320678) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 2885902347) (lf 3457381) (lf 8191327234213792120864) (lf 2885902347)) (node (lf 8707709976289488486564) (lf 1135033558256893980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 15033172052) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 120960238510160) (lf 7315693613) (lf 7315693613))) (node (node (lf 46731190542357) (lf 138547525812252) (lf 7969849227131725791292) (lf 46731190542357)) (node (lf 103916265447589) (lf 95663149203502) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317923927) (lf 139653412798566) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147447) (lf 7674692288364302270476) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966841505) (lf 139647037456438) (lf 14966841505) (lf 14966841505)) (node (lf 11658900734477227950124) (lf 8043744285419708792884) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1826911) (lf 1022408384944848918) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 7969822183543728963604) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597603) (lf 3227973) (lf 6493992592248802672672) (lf 1597603)) (node (lf 11879653543) (lf 1008901980485435420) (lf 11879653543) (lf 11879653543)) (node (lf 15503909063) (lf 9298122885732774887482) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288167) (lf 1022431476434206768) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3424627) (lf 8191201135623248773156) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 8043591158634331406380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040845521) (lf 8412724221582542372950) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 7010402336126691033100) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 1144008872412823596) (lf 7969930296323065118788) (lf 118207768879251)) (node (lf 31339772796951) (lf 9298077843139431333934) (lf 31339772796951) (lf 31339772796951)) (node (lf 122609976533143) (lf 1022408384273760268) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496542763149099064) (lf 6936696425724523053070) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1297089471455658008) (lf 13690830853) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 69823216705583) (lf 126455917625396) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 124806381305882) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 990906277163565076) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3244369) (lf 990888685782564896) (lf 1368199)) (node (lf 11611234467) (lf 442396) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 138550948364346) (lf 15638012103) (lf 15638012103)) (node (lf 128108541542600) (lf 855787289937690684) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1140973581) (lf 3473789) (lf 990910676418101286) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 9371864818334892130348) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513254010118275088) (lf 123159932829786) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2007267) (lf 747674506507796492) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 1144009971790233646) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119913) (lf 9371972905825460846638) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 1022405085873045518) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980484317) (lf 792714901499101204) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013887651) (lf 1008923970718318597) (lf 12013887651) (lf 12013887651)) (node (lf 12819308705) (lf 963882476215304246) (lf 12819308705) (lf 12819308705)) (node (lf 15101321433) (lf 1022418281220735008) (lf 15101321433) (lf 15101321433)) (node (lf 3227941) (lf 6936804516513626652694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3293529) (lf 8560136014899087638560) (lf 1646727)) (node (lf 90673421184014633310388236) (lf 1035945568885194780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1794251) (lf 125358016593996) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 120959030550590) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 102263641554972) (lf 8191291214212866113584) (lf 14026940557)) (node (lf 12148170899) (lf 9371972904725949218860) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1026943868396666976) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 6789140486433576091660) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236565) (lf 102263507337270) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150620029098) (lf 1135006070465806388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 1022407285298987028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17047716064) (lf 990879888884105236) (lf 17047716064) (lf 17047716064))) (node (node (lf 6641602578041397330052) (lf 119855828107354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033730115) (lf 14630469686) (lf 5033730115) (lf 5033730115)) (node (lf 827491) (lf 1022408385884373028) (lf 827491) (lf 827491)) (node (lf 3309873) (lf 936836688792256538) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 972880879511109658) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 17046741118) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 112162668904506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229092) (lf 1022435873809694758) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624254603) (lf 3424615) (lf 6936768495413189017636) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 17046683676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 1144039658134208596) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 120960775381080) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840614172431630340) (lf 783720902088310828) (lf 7969930291925018607676) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 11677384750) (lf 134702591025317) (lf 134702591025317)) (node (lf 47834326425623) (lf 16912449656) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798679) (lf 7674701295563557027852) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841487) (lf 963872580610506759) (lf 14966841487) (lf 14966841487)) (node (lf 16980091067) (lf 9371909858729212428340) (lf 16980091067) (lf 16980091067)) (node (lf 69825364451415) (lf 1130506870629826582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326221) (lf 7231970434992514236436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3162439) (lf 7305649331493499338784) (lf 303109)) (node (lf 12416524453) (lf 98959670804508) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 981886981401952314) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 846777891659677752) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3252619) (lf 8560081975002093977638) (lf 1171471)) (node (lf 105015240155279) (lf 9297969755648862617644) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966907023) (lf 9371954913417183887446) (lf 14966907023) (lf 14966907023)) (node (lf 974965) (lf 6124985642184786214924) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 837765197128482862) (lf 8560262135479863541828) (lf 1253401)) (node (lf 31339772698647) (lf 117659421818926) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1022420478901846028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 6936723447322287325198) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 117656804573268) (lf 1319065) (lf 1319065)) (node (lf 1564859) (lf 12080578612) (lf 1564859) (lf 1564859)) (node (lf 2089183) (lf 124807723647002) (lf 2089183) (lf 2089183)) (node (lf 3293463) (lf 999920073488187412) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204805) (lf 3391829) (lf 7305739403486046912544) (lf 204805)) (node (lf 12550791339) (lf 1026932871938015260) (lf 12550791339) (lf 12550791339)) (node (lf 14564335817) (lf 9372080998813587701818) (lf 14564335817) (lf 14564335817)) (node (lf 128108541313192) (lf 1022431477239513148) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2214731789) (lf 3383707) (lf 7674674293757002055728) (lf 2214731789)) (node (lf 11879702701) (lf 8265105209906579554348) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 125358956118106) (lf 14027432137) (lf 14027432137)) (node (lf 2023651) (lf 855760899175301132) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 837768495663366196) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 11677925422) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 1022418280012775438) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975096895) (lf 936830091722440724) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 55528357437477) (lf 1035945571099918422) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685090993) (lf 119852807913526) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961617) (lf 1130507970812559392) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227943) (lf 7305757412386998288406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3440987) (lf 7969876233336327274528) (lf 1646725)) (node (lf 97318390292621) (lf 1144031961552699420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 138552156323916) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 1022431477776384068) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 125353251864604) (lf 7674692312553558081592) (lf 1204243)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 138553498501216) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389566549) (lf 8191093036038052151308) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025429) (lf 9060384822) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967399051466) (lf 846758100450377748) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 15033171975) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 15033172022) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 1022421580024102948) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 1044923081459761178) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 936853181466918938) (lf 1204359)) (node (lf 7046766631) (lf 139647037456504) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 1008908577555513402) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 1022418282294476848) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3309929) (lf 8560081973902582349860) (lf 42334217805837)) (node (lf 34637904994343) (lf 6862972516317008347180) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 16912449620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1044953867785887832) (lf 16980484269) (lf 16980484269))) (node (node (lf 98966248267908) (lf 918828890909671468) (lf 990910677894496316) (lf 98966248267908)) (node (lf 6936804533563976614036) (lf 837765193840148526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511405016791359471638) (lf 124807724097604) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 999920072951316492) (lf 17114783959) (lf 17114783959))) (node (node (lf 122058542678158) (lf 12483338298) (lf 122058542678158) (lf 122058542678158)) (node (lf 12685058221) (lf 9371927873127721943092) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1022431474689376278) (lf 15101321431) (lf 15101321431)) (node (lf 3260687) (lf 8191201126827155750932) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1351813) (lf 3293511) (lf 6789149504627947126816) (lf 1351813)) (node (lf 15637881001) (lf 1026919677798285340) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9298167921729048674362) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1022424879901212728) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1215997189164187654) (lf 3449251) (lf 8560118003799113007142) (lf 1215997189164187654)) (node (lf 7010555477762724118670) (lf 1144008871808253996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 126458199326806) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974931) (lf 7010429357724455305228) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 981880382318559239) (lf 8560262142076933308496) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 8486484154289517969454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1022431474018287628) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 7010609502809062080526) (lf 2056379) (lf 2056379))) (node (node (lf 1335331) (lf 1089620) (lf 1335331) (lf 1335331)) (node (lf 2089151) (lf 9372080995515052818484) (lf 2089151) (lf 2089151)) (node (lf 53332689952801) (lf 124809065988122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 936831191234068502) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598033) (lf 3359063) (lf 8191183119025716002848) (lf 598033)) (node (lf 6862972516324592599178) (lf 123151745450012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5167996995) (lf 112158239785036) (lf 5167996995) (lf 5167996995)) (node (lf 893003) (lf 120958896332860) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 3506559) (lf 7305757426680649449520) (lf 5436088337)) (node (lf 11879686289) (lf 8265123224305089069100) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 126458467762266) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056403) (lf 6493974566855176880140) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 12080685108) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1144009971320422446) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1022431474152505358) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902398014) (lf 6125039689778361270292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1026940570734198874) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548465) (lf 8053751862) (lf 1548465) (lf 1548465)) (node (lf 123709890896033) (lf 972865487086747680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 8191201127926667378710) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384601) (lf 3318163) (lf 990900780410650656) (lf 1384601)) (node (lf 103915728511141) (lf 1035951066443415580) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 1035945568885194836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059))) (node (node (lf 5570256915) (lf 229381) (lf 990896383974686776) (lf 5570256915)) (node (lf 33538930286613) (lf 810743594062610478) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 126459138850916) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852433461) (lf 7674638245168773726220) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477261) (lf 126452763508790) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860085) (lf 8265060178308352278580) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 1022425976996937748) (lf 139103322218715) (lf 139103322218715)) (node (lf 3514795) (lf 7010510426915794632724) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 15301910628) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734412161093) (lf 15301640246) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 972867686110003236) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 855775192826560538) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p32864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x476e23a91d988e600c28ebc46b08ce00c28eac75b10bf217c43a51d3912e236a8e8c6bf0eb5473e2fd85fd006147361db8376a39713b42d4857a908f22a4423518b8d42462a8e4c8d90ef621d446a8783118e1d0c35c8568a38f1ccc3ae51c58bee1c0434b8616839b073410a51c38196095c1e082c4a38302dc25f47e5a36623523c0c7810fc9225e45f8896a37f236c3ad467b8cfe19ec1cb836ea37b1cd42b486b90e8d46ee1748364a3730924174836ca36f1cc43a1475b8e661d6a8dac8732367235c46347e391521f8a8d8c20d0d5e08428d7c04f041a1abc007478b90120ca6453878a863f00fc11681c503e50a0e18f86d3065102b601d8283015946b60a080fb022606bc8d5c7a50aeb23143e1416d89da15d20b5c16d001a05aa8d4c10502061ba28d3c2eb06dd424636d86e70a65418683090450456414a830c22704524182845d08b21221114842508b888e110c84551a5807a055c04251798c62113c8bc51a3838a07c40f791a18e0a0c8a8cfc1c503e14676191831f0e0a08e432a5199845e08b414751958452089482282812061462e39f82510d0d4626356918788ca1a1a821c21b0452410a8c2c03b0512124c0585179809e45e28c0c04f046202128bdc22706a145e6108802f086145be028844f010945a68b080af0d420a3a8b3c4590cad458601d80ac8f9b23143e65151809e4542007c22d22c10006007800103ba1a3c0f05163879e0f8c1ec90daa2c3013c0e28210a2bf0acc67f51518422006c0424cff809e08bc1094c738022001c0008067083e1e1441bc8c3106d1d2e3c188c70e9528261b586c70add0dc60ed838706e12116422874b118e1e0c40688ab06ca19ac36448458cba19843648365101f22bc45f88108fbb0edc8a5477d820204721b8c4030df6027c2f7860b111a1df43ee884522ca19b423f41838306337c5468d0f0e660dc41d48c050e2a454465f85950ebe235446c87830ef6215445c88c7101e0edc62582e9141233fc68683bb18e62d44578824907020d928a8c183231a337a8a7c6b50989453646b880c86e3060c66f8a8d06e2343a889c73305d21c541b6917f0eb9217e3bd88d886e31cf41b8878310be23542d691870b5a453439984e109da326465f87130a821d6c28e86a902422d4406581a286e31ccc1b88c4b118e282468688b910aa33fc6398af107021ccc4638a091a1a220439e8c990b5a457c8a69113197e0ebc2a08b510b8a032c0d2819ea2931cf42d6857699ff1ccc4638a091a1a22e442a87f10dd61c0c3808d0b175e33fc64c87090a8e0df417381110e4e141c300830a98e71a7c1d1873d0ea6160464c8c73232a138c8c58cbe94130e148c443718e66458c8a58af1141223543c188b9118e45242d48cbf0e260dc48a88d0c86e31cf41cb837105d62ebc8b38d0aa293452c578873d22a234341cb837306e21a14373857a94131cf43998a09140e16b48a483770d0a096c12e84f589ea15ea895c429006144368858f0b08f64432889d14d22261d44895514d8e7a16548b041838306342a8a5c73f04a20e541b941839a1e1c24546818302c6312c8a58783118e164c39983b7229a34348c086ed22dd4536546818302c645a462541839a1e2a342c98733230a312c0c1838115e2342c384914d11b21dec43a914ea29b1ccc3ad875f229a1a8c1d48b5105ae09343dfc0cb0589060e546914b0f061efc46388b90b261ccc8cc8b510776060c57882471a161c248b6915b180945b6399880f102a1dec3bf88d910f61d6c332856ca2cb1a548bc41838b2646645a8873305ae09348ce809b030606948b68d0d0d3e0e8c14783eb0686342c38491650de61bbc5d781ed19fd45b68b6917aa33b466c68687470e921be437a8689175e33fc0f68290a3371a7c1d18292a3331ccc1d786a904921d848bf8368a30b343c546914b0f06231c39991691a1a46048c251699a1e164c6858397076e45a48a9516d875a30128a5c59311aa21cc399914b0ebe1d6c1d4866522da15b40b18c4aa32f0bac19351959a161c24378854709fe1c9c1fd84030c7633fc30ac5f70c29464e1b883730da619dc3a951918e721a7423487530da215e28c7d1551101169639e84ed0b4a11bc2b9518d8e7a462e27685a5230f11bc2bd51858e6646148c351898e8e1bdc64c51878e661cfc1ba825122a22bc28c2c2eb175e1be43a3838b1519460e37c869307121d128c0c3790e8e1d2437c8693175e0e64578517b8e6645ec3c188c70e8e1adc35d875f06ce45fe46c917d9196203a8bdc733101a23541b386c10ebd45e604f8272a2ef0b9c1b25175870a2a328b9c4550cad45c6399887310ea1e0c3bd88c711b21d0c32d875aa2df1cfc399916d11aa1e0c46387430d262bc41288372a2db1cfc399875b22921aa45a8825706ed45ae3cc88c3109545a668787090e660bac8a48c05175e23541a486f30f0622e48b251678de630141a491659932151c39551638e7e163c2c9859519be458665f915f88de13b42bd515d8dda1a443a2515b85d20daa8acc2f10421455e39a84e50ad1455646b88d4a2a71cfc1b851518d261d241c68a8ca29f15ac2728c98a29b1aa43ad914b8e12342a8a4cc050e2a0bc4504875f0eb60ea41d886a316a2095c06582c9058a08bc10851478af21b9c1ba46518af213d627984f50061193e32780830ca1) (ReplayFast.packedGroup 6 0x81602382048403011c100440b8072102a0f1c03703c5081e0238206822b00d408a48938e6e456a210c0490841108e0248422883f012420f4425809210923afc7330ebd18962f8862490af232c42b488b9196222a3c6c8d70f19221e46b88928eeb229c3ba4831914e20c23e8c8a70fa11e56453879490a3229c44e47ed914e1fb23cfc8a70f3d20f645388509077229c41e482f916e20ba3ebc8b70fad1ece45b87b28f4f22dc3d34829916e20ea400c82910011fee41487fa8fc320a43f04865910e219242dc88710b521264438848913f22a4451488d917e22f23fac8bf0fe9216645f8858906b22fc4464827904e20d2438c82710e1214e41388529083209c420487f90fe227a40fc87f103d1fbe43f87ee8fb321fc3ec47d390fe1f4a3b9c8c50ee520b6462882c9033231440c477191861dc2410c8c310411f5646187d48d9322d436448a591661b223c7c8b10d911e3645586c88cdf229433740678f1e019a3c3c78d00cd1e163c380668ef31e1403340178ef2005a3bac775002d1dde3bb80168ee71dcc00b4817902e20a4470876286cb1cdc1b2436d8e6e0db21b3c73706cd0dae39b836a8e931cc43a4515d8e6245723b1c7330ec515b639a856c8ad31cd42b4456b8e6a15aa2b7c7350add18262f786088c1717bc30543718d2a0dc20e6c04f039946be11691aea363013c8d840ad81da02b28f0c5f723c1470e35a91c2a3971cf48e5416d8e7a05b28d3c73f234d467e116919ea2f308cc8bc518581de46128b3c23f22cd0836027820c8423013c1084215809e0852218c05108611d9639d87648427013c10941f1807e07c28acc04f22b115de39e857686ef1cfc1bb457b8e7a15ea2b9c73d0ae515e639e8578a32316048c840b3807602ca057c03b015d07462fe81d087f317ec1fc411d807a047208cc03d023118e62fc86388efb00f43be4135809a04d2058c03b016102d601d80b4823700f408d411f807a047a30bc5f70c2d186e2fb861a8c6f17e431b46358bf218d2319c5f90c6507be01f81ee83e700fc0f941f5807e07d220ac0410829104e02084128833010420c44178082105a20dc04108350dbe39f836e86e71cfc1b943758e7e0dd28c1c731230518662fb86188c3b17dc30e47538e721d4a92ac73124a9494e3989252804300fc01051df809e477a3b8c771002d49860708437246d0fde21885fb07ee1ba292fc6e90216496a92ec4ef09e200c292dc6830d0202648e75259a16a434c19b8fcca4af1a9431252558e6a1cdc61c52538e6a1ccc67552518bde17c4680524f82de05ec76d402180da00840f9474b8e621d2a8a8d1510581482e2f886a70e32493a464d20b1191493e0ff8624a49b1bd434587458e621d123efc8a90fbd492e0ba8da8a2ef3f9c7b081751dbd1d1e39887469fcb09248bb4edd9fca3b740ba8f5ea36713ac2cb856a8ebb46cc3ae52498b2e1d6a923c80d1dc605d47f5480d82de05ec76a474b8e962032447c73704920eac1b247f7911e22a43fb52458fc6204a407c80f0d91490e10c8e1ca45b48b403340a780ce48b4053490d822224323ccc8a9111d02e602188c30f3202e2920c043017148fe3528622a47b134c91dc1b310a2229c3e34789916e1e24033523990a606b441387c8a46f134c90ed21d00cd487e033921f03b948d637a868b0bde0c9419181d306f218243a282b3911a22fc466420f8566083a3d7c8c30f5d22b646588ad0d9148ce0d69227a44e1eca918c8690f4b23143d2522f95720dfc565522da44a1e1a915c7c503691e4607c81248aeb15d43c847ff917e1ffa457c8bf115e1b223f9c8cb0fe521ae45b886aa453230c3cc5227916e1f12426c84d244b23143c8522381e202124f0c3fb09fd277e4f089df0109488642a8502a43f1f343c347fda2fa1ff2194c067065221b290ec789116e213a3e7c8b70f9d486e0748084a433057c0424743a2ae1bdc32f8742a42f0bcc17891d6a42b205c414887ca4271cdc1d691f490c722fc431521181e60212504c73702c628228ddc829102d2266454889891ab1cdc1d691ba8ebb235440687330eba1b041b2520fa29a231a906c4eb0b2215a2905c8cb1105482638886a50eb547462378686910b22148e852078d6a1a1a902c4650939480e22a8084a28f1cfc3288375228e0bc417991da8f77230c3dd52018f8e47fe19480668ca31cfc342825b04ba1942403c8b7100d202e43f880aa3b318c432a51bd8f061d6a85ec1ff2179228e451866e90eb1cfc37382f105e647642bd477b8ef623223c1c73511aa23643c1877b118e21d48de865f0e91472639a84610d2247228fec73f04ae0ed41b951fb8e7e095c1e186b30eca1b6c1bb51f9819613028fbc73f04ae0f0c359836f0db61d92439c8d710e5474639a856d0ad619948e847618e661d828c9c73f232547d638a875e910b1cc446a88d90f061dec463887523e91dfe3bf88848f17019c3c58356a3eb15b42b5865f0d721d0a2aec7550edd15662ac80810ab9473639f91cca3e71cfc1dc87648a771cfc8e545358a761b6429a51f18d521ccc38a83b10eb947be238846d006147b6399874323d71f948f4c7330e221a943ae51e7847a1952313c5f10c4d47962fc86ad085e1c8431c51e388ca462a8f0c233045a185a8efc5f90bfa083a450c66f118e235c450487b8efe21ea8eec8cb10e9)) (q (ReplayFast.packedGroup 6 0x7660ec8408a7931c1430e53c790821ee249cc4fd07da1012261c10d060213f41928b86897b12f426147ef8d561d92168c7870fde0b42499c95112720eb449953c580fe15829e1c0f309bd4f0624884de8027048c0098200a77f1a8499353bd904e1eb29ddc15d0ac14ee63d78790a76f10ec3c453b58cea1a1414753b38d3e124e3818752890b12142498686a66f08fc99b53b1828a03e4289812686a7016c02e872506a5184e3098416a6af04549ab8790a75f13742b053ad839207ca9d5c239005646a418e93a98c2207ca9d3c22d04194e963098658a747175c2b153a182260034050539f8a5204d29cec0fb02ea04529cdc337038208129ccc11326ae04929cbc08901751b1630784168d7b1af4362917fa38e45fc1b25395812a03bc057539388de16b42bd512ba4ba4dc4299813322554e4611a81f2a71f08dc0f8538d82763cb407e879d0f6604929c5c1c103c208142ff861f0ca9480e0209202a713110c2e080df246d4aee2cb92ba99df33bc2a08c94a70f1c342a285910a354e1689091170b7e41a2666c5950b2e33329c1c65b238d4e0639a873319d14dfe06980d120953cb6046924089a3037c06a8f2c8997132c02f84d0a6fb110c74a537b9d06385c3108ea0a6f31e1c325c87f0c954dde6cf85111d254dd69ba8bbd0dfe32929bac6f10de62e329b9d2830e8d4dc692e8536a3a71c448f491d311554dbe0858030a2271124889536d911a236a9b5c1c103b94da614081f0a6cf36241818e06a6cb1d34380841709394d8e8c785c6a6c31074290535f82b2047a9aec2f306e94d6e2a0811109c6140a9acc0eb01694d5e3d287b0a6ab038c05a53538d521d8a9a8c7f5060d4d3e0888306a69b1bb43a3534b871a4d2637b9270a68f1a34305534588c211fa9a1c7090ebd4d0699f8c810a8e331299fc5450a823272426c84d01494cf60e983fb0c394cee03c8118a6731ab4390842f0c654cde22d8658a66b044454b533383b61bf4304533185ca22ba458c37f11614cbe1ca92bea65b0e141bf8a42a65719843a25329849a0b12993c24d0d0d4c96345869315d94c8e272856a8c17100c305532183da0c9a98fc42f1a1949ce38292728fcb46dc3f2875ea63b0a5424b861ca6371c84374531989b24c5e23292b38d5a4aca98ac7050c294c4e3348568a6231ac43b2530f812600c2986c6b325954c2e34991b6a613151439553078d522d42978c3b525e14c1637691b6a5231be494853038e2a1c3c68c53018a861472970c2e925c14bfe2a184fea5fb1a448da52fb83da185a97cd1d324154bde2f88719115d4bd61759152a5e709741b952f184ae4aba977c38b0df21d1a976c88d0e554bae37686f719394ba63c688c6a40348040d552e78f121e72972c08325c701fc2b152e185ca2dda96fc68505254b7627584e519014b6e075849ea5b34b645dc837d189d4b661c5838516ed4b5e1188212a5ab18ec30b52d3a5a60e2c1c38af6a5a72ee41c68ab2a5a307fc86052cf80f2137a966c3d30ec94b2e1de8764a5931e943c252c783da1a6c30e52c580f2158a961c4e309fd4b0638985410ebe463c2e252bf84a20dba17dc859111a22bc28182fb0e554af6222822b243b487426752bb8e121bb432f52b98d161bd48db52b784a24aba95ac09522c11d0e2728742a41b11a490652b3885e12ea958d2ad0b894abe1c991a6a5470ed493d465fa2e215a432f866525454aa637f88ae8e871bdc3a191710ad2236495452ad910622043bd9155236e196c3ad52aba2aa15a4954c6650eb54a9e31d841d0c654a9643d856aa5471d6c94dc8d90ef646da31bc6330c6e19c435791e125360832950c63b0a7e1c9a94fc7e50e894a7642d88d0a537071430b486590ca229294cc6ef09d6150c8d95297844249da94ac23304194a4e8ee8568a5230e2c3a2528f8dee4982946c405104e019a945c7272513221c45c528784ae0b22942c343064149b634b926ca367100c8d952838ef622ea940c23f0ca549fe377863d0e5149f616282c704aa084293dc25706dd49e606e92778f0e1fbc16952758c7a46563469194a36746cc504527383da0c828dad1b50e8949c634987448e8747743bd8742a4df049c3d78778a4db1c0430a526b89b2119425d526985b60b64042526788c2229a932c60724c713fc42d8890a4c31a448db5257a36a1d1a91fc249070a1d149078368a46b13ac2308568a41b15f42b951f585f6140a8dcc2df05ba02128d9c4ff10b221da8d6c6f10a8e1c9a8d1c7870fde0b528cac4030c0d45a62a28726a2b709241b65157847a195a25ec67d0979444e1f984309fcb150c3934a0988c2455a46bc04924c1029e01980a691971cc491a48458e622112462c46114111d0e3988742918705bc8d644f58e7a13d245fc03f234522f601d9168916f08ac8ca48b5875a444a459c5f124ad20360be880c91631cdc7f24791808a1e42455c5f1247d083e027820e91531ccc8d948a78e6a4832451c3ab2371227639991f486d31cdc1b446078bde181a089c0350225188e2f8862283bf00dc0ef41e1806e07820eec03703b9101e01c8406880b00e4202440980721022052c0330149028601980a0814700cc0514127808a049a092c045024904ae022812a825301140944123808a048a08bc035022d02ee02180ba817f010c05f40bd808602f2101c0470405) (ReplayFast.packedGroup 6 0x29662fb85f91ba637ac6958d6d1bba37640c0847b14ba295e52c863d14ad03ce34f83a30d0603cc1f2828e98ff125c20c481f98fe320a079c69f0d9e0e8c3a986e301e6177440f84911af74e4c2c24a05806a00e46be481f8d060f9414940f387ca03ca3f5c7eb1a6e05ec6bc47eb82fa1faa079d463062a0bdc11b80f3074617e42fe82610eda08442fc8741103e37ac6ed8dc90c421da49fb481fa96617e48218d7b008e207c6bf8d891ae6188421b9489140a33c40d38a62903f011c06f80350282207ca44844502fa468c711481f828200d406f8e89295e10dc40f8786a96b007403480aea91b52246e245838cf21a0425d40f38d3e1b3c1d187530d0603cc2c183e5051e51ce18a9462a8cb3a542e08ea081e7014434185f90bf61774225843127820a54149803f046e03cca32948d010935ee7068e1d1af635c22c1c69f07461a0c2fc85fd0b0646668cc82108b070f942c147eb82fe34922c1c69f0d9e0e8c3a9868304c20a4c147823728c60bdc2c185c9096e51d4a5994b50fd652dc6f08d6d1bba372c6e48d4f028a00d4070804728e552de9c490430b82396c6bd8ea0a96b422c821844508863a823f5c9f729661fac6f08d6d1bba372c6e48d4f028a00d407094728fd71fac82154b3a96638d410d8e1ca96708a410f8e088fd7037c3f58035028248daa57d4b31cc91fae06f8d85295e05244fb87eb13e61e22a3ac44d28e952be06f82d51ae5410e72b8e951b0235ee0be94888b0700ec02886790d021d0426080e30126473c05784770b06125ca5694af08660f44a588d7b00ba018482181b30f861f1c40c883d099a395c6c094b382fa0e42821d0431b9552c67498de11bd216ec6ee4e93a9623a342de8e92a96317042df8e9ca71336142e08d809af74e246c28d6d1b0235cc6b88d7d1af605244fb80e100720a7c1685389a71251f46475389806a0504a58948913ee05f472b93891cb552c60a08e951cca05f491c54af80a21b5c2fc85fb086204bc04254ad82be11342b154ab8f6a0492a54cdd902de36da6b4cd7f0a2635a262fc5f9197d316e0aa811e98b3317c62d863d18b1529e3108e0aa913522454954a58c7a2ebaa51c6011755528691480ba8aeb15d40d654638bee17f4a31549f9c921c9474c549d99e218f4676549ba29a1fc2a4cc025015d525e520863d147d52563008dd8a92704ec092549190621ed2a47c049008a3672531c0dd23452986531863d14c152360a8948a98ff17dc2fc8c7f0c7a31f2a45c6d70dc614e42548536a91317dc2fc8a8d0c7a2a1aa43c5f90bfa0842a42cde729073a442e08e98a90319b42b7547f8bee17f411c81f2a4cb1a342019264a8fb376427e8de0a8f7058ca3cc59109d615aaa3bc5f70bf6105aa3ac5f90bf6148c218547385420b42a38c48d08a21052a37c3371b1951b67038d8906023932a35c157023d51a6a2f8a3aa8cf1144077848f09bd4f0607793c0a88b1e24a22546582be021411d82370521518e11b81f2a8c3236c8f4545f9b9e371c1808d6c88bf3a1c74e85131b490ff634683fd08be11faa2ec87d23760d9aa2dc7010ea54bee38292fa9853165c2c98c28a8b3309c2ca8c32a3b3113c8ec432986521532a2bc787101645eaa2ac6710cee0b12a29c43907da13f4211854f107621b2a28c31f287e513e34d8614a73f054c9cf544d82a614a4a25c44d0abd476611991d894071c943008a02a8930fcc20b452d8a5a14c437454478f4a044aa22c7c50365510e1188210a88304040a68134a87f07140f7543d81da4582a1dc2ab21694e1e2759386a8730bc412d836ea52b18e494a8632a86f187411c86149ff33fe477881751ee950d634c84110c3950ce3508294a8633c54857826521cd4b6e07892daa85f151c384918fa31e1712a16c04d0096068aa14c875285150ae234857d0aed50a6a13837690eb1b9c43a54278d0a096c12e84f4a5db4bb446d53fda7fa22e2a12c63b26714bf645c872aa46b1c4c275865e8ca34bf491a45718dce15c43288376a8471ac42db91f2a8431c342a2941fa36e50769418726a837169c3b248758af611d443a5419885e1c8429952498e264922915c7892455505e29d868506ed46262fc9188a82b46ec47091c6a8270e7c190416d8b3205b2445c88b0c11504606c82cf014248943f4540f8fe622eaa06d1c70cce0d92a05c7f5111a22bc18384f90e55502644f878e90932124448540785ca1e3216fc28f052a0b7c057540589b24812942c8dd11b61e6444686090e52074c94254038db60c82a00c1ed0d360a3a445c88b11754ffe8aa91c6a7fb45543ad53fb8df20dfc3a2518fa31e1d6a97dc69b25f54fe637b91b6a7ef060c67853f5a41607fc44d880106814fce26f80e9098904be0158025025e4dc29f8c2ab04014fbe8c48430a7db042408386e8a77f119435a93bea7d7107c3d0c8410f414fa606a80a30f2620a420f420b84164f9e35782c0a7cb13f407c8116a7c7126c2458686a473037c91c84cca7c30bc412d8374a77b10d41f68115277a10129efc15502314f7621f8301127207749edc7d31065080e3108202a7b3213c26653d7867a18841025187882e104c34c9186a7ab1ebc09153d38066036c3bc45278c5a149c21853d181ae00cc02280f90f0a1e949e7520382b6039490153cf82f604529e6c0fb02de04529e5c45b0cad))) (q (q (ReplayFast.packedGroup 6 0xe3e1d185fb0bee105c13094af11f6533440e81731cca394c1c78d94903b37146db8d8b071f1104022838e85bb23b4372868307460dd42fd85f70d3e1b3c3a982cf082e52f400180f30d020a0419082dd295e23ec51c935f1cca36cc6fa8e531cb618043928c4702c633642bf91cb19de32f216ec0f3297a296416e881c91db52f400180f30d3e1b3c1d187530d060a4c4768a391c7736cc0b88d3691db1a7c1d18683052a0a4c11a94bd01e623b2714c78927b1298e9dc8778940b00fc01d8294859f10cca5e800301e61a7c36783a30ea6098416794af11f6051c5318a051c5205cc6e28daf1b6e08ac06e8039299a38ec6c54e29828e10cc03b806f1cca388c729822b01ba00e471491cf0202365471dc045234538a60408d99804a04625d5d1ff0e4a20241ab4a638746000c16794af010252f4079869f0d9e1d4c3728a391b6605c469b82810642047a51cc8fb295e1b942fb85fb0d9e05fc0b98d291b8a0a0463f83211b5636dc9af82fd0c0236fc3928baa91f738e40b98db0859f020ca5e80f3059e23b652c881d874652f400180f304c21d04a4486e50d060dd42fb85fd1cca371440e81f31c0e0bf451c83d306c239ca40ece650dca17dc2fe86cf05ee0c841c89369103a351c3ca881b81ae201e04580a0859f1b9434183a306ea10cc04194bd000603cc34f86cf0ea617dc2fc85fd04c21d041478a0503e60bdc52c81472912399473f8e351b8a00e411380dd0722206c40e88070f121fb41ab917b008a23b447d82cf0e160ba41b093f494b35224726438f871e089c71181731b5d0e3e0a38a5902e6388c1c78e5294b3051c6d78db7071f00e453140038bee17e40018d9923ce03cc34f86cf07460e3c3a985d91b32000c45b83e914b1383e2fb85fd272136662fb869f0d9e0e8c3a9838f0bb2000c45b86e501e60c8c34185fd051e4b8c0f94a598dca1b3c1918dcf1ba637ac6d48d6d02ee0bfca4b48b782b2158a001c5fb0bee1a7c36783a3071e383c07986830dca17f403e80810106000c45b8293051e02bc0f9802502320c8a45bc457089a116c21980830bee17f413083e91b9e374c6ec8deb1bba376c1158049116e4da452c8d2b01b611eca668d8d027a36a40bc80a6916f374c6e786e50d9e0c846e3935f05fa36a46b68177292d000e1c78457089a116c21980830bf617dc34f86cf0746383c07986810d061b942fe8477093e000c19181f3051e0fa46ec8ddb28be371c1f68deb04c222dc30081e327b6101a001c06f00ee17ec2fb869f0d9e0e8c3a9838f1c1e1a0422b849f0152473c07b85d90ab2113422d8433010603cc36b86e30dca17e42fe826126be5334190853d26d2000c7268e410b6a4fdc10894a680071b5c371853d291e142433c86830bf217f471d8211058252cc49986830cf20b04372837507d606340018e231c5235547048daf06620aaca6a4003a91e39b46cc813d024a468c3db803900061f6473a8e6727ae38426ccc6e50d060dd42fc8d951b16363c6cc8d9d06c218846254e6d81c2034c6af4e3b87aa37646e590611bba363401c80e1299d383e2298416871f17ec2fb869f0d9e0e8c3a9838f082e020c0798a050bf217f41088e0f07d2373a707c69f07461b3c3a980f3071e281434186e50bee17f470782951c7608d419181f29c7717dc2fd94cd082e11541f494cb1bc21c946f54e0f87461a7c3678753071e35ce2fb85fb18fd281634185f70bf631fc149438f8ed2528c1f483d5071d24ce372868306de399471a8e731c3a371414f833129a90e3e372868307460dbc34f828f052617e42fb864f01e61b3c3a985fd04c20e3c19181f3063e020c10b94c11266383c5028e391c7e35d472684fd29120df46104a05940a17e42fb864f029653140238e3b1b0236246b9844501c2468a71dc5f90bee193c17f8e651ca61c9427e8c9c9c1f391472d82ff1b0924ce50285f90bee193c4998e451d1a3a846c28e171c6239b422280e10286011c1989456926728144998e3f1aea13f45c449338d0619e416085f90bee193c0a594c91cfe38d47398e1d1d2a10fc14f89330662534a1c7c69f0d060e8c14980eb00760a3c07986cf0ea617e42fe82610e82530ca66815518b64f7c17b801f004a03dc1088085015e10cc248838f1c1e364c6d387251b41383e3418679058252cc372836f29a2383c71c8e1f1c1638ec6d8829f067a53561b08b0c9c1f04fc02294b30e4a39fc71a8e1d1c1e3a52a69c0e128ad53460228e451d1a39e470b8e31027a383e0708039066e515a1c7d4b31c1e0e3c7468e791c2e38c46d080e10072011ca67c13d2345383e34186790582387c7058e3b1b260a7c19e8b18871f052c1ab8803100a1ebc40c838f02460ccc19b8e0e871f36546c58d9906c20e3aa51c5f90bee0e8c32780f30bfa373c6f08dd91bd61c94a518c9d28fa35b4a6194cd0422532aa66c14d02020462a65cdc91b9e363419b8c0aa9931c945db54c7a98e35e417e8d6ea98f0bfc1808df4a98b383417f8d70a947374c6e786e50bee1b3c6e3832105fa528aa61c07f03d2047aa60c5dd278152fe72b85c11cb503ce07994bd8bf217dc32754bb892202baa4bc5f70bf2525c52254b9844a087c6f754b7888a110473b521f8382487aa57d4af02fa05cc6b554af9af205bc6d940f387ce03ca9d0c0d701be34fa821c7a52741) (ReplayFast.packedGroup 6 0xc9c30990dd2a6e438c0af951d08b614242b194e70b7206f4a9c5337a9d23e0c18a815705ee07e486f84b31f9a00b4382952d21ba54dc99b90e2a9d30c540ab82ef042e00ac7118e27020a0c64a7486e9216a18be3178210aa6f144c03093e50f4620dca9b553f82f606d60da90430f85533e2ed90e4862b00ac0fc953f21d2055c17784b30db2089484b83150215122677d81fb892e43920ecc02522c1055e10b802b005a388c71394cf02ae43a4112821f212e42d40f781f3289e08348d8869b049a0d741498687010212242094157a99e07e486f84b31f9a019410b802b005a5504871851303b217fcaa18211216a086484b861321ba0fb40ab8f8309fa102441588370f5e108c0fd93b082af055c1ae554389663f3486f82172a82438c289806500c203dc30f842510821ee4a62552f87a2436a0ecc4b31f9a085c015802d1c46389c0f99097043242d4108861f0c5e46a47c181d92a5d55060af835c83b30fb40328513084620e43d2882d03b1533e0fc90df09663f34032821700561b2ca9f835d0102057c0ab90e31f06144c9d49097043242d4108861f0cb217fc30790dd07da13f421194cf081154fe10b90e9043e42d410891b10c6552b6318821083f35484a5690e300c20174a9e81b30f821ebc0fc553d8b8216f487084a921cd07e62598fcd01ee07e48738511292507e62598fcd00c2017410b80f7005612dc2548f3b21c2170409181b30f8248a405e829903f254ee10690b4a95b12cc7e6806100ba085c07b801f0032057c22694ad010a157c2dc81bd0a1254e68239493244f489c0d9553780ca54d61f6841e83b3019403093e509fa0762a99c4971df654c60ba9504aa5f4374a96c455082d54ae2278430a89f07bca2781f2aa5305d477d80eb2a4f125c057551fa88e3beaa8ec15f2a27116c2af44b3842e12cc86981512a3952e600f801908a2488aa23c477117f03ac057462b8a1a062487344b382023e0c8018061042e03dc015802d043a088c11590b5212e43a4108863121be184c86e84b30102054c0a790e3208e13f40b79447277a143423b951321cd12ce11590e9042e00ac10e90b5042218c486f802d0446425c7118e270c5e4fb4a5c861321ba0fb417b861f041a0d0c0808107117e18ac7c1806500c203dc25990e309fa045c3d1883708461434873819503264ca2259c02d0446425c11590e9042e087485a861321ba0d0c0808107117e09847c1900308b6157c259951f2a4705bc823551f842e1424a2390d32a3b54741ae544782023e0c0328061042e03dc0158e231c4e0874111822b216a425c87482110c6218bc30f90df27da0fb4a5c842305ee511c41c44b3803e0064042884d01ca03c477d8f3b09664382a8ec1512a4643a417b81011f06400c10b80f7003e0064a8e951f010a06e482354f3a9e63ceaa92c0eb22c1548e17b81011f06400c07b822b21a6547ca90c3e7208d547e030805d02de28e608987a514715476032806101ee009403e844f08b2116c22a90df21c2438c86e84fd022e1ea441889392a3711dc23d9519815e3beaa8bc10900564fb418693a8aa2b084485a5513828a00b4a8780f7022a1e943e187a300ba06d402e85c121c248a42588f3b2a233cb4801550f89fa543620990dcaa170fcc2248412aa13036c23d80a2aa0f1c94a8155058116028a2d8c71f0b624c42a81c3e721a5540621b841ea46704ec9198124a9ff04f4115812306aa53f640587b6a9f74384a7cc4ad1e7553de33a84c4a9eb02240679240a9e70aec86d54f18b9e439aa77c09301c602baa76c4ad21be0fb428c841ea9d708e48b754e9843a08648698315212d4ede02493b6a9cf006400f80848393072417a4317a3520462186c317061a1ba2a72c4370999410e9129042a9c701e403e8562a9c3011490054df892e104aa6ec04907da4a32a6dc4590bba137a9e6c6ad0c69025e0a093cc812b025404b8686a9b3115c0a985250ab5002601a81b50f861f143d2878900120452309c4550c25535e15580baa87f08b4a1f40f3806a03caa6ac035028a110c07954d387da188421040a5811211ec05254d181c64582426c03b01d60212259c43d01aa11ec044884d099d129e25384b30d0d533e4168838a7670e949d954cb896a12e434354c9886601f4415893908ee02baa62c513024952fe07d83010225207613280a484eb087440e426b84d6198413a53a588aa4e92a5cc611063d52de3c3880b06a1529e09d80fd2466048aa51c22306660d42a4bc1590231517e10c81c103c1515e41d91ff000a107aa22c0dd288946ae0d691ab02294fd601c843f23fd4f6e2289391891a104a758c08d017520364068eb102e63af271dce3b02fe05cc694538d8a26369a971d1a302e652fa921cea10b7a3a9a8f3c0d12719468e6df85c11b75418673281731b8933663418cd89b0b17047224d5fa98e37cc71c83031ae933be0688d5e99b30a54707829294b335b40a28de091f70bfc0a18112903b0cc41a848198bee2ea21c8d4b71cfe10f474a438fa972490c70342dd86064daa167c14902823612079d1ff0f520452001c69f07461a0c130874101e6000ca5e82cf05ba0a3c1c78a59028e2074a448e351b8a03744768da711f60e4440c8a398f8606aa47dc2f705fe1df46c448ed828e17e407e81ab0f821ebc0918337001e387240ed4891cc9)) (q (ReplayFast.packedGroup 6 0x12449ca88bc905713f4a87849721b901967c1806502ad0d3e0b79002852f1424a4940659f0601940968fcd014a425c872829729ce0d3c8d090e2869f03c487080cd0272011401a805901ee110c8ff87a9022e0c04a8142979f060294032812d1f9a0d3c77d90e50272011484b803500b203dc015815d02b6438c86982830602045c3d487d1052e07749b58015216a20aca5690de905710e4a29429780b2027404f91ff27ea110c86e90e1091a177c5bf854917050a361468677052d0d3e09c909700b203dc012801f00562134075916102b622f413090d3049a0c0408b87a90fa24daca9d412d803e400c0b78175208e3bec0a7884c80cb01f4219844f08b2116c22a90df21c2438c86e814500ca3f340968157aa46400a032c45b21c6115486e844f21be0fb422c90e10866144c03288372a0104b601a8059004a400c0ba8efb030a02bc79d8477275102967c1803500b2009400f80a51f9a400c0ab812d208e053c41593a3069e05d477d90e5109a03ac0c280af092254a42278f3b08ee438486e90df27530354a6e53a3829e00b430990dd09fa438c872845b2343176c2b1434f9f0602947e6882b068a04b4823814f02ae016407b8025003e00641a780f321ba0334042916f08b2437c87093bd01b611dca8c482b9c46389c0a2814321c6434ca8b84b38a5654721a2c02b234104b60168345014a3f3400f8019096620ac8708459025a02128d0c049008e437ca5690b4905702947e690031f06037c8ce90e302a6116c415519d81be05bc0a080f7233912ce7c1900302de05040ab80f700fa01e406684b321c220ac871919d89fa17048d55179896e439a415cf83028202947e68e231c4e055c0838f83006a0164015944d0abe437c284852b00924fb4a8b87792752467441b861f084912ce066807900fa400c0b7814100b203dc0748f3b008603cc27e90e3274643920abc0a51f9a10cc25990df069e437421f843d21c643840a98529275e539a052cf8302ae437c1a790dd014a10f487094f9027210fc871801901ee10f4870844f0c1a411c415916f104e1ed43cf805f2a2120ae21e90e100be04e407480ef1e763bec04486110f364902308c17b00be48943d280a307fe4f3a306c15d01e2539a052c15721be0d3c86e844f1f0604e4022803500b2007c015802d0c1a149c3088079019a1de43c487af0f2620ac3189047109a03c40728efb21c23cec052826103de07c417791a09057009400f80190056388c713951d24ba0c341ae46118272011401a8059003245bc41387b50c2247fa413c15d208e057c318c0f70242524c091850922f24962308c15d29e518360ab90df069e43742278f830056438c27e86310bfe18440f7953721a654e430685ff09fa113c09c8045006a016407b8025005a388c7139545081620ac41688270f5e21a43c287ad27ca551c13d80af27de142409383490a9d551e77d94fb81b6033ca7d5545804a11dc0578efb08f64394a6d90e0aa7313f409c8045006a016407b801f019a1de403391ff01e61ebc43888270f52102c9f29541208e05ec77d80ef21c2048c2e083490aa554de2ff8139008a00d402c953700ce209c20584772a72550e03c835caa8301e442680f11df611ec870553982720164012801922de02bc0ad8efb27a2411a308c6310c2217fc7c1815721be0d3c86e84fd0272011401a8059004a006417b82ef03da4f9419187a9106247fc20580cd08ee45bc058815b1df6035c823463182ae437c1a790dd089e3e0c09c8045024200d402c80f7005607cc17b82ef27ca1e8c3d487af23fe54dc8ce863124b2048aa9bc019019a45bc0ad94f3a08e037ca78c0d129f5055e7c1802d0966055c87181bd068953a606d90e0837b144c09c802b07da13f4a2993e505ee07cc2ff8409037a20aaa29c5130f4606f641b841e82af12cc0ab8f8308b60d3c86e81bd2757048400f801900560334042815f02ba434c92c90470666083406894f2837b0fb422d8139008a00d402c802b0ef21e2441b87c52756539c2b185b9037a06cc82353ab8242057c92c82110c3e1082259c435069e43720abcf830272055c871834f21ba514c25993aaa94f037c06890e109623ceaa48c49121c94eae1f680f72755514e1f680f70a124eae093862f8f6a20ec20f44b38a3253c42ac434f805a184a0abc02b005a055c1a2c61321b9055e9d887b10f4a04e41a793e50bfe0bdc0f940658272011402c802508b2115487090dd27a6532477d40598056085c03284b31f9a055c86982230456425c8748059089e116c22a90df21c643743178f832a6e0bdc1a281f30bfe0d3a317c15721a608ac8748223212e087485a82170056388c713862e80b3055c869822b21d2088c84b821d216a085c0158e231c4e0164317c62f275501660ab90d3043a42d410b802b00b208421a7c4fd07da4ec4a48840880b300b40ab90d30446425c11590e90c2643747c1821d216a12cc7e680610c3e18c486f805921c654dc289834f28a50166016815721a6088c84b822b21d2184c86e821d216a18c486f83ed0c3e3e0c2598fcd00ba0164a74855f0ab205742dc9047200605bca538345118553a62598fcd00ca018407b8509266f108c42087b902490c560ae884c83f309ec9f180ae82af12cc7e6806100ba085c07b802d03f2437c0ab82f705de0c54a748f83266e) (q (ReplayFast.packedGroup 6 0x1142238059004a4394a938efb27724f4a253d5070aa10ca67e6806521d207ec8718447014a3e0c02c8025094e01f4225844921c2437427e951b065214448738a6301be18c48234a6383f6438c7c184fd008a01948748447014a00d402c802b23fe1e143d4882d27ca102e20582f70bfe18040f990968653011401a8329208e298c87385bb0a9a4ee4433432981be0ca2531c045006a298c318c0d5031a3cea194c5c10651129e7e684a7008a019487481fb21c6111c0528f83006a0164012801f00321ed43dc91ff10e20334042860f21ce144431890e1095a3cec0678efb292202ba318c44701be16ec823855102b61c94869460f895212dc306d0e101aa3cea253cfcd008a019487481fb21c6111c0528f83006a016407b802b024a048c28890e7095212dc8708f3b01aa1de491480bd0532083430741fb814a01948748f83006a016407b802b0c1a411c0fd90df089a129c87080df088a18c40968fcd008a1de491487af024a048c2849203041a0a6405e80cb1e75480e92c815f0abd18c603290e9094e4384222860d208e037c0fd90df089a14fc0528f83006a01643188fcd02a6400ca7380c312733cec0218865a5ce3cb2318c0df006a016407b8e251c4201143bc91ff01e61ebc3d481130dfe18c4092812309c61c6c28d82e510c918c606f85bf008a48aa253c1fb21be12b430681fb21be029403290e9208e3cec0688043005a00947c19203089a016487284a708824e4486e44a7806a48020fdc0a500ca43a47c1803500b224e48708457094e3f340a9900329ce033407493b703f63cea253c0251f061834823893921c2480c22b80a501ee007c00c802b1c46389c31880cd01ae4eac06880851df6048c79d815f0f62434c3d2811305ee0c0484b918503de09ec25346318c1a411c49c90e1004a3e0c318920382f63bec8728c7381de52ea49ccf830c1a411c06f834f0c63012402c806521d210ec0528f83006a183490090468c1f42d492c833d2a5d1836052806521d23e0c01a805902ae438430790df0c1a439c18ac18d062a400a306c60f21be18347e6806521d2055c870844502ba02947c185190c62114c86e83ed083e21043dc87908c6314640228059003e006442680851df6033407293d318e602e479d460f8c1a3f34022806521d2055c870844502ba029402c801f0032113442680851df6033407293d31e7648a404492408c1b057430690df089a14a4a6785608c1b0194874815721c202947c18345a00600d402c8185062b3cec06a93b703f71e74796415788ae1832052cf830286434c0a0952080cb3e0c00f815700ca05040a29047062a438a032c157068a019405290971f0600d402c801f003207ec871845b062a411c30780850abe033407180ef0a123cec87086310f223f34294900321be023421b8827a5ce4902318c7af0f8206b42dc85628c1f116c02c80f70056054c0af8fcd21a60c0408987a30f521eac91487d50fa2202ca5190db0c1e18c49d5820d05320aec05e8f3a8c6303dc08993d50f45183e85a9259271507ee0ab834500ca3e0c02c80f7003200b425981150f461ea43ea88310c1e18c423b81fb21ba10fc9fa89390816101486f85ff002a113c8b791d90caa42d430f820529e6053c0ad92588c633e0c032834502ae00b425994990c1f016407b80cd01de535487044b389fa4374872845529bd055e7c18065068a3bec0ab84b30c62438c0a2922701ee04543d48059104e183ca7390e3028a035c06d80cf208e43849018f3aa44f016407b843308b253a4079482781ee051408a87a9068a0164066860fa7ea437430786588c630d1402c80f7003e0064016845b0d8a43743188fcd027204543d187af104e02142af80cd0a1203cc21e90e10c1a524c8234827827201640ae8827208e437c21a93d08c63116c1a2805901ee007c00c8153010a033431880f3086a513486f4631a006022c00c845b003e054c04280630282050c82390d30c1a5504072951d21c23cec284852921be0fb49f444b39f06388c7138631027205140a18fcd21c6434c25993ec8c633bec0ab80651f0603dc00f8019022a18c406680d701b6033c82390e11e761164306808521c6480e0a78b831f9a1e8c3d780f7298918c677d815700ca03dc7c1834500b200b40798433240611dc318843f2a1918c67c180651df6055c9018477068a03dc02c80f3086604543d187af005a438ca86843301ee00b47118e27086a10f486f90e10a4e18349f690471f9a18c4a4985092a39100623b84330bfe100420a90dca40703dc08a87a90f2a028c0459002970712b486f4157868a019405290971f0600d402c80f7003e00b40ab90e3028a13f486e90e508aa104c23b848d21c2036c22191ff0f0a1e243d49225109e044c05183010112434c79d9203208e1704266415780ca029484b8f8321ca116c0168e231c4e055c7e681530abe158c8d0944d0a5616e42eb904721be4fb487081410d8a10dc86e847b24710a5e3d5880b06ad055e09c845b006a03dc8d0904701ae0a5c089830121a6057c2b181570b72489a14bc04508b6016407b802d0f461ea43d791ff02ae209c86f8435086e43749c890e082af468482382970abd01967c1806502ae2e0c9d1cefb02ea400a8d0c5db02ba158a5c1c025003e03ac057831521c613f40fd90dc862b116c18a4b7f81de) (ReplayFast.packedGroup 6 0x110c21b90e921ba438c86f812d8d8a149c37440e5a00604047e680e51e76022c01980cd008a0164920879d21ca1e2409f90e30bb622da052c0a521c6113486f845b21d200240808fcd005621a4096813d2a0504b605290e3089a437c22990dd07da00e422d90e908660194870800902023f3402c80f7062a439c28c9336814b10cc03290e1001204047e6804520060164015813f014a437c227844921d2437401c812d0a22439c3078779245206340c78f3b21b63ac414c820d011a535c85a412d807204047e6813f008a016407b81250f6a1ee48ff88710c62439c2dd84a6814b00240808fcd08660194870802b0a26029486e845521d204b441b8869084904b605290dd02023f3409f843300fa011402c802527a6489a052c3ed02023f34289813f01ee53149e3950080cb00240aa81011f9a03dc00f80190056055c07894b921c6021486e813f0866116422590e921be144c1f694c50f6a20ec9c8400980b203dc012801f00323e0c01a806521d202940fd90e3088e06f4801834f0012053c09690e101e252e404290dd089613f486f804929ba03cc23b81752a3104b60de8009029e07ec8718f83025a13f486e83290092010c86f8f3b08920394a734329804a3e0c801800903f6438c09684fd21ba4394a94834f00ca43a422380a5006a01640168785244a0ca403e80eb2a1e3bec205c4772a090ca67c18025037a400c00481fb21c604b427e90dd21ca029403290e9088e01641a780350ef248a4a938efb01164904325412d80120d3c0de900300ca43a40fd90e3088e02947c1803500b203dc012802b065204b40ba807d1df6439445f81852a4e11dc79d90dd008647fc3c287a9105a102c08b4329837a00240a7834f00ca43a40fd90e3088e02947c1805901ee009400f801901e604540248043000e002c3d490df1e761e5441880e5010a112486e95092a3e1012004c34f2006019487481fb21c6111c0528f8300b2411c0b7832921c217043cb90dd09fa00223cbc5c1200605bc07b91ab0b82400c0b78447006a01643cb844921be46c6024922a8f2f43942e0900302de111c016950f105611dc77d808b0146132e3cb885309990ca67c19003208e05bc1a7806521d207ec8718447014a00d402c80f7005a132c77d808b26f211448d8878501e64894194950ea6f30d3c03290e903f6438c22380a51f06016407b937889973e0c801904702de0d3c03290e903f6438c22380a500b203dc2659379a1ba13f407991b18092010c8ced4f921bd132e07791b0869f06f40fd90e31f0600b41a784fd21ba4394265904701be035c8708efb08a220aa265c0cd004a053ca5c952709950d3e1a790df019a06f403290e903f6438c22380a51f0603dc00f8019233a02140968151029e434c823872501be03442a790e11e76143425890e6a33b06f4437834f21be400c03290e903f6438c22380a51f060094015845121ba0fb48ce8efb299220dc9bc939190d2108a9bcc1fb21c606f41a790df0a1a439c2588f3b01a24d5e0c49046a33b033c9ce8f3b0f4620dc258841f0a1a439a437d0e101be0354823864b830a3cea1a7c1fb21c63e0c016834f0c1b13f486e90e50892542c415848d099753a477d434f837a400c0528f8301ee0d3c08a8097025a411c0c2844b0c190d3e06681bd00ca43a40fd90e3088e029400f80190f5a21c41a790dd089202140a8814f21a6411c392953d0aa50d3e80181fb21c63e0c1a79047233a53c21a7c7a9107a06f430790e7019a07ec8718025029e539c22590e101b616ec77d9447099506f603290e903f6438c22380a51f06016407b8fcd008a06f41a790dd09fa03cc9ab85110a26439c30790de869f06f47e6806521d207ec8718447014a3e0c07b864b069e411c9ab844710de4e449bc486f808a00d402c845121c2037c4375391a1ca111c01a8059005a543c4158477091a3bec87080d70b824edc9ec5379a1ca111c022803500b200b486f84492a1620ac2468efb21c2035c437c5c12455192e022803500b203dc01685110a26439c86f84490c1e12a43c480f321c2213c2a0950f08ee13321a7c025069e3bec0759202869f192c86f8449037a3f34022806521d207ec8718447014a3e0c01a805901ee00b443790d302b6539c06680e50f0a03cc79d9225069d21be86f8449088e00d402c80f7005a1c942a7950f082e17fc43790e124631234872486f808a036c9bc454f822a48c42a7464b837a3f34022806521d207ec8718447014a3e0c02c80f7004a00b4325886f27621ec43d787a5022a4394a938efb27a64384228848d2a1d46c6012938a90df3f344378065083a00ac8d882110c661b6c36c810a94c70ccc869486fa16a496419e916290d3187c31095148c97111c01a805901ee00b403e80cd01d603949db80f31df63cec3c9834faa1e0224194c477014506f67e6804500ca43a40fd90e3088e02947c1803500b200ac19490df0a260d3c82381bd21ba192c06680eb01ca4edc3bc8efb1e761e7441b9397084a0a64310953a837b07ec871851300ca43a422380a51f0613f41f681bd212e1804204882d10d2541c2a7464b80ca43a40fd90e3088e02947c18059005a298c87094b908a2056c869872521ca1234a8784150a9e17fc325886ea717123c0574a6380ca43a40fd90e3014a298c7c152279df6480ea9390e494c7))))) (q (q (q (ReplayFast.packedGroup 6 0x247e69003009201940808f83006a01644324201809201940048fcd02023e0c01a9003000a01ec02c80250402109420f862107da43a486e8239047e425c869815723fe1e1c3d487d3297e0c540ba8efa82af001403d802501aa033c0ab420180123f34801808d009201940808f83006a001403d805901ee009441c88370ee61de41f680d5019e43740abd0e127163bea032c0091f9a04047c1800500fe020c0a290e30266157a004c00500fe020c004850900ca04fc095406580120014041850900fe0194095c55f21c5048e14b811682074f342184065a006002428890e70a26437c00284a921c2110c25b8f3b0c1e0114090805901ee3cb43ce87b30f12048c01b9097046e08b492c40098012411c032810321a5019603290e3027e03dc09287b702ae202c03290e3027e00248238121000a01fc02c812b1e76062c86d833306a20d5417b872521d208e484b8301023e3e0a095c0b70255055e40587d900ca438c09f8009208e001402c818d031e3cec86d833306aa1c948748233047242d484b81c127e104b60028083005a13f4a87923121b904ae1ea81a280cb002482380650bca4b940024105a9763bea081d163000a08c485a8237212e070411f90e900ca016419e81030f6e1f649eb93f12339040e07b812a80cb0024823800501ee43840328139027a3e0c8698231216a040c8b1833d0255040e002823f21d208dc84b8231216a020c01687b70fa6040c86e860128be0bdc62d410398b6104c20b83190d32185a032c157005a04b47c18103020a02948018045000a01ec02c80f7004a388c713806521ba04943da87af0f3e47fca2b93d31e5a00dc86f8efb22c202bc79d9097097212d424c81f984f61a1a032c157008a016407b80652955055e016812d1f06040c08280a5000a01ec02c80f7004a036c06a8efb1e764584a77826108ee04943db87b10fa620b40ab90b5045a08cc84b90e921ca549c86e8601080e00540ef415781ee389c06a8f3b01b63bec711812d1f0604943da883b0f6e1f4c002807b004a4584130807f00b24394a9390dd02ae437c25c81f9212e4dac17b811e82af0fb4a80412d806a01140028059005a04b43e8815700ca47fc86e844521d208cc11c823f216a425c86981c1060207842ff952c82af035479d80db1df6017c09687d110760024823800500f603dc01281250f6e202c0c590db21ca549c86e8157216a08c4531820082af001403d802522c209847118e2702ae425c11c81f921d212e4a6990de82af001403d8059004a070418a81df21a618040ab4329800a01ec0128e231c4e45840fc90e4862b0c049b5826122c108060028083046208b411990d3212e43a4180835321c646848724157847e43a2004c009200504b63da879081d348c4209400981ee524c3da883b23ce3cec00490e101d2017c0ab812d21b906f60e0820082af12c4a7690e681d300248708045027603dca4987b523ce3cec02c812d21ba00e48ff843517050026022813b01ee524c3da80090f624894002808300b200b406f90e500ca4374a6f8efb0816104a032c039087a47fa004c00500f60164012802d02de05c47c18efb21ca040c0829203015e4374248803921c2037c05291fe800b0194823800920060014871815902ae03a479d81011f9a479c284855e800b019482380e91e76034400290e1001204047e6813b2006011402c802d21ca4f6c86e8039087e21920abc065208e03a479d80d1000a438400481011f9a04ec022805901ee112c22b845121be438c86e94c527ea1ed2074c00521c203a40ab8efb292253ba0abc009000a438400c90e302ae43740808fcd00ca411c09d9003008a016407b80d702e206f40d693f50f6a5314a9e90de8033007c00c815908ae02120dec15721ba00e400481011f9a0194823813b008a01643e287c70f124fd421990e302b2539a0abc00521c204b601693db21c900160329047001204047e69003020a040c02c8025005a02940728efb02ae00e486e800501c6480a002c157000a04b4874802d0012040c08280a500ca411c06f900300563cec0de90df1e5a1e744148869084106f60ab803921ba00b4224841302ae00e486e80590012400c0808fcd00ca411c0168103020a0294072848882af00b40048103020a0294032904701be04047e6813b2006011402c87792452055c7968f3a82af00240808fcd00ca411c09d8045005a040c08280a501be01643bc815721be400c0728efb003e006407181bd21c605640fdc44d010906f607b8059001204047e68065208e00b40818105014a04ec02280df0ef2055c86f87af024a14448bc4157801204047e680f700ca411c09d90030f5e48a441b812d21d201640168103020a02940728efb01be007c00c802b298a21a487181591e5a3cec071808508a643741f68420825b00b40048103020a0294032904701be04047e6813b008a016407b81570ef21ebc096812521be1424a6290e302b2544a0abc02d007200dc86e8613212d04b622780f700b2002480181011f9a0194823802d0206041405280e51df6037c09d801f005648a43d78123295a49648d28f2d01c63cea052c433088a10dc87480a521bd03960b8803301be04eca7040a59c46389c21e844321ba04b4871406580120414081801f005a388c713815500ca438405294e7109a3bec0728445087a) (ReplayFast.packedGroup 6 0x7148d7450b807e467a265c6b501960b2225bc3ad282a2352259c247075a0d9214bc2ef052d129e0f692c7092e50ca252c1630ad9126690a836a891315b4210c85f0ec5102e32d866122fd100622d856287eb303462783ab16b10fbe11d921886cf110c070877886a703bc05a434f808a04fc3c4434583de4c540f8432d843e18040e081de865316cc29a43158cea1302163c6b5097d0afe0a5878883d3046408f802529ce07a48b042ad807220bc3c4800b080908b68b584cc840b19fc34284c4829f3eec0a78fd5040a08b47a3843f1fb610cc45b4205829e3f5421f8fdb087a08147ec422d829e3f5421f8fdb087a3f64102814f1faa10f47ec84331fba08b49e08ec6845b053c7ea82ad1f8a03ec03184351fae10f47ec805f011618443cd822c855b053c7ea843f1fb605740a78fd5087e3f6c2198562840b175c7ee401982b2006408c414f829e3f5c21b8fd908723f6c2f18204855719c433f828e85531fb43e34205829e3f5c21d8fe1086e3f6421c8fdb086608147ee92c529b508160a78fd7086e08147ec422d895a490479340f181e2137a0a7c22d2a160fcc219814f29be3f720a7c47707e610cc7ec84431fb611147f086c50a4e3b1c7ee82a9029e17642ac414f9e8e110c7ed843300c6017c2918fdf23423f140a785bf1f7615d4a9842a988863f6c6cb8d9502b20c5a14bc2ed006108b6a858205891a3f720abc1c5274d053e0b88fba825b053c911412b85d20d043fe836482474a4417292e8822f0b1c33f82be822b1a5ca2d41098da61d4a083d1a70e06041633b875282070f8419140e986fa0d9a05fc0a90163094c04c40a582223e6a032c249116901668ff886d0aa10026209950b07ea12ea002c005010601fc0588509025602c40048fcd02023e0c8018005010600b40328059025a543c2a090e108ee43944158efb01b6132ca9840658872029486f4059816201940048fcd02023e0c02c80f7017e437c024850d21ce03a407994a70c56411a074c0091f9a04047c1900302de4d5a05fc06500123f340808f83006a400c02c80bf127202fc002806500123f340808f8300b203dc25684b721c2439c2dd80e9022a03cc3d6804710e242d42a982310466434c39290e881d300247e681011f06400c0b78185208d02fe0048fcd10de00b4002808301621424a7d8efb00123f3430790e70a16143c218861f0d5a01940808f83020e016407b80250056388c71384a5095a3cec05f90e901d208dc1168297230a434c08181150d0e1c9436587a904f60c8c42881f50bfe1922074c0b100123f3430790e70a1e142c05f90e901a2411c002806502023e0c02c80f7212e03a411890d30e4a0c0409140e9800a0f9c12040bf805a00247e69003011a014c002808301621424218861f00ca04047c1803500b203dc7128e211c46389c1198239047e18b485a909721a64fb40e083010dd6045c0ab87a30f52437491487d50ee21f4405f820507de517c15682a9065a180ca0440b180ca00247e681011f0600d4002808300b203dc08290df014a02c48748233047208fc15590b5212e434c8718047060203a408b87a90f5a47fc438860f0a9a439c2dd90e121ca530477d84ad019e3cea074c005016243a411990b5008e041486f82ab21c6029403280091f9a04047c180352006020c02c802d0c1a12cca8787851df611dc91295308163041486f80a500ca00247e681011f0600d480180050106016407b802d0162438c08490dd062a03a411b822d21a642d439280470a9e1834a87878508ee4394912953281d3042486e83150162438c08290df014a01940048fcd02023e0c01a9003000a020c02c802d212e03a4306950f08ee439424b8efb2a621e4c3d38789297e011c8698231216903a608490dd062a02c4871810521be029403280091f9a04047c18035000a020c02c80f7005a04542a787a90f5a1c9443890d30a9a08c485a804723fe183c87385bb01d2438218ac0091f9a04047c19003000a01ec0128175244d04260048fcd026602c487180091f9a04047c184fd07f618ec08290df000a020c016810902061b2c641872521a608dc84b861b0c0231f2084c0b121c600247e681011f060014118822d21a6425c141872506022e52058c1050556437a052c0091f9a02948748447289a438a052c02d00123f340848107014a438402f806502023e0c801800500f6016407b8025046608e411f90b5212e434c18082ab21c604b408b87a90f2a1f449b5945f04c21004a98843f1df6437424780b085570024a268fcc820b00247e6800500fe020c0168e231c4e041421c84350876438c86e90e90d8a157c29593ec820b01940048fcd02023e0c8018005004a041485a822d046643a4155816f02ea411c8728efb16fe0d1487042ab80123f340808f8300ca001408290b5045a425c11890d3200652fc0048fcd02023e0c02c80650f521eac40587d10f4620dc0028105216a08c4869822d212e0c0411990e9084a107c00a81e1040318f41ab4105809208040828f3a852f00247e681011f06400c0ba83291df5041603280091f9a04047c180352006001403f808300b2064c099818521ce411c0b790e5020a47fc3e381ad0b7216f42ad90e2820b411c002807b004a037c06b810521c108060048fcd2006023414b80d1208e061c86d82ab040202fc00a93ea852f)) (q (ReplayFast.packedGroup 6 0x4882a2cc76919f1515e41e8808a8a720f4266544d915e21dc2b4480f81961ad445f868505891c8e27281110de20b9c0b1837d0e4615bc3368669101e0daaa24c67f0525511e2c7857aa86f21642815383a70646daa06c8c722aa4534a065433a36e1d1c3498ab10716289aa15c63d0c1d4a8699c92a12831509e31e9332a8371a9431351ab870a46aaa0ac1631509502e95388cc914b09241b5472385ce1bc443b887d10f621643fa91bb0a060c1c1b587230cd62292a04cc3d28071d1c1c28a80a7ff0e143a352a78e1a150c2718863111a146c9538fe4a7f71bc427185430e1a3964457534987064d22992d325236d4fd636785f70a160c829f8c0af05194fbe342847308ea2814018514988de45229f6c041007a3b1a0f3c41303cd4c862d484ed0e7a4c848e553eb82de3e6a27cd10f1ca21ba417193ab09ee13e48858f952a16533429c53e9807e00f419348358b564c4238fc71f2835182e1a184030de220d442c860b232a074c3928283021a141a9f2c42f0e421ab494a53dd885e4a528eac41d098928268ea8a08a7b71a6c8cf52998b2e4a629ecc0cb022d46ae3a391ab118d4f5e43d8a08a7a713949d553d18d461a9434385f927ed4f3e2c08752a79b22bc9e5d1dd26254eae39993aaa77b165c3a153b98d52471a9d7d3ff118d4ea640893a8a7571af436488af23764ea646d940ca20347a488088d88d7b19ac35e53a7816e0ac29d2cb7f11b14e762298562a72f1b4429e5391a1c223327eec5af078a3f728f9c71f0b6a47ca9c5c465093d106e228841aa5ab074c38092d4a6ff16dc9884ecd83023b329bcc42d25294dae3879406a6d31aac31953278d3e000c9935117a22e1d4489d5365a216443c229841a93c31c7c35989e0a6af1a5c30e52cb8b6e149a4f0c5b52595104e020803f0c39079e0f384128e5f1bc442c888d0e5e1cac31d86bf13c218523f3c4e50fcd439e27190e6a66f138c86953358a863f94998d29f09fd467e0f693c9233e425a990c869263b1a04374527f85d21bdc93f5315888e0162980c4d90bd521a61768868a5ff16847dd44f3805200bc27984730b9213d2963c6f70e62138c884527f89c649fa962c1751dd54b0e088896aa5831ad4260529f8c760fec30a4fbb89b23eea949c3c1127149fe38d8844a357453443984e502c646aa92cc16f0a05490627685a50bb25062919c04f00a218e2918c6850521489e38782e521c1488e34d8618a43348642f085dd211148668a085e9212546be17291aea4171a6430a5203806a00e428251098be244228d4d1a90239479e23791e6a3f311bc45f51e78b3615da8edc10d0a05030606080f4909321249a251d189fe46ce42d88a4a35f391c8704411805e10444614fe58de23f928d5c56f0cda0da27a3c6f11e8d469e27192fea2031bc488051a58d6a47428cfc3fb021a14127f2c70d1fc9467606f87fca30b22ec1fd885709fd1966040807f0cb113ce2cd84f2a2f3166ca154fd789323f5a8b5c8730add40460b79010a2c74394895c8111c4f15bc33488ae85bf07b485a802905bd38861268e271c42143c14751098e2e22ba880c5f10e162dfa3bbc7d30eed43a6355871d0c69439e2a18502a1cb1cdc43b887d115e46ec335836ca1c31bc4a0550df807e00ec1464413a792104c30b50d38e1a4c0285ac52325f6104e22a8412a12f1c14990504f8e1e4cc2823c09f0d2a09c2804c25105d60e641ba5003a84e21d41ba4fe19a2e3f7e682863d1a193f761bb867f0d0a1d9436c857a9fb717c43c64fd789ca3f56230856e9f9b02540574fc5a4520d9a7ddc465117d3e1e338867d09390416082837483cf079c0184b8391862e0c20948a38782228a7a3c70d0a861caa793d04f1f0e05bc804442d80a210b40184efb8cfa15ea763d1091f2213f48804e27852653bc08b4e2589ca15ba710c29329de4ca26cbc04d0096068266cc44f185131f699a8bba985350dc32b86149707230c041845503de185a5bfc73509ca22b2531c59b285124e62d080cb033d230e30e943703dd22fe35a91f89167095c43cc3c106ed19be230866f113e46ec43c88c491634924275859725262362455c6cb2805228e12b91a690e3030c25e46098d161bd4304486f88d215da434c6e705de476c2bd44f389e611cc2b940ff85d2092446c80ff22fa0db2432cc2114ca058c64348518c7a482a3f0c68d18b91ef6013824f05bd159e04f83871de10fc63f088d283fb4a7c8e34169a7f6483c45840ff91ba236c44f87ff115e024419f80ff0ace0fc40fe87750f7a05a2426c3490e1e1ca241dc22327b920be2d9912a90571a6498e48298d3a4d9240ec59525810fde02883f6896f1c5425b44a78e0a129a40dc6f725851ff607e92328fdf30a4a2c412f80e604ba11fc23f27951af633186bc8fcf1bec8d947b9806a230a259c2e9096504b6026812c8f6f050ca5f47ad81aa3cb23d3c0d910391e6e22094d285bb086416e4203843e080a3cbc70b24fd041e1cd8106817f11ac05f47918b9a5362362c2392749192e11994ac8c9311bc2bc463184324daa316c67319b118ae0b8881a8c2708d49b4461181aa4dfa268c0e109a1183e38888b28c1b04e43c846038e2222aa107c22f041d15d639b88a28abf034c16994a10fcd154e04994d08a9f1124a24452b88a651da293c71d0fdd148e38292c68a1f) (ReplayFast.packedGroup 6 0x5dc53f8cd285df06c41e58c3d0aba1ce438193cf0776103c17788da881f1c3c8ab42ef9502223442c88d922fa32d44f08fe505de104c4fc8ae719664c84390840e85df23648be8cb505de2b9a4f0c8d922fa32d431d89e125f62b9a4f0c8d922fa32d4174870f15ce2d1c8bf857502ee29fc177c75513c20bbc6594b0585d22e6458284e502c6458c2ba4a2f964228bc6788b04a1cf236472fc77b257133f61a4811106fa0c1a67bc24905d21c3c37884e3115e20442ba836502ee488265bc1fd0cce1d2a5fcc72127b906be2f985f5035e37923a5c74b06c92e8e5a3927f19d92e869c1865d0cc64ebc8db49e183620ea44f08cf895d31fd41824a8386fe1af20d8c1b117ed29fe37890e683634d3c3b48cf7269e2ba429381b10e622a0c1ca839306f21bc4a1988cd17421fd4378834905ca489c18385f1022229fa574c6f103622a0c1c98395269e1da49b29433119a161c39881b115060e4c1bc83db17421c3c1a491ae95074d3c0d88a83265e1b6c98885b7269d2a0e0d8934f0ed21c3c3788cfd297e4fbc2c38a830e6250cc9e18bf915d20dcc8a9867f05c61b6c3b2858f196d2ba63988b991cbe2b7a541cae917462a0c08883871f394fbe0d8934f22a61b6c41a53c38b624d3a9b2c5ab269d4d4633488731c494d3e67c81b1229606c43b7934f072e52fc9a89364a7734774272856f0cd22dfa9d2d3f300114d965d08ae715022d1c1c3811107623e529a8c39723f94d3e3b781b125eb0e5c97a532b95ce027c5404e5f8712460c72f94aaa63717bc97492b8a6270d24172838b269d49fe65385ef2749461e21483f8a2af329c5a35101809a012c0cc5097a6a22332710c39325e933f697a81b0994f0ec49dc4c3f85ae30fa207d2fb05be42d429181ed04a6103c8b9915700f64fc231bc6152a1618da27cc69f194d06c627c9459036113e627c8bf699e30df435e44f98de230f438484f9199e13941d682e90e6e06c439c8cfd0bee1c0434b9101299233c42cb8cb30d5a169c3909339085e193494a8639005e055c0e591870c3933f63788c3d0e1213e46678ced09ca0ba439b85ef115e21dc40883ad21fe2a0227cc4f917ed33ce43484ed89da4c6a668c4690b024f3c368857289f313e461e86bd06fa2a0235ec349075a0ba4384873727521af491344f989f233445d04cd3a31a2e42668c1b10e020e849e78cd319a200a629190b525f607b48b9802900f608f49f84cd383620e8438093cf0d2e334429190b503da329c16f950b005a00bc33f835ba52a1b6c455909706b60462668cae7231a156461e83ad05d21c2439b8a81196632d4668881089f330f41d681b117421c0c1d084f9279e27864f088dd0f3233b4636927519e132d61c084b293c347a467844f9987a0eb40d887390e060e849e784f915ce1a7c5408ca705de278417487090e6e32cc5a3922104921aa48bf817711690bbe2fc872109da1ba417682ef13f24fbc8e54ca785ae388227cc1b10e060e849e78c3d075a0ba438481b10e721bc45408381275613842718cb30e420eb41c084f90a7e33b4636840326c91ffe12384b6867f07fc40887ff067d2fe627284e3194d27862ac85ef1cd6150c657477582221e34a5d45a78b66032c5fc41b197ee06c467b41af8eea06ba0d8c5a7187a06c493f8cb513c21564174870f0e6e1bc467988cd1966138c2a188af0b0e3a5a65bc8cd118e22bc43993128a3b1c3c2a18f47066614720d8cbf724fe1bc438783ad19fa32dc66941af8f8e06bc02d81b0996f32dc27282e90e6e233446388af10e619a4a0a8e24a4ff2fdca068cf70de21cdc174870f0ab233cc46688c710b2453454083851966138c2a193fb115e0f843358ddf23d749644494cf38de2500a65bd3ff150932d61d58b4697eb10bc5fa4cb186561ca25fcc6b5267210bc8a78205097a1194162845927852fd639085a909da14f4299863317db04c42004a4d902e0db238fd17d0ef64cac1b245a7987a2fb452685a717ee2a0467b838524fe32ca2d3c4ed0e3e169c77d4a4da8021cdc3788a4d0e1e0ba4a06855917f233f465a8bf519e52fe665b82e90e1e1cdc3788bf9070a49fc20591ed19612fe62ac8a6b14fe2fd66689460949b2fe45268bfb17ea47ac9ff540da3961694234858ca8130e14a0693fea8031dbc9a4c5af0a4d32de5428cb723570e1493f4e6fa6d64bf2668c6f1297130fe126940097db495437885871cde53145f684e523561c3c457881110ee233466890ff281230fa87fc16318653346a048a82986752041b64beda98a161c6688c3314f22fb49a4838515be44441cf83db17320d2487f54c58de2533ca6291ab97f229348d58bc4a99f30cc1748beca993484c9e688db0cc622ba9a4c24707064d249078364a98b0ba461e54bf823a434e1799152865f22bc869832f1e8d52ee3f88306a973138c2a18e6b115d49d63789274a95b08cc10948758b5221d4a0b53838e6222b445788d9119a4e0a963c88d258e0cac7a354aba6d6231a924c85b0a05217e454885f24914f3639a875b11b64f3446c54a7885e14d299ac4e326694a7e44688590de2141c94f8726a66739641f08dde8fef076c99987f706154f3e34e93cea9370b9c12381db06d6526c18554a383ea52860ed83871ee952463a88e96a8b71c34910517f875e1aa4124917ea4431bc427185430f1a))) (q (q (ReplayFast.packedGroup 6 0xe0404f84b71026204433288470fbe223423f91650c021c9a0e1ca6509d20eb438782e917120d241be81c322fe2b4427c8b3288171a949fb40ff8eda27dc07f84e90e064f3c2598697082617dc20587390c1611bc2d684ed25f600a485a852308aa1ab421593a489db27dc2a386f1075a0ba451584ed11b6236442c917d0d7a0db42ba82430b3113b649483ad0eaa484c8f48595030613b456c460b8bee13a438782e922fe18dc12182df0b33469455144b389d203fc38193cf08161db44fb85470de21c3c17487370966166446d88d910b222348be872b0c161af4470460b89d20eb4174836d0aea1984397860b159a2d1c596472f95da2d1c5a646bd82ee4e4c27085028b3311bc38189f70e720eb43aa870f238e484c8f48ca70d4616540c18cb7264e252459b894709d912ce37883ad0e1e0ba42cc93aa81ff102c07f84e90e024f3c34b876d13ee151c2598c6d168e1af451886a90e5d1af6387837d16121aa41248ca7116a236c0bb929e81ff102c27491910eda27dc2a386f1075a1c3c1748737096631b45a380ff2726463427086bd150e2e8c52d46bd86fa05cc40e8b92896713a438782e922fe1af458484f91565102e3b6873909d212cc38193cf08161a5c4fb8413048e1d5431b8381120a11bc2d6872f0d524f44518825504b213d2397c3ad0e1e471c46d8859111a46344f98a708c6f151c37884e9075a1d5438782e9275212dc446929f0e5e1a94393810d0686060c31d83230db618da205c24713ee151c378870f05d21cdc205838111c32a1c52d8ba30b3313849c9440b93ee151c37884e9075a1d5438782e92752102c25b93ab111a1a94271872b0e4e060c31d933918ca182c65d44b38eda27dc2a386f1075a1c3c1748bf709664ea435e93ab2376223427188e10e4e18ec2cc440f8e72103a519d17f1665070e3798a3b14662ba49d440ff8de20eb4387873703860d2435e837d120623fc5438a5b146217bc34686a901fe329a0e1c3ad0e1e0ba439b8b0917022ea44ae89610386329a65bd18d15b11b2639b86f109ca1b22244c36d0cce19b42444c6d97ee2acc1be8a2a97ef0dec1c08a4294770dec1c08a3a89f30eec27c4b4781960eec16b86b5265114ee0dd853a9507107430144e9950613a41bc8c9f15cf1c3c37684e6955b032c1614a8389d20e8454186f31711169e1dd85a695070e842748b8907460de41d682e90e1e4ea444687f509d20d2442683050c76074c8e28ad11467076c64949e182c63f52425c1631c4d1dde217853c89d31d543bb84e90edd1dde27481b10e1e1bc42a38379075a0ba49d4888d0e4e18ec9d584e309ca1af41d183a10b3223648be84b3155a463455745998eaa47a45c99339030513a61bc86f10b320eb438782e909d21db49e98ce28b331c3c27344f38de20ba467e44e98de20de41d6870f05d21db49d584e309ce331c38783790de2139c3b6859909d20e7c57b8247096e1a949208d0c89d31c3c1bc86f115ce139e17483ad08161d1442589e080f701ecaa1424b870228ca0e1c5ef0de2237446d88d90f3222bc8be9195268e13a4273836d0c8a070c0ee824b0eed05b63aa816d09e60eb4174870f0de2338ca048a7a89e71d540b6918d09e60eb417487330e1e1bc45418bb9198e0d242718f47117622e445691550cc6471a541c3ad05d21c3c3788a831726138c99693aa89e727dc3aa816d231a2d1c8c683ad05d21ccc38786f1198e28545098a9509c6150c9d5838115ee45e463b8ba31a0a13cc85a4ba38bde100c8e84b4793ee0ba41d6870f0de2166c5a38ba109c631945388691070a32da5a3c70f0de248342708ba095cf2ee435e837d15290a5e14b927280cb1aa40324aa18b3a4c620b6c16d154231443878c35189e4ef46154aa193ee2a8462883b107522b9a582c13303392b9e59281bb12712a860b689f718a21c3c3788c35189e139446a874305c64b842c781bb1542119497f84d925662c946258ca723da236c344868b0d262164622919f15892a8660b9261118e45546538b250a770eec49c416d82da14ec4fb4a81a99a14da29dca81076e14ec342837295030edc2cd81bb1b2e434ca14819d00e604d2517c3b714c505b64fb8a2f02da314228fc59b248105b61d8870f0de2313c592859b1502305c93088cd10c622340b68c2b09c6150c9638f4718960ccc357851f08de032c8ea416d964a166c0b685dd23f12a062cd8fba945f31448bc870f0de2313c60b869124c21f948f688c70b1e312c8aa8ca7164a11bc9208c2b077622fc2a185dd0bc644a2513c6a90d2607f24fbc1b117ed27ce378933493c3102c0fe48d589ca2e82425c8c70cce453446a46c9a1ca44ac87f44ed8b52120639e886905dd07563789312836307540d883bf19f1103e35a932683ab06c41db81d487fb099c0bf8a2685df17e427641d58aba30f40ea82ef0e661c3c0d883a90de20f2c1e983bb081e23648be8a8119e232d458287030ea616141fe846315422b7c0b1857488c707b4291849705190ff6174870f0de22e8c66741d585d21ccc38786f10d121a7c34b869d15ce2a041c08cb5048e204c8dd8799108e1f7c4f989f718da33b49959165208e17bc8ca864308060ff40ea86c9090211fc27480e108c61dc442584d285df30f4174870f03620bbc1dd840f145e236c354824922fe216445a8a8106fa) (ReplayFast.packedGroup 6 0x13cc54743bd86b617c401484a70de21c3c27681b10ab2151c74b87690b0e1634234856f09661c1434c83bd1d3e46b445d885709fe0fec1df8e6b07564d246148b530b5e113c3bb43bd8d321c143b485f10c760ef4686456f8d92330a25bc3bf10690ef638e86ab0c6a185c0ab83bd10690d6e01486f10e1e0ba439b88ad117613b40d885470e560d241ad876917710d6e38780290e6e0ba437888ad10c2129c27685590362151c45d872b235a18ec3c688550a361da427f83fb115e21dc2b78a9506b61cbc38284b70c361a64249800f0b1a433c1df833122511cbe7ef8cdb0d931aac38e83bf0b5e1d922b7c5ff1fbe2a54355871d06b60efc3b285af19c5146e3b48cc689db1dac01444b38cd217bc01492510d561c74259858f254e21dc45385af19b512ce92883bf0a4d124e355871d26d218d420e81570a36163c98644898c7a2ea21adc59102c64c8a014c02909c613b20d7c58102cb1a7424940298de203fc38782e90e6e00a44578489119a06ba014c4b306b6129c0b285590362151c3b78e970ea239643a786f101fe1c3c54b84f307022eec57c8029230a148a259c5ef01fe341a1adc4a702ca15640d885470ede3a5c3a88e590e9a1d3c33484ed01fe1c3c2c0835b0966104c43b88a713e229f42798381173e0a5c572435b82ca06c42a384a70ab21dbc74b85810cd217bc27680ff06b633748ee88a6891303fc2448d1a8a3b1c1425b448982ca06c42a3870f0e6e0ba407f851d0912341c3808697096d147617486f10e6e1c3c45684ed02ca06c41adc5470de21c3c45d872b069203fc5dd870307424f3c45d886101fe1c3c1748ce5152e164428e835a89db129c07f8cc8896f151c37888ad096d059625380ff02ca138c66441658de203fc38782e90e6e059436484ed119a231c42c888d115e4534901856f0a863d1c7f284ff069a0d2c22088b50cd616e42ee85d90bc23a2c3978dde916b19ac90185b91d2e178c2f38e8f1bca1cbe06f8661122648aa330c38523d515be37880ff02ca1b2427688c7229a129c53b838509f214ec59e4165a2f205920d7d3ff152d059625386f101fe1c3c1748737109a1b243a0872f09da162c46688c710b222bc439914d240619ac0b28cad14fa150c1c28e9706d6179c92c8de482cb19a42dc86f101fe1c3c17486610ade244c0b38165037606ba397c6f10e1e03fc253884d0e6e0ba498d872f195a29f466e854327fe13cc34c88cd173e1c14447c859111a27ca426c4e509c632b231bc63725711f8634b84128f7b1ab45fa46378c7a18da3bbc0cb229d124e1d08492894f46342d480ff094e3392279c6f10e1e0d24279940f0e55129e253872f85d21c3c37886610d7b03fc54b459987562c2a253c0ff0e1e0ba439b86c903621cbc2c284a70ede03fc38782e90e6e0454380869706f20f6c1d183a10b32391c1a486bc8e5f1b243b781b10e1e03fc174869d0e5e03fc38782e916b62a5c1d5835a8e5f1bc439b8a9702c64ee445d91ad0eee1cbc683477789ca12cc43b856f0e0219a42cc472f8c7a169c68746c981fe1db468d46bd94922e1455c8163048e3f5a330c16309ca1cdc9ff88cd118e4d444574637a50646b2305d289235912ce34b87010a8e1bc442c888d096516a61df85b08b33151c27286f116fe12da2bac70f06920dfc9b9872a89f30ba444744eda4c231e2274c59d260112de3c688bb10aa12ce99891ac894f13942a38d0709131bc45d18c78890303e49cc42df8e421dda014c1ed25f6148c16f80290f7a18eca85867f049a1ca494a8343115503d606180f488ff16348a444638b721dba0b6c73d234903fe0b685b901fe1572215c6f116fd03a60b180e882db118c0b683ad0e1e0ba437888d5085505b607f84e906be05b4231c0ff193e29941c28ae6885703fc1d6870f05d20d6c54a440b8e6e1aa4124889e838716cca0c41838de6213207fc1830eda1c3c07f8a65075a0ba464781630b2645b424440ff830603fc64341838e1e1bc43b689f70386151c07f84e913d6279c53d842b17361c0c2058ae3276616140c18cd7052f129c0f6846304a650d41f2829683071c3c37889f7038603fc2058ae300061ce49df85ef0e1e1bc40e18547075a1d5439b8b41194e33dc46e88db19522264446885103061c9a205c70f0de2070c2a383ad0eaa0ba41238cb5070220449d584b7111a138c35287271952060ea12818283870ba439b81c286b7058c36441c38b261394a6440ff81fe1db427483ad0eaa323c4df89c114ca46440e1870106b6151464085a908162e2424093f7005247a456888d922fa32d2205c697075a1c3c17483490de60df49d487f5111a0c1496a884c86b713a407f8a652322070c34b842b1712102c1c08ad100520b7c85a81ed0a4613e433f824f005a0fcc1ad440b81fe29942158b89075a13a43b6919103861c042fb89c1137e1ce43aa870f05d245fc59983bb09f2443c5688559048e16a4679840b096d10ae1d6870f05d20d24379837d0e5622349d441c381fe324c37789c1137e1db464784e9075a1d5438787e103861c0c215853f0a8a32042d4848127ee47a431e928523a61074848442b81fe1db46478a6518ba1f8437785ef09d21c3c174873708562b4427c8b330d5209248bf8ca7116a237446d88df02e6227c457877f0b8a1174270944688571bbc3878247196a)) (q (ReplayFast.packedGroup 6 0x1f9495685c310b2218c44680df125246b439586430c8a0d341999337243a21844cb426f867603fc46b87090e861bac4248b190d160c3423b86d304de27dc27093f90ff223343f292ad0b86216444683a90762037c49491ad0e56190c322834d243a0c4ca0b87bd18950c4e4f185a7127d09be13783130da20c3432f833b01fe235c38487430dd6212458c868b25721f9446383a9076245543ad8c350d464bc4a1c8bf9167d09be46b884904de397c45d426f8b3e1b44186865f0676235c38487430dd6212458c8705147a1c9c395863b04de153c36592b9118e45543ad86a30c66337a137c33b069a212432286430c76167c46b868b061a11dc38487330dd62c7c300826f21620c747da84fb151d09be01c830d0676235c38487430da2197c4f4834d0b3e11dc2ab84d5106a2cb407080db04dd20d601c830d0676235c38487430da2197c4f4834d0b72511406b826f8da20c3432f833b01fe235c38487430dd6212458c868b0d964ae43f288cf118e0ea43ef91550eb6199c1378835256e30d226ac5b90f121f1442781b309aa2cb62f185e721112c7e2dc91350bce178c83c913101be2c3e91d84d4947b0cec46b88490d161c2438286eb0da21b2c29f85330a9e28f43928b0f0c0e44e444491d922aa4334198875e961f1a2c39984f7151f4c6c19587e4947b0cec42486eb0e52440c27e86011f260c7485346cd86761c0c36986cc941330e407f8bf091af0cec38186d310c20c62458c87325551f9e4308b1f01fe2c3a366c86114790c363aa8703061a1dba270c54713ed0c360dd830d09c1192623088b089c30cec38484e10c92317464391c90ebe1d6c1d489391471192619d88490d161c2437586cb16321d0c66f8c6b2572100c46788cd118e1e648aa86070eb618ec35192a7267232a2270c33b0e12212438186d10d96338c64f8c770fce4a64504853f198e1a942cf931f0a650c3619d87030da621841868319989e03fc606430d8da22a3c3688849067619242cd81bb0b721c2437592b9119e23344638799111a45543ad86a9167a0c342618a3909c22cb2186c5b90676212432186450e4a0c3490c910702920c4c18c83e522363ec4877803502fa240ca22430d86761c9442486450c861c1436886cf0d9a1b2c5d1905f06320c341f28f71207a414401a81450c02235c83c854f21012e8e0a480df24792cf6847913d0e561c9c06f81470c8648f2324c5d90c912c9e59d8aa116a52c66873920895d32cdc9788c2a959b16745734a3d984a03fc5f04a398d522cca3b0c5b314791b0613290dc8abb2c641d68b26867732743608ce10676163c3688ae08a430ebc59c433b8aba1d8446787991092231c8aa8acd18ea138431d8a392412342c46688630d8233843818d170e661bac365851f0d5a3314319871309c610743af931b0a420cec6054acd8d822b3467047618e062ba468b455d94721c0c2ae46c194721bac38186c112263132360cd17193a302c2728715075a0ba442283851525102e1d7840b238e1d84360856518652ba695c884894731b2c5748d1890ff03ec0a08a3890931c1443f8c0110fe1c144898c4705d221243758b3d1a121c541d694091511139e38a84e690ff21fc3828c92967b1b2c574c3bf26fd2b9e37586d125412b86237857a959b1b4432f4a8f8bba1922543c4690af528f699c81c314772fb416f475d8d5209241d783850eba147243fc91310fd24a601a80390a0d244e1c988e18da623561db9152916b17142e1814701be52da43fc70510fd22b6385928b0c1d229e0148c4490ff31140148bfe90c30edc1c9915290931c0c3828d048843165c21088a8906b2b8499c86ad289618ca419cc93193a18f464c47f98dee151c38492b08fa71ac425d47b3889a10c23a0c46f0eed197e2cd920c84ab1c4c32f416d84aa05b2397c2e50dfe22b2364c7090b26463a355c15d010a113422b84bc8cd70efc9884661819612fa32ec219243d004e3d987d70025039e22980410096039c1f7464788c21a5404f847d087a4d1231ac4e10806212230bd2490ff117d68c1838903b62ba446645f384ae481a159c60905664ae22bad22d0c5515ce34794268adf1b949fa451d8dee4ffa208c6990821146e2c99234825f01ac09744ff873e30fa177c73d05dd13ce37d934689db1c44a0d44e18df64652261c5ad23f112ce8b78085009612f2253c34309850bee37982fa82471be409144938c7a341a203c37d07022ae219fc2e9067e13e21adc87710fa22bc8dd866b06d506c61bd8afc80530d6c3a081b109c200a43b5840703c216342d58492852f0e7c14b449388d206c4270857a880f129c0d884e309ca32a21dec1cb04290d6e0d884e3094e146c01441e188de16bc2b941b18052129c378870f05d21cdc1ad874126360ef427681b10ab2151c2ba84b30cd617c432e85f30bea3a5c8db858d119a231c23b885910c622348a684ff235a1cac220863b0696101c41987d303c237fc24983850cc24cca249ca3d09262902259c6f10e6e22bc46693ff14850ef6378870f0e6e0ba41ad931b0e82129c27681b10ab2151c1de85f10cba17cc74b91b70b1a233423b8859111a13fc8d6872b08820d2c203883310fe191a1dec6f10e6e4c6c45788cd27fe46dc344851d150d0d6e01484a706b617c41de84ed036215642a38e970ed2161c1df93491766) (q (ReplayFast.packedGroup 6 0x164c2dc91fd06f20e5c68b87830df2482428d8d0b0b4e3312335d3030e5d18d639a83bf0b6e149c68585b1198a302c2b6c2e509d64422273c379072e0e4c1ca8d17176e2bd434986f90e890abe35382ae86d333d45498815101215b457a84e719c219ac6268163070a0da41d68c0a86d319ac6268b4716ae092440183688adb139c670866b189a058c3b68d170d2615b463a92ff16ae0ebc975923e8adb1bac43d838102c6118433789e10ada1d6431a466f848e0e0439a89e10d2a1b0c337466b902e47f433588168eeb1cd427286ff0ee9205e40a880915264bac5ab88171815206e349838d0e89205e8f888d90ef64bbc9858bb720122bd2273ca0f141a28bc8f3857f1a2e4bac5498c4d070a20542738c0a902b1dac68c48098eda345a401d20f0ff34bac3a347e787be47da3f2c89d18151ef62d88cc48f2f1194960475f822250da3a1c44b08611cf639e931d0af50cfe38c833e8e0b139495447038bde1a2c450924c8cab17e42fb86548dd70e0c3498247102a23440b187450d760daa157c3ab09f207fc92282ae8d9b08e40f8468d85e2096c1bb466b87be470a32fc1f106410956275859704a9197637f8111061519169ae811c8c871a4494846378d8e1afc1d7881722b518d636386b90cce196c3a5462389c233ec2a08cca8c17005401f803d0649182620e93868a97161c8a245498e1e18f430588508a3f30340148c4e89ab011c32e44cf9df61d92205d20f2499005600a840b0d9619aa205c5b700290cee0e982b286731c348b4431d8ce212ea186c1c704bd0776607802918a1005619d80151942303c014891318a101561f28282802b0cec381833901fe303436880150b1e0774205831d06720cec07f80550e122124375868b2572233c4668a4f180a1e64446875d0c7a18dc3038727162e27dc27b830c88170ce419d80ff03ba015400a858f0676212438186d117d216544fb920d181a150c1978bd0873318f4301433986721b4c0ee886100aa00542c7833b10921b441cc8c2b0a86165419789f7241a305a1ccc8490da2077419c92b90d161b4c43080150b1e0cec375831d189647b41378bc886731b4c4308703189d0c7699c94190a3e28ea137c8cf119a2264446942b06621e5a0eec33b03ba03fc5f788490bde0774137868b0676015427292b9119e231c4399155229a0ce4466888d0e1200542c989f7063a03fc5668b17061b4bfc5e8830d18090ce6354840a865f100c947929d10350c7619d81dd01fe2fa400a859706760774189c0ff17dd09c69ea880322f509be19d81dd01fe1c0c60641dd8e060774137827118724bc45a1427184de077402a801506761c0c2c9859713ee0c4c18e827125e22c9c5974271865e015418e81dd04de0c4c27280150b1e2124381827125e22d4a197c1dd04de0c4c00a85970e064bc459d431d83ba09bc189833b00aa00542c989f70b2e2124381863d063a2cec45192ff0732319c56d8a750d1a027c31a431d80aa13941868849067618f4375831d065e095c1e084cb03ee22b2197c31d10920cec31e80550e1217bc38186eb0e4e22b445d88b916fe45548f4833916350c763528849067618f402a80150b2627dc2c787090bde1c0c37586d10d9614fc299841d0c46225444b889916fe236c460831d25fe2c6c3848cb123d10c769788b2e861b212419d863d00aa00542c786eb0da21b2c18643138676015400a859313ee165c272858f10921c0c37586d10d962ca461792ff183209c4625863d061b49d493288890a7e221c541853284e31bac3689339283218ec29f926484df077402a801506761c2439988490dd6244c138859309ca165c4fb931b25722334446826f061a312a137c33b10924ae4466888d119e22643cc868b00aa00542c787090dd61b44365863d23da49d4301942b0e4e107419c853f0a6609bc586430d802a163c19d870915ce2ba2138c913186909be97f8bce83bb244c4248703189e07745e4406383fe432a02ac6cd00c60cec36987e706761c2442486d30d52439c8f891c7075e01520eed0e723e1018e19d806301fe2f72031d2f11841015e60f80ff17b10056368830d002a197c137833b11ae1c2442486eb257245c446391550eb6321c51c92f110ca221200ac33b04de005407f86d310c2308200ac8d710924ae419d870911ae231c8aa875b0d52199c3af88d10efe233444688cf0fbe1e64137830d08ee212417b86eb00ae323c00a930880af482413786d117b61d845ea405590c22f0200ac1dd002a018c02a80570a9622d20eec6450446182200ac68b06a2200c4028809101620843e6882d107a0ecc18987270c12181c2a48037080a002c00a878703ba0e0c18e85c701ba035c138431d81c2036c13843138c861c942e185c501be133a137c33b11ae2124345830d08ee1c2417b86eb04de0c4c4fb84e127f21fe446692ad0b86223406f872b0e4e051c321864506a2515c267431386761c2446b83130eb61aa41378743061a1b4432f92ff16210c4e42490e711ad09be368830d0626197c13788d706761c243a186eb109217bc18e875b11b632a444688630e121ccc271832e863b1b4418683130cbe09bc19d80ff11ae1c243a1884916321a8c354833b10921b2c61a92f125722cd4a058b3e862709bc19d80ff11ae1c24424868b061a11dc37586d313ee13849fc87f9119a) (ReplayFast.packedGroup 6 0x38e437285f70bf217f43678045066e04f47068211042a0aec8af800f042e08cc6ac8e23064239940698969175a18fc93b43478bf217f41a38e0d077608521a3ca0f1c720d1c17b85f70bfa0cdc6ca8b0515de01fc0a681f3298d2c1617b8a0f1c7217dc2fc85fd0bf60404a63947f03e6399404186211caa04cc2184aef830e06446d98dd31ab2034475892290f8206ac08d94ae951f01340278a8e95372bbc54186e515ea2c149518a55177e2df41c28a4894ab29541c5837d18ad295654d837f14a92c165b08b0b071628d2460c6e503624a8c5528a31070e2c2a0d8c8c118ae06c45df4af3941e2bca57aca0f0bee17e42fe800303ea193c2498af39ce60f4c4344aef95062ba62fc86cf141e1b94190800f15d220545778af307022ab45524af38dca1a0c579837516552bce3678a0f0dca0c8440a85f9001e2ab2577cae90d9e283c3728321102a17e40078a35155b19e43418aac95d317e43678a0f0dca0c8400786790d06000c5668375155a2b6a573cdad1b160cdc6d84adb96c22cac1c28a34959b0b5c5ad4a91a8de372253fc5f9152234545418b5514fe0eec7284a7f8bf21b949518a7f18952a4654185f916aa1b942fb800315e64a8c625864f092639941c08a909527076c6f945658aca1c0a547cd95066e3832541c5f90bfa0a6410a85f70926193c70e81ff1a1d02e604680b90f8129fe1c28a9094eb18f45af4a3d8c7a3152507c493141d28ee1d58a2f989607fc5954a0f8dca0f6c34183d106de19e41f289bb058252f470e8e651c6a39cc14f8b2b06c23712506cd13182607fc5af4a0b8efa369a4f4c9e91bb5124e2fb85f906d2124c68749f593ea111c2228e8c93eb4df475049f38bee17eca3849e99b9218846f549e38882111c73c49e19bf2517c70849bb8bf217f4a2149b19cea18046fd498f9c0213f46b74953931e282c0ff8952932f51f46b6493f862251aa494c7171bd520266838809177516662cc8b7c922717dc2fc845925012286450817b02e235aa488c23d0ca9211e2fb85f9108e2bba40ac5f70bfa205246bcdcb04c6374a460d22f07120e0c5be48bf9a6e394c23d8e56916b34ac6e582651b8d22b66d58daf04ca34a2451cdc71b9e0bf46e948a1a49635b244ec45b0ca9225e11791de90d319cc341828f10d238d2443ce1f1be6099469a48858446089c6f848698d9e1b941908e4d1c0e399417e82631571218611380dd05a910562478414909f17e42fd8529086121266f786011c21211e57d863d15e51c5ea4a8dc68c4b1c5c31248358602380240ec0c70981205e080925a84ff17dc2fe827f102b08d40f8480983b62be2401ce030c0239ea2bacdd91a7636dc06b81410ae91fe638586ef0c7a4a2c31246eb8dd633d23f2d2c312211f7e63e8ca08f7b2a645de811119491e0e5de8bad0c7a2ed23bbca99151618f454846eb93ee3242361c457243519be4fb8cf4862b19c418a445593ee26ea004c455001119ae38485930de2138445892fc8c8713843954635a12e1d12060c1b90181169e27592ba8aef19c4a7b447d8d621194262447580de01ac2b04473889a115c25d43ff917e1d0c3bb432f807e53aa177c2eb10c109ce13985950b2e333a139ccb30b2632a2135c04d00a214f20f3c2e506924382087c10f0b4e163c0f383b70aed079e087858f03ce50b4a14826b231a2762135c58f285a50a42ca89f5272645e436886e7137e26c448083770cee0944209892713fe38841b8895e83cf0edc087c5a718a218d43358c4f23ce30842be8c1714a616e42d38c510c8600540f38c2b189a1c4c37b8691134226742a1928f065e233c4668c45108e1f7c42c888d14fe469c4f9872b0e4e043c1fd83ff0d3618ec1158ac50c360e3404f81d304e609ac336847d01c248da0f3c6430cd6479c2d38c510b1e0da4627857d182e308494788cf0f32005437b86911346267c43491cb05de19d42398475189649d48f68c45075206ec58281e68c8719ac62791e7184215f460b8a5316ee190c46687f516ee2f240ea8c4c8cd71db42d38c510c6b30f42ca85aba31a30aa2d3c3bf0b1e15ee9c986d92621133e7ee86db0dce133a2bbcc511432285ca1445718b6606720fdc05103f50ee61cb93cf0da60dba1b4c3b906d20edc62643b986d231341dc8ce1141e2834a148369189a0ee46708a0f141a15c49c944e78d3e1d4a25bd1111e3206047d3436986d20ee48c68ce086d30da41dc85ad19c10da61b48cc50b72156425b84e708c60da2273c3b919c20da499f84e70aee12dc68c85952056327454985950ea244841b081731039139e1dc846f19c112de1dc8ce109ce11bc2bd86d9096d139e1dc85ab19c10ee62d387690cd6345c2738c4d077221ec4688a930ff24bbc1c68bb7256e2bd2273c3b910f6234454983850ff10ee62d383690cde31341dc84e70b221ef2273c5a70cde31341dc8a9322961a3457a85b7071a47ec2938b571816342c10a81ff218a0e4c2738bb7119a1be431a466f8b4e0da454981630cd616c4a3c8cc48cd70efc2d3c66b1526169c626816306d234642c9866e8cd7169c62683691a32164c43d88df2426302a2d3c3b70b4e34641b485930fca23643bd84e715261cd48a5915318162bd41758bb7070e393c64e84e50cd5169e68c85a716ae0ec460545a78b4e3462337d3231939169e9788bb706d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366c3d8860d079e20e422b844b08b239e473a8e7f0a261884212488781c2037c71585cd87c637621e7ce1105a6366c09c8847006a011c3d8860d0f0a1b5c37286dd0bf21b3c2e68e7929160fdc73a83cf2761173670882d31b3604e44238035008e1ec4306878502be221c28487b31cfa17342b0488781f204e409383cf867a399c1e683cf1c5518366cd85f90bf610cc3f489131cfe10ec73a84310a121832153c4330dae1b9436e85f90d9e39e421c948b054d1fa62fb85f90fd10b4e1698e67110e0f34715488785a6399c44383cf81ba0f3a443ce1104360b4c7338e11008e00d42fb85f9110e1e14219863f250239fa443c141079f0f3c6ec47e9a5020e42169ce1105a60a7c1f28e2a85a738443f483e51c56086c4438e7701c20b4a443ce1107ca38ac10d8047006a17e48b38e7f0c7e22b43c280dd110d22b60a0888787ce3762423c21f297a39fa3d9c5090bf217ec28885191cf21ecc73a4777808e087c3c246cd87d23762009c0bd00261e7231fc43313c610ec2b7c84f1ce9159637286cf04fe0c8c707455f886624441c84493866e0cc46cd81871ccd0cee14285528587024ca1e40ad812602b2160c27f102a394c130817f01410a9e1fb8e74853b393470382fd1cc906c606880dd1aa9060e3528af081d318f41b440bb86922b1a043c29d036202ec04382c3032a0aec1534087853a0a640c1808701d20de446040bb8362060c0438c0f01760ea434186e506620ddc45941b1853a060c04380e9181e02ec1d48a0f0cf21a0c1af81b1067607dc19882c107be38e219dc08701d2060c1af8a0f0176303c0d882c3102e19e414e868307520b141d383a907d638e40c283331b290b0e14e80bb075219e4341856505810a762fe80870bee060c0fa8c0f017617e410a833b1bde0a741af83ab0586166219dc5fd010e17dc0c181f5181e02ec50783311be60cec2fc8c0f01760ea434186e506ee28ea14ec5f90bfa085404385f7030607d460780bb07521a0c3728def06ee16642af81db1595060e0438c0f01760ea450786e50bf217f49978b47042a16640c18b2b145e382c1998d8f053a124c6f782fd0acb0f7c70641838176303c5a383ab0aca021c1d486e5265e16640748b6106fe17dc2af924d119a22340c18b5e8acb2d1c2fc8b550bee02ec60783a90dca4cbc53a855f98920eac5a742a781760ea404382a7181e283c2fb85f916fa312c6248a3d14150cee1618b0a854f19e434185f9001e383c16040878bf217f42b78215141e03a460780bb07521a0c2fb92af010e0cec19983311b1e124c704829d16aa25345a7895116c20a9c2b785f90bfa085434180bb07524abc607833b06620ccc6c7808709260a745748e0c854f089c37286cf06360f846b888cb1b92050c31f9278853b382468e80e9181e02ec1d48a0f0dae1b8c37285f70d9e0eac14e82a7054a315c6248d53032606146d6873d1c360fac61d83790ac9124e60780bb102a2b341d58c50867715bc2fb85f90d0602ec1d492af181e17f410a8a0f1c1628ec5a78b55067629d4434433b8bf215bc2fe8215141e382c34180bb07524abc6078a3b010e03a42fb86cd073e2b6c71c40878bf215bc2fe8215141e1ddc70589530dca182c36783250176303c19e8d930202473c04383210d060ea4957839f14762a94249863b067608641ef8e1f110e157c2a98d568eef283c05d8c0f0d9e1b9419285f90bfa15bc10a8333066253346c74493941e02ec2fc85fd0ade0854607849310d115be60780bb0752283c33c86830dca17e42fe86cf053215bc16082c50422003c0ca821706420c941cf855307c21ddc51a8e348eef303c05d8a0f0bee17e43bb8847116a22b40b88d35066653346934a35867637146a38deb011609940b894108adf02ec1d48a0f05ae0f7c2b74a0b9c9a51b41998a0a91672b2c2fb8c49141e17f40fa8a9316f915be33c86830dca1b3c2b78321102a0b02074c003181e02ec50785f70bf203a41d0864f092615bc434ce4d0662387219dcdf31c0e0cc40ca8dee81d317f400185f703ea303c05d8a0f0bf2193c2498e4d0662387440b88690ea23a9205dc5f7017617e4609864f0bf202ec60485f7180618f40748c151ce60f2c19d8af281d302ec50786e50bee19cc2fc85fd0d9e000c3b68abf0926193c5fd8e7307960f4c1ea8af30ea62bd47328e351bd607c41918267010622dc6a394c128c902ee05d83df01d1205e2fc85fd045e08423dfca911b9d0aee37288b281d303a433c868307761efa074ca830176205c1cf8b0b05ca28d41ca8b2b05762d842fb8b4f0d161bd41bc86e30e8a231c8a680e927262d1240bca7f01762a0c2fb881716160b0c1e58df6902f2a0c55282bb16c217dc5a7868b0dea02ec1bc881694ff2a0c55282bb16c217dc5a7868b0dea02ec1bc85fd03ea205e1c98b2b05d21d2e123874a901305bc31a42bb81760e8415d43478322042a161cb4f03b62a9215dc5fd000617dc0fa82bb101237da15dc3cb017506562fc85fd0466084205dca8314fe2a6c72886830dca0dd45078e39151e1b5c33c86e30d061b942fc86cf057636541a3860b06420c8c0078101030e06440ca91cf1b661cf46e98d59102e021c0a380d1058602ec5958b452452058c3e081aa868f0d1c1dd8b0a902f1b942fb85fd0d9e182c19083230c26205a15dc347141e) (ReplayFast.packedGroup 6 0x26e04480211afa080404d8db7013a022473e80211afa1b5c37186830ce639e42de81d71bb2056c29b83e107d2394c715829302f2099c512409d8dae1b8c37286cf0e7a02720ebc5090a1a39d4081c5f90bf61d0a04ec2191cf2022473e80211afa1b5c37185f70bfa53342c381271b360a9c29b80031a7601143d9813f0206273c5358caf15ae21b404e91ff042e075c0f88df8843302240108d7d0403115c45b412789221612044c0891cee39f40108d7d0dae1b8c37286cf0b7e049c6ec4089811237640108d7d0dae1b8c37286cf024f1cf4093419581fa1ecc092415b807a0134080818524b504e6080803d009a473c33c868101261302093c6810ce64f7c2c38585004a000c24f92db22c102260108d7d0112043609d94cd1b35022673e8e7701be00846be81b30f821f143d7886b011239e4a4b80211afa03dc0808d9b0f66524a044ce771cfa00846be844302061ecc04481011b35040e2a684e10aa1022673e80211afa00f433c86810f66366c026881d239d0086093802129520f540ad8d3b007604e408686790dc61a0c37285f90bfa17ec044804f042a0b14049818526dd022609c8e2b011238fc1ea8e6702b634ec0ca810d0dca1b3c7088aad053e0cc40818afe82b7049c010817b1bb206040ad41518bc2376209cc3e9024e52a40104127811238fc0868227044638ac2b28df88043008473b80891c7e050c09c8d9b01f2054469d819502261ea409387d1040106560448e3f0bee17f417b830105fe37e4729828503e9054609c8d9b01f201140108e77011238fc0a1810d006a347c2fb85fd01b6049c08982f706020bfc6fc8565063e51fc0fa8e2b1c220e441308003066e029c5ff82d1181a11e4151829b0e05049e07c80451cee022471f8143006a17e42fd87a30f521ebc8ff8433072210dc73a84310a12049c19b81951c2104e60108e77043205443d48139011238fc0a180350bee17f415a8e2b047637e46db80fb02260bdc17f831f28fe07d47298e111cfe098414287771a764894050423b82a21ea4044823b1c7d0ad60448e3f021a15946fc823b8f6e36da10cc0e101be1b347154151804239dc3e881510403038406a82c31c56356c70881e3845e06ae15a91de82a300d40108e770272022471f814323fe011c70880891c7e17dc0a8831f1bf20c044724151821a1b942fc86cf001e0c9209cc433088610dc2b78e78804336dc07d80891c7e050c01082f702261eac405810d0dca1b3c19283230bf2003c70882751cce04e41e48dd8827336dc07d80891c7e008417b810d0dca1b3c192814302261e943e18565027100866db80fb011238fc0a1802102261e943e181ab1bb2054409cc1391c550546044810d0aca36dc07d8e3f0286008408987ab10161ea43e881510bf20d5ca5e88171cfe52944f041ab87d206ac6fc8db701f6022471f81430042044c3d487951c56078c69d82650141078e0f18353092239ea0f1c1ab1bf236dc07d80891c7e050c01081130f56202c3d487d102a217e413081e30c6238445208201032a39fa100c0891c7e050c10041ab9b6e03ec0448e3f0286008408987ab101604342fb8565063e38ac708849322f5028604580d9014100866db80891c7e05440a1810d006a1b5c37186e50dba17dc2fe86cf06020bfc6fc8e53007e1594a3f802103ea0c7c1428e2b1cfe09847088d3b01b2011c40387930f124edc31f8e75095a497a0adc3e11ca505462fb85f9042e08ac73f84590ca504e606e81aa811304e46ec82d3244a36dc0448d3b02ea05441f18e2a82a3036410c8806827336dc0448d3b05a648940a0862b02b608641a38e52811336dc07d823b01120b4c3d281391bb252a40a0811305ee518c6fc82c102a208944898e7e8583022402f89131cfe18fc21d860d1cea1ed43cf84ad1e5a356a11dc047058104e61f18e2b027208ec0adc0fb05a61e940bb811305ee0c0ca318df88273056c04480ef00760b4c3e68145027239e46cd8457230204b470882371bf20f64729826305b905466db80fb05a61e946ec94a90282044c17b94631bf20c0c7298151068f0f5c71541519bb205046db803501ba1e243ce81511ab63ac415082c1937638420a8c0351bb2050406e87890f8a52a401d8089021a1b8c37285fd0bf6012c0498031021605442588e7d035a16e42de8e7908ae158a044c2d30f9a043401a86e30dca17f42fd83cf1376384402382c3011238ac10d83e71bb205041608e67084a0a846ad804b0aea00ec0498347006115d61f389bb1c220224715821b008e0f3c01a8d3b043215d2212c3cf24ed0b0610d8047053e49da11dc3d91ca508662fb85fd04c209949c78df88113173411d8d5b084a34ec04482d30f9a26ec70882c3008e0f3c912803502820b046fc8219104d10961eb85fd0bee184c6fc82d30f4a394c1818db701f605dc08981410b9908ee16987cd1376384416187a5009608ec6fc83e31bb20504212803b0126473c07b80ad1ca60c0c0be8112884b26ec70882d30f9a0b0c11d8df91a7610941eb8e52847708ec16992250bee17f4a3181f10c260c3c1308d3b1ca606044038db6884b09a416e42c39cee17dc2fe80e101aa036c7158d5b1a7602b430982c31ca637e413082dc879f10cc3f442d393761ec401a8e11008e0b4c6cd8139108e18343c283cf110e39da1e7ce1105a6)) (q (ReplayFast.packedGroup 6 0x2e4045800d01ce197c4f989f50bee17ec20c854f08ee125c69e8d411a7e34d402487250b82037c05394cd1a4a00d471440a79a7a01246a086d70dc614e4693851313b60162045c6830bee19cc2fc85fd042e022c114822b044a087c70f8df31c1607c413f91988117085c2fc85fd1c9a08741088e1c801b022c073865f004202e44f989f5001a029c07380d7006600842fb854f23623a22053c0e702e23712006c0e7001a029c0b88db0814f008405c89f3001a022c07380d70066197c4fa849323623902006c08b01ce035c019865f004202e44f989f50bee17ec00680a70832153c23b8e83276e36fc3c981710621029e07380d7006600842fb80a702e2153c4f985f70bf6106423b8dbb1c520124a4794cd1afd029e39280a701cd003604580e701ae00cc32f8021017227cc4fa817b0926003439280a7921248aa006c00d1d05022e073865f004202e44f989f50bee51940ad938901163914006854f1d05003611580e702f6035c019802100924edc3c980330f0a1e942fb85fd0bf651dc20c808308ee028c053800d04c2044c0f888348117039c01080b913e651940ad93890cbe1704721822b011510c624980208117039c0bd8021017227cc06b91a30116124c740408b811600cc2fb85fb276e1e4c36680a282b7039c06b80330cbe008405c89f30bee17ec20c854f08ee468c045817101461e4c0ad93b71d061704740415b82b608ac6c240b9804211e405c4415845208841138e0728e63932188c0a3011636fa05cc0210bee17ec33980b90d02128420c42dd9a5a51cc69a415b8456089472194731bf902e60738021082a02e406f8e908173008405c84151d220b7422f847701ce0b3c0ad89f5290648e216ec0b901ce062e6e0816f1b0d02e6218811f0316039c18880b9056b37040b98e608173056ca468021082a056c0739483291202e2080c04d056902e6010841501ce01042fe85fb1d420b740a4804d020200c404980b88317056c0c58ea485bb039c01085f91b4e0b743fe8509222510c62188020817302e46b347958dfa1fda3c3c0dd01ae34c23bbc149027636823a1c049008e384a381c5511d09197e0a48653828e391205cc0e7017206b22bcc0df19dd0dbe33c8681032e12ea16ecdc51d2a369c8ce81959d424e34744418ba93e0da2073c02101ce056c0ca82dd0a560f8436b86810dc617e42bc818b030a063429b9113068e0f9c372868306de194c5398cab185a058c6e04653a93e3a92306cdbf1b8a1c946d8443994e632ac5f58c2d02c62b9a212ccc518be18f465d42dd81ce06540ad802107c20f9c1f486cf00821a0c37285f70ce617f42fd82dd18fe51dc62d82930106197a16ec6e50d9e0c8c1a78d5f03560b746c4434f8d0617dc33985fd03ea173414942dd9cca38d43418673051e381c2a982631a8e060451141ab8bf22064a528bb6832b056c07384250042358c6b385f70bf631fc6918d4d291205e41f08d5882b7065401040e7804210946a785fb0bee54b416e8deb0356371c1128037009601042fc85fd1bba1114073852b1bc210e46e5860d01c2194c3e7834f1b1a04048e78093116a510c6e4815b0c61194e6d487931bce17dc2fd8c7f083234ac23b808b0f4d10e66ee85f70bf610e406d8d2b18fe379a21cc1ab03c6039c6e480471bd637742228dc7044a00dc21c87870fb20f946e78dc91bd608942fb854f299a27a49cd8d8c887314ac6f0813f299a3632073cdeb1bba11146b684391a56036c3298703028605146e780e71bc11c0e0d58dc703c637240238deb044a00dc2fb85fb0f0a48946d486cd2a61194e21c81ab0d0619cc45a82910ca51b3623b84188ca734ac4508a2a887310e4a77460d9b9e18346f541ab9bd606ac6e7852b0c7f3784306c72506d106ae6f582dd1bba17dc2fe823728c651cc0f882f7061e35b42958de1028a379c0d5849729dd06ae01a8dd304c2111434186731a560a4c06d818120861ddc0d58dc88b9b17f42fd804b012600c437186e5030a042a160c2c119e915d6477890b01fe23a22b7c3ad010d10e624b8de6857f10e415f45519d32144c6d1445f8bee17ec20c44258042109422f45118a2205dc0ba8d368a2334940bc8d78892717dc2a7445f816e1a0433c845f097e11e6228947688bf1a0c340809900821b5c2fc85fd00a2444c295882e884b02dc01086790d0217e420a8425222616cc2604431810251da212c6810042105433c91c0882b17dc2fd845108290f3e1ea876487933a8c74285191b450d5e1d78086868f117c1a3850d0a2236721a3ce830a32368216ec9f31bcd0b4e33c8681097d06562fb85fb2a59054633c84c0821b084470c4089889a213a010ce7b011205446db80890b9200846be94cd1cfa043404485b91b3606543d787c10bba39dc06f81b2821b00840868d7c85a31b5c371804d00a214e204ec04b261d022604485ad01390b0e0ac823b88ae158204ec09d0ed208ea160c5f70bf2527215ac101239d0a9e2fb85f914ad0a8e6cc9160813b17dc2fc864f1cfe522404e876e85370d8419e8a4a8477161c73d415b85ee1df204ece7b02b637640108d7d0006075c69d8db702f202720adc15b1b6d0866248835283af03ac8b0802527bd056e0b9809d8ea2394a04dc6cf07c21d4a044ce7b01121b5c37186e50d9e1cf404d8d3b01de124405a80030b11) (ReplayFast.packedGroup 6 0x17401e81010002035c03380d11a46078c69793a101ce351c2568d3d0c42003413f8d2d0c020f1c36b86790d061b942fb85f91a720ddc6258193018a1d941ab8b4a80bb035c000806701a2348c0f18d2f2742039c6a384ad1a7a188400686d70cf21a0c37285f70bf2017413f8d2d0c02064469c83771896064c3b2856f17f9005e00b88410f3501766948d2502de1a0c3728d3706ea031c02e408f832234e202ec1e31a5e039c6a3804b0bf2064469c836111d6312c8e786210266040c69e400180ce037c02d800d0bee17e42fe803b0c2600042bc80ad1bfa012c04981e31cae473c70a80f700ba180474a8dbb017204040c8808f1b0239a43d5830310161ee413a81931c8608fc74940b981be00046cf8067001a17f42fb86131bfa01743008e950af2078c70a804b0076024c8e780ad1cae033437186830dca36ec1ba810b02e602e414d8e68817308f401d86d70dc617e42fd836f032e54ac8b781590a6d023e72b803b0171017606f85fd00ce17dc30980011bfa15e40f18e15009600ec04991cf01ee02b472b805b011e39a402e87cb0fa21ea40538d9f01730404a578d810606044a053c05b067a4f5202ec1c100ba077c130943c811f019c1e6800101be019c2bc81e31c2a02b472b85fd0bee184c6fe805b00ba1b942fc86cf1c860c8417e8ba728be1f34402835104ea07fc73482b7160d00060688001011e019c2fe85f70c26354401d86790d0213140538791007600042fe80670bee184c0688d51011e029c0268d5d001a039c6b3860100be033437286cf1ac202e40ad8d53045e26ec0428d57029a129c6a4415b801a0fb4300879b10721f34416945f08120bdc27e877d1a9102e600085fd00ce17dc30980d11aa2023c6ae800d01ce359c30086830dca17e426d80b913760f5c6a98d5906ea1e6c310883918961f34a2f837b065902e606880011ac2003403380e71ace17f42fb86131aa218046ab82c10e4a06a454440a781a23574006806701ce359c30086d70dc617dc6a580a708ae136c6b085390a2632bc0d48a6c814f03446a5800d00ce039c6b386010bee17e40538d612916144c65c8621102e354a053c0d11a960034300806700ba03342fb85f9102e354c3cd8621107e27f43ec83ef2736355a048c05b00be02e2047c0d100021b5c3718103089612a46b1808f0a6e175c9e0408f81a2019c000800d01ce359c2fe85f70c263544300844b0952358c6b2884f1ac216f46b0800d011e13f4a668d48811f17dc2ee8c8c8003029c025803b0126473c07b806703c6039c2fe85f70c26014c02d805f00ba003401c86d70cf217b425884ad02b6059c7448da71c3a37147038d2107da04040c881c11b121d94739816f010e1d5c3ac81b102261e8c3d488370f761dc43e8841f0122023c000945f0a2a165c44f860502d60d8c3c741b19b1217f42fb86131c0e0c0ca3683d71cc9059e2fe80670bee184c05384b1095a059c0f1800d0dae19e434186e50bf236b46d58d8b1b721e6c0e081910c4220fc3b283771b6a312c3ec8087075e080a0b3c093014e06c40c88166836331cc6d14167819617f403385f70c26039c049804b0076473c07b80a7096212b40ad86e50d9e1b5c371873d03c6069402d800d07f619e43418765033a0ddc043810102ce35fc7098dfb136205bc0da87d10f52044c3db8303036106d6a2f8303060206c672a83d71c81059e025803b0126473c07b806703c617f42fb861300a6016c02f800d07f60fb40b38d71109205bc0d887a3106e107c2868ccd0bc6385a0d8c1e30bfa17dc3098def009600ec04991cf01ee044c3db83031c160f5c7064167801a0fb42fc86210f36312c41c81671bee0ebc1d68b1482cf003401c85f70bf20704300877302ce33520adc6e50d9e1b5c371873d00ce078c029800d00721a0c2fb85f91c3638146e18da51d0e3a9c0e083ed0c0218843cd8cd5107206443b9837702ce310a073c4591221029e049804b0076473c07b8c73014d02e63178124814f048402d805f001a12c425683c91d0a04941f6862e80cf037406f81b10f0e38bc0498c731c6501862d98560804310ec8ff400d804214ac01085f70bf654b4006806700c23a8410f89bb1c2d0186033800d02b60182045c5f70bfa52cc309838e80c3019c045821f014e003401080b913e6039c0da8e150b8201820dac9bb00190186030805d042e17dc2fe89bb1ae234bc1c7946303e20bdc130953e8117029c033806100ba085c0068021017227cc07385f70bfa51946c4808b28c607c417b830f04c239940be82dd036a351a16ec00d00ce056e04585f70bfa184c4dd94b2814f019c0069473011726ec1c74067804217dc2a7800d0686022c16e80671a82039c01080b913e63a3406f89f502b6029c23b8dbf01ca0c446d087930f12533416740a788be0082033c021017227cc07380a701ce019c2e0800d004202e44f989f50862056c0a483430bee17ec63f84191b760b7469f84770f0a48941884067804217dc2fd86cd017200844f989f5001a10c40ad80e702920d0c01089f30bee17ec20c849727420b743c28067244a214c2668d3f1b760c460b8950485bb00d401b803305ba34920adc9bb0e8503ce0b780f2814f03342bc93a10126549a045c0211ae602e2006c021017217dc2fd808b001a029c63f8d4681e703ec07940a78042))) (q (q (ReplayFast.packedGroup 6 0x23dc01e803b013e044475d423d83b6428a11dc03b007e01048518f0904ca4352089c111120d02b64e48a1b0de2029c38484770e6601cc01e803b008201d44c5811325e2259c1ae80ad047a08ec7848ebb1a6613ec27e8e6e847b01cc03b85630b1a4fb211dc9c91436044c97880ad00ea01cc1ae8967007a010411e823b007a0104763847b0bc6441211ec9c91436044c97880ad00ea01cc1ae8967047a11ec01e890d0bba3e3211ec03d008208ee4868f8a845f165c32841f7808a49ba0adc0a7241247a4301860f0b1e0ea420e81f702b5083e2d9819e84070b941a485f483d3076c2b341df84ce42720e0c6890d16104c4ff4091872a02420dad031060641520d8d45d0ad5065e7b792c51fe5017e1d1805e83270e1c0b1949a82d73af47b281711ea5059e0a38f8e82b7032c10284ca814f0da405389bf029b267c01489828227262c01489a682030404014899b011a269a080c97d011a262a05cc97f267225e2053c0b9014d03461ce805e819b1a2c3498924817316dc35983c304ae01cc038807500ee149c3f39150815b262c4b383491435029e4c68a1d13964bc44b5834905ca0ed4378825712d61f941b98379072e0e54510892d0d2618d204ec6930e95026e8ff882481230b5c86f408d8e021f8202fc24d0d3e281202dc04f00961a1433e82c880a716345438586802f000400b8d8d00a6367c07083e91b21014e0298001002e363402d86d70dc61b94367805f09224d6400185890b5a1cf2033c6730135017e00b8da280a7000400b8d8d00b600341fd86810ce617a46cf80d51a9653bc2f0849c802f005c02985e900b6014c04683530922154c02f8066811f0cdca7f408d802e02340ae805308ae024436b86e30ab60fa403384ad031a14f2046c091011a014c00b805b0dca17dc2fe86cf2916040c04e8e991d0a1544053861301ce0c847528c5b011e207a053c01701220274046805300b6033403386730d060a3c01d86e50d9e029c191834e814f53bc0aa84d703d102761f080168123000c029805b0dc612449c98588811b0f9c00b40679c66034c6b1405380a6017e1f4801680a7014c00b805b0076173402f4053802e016c06686e50d9e014c033802522c2316ca09805b002e014c03380cd004a458400186730d0200341fd80af093a17dc2fe861300be178436b86e30dca1b3c2c3818d0e79019e0aa86e50bee17f4367805d0236017c30983dd0641014e00b805b00a601741f1805f9cda355406a8e2e80a751cc00b805b019a1a0c01283d907c622f200bc05b00021b8c34186e50bee17f402f8da901fa005c6ee80d501c2353c6e581e300ba154c30980ad021609841ba809128d6374c45187bf16c60e1451b4017800236a407e805b013a00046d4805b0bee17f402e8d4f01a602346e5861301ce371c40b80b9001a00046ed83ed1bd6014c01c8dc90382005a02fc05b000200341fd85f70ce617f43678067014e01746a780d31b96184c073892900be000c1a9849107be1d4a02fc0e700be02e6254819a814f019c000805b013b00946398de680cf00046d480fd00b61b8c37285f70bfa377406a80e11a9e372c0f1805d0aa6184c056810b04c2000c03380918002371c0f18dc90dca1b3c17b83210c621f2c05383cd1ba9019ea3587bf11462dba02fc5f70bf217f46808199041e27a202ec03b0bfa17ec04e405b80ce036402d805f2916040c0488e2d1b2203647188513001a0fb402e8dae8123017c02d948b0206019c000800d07f617dc2fc80e70122205c1f18d8d1bc237ac4f48ddb0a2632e438b9473114229ba048c05f01ce016ca4581030002205c04883e91b9e17e46f08deb13d21c946034091902e0fa43df408f801a17dc4c784fd09c236246b486011979017e02f806680b7019c02d805f81b600046ee80d907d238ba02dc08f00ce03640678d55095a017c0ae845700b61b5c37184b10a7a156a047c3e900bf019c06c80cf0002353c6e584b1095a000407381e313d237ac6ed804b1b1a115c066800d07f61b5c37185f70bf237a429e85191972275438b83ef046a15940ac86c280b7019c000805b00be17942eb8de680bf036c00085e71bb9016e36b86e300b6167429b405b80ce0004047809100be02e402d8d8d0bbe368a05ccde10bbe3a6202fc00d07f61a0433985dd0945016e2dc80d9019e000402d805f001a17dc2fc85e91a9e372c6ed80e703c60fb428989e90846318c65c88370806219c2a64091811e019c06d80010cf21a046ee8e910b9612ea047c06701b6000408181bb1bb9019e0338d3d000234ac0478d2301a602e2047c0011a5612b406840679a4e019c69280f9011e146400683ed0121023e0008d2b1a8a023c0c68d22811f019c693808f000234ac0698d311a4a016c1ee8d291a6e144424082f70606383c696408f81aa34fc6a280011a56175428485131a82057411d40679a4e000469580670a1214642898d451a8217440478d2301aa0b0c69f408f800234ac04780d19a7e038405cc3e91a61019e00683ed1a4e34a402ec0fd0121000602f800d01ae034403380012742348c07381e31a8e34bc2568d3d07da188402e8d271a5203f40478423278e524a047c4ad1a7a14642588d4480bb000406b806701a2348c0f18d2f2742039c6a384ad1a7a188434186e50bf234a402e8d3706ea312c1b0808e80bb) (ReplayFast.packedGroup 6 0x6f637f935a832705240a3872a825305dc47d40d1802a0c92050c26702f20282067c60109fa2e1a066c221053e06f2064c033019e1de205ec0cb0d6a0f0494340a7887a11148964091806a00cc759408d843a0cdc1aa94fd025101de16b9329022e143c15540758a2e189a039c5e10b0901c6350825301520a4202fc2590192026202ac5070d721402020c3d1265d00fe06a80bc807b1bdc8da8e24807700e423d843d2519006e038801b05c60344305401b930600fc039803b0706006a01dc01b007e00f403983850076238a00dc03f008201cc92688c7229a0154466888d007a0d0c03a805f0036083437a84f90e1e064c394405580be252c27c8988807f00fc03992b9008100fe053896f134a1c3c02f893700aa26a401e834300ea006c106807300821bd434585ef0e62233c4668799113222344578851189643a431d86070e5a13dc4c8403d814e267c038803f007a0a0c1cf837900e60104046807700be251c1d5898280ef102c1b24041814e267c038804100ee148c4ff407780ee01cc0388015019a2494048891b123e24ac0e0838511c5070627c920f22b903360668073070601dc4c184f92376234c0e0874480ef01c400a805f007e01044a180910c36148c49e8917011a01cc1c1805f12620ba402a894f00ea01dc0f388c7229a0d941d492cb0cad079e039838300be45744a540cd80e601c401f80410d124f2406641c1a5d601ca053c0a700e100ee01d803f07b60f9414641698d0a127a038c05500e2285a089c3ab02d101c61df876b007e01049bf86cb00ee01d438e86570c3616c403981c10226257c37c836913b227fc038942080e701cc50941d5860240ba0c9c05500be253c31d863d21d22512089c45513f504060bd816f1da102b612482ae80e71da4039408d80be0924123891680e7015450b40718c7a281a02ac36900aa02b4046898303aa064c1cb89ff00e201d4039835d007600fc4af892703b60d2485082671ddd01c6038805f00ea0b8408091f111b62234039835d0e12257c49383490225075602a80ad0d3e0e8c50282510e1204044cf895f029a0df44804055814e01544c1819381fe267a02ac0ad014e015408086a9125626244d2827f0ffd02b60568a1282b70c0c1808f04829b0b9c8bf41138dde00fc11d90950c021ca202ac03d007e0e9402a90de8203017c4a340ad937e260c02f894706d203fc8f8899f11b6029c3fa895f03aa2402053c03d007e00541c99196812300fc02086990c39017e053805f06d21bb404880ad020225d407f899125e2080c4ac41019306029c1b480ff047e017c1b480a70e1202b42f78733012202e44af40d1802a0f6c9f440b9a3060e241a482e5272102b604880a700be0da437687090e6601cc02080750226233444680ad06ba02e44de897d12b60d241c4815b0e5502e606880ad007e01040a6861b0c321b4c33b89bf017221e44ab40b98226233444680a700be0da4376870901721cac1a4887912dd02e602f8091071201d403980ad06ba044c4668101014e0da437687090e6601042a180b902b71fd41a482e521c20c1c27e8e3c829b044c466888d00be0da437680a70e1218ec394814d0692260a0a6c95f015b044c466888d00be029c1b486ed0e1200fc020807500ee0054978814d0c3618ec32b87290e4e0d0c29f860b0dce02b44c88543038626520a6c9bd12fa00a44cd411380be0244349930506d1040602f80910d260da4376929b00be024434983690dda46dc053805f06d202443848733119a04044ff85f1007e010431d861b002a260c4df895f0712079a080c8cf1132056a048c369014e04044908091132203fc4ba410180be0da408092f10122246447192ef119a1fd40ea891a8203267c068c0a706d202b607f898280bf034450980ad00be24aa056ca1301a202b402f8921123e04040a689188203017c490810112461394053891b0eda0d240c940d181a2284a080c69d0076010423485810945034605680d1011a28044d6808d137a044c4ad80a700e601c403a807712fa04041a48257076a0ee44ef876d09ca064e335845482274bc408040d181a2044c4df895f029b4bc40a64113822600f401f8193294204444df419391e2044c3b681db05ee0344039807506ba01cc01e803f00ee158c2708f79215a0bfc852411381a2029c1cb8193022623ac07f88e683270e5c1d080d1014e076c0c94113872e0e8406880a70226064e4ab80ff12a9044e1cb80d1133e029c07f89730dde044c0c98751007600fc77a81751ff9064e01e803f032608f44dc4113814e1c24399803d007e04443918f7b0b02279a068c03d007e270c4da86fb01a225940ed8113072e241c4d28111032627b411ec5811ef5044e068896502260e1c4834113938600f401f81131ee90346053803d007e0e8497881af120e0a0c4d289ed070226241e883ad02c6404a056c0a7007a00fc05689bf01a2100c02f823d1256262412692f10742269414183ad04ea09fe1c0890684eb00ec01f80412156442c78683cd0d8109364b28371120d08f602f89bf080601cc01e803f008201d411e891b00522474978839706ba24641a48f8b21460c0c87a423d930626fc014823d047f4bc44cf423d937e100c039807506ba257c01f8041069208f2068c0ad137e02340398075140225f408092f101a20d744ad89250692)) (q (ReplayFast.packedGroup 6 0xa84009408d827a0232003c43d000d14163ce94f48a0703fc1b445018b2629a215dc4e50b2610649e64135826a066213ac2bb04e913ee97c91f08037012c00d44f78e4a016227ac1450292052c7b144f38b86064c2e244dd85ce044430b865c89b7074401844d58d6a1982240c6b50901133e0b1836b242a22a2250cf551fda05ec76b4305804e1282179c2f3060911e63aa84b308f22b7a265ca6b0b2e29e2259c4b30b26165456a44b395ca164456e4305860a2b2a1c4c871071112c60ba81711ecd05860db8160894f3c7c81681751f6d0f6612383d88943009417a449991021712249c04f04660212240c0cb24f90c26173830888f3165c56b447189ba136c042446988d2164c2ca8b8e88d32e642cb8b9088cf2e945cf8591172d077ea1881df04c609a478141df83be3bda22fc3b1146111665bb83ad16d5115613483dd8c022bb21e4c42116c50ed61328f1086070c0c79a82651d590dc60659454860b2a7c1d88aba85e70bcc1824335866a31045fd83ab16910cd619a8b2107622f1219ac3af075a2c4a190c16308250c2e5e381ff16450c265ba82e517850c1655f83ab15490bce1d783ad15390bc68be91dd02c612942b5866d0769041600a82eb0736041213fc37d0299096e2e388c90e91076e1c38aca80770bbc3b4803b17750156378864280770edc01d40419f3e0c04857403b872e50e401d81150e021db434b82f705e21da439c93750b0a52fc0208ce92702329454c87bd09ca01541f283e91826076c12882d710560c24140825b04fe4624506427f9ebe05fc75b425b9f2a3e241988f7c83b70b9417b88c315f60fec1c385051f2a35dc7c48855066a1e3202ac76905e20e5c01d804119d2329427282f70f7a2a643809381143e52fc08a876d0b0a4dd4a1c8697010e01540ed8c1280ab0e5ca1c8701022a1a5c39c805483b70b9417b88c315f60fec24b83870a0a3e546bb8f831d7a215442e878d04ca1fec19a830481530d24387872a80ab0944997919b0dce0bcc19180a927c6125c018861507f218a466c404180761db43b487010d2e32842708c0f05ee1f7c02a403b8ed200ec64b876d00761da412d82f11a12076c60183490d3e094417b83971516161432281110ea63e44369804084b71da401d8d0903b6300c38782e50de60bc466e87350d3e094439c876d192e138454584e50222140c8c488551fb6340a01dc3690ed2303c37e85ef05ee1da412d873519421f7c272803b10aa140c3b684e084b70bc43b48ce483b70bc43b48ce508b21da412d82e503b634241a4870f0ed20e5c545838715160bdc64b81110eea35dca358e3683b71bf42f7825b0e6a0c84272876d03b613841a4870f1cdd076e22c832104b613940ed86fd0bde0b9439a82f70ed22a643de8387061609fc3f8863b0f1a1c6c38c8cc92672344a190c7691941096e3b4825b09ca2f8a12dc25b0ed22f8a12dc4590ed20e5c3b68c0303b6304c37f873505ee021c39c84e1064230241b88bd30d3a29441c38465231209d412d93e503ea156485643718806498c27943218d1e076c2f786ff0e1618f42b983dd111222443c6885b23e90bc63ee876919421da41cb82f108aa0dc4497832086e3464463c8a9702220e1c04f8f9d07923c4a178c76905e2328202ac6ff05ca0d24387805485e30bc41b44309a3c20832178c37105e20c241cb88e0861315fc270845502221bfc3b4845f05ca0d243878d070d2e015639588bb10ae1fcc02a933d0611117e3b48c0e85e30bc41b8c769152d0bc62ff858108aa0bdc3b48087072e1ce408883710fba2b3c46a86d30db60bc48d494a286e31f7422a837108b31da457c44558ed20bbc5dd443b82561464313443181024b3a216c6a5260d108e132862a884316641d683b11601107e38485930eb5064e06f872b0e4e064c95e44198cca198ca26441387da164c952440b87da164c9eb42db8d6e1afc16d40138436004a204c3af26a50fbe38a83ed10f6164c39984e50ad2199433487630e5e23621f6c59311be4d0c1b4436d85d2058c1b643e388b2137a1eec6ef11161cb21ecd26702c612621ebc1b9036e02121e6c46707f10f2605980b5004a4cea1e3c6990e7e1a1c8c5825d082200c21e1c033006e00e401a8f7b1d6a125c7bb43c1837a1bfc27191b2877300cc01c89af13ca1a549a24355876e0d521dac6c706d509c609e833304e1006e00d86c283f7006c0fd43a580361aaa1c4c01b09650dbe00d937886cb006ca1443638036400a14bc01b052d0d8600d887486af006c21643558036298a096c01b02590d4600d882e869f006c9b8433f80364972196c01b24d10c9e00d925a864b006c8dc43238036485a190c01b228d0c4600d91ee861f006c8eb4307803613d2018c01b0061021600d808485371aa414d430384ce098c75442dd8aba0ec41d78bca84df1a2c37792b904de47b216dd2570ad50b2600d845724210afe2dc866a856f1cd438242af80920afa156c03709a9015e4fb805685371c4c210427f8d1e1e5213ac73f0be5030616d80c084b31aa431b412987560cfa07dc0fb0251094e21a953480bf11c402f424d8b5a1d0211fc3c5099d08f62779186847700541904203802a0c9a0f3c0150645048e00088ec81471cc4091403b8de64daa008c6f3209d001e23d82ad0f26028c0038011007507061c683891491) (q (ReplayFast.packedGroup 6 0xd496480fa8a5700341fd852a8d731ae49924229844e08a487d4705846e07ba380c6e5102a080a0adcebd02b63bc217fcfaf220a0bfc88c46ff9fea16ec7f74493849e157424981e503a11bf61f2823a8df704fc37d46ef83f203be07786ef06a51bee0a58fc28d7b00e401b9034876b1af485683b521c51bae3758f448deb0f4c0ce46efa56a1212375cf430b823cca374ca53152a1b4e1c18a2a8d9b31b4562838716ed07760ee83688d8729545be8385177d1b0696c8a43152a0dfc52946bd8d7a3c04134909a8d7b099c1318ef28acf052c2b346b98dee1bd437c8b8687f3114422583f88d6f0e3455446b3a252449c2e090708d571c249fe87288d374bb43ad46238c46321434bc5450a82329234ac6970d2a16f42df913a8d2f423484985bb210d1a568a085c12289032691480c883bb0774650468f81fe00a46504501820214041138606830f16d40c387648d131a0c37291cc8967408c7d481751e3510161b48a530d7a293a154c86101ba0aa2150c2a1080a0a7c1528eaa880b12cc75742a1880a05d4150829f054a3ca2150cf2b05423ffa202c4051efe0a84792467d876e0672089c693022519de6738a0919d510d60068441086a3a220a6cc4f177205345ac46718096014425e466b89f2293a331cc35168213e45f746618be20b9415b465f9162220232ecc35075a2fba072c00d07f60e446f58e951a8e37140728da68ca305bc7c6461b8aa6068a07ec0fd292514a65888593163911863378a5e81b714a425e400781b6001a0e7d2d7039d059e0a0816686130bdc18440c980860322075c0eb08c111b630d8150847f16bc11f423d88da08f2322c6f910110dbe390836e852f005414b463782e2350a31ac04900863d022ccc3cb0746154c292c1990a4a067a2b9c6cb272d015e67a80570dd505463408150844b15cc11245758b6612f2259c2a11df10c762328f8709750a461488603063911e623c84b315d514062cc902f0446411216ec2dd0a0231541d58c128a030b745af44cb8aea2452148c603052219fc25d42f587961df40ce42a9855206ca04bc2f5150a025c53b42f58996025c28042ed85da0bd47b781731eb10bd6176817d0c890bb67ce906b02de40620e7c157042a0bb411d41c983920bd40e7828e8c57452c95a837288c352649ef403d88c200f2303c63502e205bc75d455b8ab63d5c3288fee8ab7156c32881711d85156e3038f6a8397072c1064101820245da2a8c1811db1141e350824f052111ae2ad8550832f05cc0b78fa082171b6c085413d8a0e065a009c13d002505a633b8168813311ac04c46298c5218ac7898171203118ae0b9862a820318dc08081711d7119460b7817b1db1127633986810939121ea1c90d3090d19160bb8ff28c874ed42604013866e004a28cc5f91bd2373c6ed8d8d1b9227a428c833717cd15fe3b585588adf0bb406842258ade15fc84a822521b1141e9278f5902e23b121b1c869296d05ae1b1816b0a0e3b347a5463782023d3a31aced302f63d42318c083278918be34d8c288c5705fc76d4629a0d63bac0bc8ff28c3751d416946199f0a05dc8034617828e1e2a14ac6730d060a5230acee702f23fba149c6730d060a4a308cf9902de4052307c67525bd182e3389448867b421c19e90268c0f05d4773433d82de3eba0e3c1c703e90a267e790f3067a42e20fcc28903f1180e33a9230836b06d47ae8f6305fa3d920eacf6103aa41122ffcf8521ae0c0484c45f58092011c0218f388be749b422d85ca8bbf00d401c80331d8115e6a2793ad0af1035e06b85de8bdb085c10985148adf15fc2b745e5808e01147e040d781ba035a2efc0d701c2036477345d7806a00dc0198eb48bab24a445a8aec8ba300341468d311c4638d422a8df0814f10dc05345cd8b9a43f47f18337218d17362e68fd106623f2a2e6c333067a42ea10dc227043640fa2e5c6570c9e08e49ab456b8072037c2b545b181ba037c878455b81ba156a2a8c5510ab5166611082272061154607085508aff08a411082270ae642a22b7c5730add15e62fe86e8811f03f40474573842e514428a456f844608ac84f456b887a48aa0dac1b505fe0c048194569877e0faa2b3c22b08d1059e27a816681af159c06b80df1dfd159e76f80db20950086878802121d9157602580e30109156e30884d11e79061e0c3853c84e33e341388f488aa3034c798444980a2112404244239d963f1c2118fbe87bb09941ee454d8ede15841e885b08043012401042719eae09c47d14469888e2eaa202c29f054a3c821f9c0ef09bd09c607e827081e70fcc01840978b2a164453e400b8282025c07987a9001620c4202446788d2119a294c44d0a52054c2b0444f889e12ea2a1c185098114ae3398681093d094e3d687a104a5149e77481791fe1145e02480472081145628a85170452086c85f45178a2a42cc10f90d88a2b08741158227216d144e0718553049e22f2288cb73172e0ebc5814487a5e600c21e3c7010d2e33649364023872e0454011858127c21c043b6869700760da428783b70a22452c86985f71186121c1e3867f06e514464c3896313d627041a482bf89ca0afa011c7dd076e008a287c66f191d09ce087827286c705ac0bf880c80470e5c34b870128721db45c18023022a16141cb85ad06c5141e0bb81791d6505ae923816a8027) (ReplayFast.packedGroup 6 0x42b47cd8111060228e434d41e9876e1bcc2a285950e2602cc0f484eb11621f6c4218881117217142e1872b015206941a183eb05962af41dc86671366064a0f4cc6b15c607a466b42f18b5a0d9436685b90ab216b42ca83690a8a44843a8914485371714395817305f21062139c881117213ca0e0c3850d6d04d6084859b0b720a6c09a84770e9600ec0e08467177a25b44b48b9f15722df43868545080e0bc40b18247110622eca3c85c50b8621f48dd836b0d76064a0e0c03b03b60a6c2cd81c10e1a1bcc139835b18a109ce2cd829b0076076c0e085450b7230ec39b855919161c8ca488e58838333a462a81c115f504d6084829b0b3604d45dd803b04e61bcc0ed870d18a233941adc4eb05ce058c1ad427398f62ef46748c5515f6076c1ec413582120a6c2cd85b90b1204d42ac869704e60f841e5908d01663c740b890288537166c2d6829b0e52118a14dc5ad06ca166c2dc829b0ab21a5c1ce8b7d15722e1420382b7813e0adc2078f10873b16b41b281db0b5a0adc1ce41db880e076a1cec6971cb2103c788839d0f2a306a207d35906a64e121cec09f15f10ade3a891488537166c09a85ad06ca0e9c139c5b90ab2163434b911e84b30e1c12382e702c645b41b54251911a02a20a6c771165104263c6810908ca166c128814d081e0a6c1398259056e1aa459b42598b72119c5c78b73160614440b1825908250ade15b839d0d7e1e14384852106410e762c9875b11b6236442c91dd073a1bcc20f87871839107e2c9854709ca4c8c92c942e873b30b413f8b38856f309c59a8773195509ce00185b906be478c1db86a30cf60954171836904e632a4640841f25ba0adc5c9429b88ca103c3ee839d17360a6c5bb439d8b2a1c4c17d84eb11620e7442a81bd18410bee61a827f16810536128878d0b361f745a3847f0e260da436082fb0299133e3118c85102221343af4251821216b43a583a319a104262cd878d04a204245a3822d08ff0da43b18b92845b08b41ce8b9b05370a6c584439d8e260df4173827f099e2d02116cc35182e08b459242fb8a36169c5cd41098b72118c34f839d076e1614084932e84a31e342cd85b908de16b4128874b081e0bec23f8b9516e603fc5b2447f88de103c2dc825108fe1d8e3848c2b04fe2cda23fc46f081e16e41288c2d1672095413f42fb8b7215641d182fb06d21d8c5bb42fb8b2a0da42a28e9b22420df42a285950e261ccc6108b2509c61aa417d91be84a3094423f478d8e961e342cd85b90ab2188c1d187990f2233223cccb7d177a2e340148b708f2331441be8e590f211e5639b8c7b0e4631823c8c73706d21c8c650478d80761d2e231859a8e3b0b9c1e04667a08e199c32440b3a6b202ca334c2e7099d140e1c5850316f50e2e1c3837d07162b221ecc2e707b1146e2ca871325de1be4463851b22aa2d042048c348c8b032c1dd824d0986112c322425184a24e4c1ce86e706e90706173824702c60dac90a9478826b04d40e0838b15711916078819e86cb0edc1b2435b86b651e22a1c1890a85168682e90111f21166e287876d05b1165e0ce877d09610b66287876b014708bc177822f0a1e028c3c88d1b076e166c9298bb90b420edc2cd8b59076e0da46068cc719c60ec48f884eb0b2e39c400888da84ab1c4c3a540bd876e470c05e83df05b2456493d40a38a1e168411781bb076e1e443ee859b25a60da437680a319922cdc5f48ad90e960ec451340a38dda028c12a8b4115c62fbc1d886a90d261e32051c70d1776303c57c8ce506920b9434984eb014619a4322871d07b637323c8c1bb25251e3e1db859b8b360d923c6c71303f904d65df838715f902ce05980b50aa6009403c81348f17091c82387db10e64534462478784fe2cc23bac24704922a8a3b1c0ff16d508be287876d045d1d2e384871517d508be1178c4f0a1e1dac1178c0d0d1e0da2281c37d07022ada14dc3af02c60a6a117c50f0ed6077428785a10376140c5e48c2b0e361d2c59280cb25fe0eec5a381a1182e2b14090838d18421bdc271934b045e233461a8863021e4d84126474b98561c6c35483b11842138c3ba8c210dee043c3b188db11b221643bd934b158a1d1c1bc92d90dee2e8495c874a8a071e1c2818be88f0f14ec1d68713070a1e1c17491ab14651e1e58b875d17b90eb61d783ac8f0b1c243898c2c8eeb0da461585a718691dce384827e8ee32c6c07f8b5c8e470b9c39140b7816e04840d143ad875a2c5a3acc0ff17c91d5e35d84ce8e97311417193da8e934d343a2c8c710e6233439884eb10951c8e088945a83f31a840fc849e80ef0eec03b46698df20e2c3a280a3118e19a48b5422d8d52192206ac0d5045a3cb215bc8db11b24f2c15b4365a85a0d92267c163099e199c42f435b8e6e0d6a27dc63b09f5147639886f709c64ba428e46078c0e1c8a38ec19d033e510438e44198832217a3a0c3b7072e464a397c72f02e605dc7b9472f9eb605f47fb46378c6e379a0c5c18b1bcd18de31b8dc08e5b52bc6e944b1827a1d440b54041808243e2250c4a109623b940b78ebe8e53160443746ef8dc61b5c37747239ec63b840ba8fe88e3b154c0b546ef8dca1cf2009c0d3002512163778485077a090238cd0131f2a05d4785408fa02643cc7e99115011e430238bcf051f1205d480546b5968e1ad495a82c481f7))))) (q (q (q (ReplayFast.packedGroup 6 0x6141e0879707820f5400d877d04e6178402b83e102ea0b9c1f4827107910b9e25984470b760db2138c60b0c1e150a0f5c175066a1c6200dc3d5078250b413985e10ede0f840db809f0346161400d848722a60b9c27786db095a14f200dc3c10bc206dc0dc83e707aa316c2c281a304e61dbc3a6874f07c20fa40f592e500364e749c541eb813e015c0d18535095a07ac0658175079212cc9c5854f0892478422385bb04e217341ce44479f4a05dc81043c987920bca0f5d19b051a05a42a781eb08910f261c0838707910e6619a8447085a1b2432e436da03e05e478b430b885a471c46e88d9113245f4185837d073203fc1b68b9c87332db45b3839916d10c2e62591d309da03a4185445986920a22223cc0f18a20eac5ad408d9fb2430c88b90f7223a1c94046441fa0b610660a181471ed9104e21e8445226d016602c9315087e44ca208c43f088e44ca203c40716f9103e55c8ab10b262aba203c59316e90b9608885c1270902c60d18133016200c20bac2e5036216ec80b8f1102ea3e6a06ac5b91e5e03547f54145880e3d940a29068880f05240a08f9a856f0adc7b243ff8c22419a1ecd3eb202d0f062d9809e877311643c1427185ca186413881770aa10e761be838715750e5e71d8dd286d71c9416e41db870e0df40ed8ac1158e0afc561435b9792077461083ef18690c4e0b88f1085f33cfc7e9801321810bc61528f3685cf008c1b9915302d21b6c373939d0a9e14e2172d0151f3205d478742d982b609947fc42cb82ee3d82084c1090c2a05cc0bf8ed882133c3c80a81710211094e7f58f2f20c6094c83242b7a0c641a427e88651fd50a6e11c81ee84eb09d40b9817d1ead09d67f781771ed509ce2d4809e84b32c245b5836917122ebc2a48ba884a3147c64f4247964a2ccc0148b16825f047c08e935f025d07867cd8301215906f6a1d8f3a8363406c7cf81751e2904d69d18f828223042426386950ea241b42dd90688213421c3a890668153112c07840a59162126203ac71f108a225403a409f813e1da40548b930152027c0888bb90b6e0efc9888707014a04d408481b10dda06f49698b9b16ee2dac9708748837b1bb42db93110db21b2c96585b908de07841ff858d08221ae4466888d067212245d741b1a59616dc988870716da2ec45bc85f105d214745c541358b6e02942dc836506d215141288b9a822316dc1df8b4726221b6c9978bb902130da496c8b7716122dac05cc4f9241e4d32054c09f021202a466385b7077e4b2c98880a90e0e029409a92ef119a16e42c381110b7215643988ad926822fa46408e97017104465f58cc11956198464140a9877e06c405483a70b6e4c4438392cb014a0e2c1b485450b7215640888c9f1cba396438e40a98b6e4c4438392cb014a1cc437c92ef119a231c42c888d037a04d405441b1836216dc1df92cb06ca4c4438380a50b72091c2a28ce304a316442ac854a848f339c6088d110e6a0b942f883c1194506c62db83bf25960d949888707014a1cc437c92ef119a231c42c888d037a02a62dc85590b0e06c42a280a9228a16445eb41b19912326c5ef84eb0be2501a084c09f0b6e0efc5a393110db61b6499786c10212331c9778c2b0362231c0b1822da29a2b8433141b1a5de231c8a68c2b05ce229459b41098b6e2d1c1df92cb26221b6c9978707014a08b4360810905ce091c0d886f306b6338a0d8cce716ba3044275859102c60eac0d84109a4aa312c62786f925de233412885450211094661b856d1795091e37c92ef06b6231c8a68662845b0efc09ac5b70af5044662585f1022215140848c4e8223314c6118bcb0e620b941e041098de64bbc4668251179102ce37980a8814b143c3b382d8813f042404f874b1726166c059811115b204d41c385b9076e0e5c2ac94bf26820294640413586d21c2409a859304b230aa09ac759184d0446059859b022216b439441118b5a0d942dc86450ec60da2059c59b0b722b74665803b03b61bcc61882e7048e02cc6568163099e0daa059cadd0b3616e42d685590c461ca415b8c68813f042409a874b013e166c17880b306f21654389811109d60da44588545110217142e18173098e104c42f88a90d9a258c1d486a910ee4f848698b0910c60c4430484d482232e6c059c3870b2a1c4c57184eb116221540de8ad30e26165427588b11172220439985450de60a6a04fc1110b36042409a874b05e2165438985b9173613ac458888111720da42a285c50b86027c23b80b316ee25844ae8757032502ce34e8465076e0e5c13a8559297e3e6c0b7885f0d522c2204fc59b026a1c4c084874b05e204445cd859509d622c444083690a8a17140d381a910861f6c04f822d05322acc5bb896112ba2e04123878b0c8e4a5c8b2409f8e26165427588b1110215142e281a70352210c3ed8023076e0e5c9f080b303ea2acc4b0895d1702192404f86670c8e1aa494b8ef08223166c08481350e9604441b486f30a8a165438982cb08ee0be42758669116226844ce827285f3166c17881e88597166c08481350e9604441b486f30a8a0bc42ca8713045a0a640f484eb0cd222c43ed8881117217142e187270e5606a40d38445045626844ce8ac5182e49dc33341e9862630d2088c023072e0bc49f081f5076e0da437985450b2a1c4c2dc81e908ca1a7413a8559297e) (ReplayFast.packedGroup 6 0x20f4062864f0c96187c018829f0662081a018c0311d6e05c47a6403182f605bc76740218ab6175c06b803100423b74013d3e5042900860238e28800b09cc3b785d900360f0404f80d5000a0134099813100e200841e980ed05ae0a0413b8325033e024ca778aa1084e549c67f9091047a136a010c09f000a04cc038877d0262013406a82730ede176400d83c10052008414283eb077606440ab858b050a017423580c10b72027c2848477092e02ac013832f047202142198b0f0bea017423580c104a6023c10d8e29006a00e47b4408f85963f9a02ec27507fd009e23580270366017404787c7088a514a013d2d9056d00861e080d504e6006c3b785d9000a013404f813302621df4038802900420f2c0c88026811f1cbc0cb901c80bb09d43084021833e0fac071809329de09f41459527078614ec01040318062421421f90748063110c21e90768043067ca77847700ba024c07180c10b72027c550823d0062008421394cb0dc2124c04780cf01be48ec06240cf9b7a05bc6c140c5899a029e2218412811f375c6e88ded06d6378a010c1bf04c2027c84881d1295a488c2f68021011e029c06280dd0b6243ac2ff83b8811f038406f904d1ec240bc0ea9053019e4122010c0c1011e029c06281b30f8e1fb416a8020818b421483d9075207220ec7b540a7a01e194482c408f814e38a4266804910a61f240d9903720e6420c82b8a0320f900a61e883db00f60d740cf82370126144ca93802880e3001406a82730ede176400d83c1011e0f6c1ef83cb00e103060b384f5083d01c63be809f026204cc026819f0c0e0494038872101a609e407980c1018a4f9c10586af04120c7c1ab86330c9a0212079c15723c9034e30192b280e31df4080855b033e027c0988133009a16e4069853100e203d4063842706a2079404240718b16180c35080710a0e03cc24f40d381ae0a44143800f04c2034c362938b0b15034e06982a90121034e069810a824b13d420c410b844e0aa484585171c51023e002801b02e90016139876f0bb2006c1e0809f294e1bd4047800481a711dc2c540278556190a002c01b026a0fac1dd83a9004e027c1e082730ede176429a8051083a03542dc85090336030c25a80c70852109c25c94ef2a4e11dc24d810b025e047c08e86cb0daa1c1c36b807f026e00ac31781f92996083432b82430a2a001418586c2800b03dc00280d3024a06cc35e8144824b1f043e387af107a04940a784cd1fb105162f2906721164872085c0c701860584042810b03ca144a085c33f06a2042c01841358782006c1e8819c81a7038406e9066804f0f0400d8027011f0f2c0ce403397920eb46074027804e0f441e983bb013e0f0400d82730ede176406a85b902d604bc36a872125b205ac04f808f01a60a340ab860f0c16035c31682610a12162ca61811d03f200148b98515006606cc3e387ed05a90356139876f0bb216e400d83c1074e04d43be815b028a068c2a9819f07fe0f4c26881b10886162c23b8b0f01a906c61ec90688347006c1d3813502eb1df40b5415b8a060e2c0e0413580360f0409a8553033504d601383d107a609cc3b785d9013e16e400d858b08ee2a841d386c101ae027c284816b011e047c08e80d3010201fc01580f7000a195c0f78211045200cc0d987c10f861f1c3d79225107a0494211814f0999034e0a486fa811f41a4189901680673b8c2f2905520de422c01984f6804f0f040ce801b84e617840dc83e907c21dbc3a7874d0036023c24883f3272a31cc1a9946707c6020c1478027289d023e00d83e107aa06e4315801b0bc2027c13983c107c21dbc3a7874d07d2023c09981850e72034c00180bb839202ea069d525060a12f40a8852c81931a8c12c805706fa04d406984e11841023e2f0809f04e60f043b7874d0036161424b9317011e17cc1e38534811f0f041ea81a304e6178400d80570b0a122c0d280c90a7e468404780cb08e61a8c12c813586fa312c069870b03ba1b2417d40d385ba308c5e58c5507de30da047c27307820f541f085e1003603248d092e50a7e16141f383e90c9e068c02b861b09160694065847304261a8c15581d3011e0964379845901a61c243648b11061245fc5e140d397e62f345f184e509b9023e16e808e8193193c1e083d5034609cc04f85e10ede1d3c00d81b707ce186c001873907d214d405fd4cb0196109c13d83bd0482157205dc52d097900a611e803080470b7419a85bb0731006e13985e10ede0f841ea83e907ce0f0404f942d003604cc2c2802900464f843ee91fd06e6121c8a98323038e19fc12e84ef06de0734327824107ae10341fc81688053178400d818507aa0f04a1681b9005202c697283a48053027c00d82730bc2015c2c281850efa1dbc3a6874f07c20f541f483e7078205d4241848d016209c414c8117287e02fc05d80290702101c0ef402995522aac55a8029154d02ee1c3839d06fa02ec0ed40bf8bbe1c5c0d881351ff2089c05f840f06060ed4132804301a6052c76a8f0d1d6210fc97340bf844e07840ad8301029603647a98f971e463ac421f80c8816350b409983270e72466c05f824f039202c419f852d079909c636685e1003609cc02b818507aa0f043be83e107d20f9c38c81b1026a0b741798271287e0a84123427185b20c0c21082a50a5105d600d85e10b0a)) (q (ReplayFast.packedGroup 6 0x19cc2fe82370689027e0008ddd01c2372a04dc09b110a08846f940998eee0262024c09f0ca63782021c0490086357205fc00d087a10fc74640bb859e296205ac00d07f6265a058cea31d2216fc6f340afa9de11b2055c38525723112053cdc71ba634ac22a8dea812302446f0409f829605246e7409b910a387a02cc38f0126016204ccde1027e363202cc017001a0fec1c880391c523a349bb80588127011c0228d8e812335040bf8e5a811f1cb4a578da902ee35b2046ce3b072e34ac0bc8da880f301bc03484de80e3527467a405d803e01ac08c40578c42275a020c06f00da195201fc005074216dc3b74037a99a158ca454035861a15bc12f40318fd634ac6e981811ad900be305860f097d008e01181bc804f1c3c013402d805a0a247e98337218100b6144833306623f22015c11f023a01e40ec4029829a2d82010c7090e2a0082013c70b1811008e14f82f0803743cc17c90da800b027c8c6800518b6006a002c3c1000a006c01282730ede06e41f08023004e0f541f481b7034a027c2b1840125ca01bc22b842708a64ce41d284810ae60c74a7784e70e8212dc1e4802a804f01340c280b08047027c2d9809f000a0094139876f00360f8408a83d507d2009c02681850046153c25e8577040a106c24784510ea6026420b86cb005e0d42013c1b9013e14d401384270ea6139c34e8371016a03c425b8741079207aa011c09f000a0094139876f00360f841ea83e907ce0614011802d01e2112c2bb8028805b061408a80670e7206e434e846509ae1d4c251812d0d961b4435a8533038612ac327848480470094139876f000a006c3a0818507c20454033873907aa0fa41f381b9034a027c40784bd062a10bc32792050056008c17f91270772450a011c1a5005a12dc01184a6805b015c0d280c91f9900ae88c912500464442014c7530d961b4429940278d961b4429b40258376006a010c711180d006e04f801b004a4d7c3be85b300410096002802504e6009c09e82ed0aa60e8c3b74027800a0bb404f83cb041d009600d8005013e167c2f1802505da1df40104025813e167c17a8005013e167c09e801b0796067c26c94ee8037001404f801b004a0bb43be83d30ae100961ef801b800a006c314802507961df42b8809e804b006c002813c8037006c002827300520bb43b7811d023e00b40158025010201fc03c80af22c2045427381f3004d00a600d8273013e00a42cc876e8053006c0028273013e0f6c1e580310e820e8c2a9819f033214bc3be8f270182168402b82270d660cf431a80288063006c139876e80531bac15280290b823ecc0b7902880533dbc846803f006a3f1200dc01b013e167c00285eb26be04f200dc09f0b3e00142f5935f00360f7c1764027a76a20a200dc09f0b3e00142f5935f0b720bb419e8f2707b60f2c07085a1033a1494099939f0aa653bc14284770036051c0d987c7107a53947d5816f2049006e23b8f270b42089c19e80e10b72006c7b7907f0286012421b8e28803700d401b8f5c800b0f0400d800504e617743b78127013e12c43be935f0043066c2568534800b0084002876d0ea2006c1e08273004e12c4084935f00ae0b9404d85270dfe16ec0bc8eec804f0084002801b07820edc2cb4021800a1db43a6874f0ea21ce400d83c104e600841f283d301da023c0cf8553012653bc00182d7050209dca93861d299646240ce877d00ae33fc02e80270c9e16fc12c804106fa05f46258fad1f7218847c04027836a0962010c0050eda009c010815f25ca0d72010c027013e006c002875100421db43a683c104e60fac1d483bb0052066c06180c729de549c98b80570be60da40ee824704b21c2413f835a805300143b683c10322036a013c09f003600143a8874f00421db43a68739078209cc284802707520eec1e8802904c2000c0188535294e1074028819b0186031c21394cb2a4e30a42e5824304f6093c1de8071017e0d3c02b81370e0e02440d4809b011a05cc7fd9001201e0bf4156409b85ca16fc2e0817320550246088830b03b900c600280290006009c04f801b0ea21d3c010874d0e720f040998191017500a600d83c10aa6066c00d80050ea200841e082730efa1d4402e876d00ae1b341724027813e006c00287510782365c1f5819d026604c40144021876e00c41f5400580360f0400283b70042009c1ef808f81da18aa03dc725262901c60538411227e11048974027876e009c1ed803180f618aa013c3b707d60e542a9819e804300141db8021004e0f7c11a93e1229607ba013c00500360f04013877d0cf9009e0028021003609cc3b785b90bb2035c1db835f0fba1a3408084a10e0a50fc0f7829b0182181c10b80310122422c76e8047013601c2010c005076e0f0404f802107be434c013812f02361b6c03f807924f64afc170402780420f7c00d816a8043006c06b83c1000a0edc6cb809f06be09cc3b785d90b720674346819f02661df40b5855b094204041ed80c10c0e140404780210b161a241878495004d0086010858a811f175c0188edd008e0cc4038882310421f5c1b380cd207500c60d980310f82208403840278e7e009c12b82bd0d0d01c614f83310765008604f83b7033a04cc3468d97061e11dc3be81010942156c06b85b902d2127c1bb8699212201c429d802080e306cc3e087c70faa) (ReplayFast.packedGroup 6 0xc4012800b001a0fec2fb86730bfa014c001804702aa022c04094bd00b201cc1f383d50d1201f41a2850b01062ab4a6680370192040c04d83470872317c270937a80fb014c02c8047001600c43b480870d120f9c00181d7297a020401286d70dca17dc2e880e1047601f4063407380a6000c018804703ae0204295807280fb04bc071404780a61d44001808f0432030c04594bd00620094005800d07f617dc33985fd0ed2026403e9473068a07d42858049010601fc10b82f70102533401b8093011a025c023407d801a0fec2fb85d50ba2031403e924281330b0471a8deb1a8e0ff4732408f811652f40188025001652c41608deb00b202fa045c031004a002c36b86e30ab222dc22694cd0a79020601280b4808f003401c8ea71c9611a474e403180620fa401880470102000c37285f70bfa0f9c0f381f51abe52f40d58e351cca381c6c48dc504c605dc04540818062009400586d70cf20f3c3b7404787c200c60128081008e023c05d80310132000c40a870107ca357c2fb85f9147e29045228a2301be18f404f4099808e02ec01880250102023c37285f70bf203042b281e71abe0a5451f8a41148a288c52380df0c7a026415940c187ca0202047c6790d02039c2278910808f02042fb85fd0c2602eca5e86e5040600341fd85f901820864047855f07ca357c51f8a41148a239431e80468183002c012808100061b5c33c92cd0edd02ee1ef8080811717dc57685f9144628b4514863d26cd0206a5e80590176022c0408003001615a43b740bb80b252f4012800b0dae19e4045808100061dbc1e8876481170164a5e80c10002023ca448e651b1237149b3887e80b31d44029c02500161b8c02940479cca37ac7268e071b12371400080cf044603ea012c02507d2028401280470116002c05d94bd019a034440a82010952010c0688e0f05ee012421a800d00720f4ca4482d71bd639347398897000203741b14047811602eca5e8025001600341fd86e5072202840698003102a033406d823b009200ac053881701ba011c02c948928c9034e05080bb297a009400585f70bfa0334068861301b10346372823b29120a7452140cd87ca0092050c0050176009437285f70bfa023430986fc813f381c04cc2691a8d022e01280bb01321b941f281e70aca022a04cc6e50bee17f400280310c26080a012c099013e163c00586790d0617e401281a50142131c1008189031e06343b4948b058a021c12a850f085a4d8c3ad40a1813e0264001800b004a075c29586e31af501f606a80cc804b0264005809f297a00940018219018612a410087510b1e003401c8769010e01f404694891c6a39947508e4d1a8e3a246e28415055e1e4c050407d801a17dc2fc834328e603042e880c701aa2bb40c180cd1c0e351c302817f0d5628b2012c00b013e0264a5e8751000600341fd85f70ce617f406888b702b2533403e808305460d142e8808d082a0092068c0d1017e37ac31f8dce81a351cc06080bf817e0034a448e351d2a3a84a328415029223d42b540cd8bee17e457680e915e103262fc85fd042a24cc72640c18d0619cc147800d07f617dc06440bfa0c24b8c160409f813202ec00185f70bf2193c040809e81771d4404c40818dca17dc2fe808103e9027e34186e50ce6080c1478005291238d47328e0726ce098c51140998016161c2d7876e801717742ec800a808f00342fb80471c3a382c6f78a031c2d020606081e680b3003401c80cc80171db42f0800a800f003474a80071a8d002e2e4800b0a56016203dc52b001a0fec2fb88bf01be31ba012d48901c9002e00585c9027217240058025017e16e400680390dae1b8c34186e50dba17dc33985f90bfa1b3c00b80990a6e027c05d864f0c260f9411d9199012603743bc87af023e047404080f707ee0d1c28c94931b42364c03d8da68177009400585c9013e1a0c339828f28e602eca5e94891bd637146d381231c9902ee34185c90dc61b5c29b86e506ea16e4117409f8aa60542005c0250dae1b8c37285f70bfa1b3c04785c90e7a162c23b800b0c26080c1f2808b9abe290a005c08f017e00341fd86e50d9e027c04581e7297a0894005408b813e02fc00689bb297a022c005d4891d4237ac6c4800b1b8902d636786ee813717dc2fc8832804b009429585c900b31b3c377858a804b00941ef85c90272034c1ed85c901da11dc37186d70a6e026404d809f017e16e400680390cf21b9436e85f90bf61b3c935952b07ee020ca43809300b21de4714860d0f5e37746cf8e8d26ee03f2012c3df0b921b5c37186e50d9e0f6c39e94bd01e20cec06880b5004a5224a3688e4816b0cec04d86e501a2027c05d80bf0b72003401c87890f8a00940d980b481e30f2c0cf40eda9de054204ec383013903860708e6281c7119c23c837b0fdd038600685f71d4e351422a8e0481bf00346fa86011cc9037606e822b043e382a06ece4d043a387206dc1590dca17dc2fe935f0476184c11a88150592000c06cc52b0b19035e00680391bce185c72440d584c6099c69640d38bee17f4142831b03e9033e0a081471ae90336000922a8087010c0f18742801713f400540b58dca034405a94688193371c49488d715d9029e14a800d0bee029a063c00d0bee34dc6fa83dd1cc9031672d85bd1cc5030e0008dcb01b234aa060c00d07f6))) (q (q (ReplayFast.packedGroup 6 0x212038d0c9221e07fc1c18aa28007115c161800303cd00ae1b4806704a1001e00784c7077e1ac42db836926fe1c1c36c92cb0b52019c39d8379005601d45ac8c4f07ea28446068cc71a1a2bdc124812909f207fc05686a7069a0d2c40980710c4e001c16686250fc64edc78d8505056101d637680810eea021455e8af115462b6417481ff07561a9c03a812a810b1bb493888c7229a021404193930cc502163358a3081074534439816328f6224c5f440818dda30ac562854524e223443bf85c300ff043c2c88c3480f7003c0338005146228ac5278a4314a6044c54a400f877e1ac42db937f259616a43b5873b019601ec0658b4706d212049ec82310c62003c0cf83e1115600ac0028a2b14e215141da407d8196203c03dc3e9033d01ce1cf92fb0a4649cc1ac917280e30ba41d5824911361e0440082b1016e0d02033c3690d6247cca1186db0b6e0f143b5850f259602f411f868d22a60bbc10a83db000a290c5188a7b149e2a3453883490b2242f202fc0b3148500a6014805e807b1a4401e40658d5a479400c91e1039501860b1832107da1afc363887b094a19b43328a4c80b30e145184057848e0da2029c69324e20fc41364047808e028a024c0110bd500b627285930149008e90493f6802701240298179200a3ef479580131ffd006e027801b005a24d200dc02307ce006a029cefd1d923abc0098ef880933c1c0bc900c808f0014082822e808b2d340748b5080830e0c12540338dda507a013c02706d100463b685dd00210006000816c80570004077402980020252012c001062d006600086868023009400c80110afa29ea008c76b00220064202401180322a542e48735003200942be8a650dee139454b8037262e4bfc5188369149e2a348f8845f0be2236c8f680110d26290c8048a2a80331dac012857d003200a4021867680530064020802500864bfc01482511822314c0b18064804300ac1b44019804a00640208043004223643bd836925d64d3440d83850d8202ac14b8ac480432a84010836925fe10b412391c723e200ca021c2ef0009010600282ef03b900fe45c819280731a4452d403794f60da454a85a714e1002e2dc800a80632f4407f8c16805707a4672402797ba1a3c6104025804a162c3b58355080900962c585b90ed6463405140198b72028a00bc76b080900363848026800f1c6c21d400382be1532000c019000e00040ae80030dae19e437194e325ca15640fd8067030e1dba003c0031d3200040068039297a3a940038c5b299a0bdc00b8da3008a159c1f38e488033000c00683fb0ce652f47528019280a00340008003004a350c018802b000600046e08c5b001a0fec2fb804902f2398449f831b293e200c638403180063a64000800d1b0e13f4018802b88f617a47484025800203ac00340198bce0006000806b00de00942b180368003000c6f380010082009400683fb0ab2538c9728509008600ac0428457093a00942fc85f700064b9444e8ea500e202c4748800d003200fc153847b015e350a015c00d000622747528441007217e42fe813702b2057c0a98d871c92368c07c822b03ee0cdc0864019804a17e42fb800325ca2274752807129c6011c015803f003202c2023c00d0bee011c52e403f804a000c01f8de68087010402180250bf217dc00192e5113a3a9403894e31bce014c0158019007e02c2021c00300820094972889d1d4a17e42fb800d08820fec36b86e30dba1b3c64d8c95100619042bc82f7138a000c6f3800114ce010c01540538bee17e45304041801a000c01285f90bee010403894851bce3a642de8ea30136150427e84e11b0e00fca66948b14e500fe001803f056901261538a5c808f100c5444043a8e6035a020d4bd00063a9201bc2d100820144027804d000617e47528e191d0a1c0c02b40258eda00942f18003001a0fec24e80250b72379c74880010b9e160c0448da308da04ec01b81ad29de18da01bc00d087a00043e3883d09a500c62fb85f918b100ae001818a804b001c36b86e3004a174c0158a81020500ae0018ea30bf217dc3278ea51d321b5c37185331d0a14342124025800617e42fb864f1d4a17ac3b585b92912002e2ce80a2800f17e42fb864f0006003474c8ea51b0e13f404d40038dae1b8c34186e50bee17f4003806f00da007c00580250bb64f7c9dd826b0056000c0f885b5031e0ddc265803f04060012012c02b0ea2001c03685fd0bee000c0f8800b0dca00941f3823b000900ae00580070082014400e804b00da00341fd86e50ce617f401883e707d20f84002823b068a0a4c63982d28017001c035806f0016010c03080370006001c005804300d200748b0802b004900de003800b006e010e0208051009e013436b86e30bee17e41358475068e27744e889d313ae18f492189e8806f0284018c0070bee17e4487890b11f223f401286ed25721c2c31e853f283900ae005803f01190096168804100a201342fb85f911e6242c47c88fd0c7a0652003c03707d20164a5e808b006e00c401286d70dca014c0018815000e0f9410c8049047603840978103102e010c21a80dd102a029c000800d00721e243e29201036616f40484007806e014c001881500b252f40458031004a002c37294b1008e012411d802b014e205c06e8cf513ee01ec1608d4702fe001a023c3e5006f) (ReplayFast.packedGroup 6 0x360dd83d5001a0014007876f080a006400f400d801e463417781bb0a1e06940128369004e0774010800d09c200b2012c0410e7200541f383e1036e1c8401281e70dce00aa020c1bb0edd00fe05484c4801310bc0048328806700cc374402b80561d8201ac735057500ce019838507022bda019cac5071a313a015c59d003a506200fc043003e1db423b803b08c20da45328a7b120623fc38485470de2164c272802b0059007e3b6803b0b0a143c1b48105000a299453d8033003e293a019ca6514f6102c52d402f8c7a3112015c8b1007e016a00fc6f10e2a1ccc15d832b057d005e2ca833926da4822009c76b152e004c2ec85a4802729ec3b68a9514ca139400b83b706d21c2453286f10aae155452780131462117c8f88ba111b20b8c3bd932f261628aa00ec59d0011004e00991c2801310bc004400380060122008c0030021006e00184708033000c1b0401380060cb2003c3070007012c0288003097a2414002800705d616dc01a800300a2012c3b7839b00560dd2003c069003a001c8b0806b003e004c1ea81190065004e00983e12201004e003806d00d200641708905003a45842db804f0096013488083e70036004c179838100b226aa00cc0030776014a003c905000a012c003839f00ed001e2db80070752268c50c85b7120a00d4287858f00c216b400c402b8cfe1a1425f4007a20216b44828005073e0f5401a83e700c60fa40d285b700060144025802f296a119425f86a3120a001c287806b00de158400c805d0056111c16e86c9143100d62dc8007120a168c2e4804680672414025804d03320f2c0b5401980be27c2003c003009601442ba400380ca000c2d9942c8007001c0018065120a001403380790a1e01c40b2800300f21a742328905000a1ce403284c700a2013c00e804b009a31cc2c0875100ba50b4880858f095e06941f483e70032171c08b80630506079c01a8883002607b417186db00820b7431c800d006601142154071920a019400192f50009019e00285b9045e1774083400780061d9c2db80068007000c0328905001606ec6cb400b8b46002a001c90500ce000c50c89f9134628541c2807113d601cc2c9816305b6196c8de4071920a01441268071129101ce03284c7285a163c880850f034a096a033c0670edd01c63ae89c080cb0f5402e83cb120a05ac17684912969018e026804b07d2006a02fc97b13de03fc4cc40238b2a1d54011405b8cbe170a02cc93b076225c2029c0510096016c16340458bde17c44fe404193e226641d78940806727344c980ff12ed00ae01589c70a8a26da015c4e10a822772004c02b00120b7c0a984012671002699c840109e21b4499c91e50e421ab4919803309764c5c00486750622071430e865880671b7c368933923ca1ab432c843108ca1a64262801905720192015d33908b6479411987210d5a48cc2ab84710711003e3b48002800f012c028867108fa01e2001c76b0a1e16dc1df92cb00ce000c03e8007001e00cc00283690d8200aa019c00514a500ae5218a31069204a4546400f8056001e2db83bf0b52000c03e836926fe1b64033800706f20e7c00786ed00662f2455e8a4f0eea49c4463808327262fba019c3bf0b6e0da437687310b524b2c03e937f0e0e1b640198c4b158a2c942f886a70d26091493881ff119e226444f862708ba10743e940338dda0ba405c8b37154628c493888c70e8a08b2007c5b7077e0f841bc92cb000601f49bf870700ce2d6462783f5181a343412486a703fe13e4095881302421f8c9d381a0800f16dc1df92cb000601f403381cf000e003c5ac8c4f07ea30346868af703fe43041c086e8801f001c1df92cb0b6e16a4001807d039e4dfc38386d90db61b2c033800f0066312c6158ac5164a07fc03f90c5071a1ba2019c3690dda01140198041166d01161748b5115e20eac04e404185d20da4376873100662a8c0209271119a4bdc57084eb168100ce1d581ff21820e14369400f86d21bb439886b117922c5c5f48c05157a1dd435385450be21a4c1c19271119e233444c889f111a117419c872b09821f4c31d80e9068610748898bff0476189c90581d317a24d54029829f2219001e1df92cb0b6e16a4001807d039e0da49bf86db00ce01cc038800f000e14fc2a2804517d1003e1df92cb0b6e193c001807d00ce2d641fa8c0d1a1a3f84031400780ce16dc2d483bf25960da4001807d26fe1b6c0398071039e1c1c0038045180a00cc5ff40078b5215fa001c007001e0e7c001400f80ce0014529800f000a2a541df8369259616a40158059166e32fc5c9834906fe04a202cc3690a8a00ac02c83690dda019c46686c10e8d0166002888d00bd00ae0028a4e8007001c00783bf06d24dfc38386db259616a43b5806700e6073c001802b00e201145f48c0517fe1514019c68b0c7a00ca022c3bf2596193c1b485a9008a2cdc65f8cbb075607fc31e90ca808b0efc965864f06d2151403a804500b2448a03ac3ab2192443c0ff917480e3312c6158bc9164a311435381ff0a8a1fe2003c00f077e16dc1b4937f0db21b6c96585a90ed6019c03d8007039e00ac0018071189630ac5e48b2503fe151403f90d080e30da43ba8071157a0e0c042407180e22b6459b8cbf07060eac968407186d2151403a83ab221e01c41c18af080eb0da43ba8aa30082)) (q (ReplayFast.packedGroup 4 0xda43b580170016000401081dd00122f241c2875d02c6015c01e92ff006100261b4876b03ba1c2400680010dee03fc0018c4b04de1a940118019158a006c34981fd07520ec449c8b2480030004177800500110006007800106d1008e5ff88a71925005e2dc80170039001e2dc8006803313fc97d84fb16490006000801880170004005401f800200da00ec0010145006e00080328013000454a4003801200748f293390262000c119801a80031db400040198632346a00bc0110b49005600780078ede00060008005003d0006177801906d2143c015801f004a138401680070de20e8400a8739179200a4615855909c616b48a291210e9e005c0008b250d5247c4a1788db02fa50da00bc6f10eaa4fdc011801711b6223c01740298a1216aa003c01f005600b408740018d5a11bc0008029000d00b600c850f005a16541b4801901fe46345f4402d86d2006407f81af004a143c17b870917a226144c0846f0b5a00b4204875b2686015c35183a90986032c01f819e805b138446d88df111a1dfc8d680550b861714222822b0992069ca5b402b80321d5401383690032143c1d0875509c2008437887090b2600d427282bf05c622c41a181e710aa476a012c755004d007e00c8755004a007c202402580321d542d683650809006601d876903b9) (q (ReplayFast.packedGroup 2 0x16e40038001001a002c002801d00220edc0dd92f120120e4c0018b3315a2073c64c83b103fe0e348604011801e001c650400d800e2992004c00f004e001e00780070cde00243b584050ed62a5c3c781bb00021bdc00f859f0026293c00884e9000600e454680bd08be47b2004c66f0ed6001400e82ef000a) (ReplayFast.packedGroup 0 0x800717b90006004800f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32864 : (runProg 6 (evenMask 217) (s32864,get4 s32864 0) p32864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h56 h64 h77 h78 h79 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32864 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7326 u77 77),(R u1 Z4 1)⟩,⟨Z938,(R Z4682 u124 124),Z938,Z938⟩,⟨Z1724,(R (R Z5496 u91 91) u124 124),Z1724,Z1724⟩,⟨Z2576,Z6382,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z172 68),Z3758,Z7471,(R u68 Z172 68)⟩,⟨Z1114,(R (R (R Z4885 u56 56) u78 78) u120 120),Z1114,Z1114⟩,⟨(R Z1950 u46 46),(R (R (R Z5757 u56 56) u106 106) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4034 u56 56) u78 78) u120 120),(R Z7708 u46 46),(R u65 Z415 65)⟩,⟨Z1302,Z5194,Z1302,Z1302⟩,⟨(R Z2158 u46 46),Z5855,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2977 121),Z6824,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z669,(R (R (R Z4353 u56 56) u91 91) u120 120),Z669,Z669⟩,⟨Z1508,(R (R Z5359 u56 56) u120 120),Z1508,Z1508⟩,⟨Z2382,Z6146,Z2382,Z2382⟩,⟨Z3339,Z7104,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3606,(R Z7365 u77 77),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4730,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1788 u39 39),(R (R (R Z5547 u56 56) u106 106) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2623,Z6453,Z2623,Z2623⟩⟩,⟨⟨Z249,Z3801,Z7512,Z249⟩,⟨Z1135,Z5066,Z1135,Z1135⟩,⟨Z1974,(R (R (R Z5785 u56 56) u106 106) u120 120),Z1974,Z1974⟩,⟨(R u117 Z2789 117),Z6682,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,(R Z4150 u106 106),Z7760,Z493⟩,⟨Z1336,Z5228,Z1336,Z1336⟩,⟨Z2215,Z5947,Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6888,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4407 u56 56) u120 120),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u96 Z1539 96),(R (R Z5399 u56 56) u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6214,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3390,Z7135,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3651,Z7416,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1018,(R Z4794 u78 78),Z1018,Z1018⟩,⟨(R u4 Z1834 4),Z5571,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6506,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z315 79),Z3862,Z7588,(R u79 Z315 79)⟩,⟨Z1177,(R Z5105 u106 106),Z1177,Z1177⟩,⟨(R u103 Z2027 103),(R Z5808 u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2922 57),Z6740,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4224,(R Z7837 u46 46),(R u4 Z557 4)⟩,⟨Z1367,(R (R Z5288 u56 56) u120 120),Z1367,Z1367⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨Z3158,(R Z7018 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4576 u56 56) u106 106) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1593 79),(R (R Z5421 u91 91) u106 106),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2472,(R (R Z6278 u46 46) u77 77),Z2472,Z2472⟩,⟨Z3469,Z7189,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3718,Z7442,(R u4 Z155 4)⟩,⟨Z1076,(R (R Z4862 u78 78) u106 106),Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R Z5671 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2725 53),(R Z6554 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,Z7646,(R u4 Z353 4)⟩,⟨(R Z1231 u120 120),Z5167,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2083,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6782,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R (R Z4299 u56 56) u120 120),Z595,Z595⟩,⟨Z1450,Z5312,Z1450,Z1450⟩,⟨(R Z2293 u124 124),Z6082,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3235 u64 64),Z7070,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z888,Z4628,Z888,Z888⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5471 u91 91) u106 106),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2496 128),Z6330,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3534,Z7255,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R Z7339 u46 46) u77 77),(R u1 Z9 1)⟩,⟨Z950,(R (R Z4696 u56 56) u120 120),Z950,Z950⟩,⟨Z1736,(R Z5502 u91 91),Z1736,Z1736⟩,⟨Z2582,Z6402,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z176 1),Z3775,Z7476,(R u1 Z176 1)⟩,⟨Z1121,(R (R Z4891 u78 78) u124 124),Z1121,Z1121⟩,⟨Z1957,(R (R Z5765 u106 106) u124 124),Z1957,Z1957⟩,⟨Z2753,Z6646,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4039 u78 78) u124 124),(R Z7723 u46 46),(R u65 Z428 65)⟩,⟨Z1312,(R (R Z5204 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2189,(R Z5861 u124 124),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6831,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4358 u91 91) u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1518,(R (R (R Z5378 u56 56) u106 106) u120 120),Z1518,Z1518⟩,⟨(R Z2398 u78 78),Z6162,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R Z7388 u46 46) u77 77),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4763 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1802 103),Z5552,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2645,Z6458,Z2645,Z2645⟩⟩,⟨⟨Z264,Z3830,Z7520,Z264⟩,⟨Z1141,Z5074,Z1141,Z1141⟩,⟨(R u103 Z2008 103),(R (R Z5792 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2821 53),Z6717,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4176 u56 56) u120 120),(R Z7787 u46 46),(R Z518 u15 15)⟩,⟨Z1340,Z5233,Z1340,Z1340⟩,⟨Z2224,(R Z5966 u77 77),Z2224,Z2224⟩,⟨(R Z3074 u64 64),(R Z6919 u77 77),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z773,Z4418,Z773,Z773⟩,⟨Z1553,(R (R Z5404 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u79 Z2440 79),(R Z6234 u77 77),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3417,Z7142,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,Z7426,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4798 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),Z5576,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z6518 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u103 Z323 103),Z3874,Z7600,(R u103 Z323 103)⟩,⟨Z1181,Z5113,Z1181,Z1181⟩,⟨Z2045,(R (R Z5813 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u57 Z2929 57),Z6755,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4240 u56 56) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1398,Z5297,Z1398,Z1398⟩,⟨Z2259,Z6030,Z2259,Z2259⟩,⟨(R (R Z3182 u46 46) u64 64),Z7047,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4582 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1635 96),(R (R (R Z5427 u56 56) u91 91) u120 120),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u128 Z2483 128),Z6298,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3475,Z7217,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,Z7448,(R u68 Z160 68)⟩,⟨Z1093,(R Z4868 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z5679,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6578,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3992 u78 78) u91 91),Z7650,(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z5176,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),(R Z5836 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2945 121),Z6788,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4309,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1471,(R Z5322 u91 91),Z1471,Z1471⟩,⟨(R Z2316 u46 46),Z6102,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7074,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z901,(R (R Z4635 u56 56) u120 120),Z901,Z901⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R (R Z5477 u56 56) u91 91) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2500 128),Z6338,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3546,(R Z7296 u77 77),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R (R Z7349 u46 46) u77 77),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R (R Z4713 u56 56) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1744,(R (R Z5506 u91 91) u124 124),Z1744,Z1744⟩,⟨Z2601,Z6418,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z193 1),Z3782,Z7481,(R u1 Z193 1)⟩,⟨Z1125,(R Z4897 u78 78),Z1125,Z1125⟩,⟨Z1965,(R Z5773 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2761 53),(R Z6658 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z459,(R Z4046 u78 78),(R Z7737 u46 46),Z459⟩,⟨Z1326,(R Z5214 u91 91),Z1326,Z1326⟩,⟨Z2196,(R Z5866 u124 124),Z2196,Z2196⟩,⟨(R u57 Z3010 57),Z6843,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4382 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1526 u32 32),Z5383,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2402,Z6186,Z2402,Z2402⟩,⟨Z3373,(R Z7124 u46 46),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7400,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨Z2649,Z6474,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3839,Z7558,Z277⟩,⟨Z1155,Z5081,Z1155,Z1155⟩,⟨(R u103 Z2012 103),Z5797,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6732 u77 77),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4194 u91 91),Z7805,(R u79 Z526 79)⟩,⟨Z1346,(R Z5268 u106 106),Z1346,Z1346⟩,⟨Z2235,Z5982,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6940,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4498 u56 56) u120 120),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1571,(R Z5409 u124 124),Z1571,Z1571⟩,⟨(R u103 Z2444 103),(R Z6250 u77 77),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3424,Z7160,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,Z7431,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4812 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R Z5583 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6534,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,Z7624,(R u4 Z339 4)⟩,⟨(R Z1205 u56 56),(R (R (R Z5153 u56 56) u106 106) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5821,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u121 Z2933 121),(R Z6767 u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4251,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R (R Z5303 u56 56) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z6046,Z2267,Z2267⟩,⟨(R u128 Z3200 128),(R Z7057 u77 77),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z859,Z4596,Z859,Z859⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2487,Z6308,Z2487,Z2487⟩,⟨Z3493,Z7242,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R Z7457 u46 46),(R u68 Z164 68)⟩,⟨Z1100,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1100,Z1100⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5695 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),Z6589,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4010 u78 78) u106 106),Z7676,(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R Z5183 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R (R Z5843 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2949 57),Z6796,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z654,(R Z4316 u91 91),Z654,Z654⟩,⟨(R Z1496 u77 77),(R Z5326 u91 91),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2322,Z6118,Z2322,Z2322⟩,⟨Z3317,Z7079,Z3317,Z3317⟩⟩,⟨⟨Z913,Z4648,Z913,Z913⟩,⟨(R u1 Z1677 1),(R Z5486 u91 91),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6354,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3563,(R Z7302 u77 77),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R (R Z7358 u46 46) u77 77),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R (R Z4720 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1763 u106 106),Z5530,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2609,(R Z6434 u46 46),Z2609,Z2609⟩⟩,⟨⟨(R Z225 u77 77),Z3789,Z7506,(R Z225 u77 77)⟩,⟨Z1129,(R (R Z4902 u78 78) u124 124),Z1129,Z1129⟩,⟨Z1969,(R (R (R Z5779 u56 56) u106 106) u120 120),Z1969,Z1969⟩,⟨(R u117 Z2785 117),(R Z6674 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4126,(R Z7755 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1330,(R (R Z5219 u91 91) u124 124),Z1330,Z1330⟩,⟨Z2207,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2207,Z2207⟩,⟨(R u57 Z3014 57),(R Z6852 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R Z752 u77 77) 79),Z4392,(R u79 (R Z752 u77 77) 79),(R u79 (R Z752 u77 77) 79)⟩,⟨Z1531,Z5390,Z1531,Z1531⟩,⟨Z2428,Z6198,Z2428,Z2428⟩,⟨Z3382,Z7131,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3644,Z7405,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4785 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5564,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,Z6494,Z2665,Z2665⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3858,Z7578,(R (R Z303 u15 15) u39 39)⟩,⟨Z1167,Z5087,Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5802,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z2917 57),Z6736,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4199,Z7815,(R u4 Z548 4)⟩,⟨Z1352,(R Z5282 u124 124),Z1352,Z1352⟩,⟨Z2239,Z5994,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6964,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4558 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1583 96),(R (R Z5413 u56 56) u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,(R Z6266 u77 77),Z2454,Z2454⟩,⟨Z3430,Z7170,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3710,Z7438,(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R Z4844 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z5666 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6549,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,Z7641,(R u4 Z346 4)⟩,⟨(R u96 Z1213 96),(R (R Z5161 u56 56) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2058 103),(R Z5825 u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2937 121),(R Z6773 u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4274 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1431 96),(R (R Z5308 u56 56) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6062,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3231,(R (R Z7064 u46 46) u77 77),Z3231,Z3231⟩⟩,⟨⟨Z879,(R (R Z4606 u56 56) u120 120),Z879,Z879⟩,⟨(R u96 Z1644 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u128 Z2492 128),Z6318,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3505,Z7251,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,Z7465,(R u68 Z168 68)⟩,⟨Z1107,(R Z4876 u78 78),Z1107,Z1107⟩,⟨Z1928,(R (R Z5704 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z6610,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4028 u78 78),Z7694,(R u1 Z389 1)⟩,⟨Z1289,(R (R Z5189 u56 56) u120 120),Z1289,Z1289⟩,⟨Z2140,(R (R Z5849 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u57 Z2953 57),Z6809,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z660,(R Z4334 u91 91),Z660,Z660⟩,⟨Z1500,(R Z5337 u124 124),Z1500,Z1500⟩,⟨(R Z2346 u77 77),Z6130,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3327,Z7090,Z3327,Z3327⟩⟩,⟨⟨Z922,(R (R Z4660 u56 56) u120 120),Z922,Z922⟩,⟨Z1706,(R Z5492 u91 91),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6370,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3569,(R Z7310 u77 77),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,(R Z7333 u77 77),(R u1 Z6 1)⟩,⟨Z940,(R Z4683 u124 124),Z940,Z940⟩,⟨Z1729,(R Z5498 u91 91),Z1729,Z1729⟩,⟨Z2579,(R Z6386 u46 46),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z173 68),Z3759,Z7472,(R u68 Z173 68)⟩,⟨Z1116,(R Z4887 u78 78),Z1116,Z1116⟩,⟨Z1952,(R (R Z5758 u106 106) u124 124),Z1952,Z1952⟩,⟨(R u117 Z2748 117),Z6634,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4035 u56 56) u78 78) u120 120),Z7709,(R u65 Z421 65)⟩,⟨Z1305,Z5199,Z1305,Z1305⟩,⟨(R Z2159 u46 46),Z5856,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2979 121),Z6826,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4354 u56 56) u91 91) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1509,(R Z5360 u124 124),Z1509,Z1509⟩,⟨Z2388,Z6148,Z2388,Z2388⟩,⟨Z3341,Z7108,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3609,(R Z7367 u77 77),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4752 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R (R Z5548 u106 106) u124 124),Z1789,Z1789⟩,⟨Z2634,Z6454,Z2634,Z2634⟩⟩,⟨⟨Z250,Z3806,Z7514,Z250⟩,⟨Z1136,(R (R Z5069 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1975,(R (R Z5786 u106 106) u124 124),Z1975,Z1975⟩,⟨Z2806,(R Z6690 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z514 u15 15),Z4158,Z7761,(R Z514 u15 15)⟩,⟨Z1337,Z5229,Z1337,Z1337⟩,⟨Z2220,Z5954,Z2220,Z2220⟩,⟨Z3062,Z6891,Z3062,Z3062⟩⟩,⟨⟨(R u79 (R Z757 u77 77) 79),(R (R Z4408 u56 56) u120 120),(R u79 (R Z757 u77 77) 79),(R u79 (R Z757 u77 77) 79)⟩,⟨(R u96 Z1541 96),Z5401,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2437 79),(R Z6218 u46 46),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3412,Z7139,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,Z7421,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R (R Z4795 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5572,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,Z6510,Z2680,Z2680⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3866,Z7591,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1178,Z5107,Z1178,Z1178⟩,⟨(R u103 Z2028 103),Z5809,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2926 57),Z6742,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4230,(R Z7838 u46 46),(R u4 Z560 4)⟩,⟨Z1394,Z5290,Z1394,Z1394⟩,⟨Z2245,(R Z6014 u46 46),Z2245,Z2245⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7023 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4578 u106 106) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,(R Z5423 u91 91),Z1594,Z1594⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6282 u77 77),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3470,Z7191,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,Z7445,(R u4 Z156 4)⟩,⟨Z1087,(R (R Z4863 u78 78) u106 106),Z1087,Z1087⟩,⟨(R u53 Z1881 53),Z5675,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2726 53),Z6558,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3978 u78 78),Z7647,(R u68 Z361 68)⟩,⟨Z1235,(R (R Z5168 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z5833 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z6783,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z609,(R (R Z4300 u56 56) u120 120),Z609,Z609⟩,⟨Z1459,(R Z5313 u91 91),Z1459,Z1459⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6086 u46 46),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3237,Z7071,Z3237,Z3237⟩⟩,⟨⟨Z890,Z4631,Z890,Z890⟩,⟨(R u96 Z1649 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u128 Z2497 128),Z6332,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3540,Z7259,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3586,(R Z7343 u77 77),(R u1 Z11 1)⟩,⟨Z956,Z4708,Z956,Z956⟩,⟨Z1738,(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),Z1738,Z1738⟩,⟨Z2585,Z6406,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z180 1),Z3776,Z7477,(R u1 Z180 1)⟩,⟨Z1122,(R Z4893 u78 78),Z1122,Z1122⟩,⟨Z1959,(R Z5767 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z6653,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4040 u78 78) u124 124),Z7733,(R Z436 u77 77)⟩,⟨Z1313,Z5207,Z1313,Z1313⟩,⟨Z2190,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2190,Z2190⟩,⟨(R u57 Z3001 57),Z6839,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4362 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1519,(R (R Z5379 u106 106) u124 124),Z1519,Z1519⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6170 u77 77),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3355,Z7120,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7389 u77 77),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1803 103),(R (R Z5555 u56 56) u120 120),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2646,Z6462,Z2646,Z2646⟩⟩,⟨⟨Z270,Z3833,Z7523,Z270⟩,⟨Z1146,(R Z5078 u106 106),Z1146,Z1146⟩,⟨(R u103 Z2009 103),(R Z5793 u124 124),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2843 117),Z6718,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4178 u124 124),(R Z7791 u46 46),(R Z519 u15 15)⟩,⟨Z1342,Z5234,Z1342,Z1342⟩,⟨Z2225,Z5970,Z2225,Z2225⟩,⟨(R Z3075 u64 64),(R Z6923 u77 77),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4420,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1564,(R Z5405 u124 124),Z1564,Z1564⟩,⟨(R u103 Z2441 103),(R Z6238 u77 77),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3418,(R Z7154 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3689,Z7428,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4799 u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R (R Z5577 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2692 u56 56),Z6522,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3875,Z7603,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5815 u124 124),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u121 Z2930 121),Z6758,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4242 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨Z2261,Z6034,Z2261,Z2261⟩,⟨(R Z3183 u46 46),(R Z7053 u77 77),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4586 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5428 u91 91) u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2484,Z6302,Z2484,Z2484⟩,⟨Z3488,Z7221,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R Z7449 u46 46),(R u68 Z161 68)⟩,⟨Z1097,(R Z4869 u78 78),Z1097,Z1097⟩,⟨(R u117 Z1907 117),(R (R Z5683 u56 56) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6581,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3994 u78 78),Z7654,(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5177,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z6789 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z622 u15 15),Z4310,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1472,(R (R (R Z5323 u56 56) u91 91) u120 120),Z1472,Z1472⟩,⟨(R Z2318 u46 46),(R Z6106 u77 77),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7076,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z903,(R (R Z4636 u56 56) u120 120),Z903,Z903⟩,⟨(R u96 Z1653 96),(R (R Z5478 u91 91) u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2502,Z6342,Z2502,Z2502⟩,⟨Z3547,(R Z7297 u77 77),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R Z7353 u77 77),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R (R Z4714 u56 56) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1760 u106 106),(R (R Z5507 u91 91) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,Z6422,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R Z7483 u46 46),(R u65 Z202 65)⟩,⟨Z1126,(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),Z1126,Z1126⟩,⟨Z1966,(R (R (R Z5775 u56 56) u106 106) u120 120),Z1966,Z1966⟩,⟨(R u53 Z2762 53),Z6662,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z461,(R Z4047 u78 78),Z7738,Z461⟩,⟨Z1327,(R Z5215 u91 91),Z1327,Z1327⟩,⟨Z2198,(R Z5867 u124 124),Z2198,Z2198⟩,⟨(R u57 Z3011 57),(R Z6844 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4384 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u96 Z1527 96),(R (R Z5386 u56 56) u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2404,Z6190,Z2404,Z2404⟩,⟨Z3375,Z7125,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3639,Z7401,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4782 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨Z2660,(R Z6478 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R Z279 u78 78),Z3840,Z7567,(R Z279 u78 78)⟩,⟨Z1160,(R (R Z5084 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u103 Z2013 103),(R (R Z5798 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2847 117),Z6733,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4195 u91 91),Z7806,(R u79 Z532 79)⟩,⟨Z1347,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1347,Z1347⟩,⟨Z2236,Z5985,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6942 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4499 u56 56) u120 120),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5410,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6254 u77 77),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3425,(R Z7163 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,Z7432,(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4822 u56 56) u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z5584 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2715 u120 120),Z6538,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,Z7633,(R u4 Z340 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5154 u106 106) u124 124),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5822,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u121 Z2934 121),(R Z6768 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4252,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,Z5305,Z1418,Z1418⟩,⟨Z2268,Z6050,Z2268,Z2268⟩,⟨Z3209,(R Z7058 u77 77),Z3209,Z3209⟩⟩,⟨⟨Z864,Z4600,Z864,Z864⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5453 u91 91),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2488 128),Z6310,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3495,Z7248,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,Z7461,(R u68 Z165 68)⟩,⟨Z1101,(R (R Z4873 u78 78) u124 124),Z1101,Z1101⟩,⟨(R u117 Z1914 117),(R (R Z5698 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6594,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4016 u78 78),Z7688,(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z5186,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),Z6801,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z655,(R Z4322 u91 91),Z655,Z655⟩,⟨(R Z1497 u77 77),Z5331,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2342,Z6122,Z2342,Z2342⟩,⟨Z3319,Z7080,Z3319,Z3319⟩⟩,⟨⟨Z914,(R (R Z4657 u56 56) u120 120),Z914,Z914⟩,⟨(R u65 Z1689 65),(R Z5487 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6358,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3564,(R (R Z7303 u46 46) u77 77),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3601,(R Z7359 u77 77),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1764 u106 106),Z5531,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,Z6438,Z2610,Z2610⟩⟩,⟨⟨Z228,Z3792,Z7507,Z228⟩,⟨Z1130,(R Z4903 u78 78),Z1130,Z1130⟩,⟨Z1970,(R (R Z5780 u106 106) u124 124),Z1970,Z1970⟩,⟨(R u117 Z2786 117),Z6677,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4130 u91 91),Z7756,(R Z490 u106 106)⟩,⟨Z1331,(R Z5220 u91 91),Z1331,Z1331⟩,⟨Z2210,(R (R Z5871 u56 56) u120 120),Z2210,Z2210⟩,⟨(R u57 Z3015 57),Z6853,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 (R Z753 u77 77) 79),Z4398,(R u79 (R Z753 u77 77) 79),(R u79 (R Z753 u77 77) 79)⟩,⟨Z1533,(R (R Z5393 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u79 Z2431 79),Z6202,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3384,Z7132,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3645,Z7406,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4789 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z5565,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,Z6498,Z2666,Z2666⟩⟩,⟨⟨(R Z304 u39 39),Z3859,Z7582,(R Z304 u39 39)⟩,⟨Z1172,(R Z5088 u91 91),Z1172,Z1172⟩,⟨(R u103 Z2024 103),(R (R Z5803 u56 56) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2918 57),Z6737,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4200,(R Z7833 u46 46),(R u4 Z551 4)⟩,⟨Z1353,Z5283,Z1353,Z1353⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6972,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4562 u106 106),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5414 u56 56) u120 120),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2459,(R Z6270 u77 77),Z2459,Z2459⟩,⟨Z3441,(R Z7178 u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3713,Z7439,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4845 u56 56) u78 78) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R Z5667 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6550,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,Z7643,(R u4 Z347 4)⟩,⟨(R u96 Z1216 96),Z5163,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2061 103),Z5826,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2938 121),(R (R Z6775 u46 46) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4290,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1432 96),(R (R Z5309 u56 56) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2290 u106 106),Z6070,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3232 u64 64),(R Z7066 u77 77),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z882,(R Z4609 u124 124),Z882,Z882⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5468 u91 91) u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2493,Z6322,Z2493,Z2493⟩,⟨Z3527,Z7252,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,Z7468,(R u68 Z169 68)⟩,⟨Z1108,(R (R (R Z4879 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1937,(R Z5706 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2743 117),(R Z6614 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4031 u78 78),Z7695,(R u1 Z392 1)⟩,⟨Z1291,(R Z5191 u124 124),Z1291,Z1291⟩,⟨Z2145,(R Z5851 u124 124),Z2145,Z2145⟩,⟨(R u57 Z2954 57),Z6819,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z663,(R Z4340 u91 91),Z663,Z663⟩,⟨Z1505,Z5338,Z1505,Z1505⟩,⟨(R Z2347 u77 77),Z6134,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3331,(R Z7091 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z926,(R Z4662 u124 124),Z926,Z926⟩,⟨Z1712,(R Z5493 u91 91),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R Z7314 u77 77),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3582,(R Z7334 u77 77),(R u1 Z7 1)⟩,⟨Z941,(R (R Z4693 u56 56) u120 120),Z941,Z941⟩,⟨Z1734,(R (R (R Z5499 u56 56) u91 91) u120 120),Z1734,Z1734⟩,⟨Z2580,Z6390,Z2580,Z2580⟩⟩,⟨⟨(R u68 Z174 68),Z3762,Z7474,(R u68 Z174 68)⟩,⟨Z1119,(R Z4888 u78 78),Z1119,Z1119⟩,⟨Z1954,(R Z5760 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2751 117),(R Z6638 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4036 u56 56) u78 78) u120 120),(R Z7719 u46 46),(R u65 Z422 65)⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨(R Z2161 u46 46),(R (R Z5858 u56 56) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2981 121),Z6829,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4355 u56 56) u91 91) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1510,Z5362,Z1510,Z1510⟩,⟨(R (R Z2396 u78 78) u106 106),Z6150,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3351,Z7112,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R (R Z7379 u46 46) u77 77),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4759 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1790 u39 39),(R Z5549 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2635,Z6455,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3809,Z7517,Z251⟩,⟨Z1137,Z5072,Z1137,Z1137⟩,⟨(R u103 Z2004 103),(R (R Z5787 u106 106) u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2817 53),(R Z6694 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4166,(R Z7763 u46 46),(R Z515 u15 15)⟩,⟨Z1338,(R (R Z5231 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨Z3072,Z6892,Z3072,Z3072⟩⟩,⟨⟨Z758,(R Z4410 u124 124),Z758,Z758⟩,⟨Z1544,Z5402,Z1544,Z1544⟩,⟨(R u103 Z2438 103),Z6222,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3413,Z7140,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,Z7423,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4796 u78 78) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R (R Z5573 u56 56) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z6514,Z2681,Z2681⟩⟩,⟨⟨(R u79 Z321 79),Z3868,Z7594,(R u79 Z321 79)⟩,⟨Z1179,(R (R Z5111 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u103 Z2029 103),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2927 57),(R Z6744 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4234,(R Z7843 u46 46),(R u4 Z561 4)⟩,⟨Z1396,Z5291,Z1396,Z1396⟩,⟨Z2248,Z6018,Z2248,Z2248⟩,⟨(R Z3180 u64 64),(R Z7027 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4579 u106 106) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u79 Z1595 79),(R Z5424 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6286 u77 77),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,Z7192,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3722,Z7446,(R u4 Z157 4)⟩,⟨Z1088,(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z5676 u56 56) u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),Z6562,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3987 u78 78),(R Z7648 u46 46),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),Z5171,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R (R Z5834 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2943 121),Z6784,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z4302 u124 124),Z618,Z618⟩,⟨Z1469,(R Z5318 u91 91),Z1469,Z1469⟩,⟨Z2310,Z6090,Z2310,Z2310⟩,⟨Z3263,Z7072,Z3263,Z3263⟩⟩,⟨⟨Z891,(R (R Z4633 u56 56) u120 120),Z891,Z891⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5473 u91 91),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2498,(R Z6333 u46 46),Z2498,Z2498⟩,⟨Z3543,(R Z7294 u77 77),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7344 u77 77),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1739,(R (R (R Z5504 u56 56) u91 91) u120 120),Z1739,Z1739⟩,⟨Z2599,Z6410,Z2599,Z2599⟩⟩,⟨⟨(R u1 Z186 1),Z3778,(R Z7479 u46 46),(R u1 Z186 1)⟩,⟨Z1123,(R (R (R Z4894 u56 56) u78 78) u120 120),Z1123,Z1123⟩,⟨Z1961,(R Z5768 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z6654,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,(R Z4042 u78 78),Z7735,Z440⟩,⟨Z1316,(R Z5208 u91 91),Z1316,Z1316⟩,⟨Z2194,(R (R Z5864 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u57 Z3002 57),Z6840,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4366 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1520,(R Z5381 u106 106),Z1520,Z1520⟩,⟨(R (R Z2400 u78 78) u106 106),Z6174,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7392 u46 46) u77 77),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4765 u78 78) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R Z5556 u124 124),Z1805,Z1805⟩,⟨Z2647,Z6466,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3835,Z7526,(R Z275 u78 78)⟩,⟨Z1148,Z5079,Z1148,Z1148⟩,⟨(R u103 Z2010 103),Z5795,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6721,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u79 Z520 79),Z4186,Z7801,(R u79 Z520 79)⟩,⟨Z1343,(R (R Z5254 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨Z3076,Z6934,Z3076,Z3076⟩⟩,⟨⟨(R Z780 u15 15),Z4490,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1566,Z5407,Z1566,Z1566⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z6242 u77 77),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3420,Z7155,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,Z7429,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4806 u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R (R (R Z5581 u56 56) u120 120) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6526,Z2695,Z2695⟩⟩,⟨⟨Z334,Z3876,Z7609,Z334⟩,⟨Z1185,(R (R Z5134 u56 56) u120 120),Z1185,Z1185⟩,⟨(R Z2052 u39 39),Z5817,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2931 121),(R Z6764 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4249,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1404,(R (R Z5299 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2264,(R Z6038 u77 77),Z2264,Z2264⟩,⟨(R u128 Z3196 128),(R Z7055 u77 77),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4588 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1637 96),(R Z5430 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2485,Z6305,Z2485,Z2485⟩,⟨Z3489,Z7228,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,Z7450,(R u68 Z162 68)⟩,⟨Z1098,(R Z4870 u78 78),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5689 u56 56) u120 120),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),Z6582,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z3995 u78 78),Z7667,(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R Z5179 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R (R Z5839 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),Z6790,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z623 u15 15),Z4311,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1473,(R (R Z5324 u91 91) u124 124),Z1473,Z1473⟩,⟨(R Z2319 u46 46),Z6110,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7077,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z908,(R Z4638 u124 124),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5481 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z6344,Z2507,Z2507⟩,⟨Z3548,(R Z7298 u77 77),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R Z7356 u77 77),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R (R Z4716 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1761,(R Z5508 u91 91),Z1761,Z1761⟩,⟨Z2607,Z6426,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z207 65),Z3786,Z7501,(R u65 Z207 65)⟩,⟨Z1127,(R (R (R Z4899 u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1967,(R (R Z5776 u106 106) u124 124),Z1967,Z1967⟩,⟨(R u53 Z2763 53),Z6666,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z462,(R Z4048 u78 78),Z7739,Z462⟩,⟨Z1328,(R Z5217 u91 91),Z1328,Z1328⟩,⟨Z2200,Z5868,Z2200,Z2200⟩,⟨(R u57 Z3012 57),Z6845,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z750 79),Z4386,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u96 Z1528 96),(R Z5387 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2407,Z6194,Z2407,Z2407⟩,⟨Z3376,Z7128,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3641,Z7403,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4783 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R Z5562 u56 56) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,Z6486,Z2661,Z2661⟩⟩,⟨⟨(R Z280 u78 78),Z3841,Z7568,(R Z280 u78 78)⟩,⟨Z1161,(R Z5085 u124 124),Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z5800,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6734,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4196 u91 91),Z7809,(R Z543 u91 91)⟩,⟨Z1348,Z5277,Z1348,Z1348⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6949,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4502 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1581 96),Z5411,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2446 79),(R Z6258 u77 77),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3427,Z7164,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3707,Z7434,(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z4825 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z5585 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2716 u124 124),Z6542,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,Z7635,(R u4 Z341 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5157,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2056 u56 56),Z5823,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2935 121),(R Z6769 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4254 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),Z5306,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2273,Z6054,Z2273,Z2273⟩,⟨Z3211,(R Z7059 u77 77),Z3211,Z3211⟩⟩,⟨⟨Z871,Z4602,Z871,Z871⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5464 u91 91) u106 106),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2489,Z6314,Z2489,Z2489⟩,⟨Z3498,Z7249,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,Z7462,(R u68 Z166 68)⟩,⟨Z1102,(R Z4874 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1917 117),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z6602,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,(R Z4023 u78 78),Z7689,Z384⟩,⟨(R Z1282 u91 91),(R (R (R Z5187 u56 56) u120 120) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z6802 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z657,(R (R Z4330 u91 91) u106 106),Z657,Z657⟩,⟨(R Z1498 u77 77),Z5332,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R Z2344 u77 77),Z6126,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3323,Z7085,Z3323,Z3323⟩⟩,⟨⟨Z915,(R (R Z4658 u56 56) u120 120),Z915,Z915⟩,⟨(R u65 Z1692 65),(R Z5489 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6362,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3566,(R Z7304 u77 77),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R Z7360 u77 77),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4726 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1765,(R Z5542 u106 106),Z1765,Z1765⟩,⟨Z2611,Z6442,Z2611,Z2611⟩⟩,⟨⟨Z242,Z3797,Z7509,Z242⟩,⟨Z1131,(R Z5058 u91 91),Z1131,Z1131⟩,⟨Z1971,(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),Z1971,Z1971⟩,⟨(R u117 Z2787 117),Z6678,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4134,Z7757,(R (R Z491 u78 78) u106 106)⟩,⟨Z1334,(R Z5221 u91 91),Z1334,Z1334⟩,⟨Z2212,Z5903,Z2212,Z2212⟩,⟨(R u121 Z3036 121),(R Z6874 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R Z754 u77 77) 79),(R (R Z4405 u56 56) u120 120),(R u79 (R Z754 u77 77) 79),(R u79 (R Z754 u77 77) 79)⟩,⟨Z1535,(R Z5394 u124 124),Z1535,Z1535⟩,⟨(R u103 Z2432 103),Z6206,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3385,(R Z7133 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3647,Z7408,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4790 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R (R Z5568 u56 56) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,Z6501,Z2668,Z2668⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3860,Z7585,(R (R Z306 u15 15) u39 39)⟩,⟨Z1174,(R (R (R Z5098 u56 56) u91 91) u120 120),Z1174,Z1174⟩,⟨(R u103 Z2025 103),(R Z5804 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2920 57),Z6738,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4206,Z7834,(R u4 Z554 4)⟩,⟨Z1358,Z5284,Z1358,Z1358⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6976,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4566 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1588 96),(R Z5416 u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2461,(R Z6272 u77 77),Z2461,Z2461⟩,⟨Z3446,(R Z7179 u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3715,(R Z7440 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R (R Z5668 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2722 53),Z6551,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,Z7644,(R u4 Z351 4)⟩,⟨(R u96 Z1219 96),Z5164,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2065 103),Z5827,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2939 121),Z6780,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4297 u56 56) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5310 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6074,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),Z7068,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,(R Z4612 u124 124),Z885,Z885⟩,⟨(R u96 Z1646 96),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u128 Z2494 128),Z6326,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3530,(R Z7253 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,Z7469,(R u68 Z170 68)⟩,⟨Z1110,(R Z4882 u78 78),Z1110,Z1110⟩,⟨(R Z1948 u46 46),(R Z5755 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),Z6618,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),Z7699,(R u1 Z398 1)⟩,⟨Z1299,Z5192,Z1299,Z1299⟩,⟨Z2151,Z5852,Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z664,(R Z4346 u91 91),Z664,Z664⟩,⟨Z1506,Z5339,Z1506,Z1506⟩,⟨Z2376,Z6138,Z2376,Z2376⟩,⟨Z3333,Z7097,Z3333,Z3333⟩⟩,⟨⟨Z928,Z4676,Z928,Z928⟩,⟨Z1718,(R Z5494 u91 91),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3574,(R (R Z7316 u46 46) u77 77),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3583,(R Z7337 u77 77),(R u1 Z8 1)⟩,⟨Z942,(R (R Z4694 u56 56) u120 120),Z942,Z942⟩,⟨Z1735,(R (R Z5500 u91 91) u124 124),Z1735,Z1735⟩,⟨Z2581,Z6394,Z2581,Z2581⟩⟩,⟨⟨Z175,Z3763,(R Z7475 u46 46),Z175⟩,⟨Z1120,(R (R (R Z4890 u56 56) u78 78) u120 120),Z1120,Z1120⟩,⟨Z1955,(R (R (R Z5764 u56 56) u106 106) u120 120),Z1955,Z1955⟩,⟨(R u117 Z2752 117),Z6642,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4038 u78 78) u124 124),Z7720,(R u65 Z427 65)⟩,⟨Z1311,Z5202,Z1311,Z1311⟩,⟨(R Z2162 u46 46),(R (R Z5859 u56 56) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,Z6830,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4356 u56 56) u91 91) u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1517,(R Z5376 u106 106),Z1517,Z1517⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6154 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3352,(R Z7114 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7384 u46 46) u77 77),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4761 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1796 103),Z5551,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2639,Z6456,Z2639,Z2639⟩⟩,⟨⟨Z254,Z3823,Z7519,Z254⟩,⟨Z1138,(R Z5073 u91 91),Z1138,Z1138⟩,⟨(R u103 Z2007 103),Z5789,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2819 53),Z6702,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R (R Z4174 u56 56) u120 120),(R Z7783 u46 46),Z517⟩,⟨Z1339,(R Z5232 u124 124),Z1339,Z1339⟩,⟨Z2223,Z5962,Z2223,Z2223⟩,⟨(R Z3073 u64 64),Z6907,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z771,Z4414,Z771,Z771⟩,⟨(R Z1551 u78 78),Z5403,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2439,Z6226,Z2439,Z2439⟩,⟨Z3415,(R Z7141 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7424,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4797 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5574 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2689 u56 56),(R Z6517 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3873,Z7599,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1180,(R Z5112 u124 124),Z1180,Z1180⟩,⟨Z2030,(R (R Z5812 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6754,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4238 u56 56) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1397,(R (R Z5294 u56 56) u120 120),Z1397,Z1397⟩,⟨Z2254,Z6022,Z2254,Z2254⟩,⟨(R (R Z3181 u46 46) u64 64),Z7043,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4580 u106 106) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1634 96),(R Z5425 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6294,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,Z7209,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7447,(R u4 Z158 4)⟩,⟨Z1090,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5678,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6570,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3990 u78 78) u91 91),Z7649,(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R (R Z5174 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),(R Z5835 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2944 121),Z6787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z619,Z4306,Z619,Z619⟩,⟨Z1470,(R Z5321 u91 91),Z1470,Z1470⟩,⟨Z2313,Z6094,Z2313,Z2313⟩,⟨(R u128 Z3293 128),Z7073,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z899,(R (R Z4634 u56 56) u120 120),Z899,Z899⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5476 u91 91),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u128 Z2499 128),(R Z6334 u46 46),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3545,(R Z7295 u77 77),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R Z7347 u77 77),(R u1 Z13 1)⟩,⟨Z966,(R (R (R Z4712 u56 56) u120 120) u124 124),Z966,Z966⟩,⟨Z1741,(R (R (R Z5505 u56 56) u91 91) u120 120),Z1741,Z1741⟩,⟨Z2600,Z6414,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z192 1),Z3780,Z7480,(R u1 Z192 1)⟩,⟨Z1124,(R Z4896 u78 78),Z1124,Z1124⟩,⟨Z1963,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2760 53),(R Z6657 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z453,(R Z4044 u78 78),Z7736,Z453⟩,⟨Z1325,(R (R Z5212 u91 91) u106 106),Z1325,Z1325⟩,⟨Z2195,(R (R Z5865 u56 56) u120 120),Z2195,Z2195⟩,⟨(R u57 Z3003 57),Z6842,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4368 u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R Z1522 u32 32),Z5382,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2401,Z6182,Z2401,Z2401⟩,⟨Z3359,Z7123,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,Z7399,(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z4777 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1808 103),Z5557,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2648,Z6470,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3837,Z7528,(R Z276 u78 78)⟩,⟨Z1151,Z5080,Z1151,Z1151⟩,⟨(R u103 Z2011 103),Z5796,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2845 117),Z6722,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,Z4188,Z7803,Z523⟩,⟨Z1344,Z5256,Z1344,Z1344⟩,⟨Z2233,Z5978,Z2233,Z2233⟩,⟨(R Z3078 u64 64),Z6936,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4497 u56 56) u120 120),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1568,(R (R Z5408 u56 56) u120 120),Z1568,Z1568⟩,⟨(R u79 Z2443 79),(R Z6246 u77 77),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3422,(R Z7159 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R Z7430 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5582 u56 56) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6533,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R Z7623 u46 46),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),Z5137,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5819 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2932 121),(R Z6766 u77 77),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4250,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1409,Z5302,Z1409,Z1409⟩,⟨Z2266,Z6042,Z2266,Z2266⟩,⟨(R u128 Z3198 128),(R Z7056 u77 77),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4593,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1638 96),(R Z5445 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2486 128),Z6306,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3491,Z7238,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,Z7451,(R u68 Z163 68)⟩,⟨Z1099,(R Z4871 u78 78),Z1099,Z1099⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5694 u56 56) u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),(R Z6585 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z3996 u78 78),Z7675,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5182,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R Z5840 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),Z6795,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z653,(R Z4314 u91 91),Z653,Z653⟩,⟨Z1495,(R Z5325 u91 91),Z1495,Z1495⟩,⟨(R Z2320 u46 46),Z6114,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z7078 u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨Z911,(R Z4640 u124 124),Z911,Z911⟩,⟨(R u1 Z1666 1),(R (R (R Z5484 u56 56) u91 91) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6350,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3550,(R Z7301 u77 77),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R Z7357 u77 77),(R u1 Z18 1)⟩,⟨Z970,(R (R Z4718 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1762 u106 106),(R (R Z5528 u56 56) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2608,Z6430,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z208 65),Z3787,Z7502,(R u65 Z208 65)⟩,⟨Z1128,(R (R (R Z4900 u56 56) u78 78) u120 120),Z1128,Z1128⟩,⟨Z1968,(R Z5778 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2784 117),(R Z6673 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z464,Z4122,Z7754,Z464⟩,⟨Z1329,(R (R (R Z5218 u56 56) u91 91) u120 120),Z1329,Z1329⟩,⟨Z2204,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2204,Z2204⟩,⟨(R u57 Z3013 57),Z6850,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z751 79),Z4387,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1530 96),Z5389,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2413,Z6196,Z2413,Z2413⟩,⟨Z3380,Z7129,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3642,Z7404,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4784 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R Z5563 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,Z6493,Z2663,Z2663⟩⟩,⟨⟨Z281,Z3854,Z7576,Z281⟩,⟨Z1163,Z5086,Z1163,Z1163⟩,⟨(R u103 Z2021 103),Z5801,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2914 57),Z6735,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,Z4198,Z7810,Z546⟩,⟨Z1349,(R (R Z5281 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2238,Z5990,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6961,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4556 u106 106),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),(R Z6262 u77 77),(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3428,(R Z7167 u46 46),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3708,Z7437,(R u4 Z149 4)⟩,⟨(R u117 Z1064 117),(R Z4843 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),Z5586,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6546,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,Z7637,(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),Z5158,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2057 103),(R (R Z5824 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2936 121),(R Z6770 u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4258,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z5307 u56 56) u120 120) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2275,Z6058,Z2275,Z2275⟩,⟨Z3230,(R Z7062 u77 77),Z3230,Z3230⟩⟩,⟨⟨Z877,Z4604,Z877,Z877⟩,⟨(R u96 Z1643 96),(R (R Z5465 u91 91) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2491,Z6316,Z2491,Z2491⟩,⟨Z3501,Z7250,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,Z7463,(R u68 Z167 68)⟩,⟨Z1105,(R Z4875 u78 78),Z1105,Z1105⟩,⟨Z1924,(R (R Z5703 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z6606,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,(R Z4026 u78 78),Z7691,Z387⟩,⟨Z1288,(R (R Z5188 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2138,(R (R Z5848 u56 56) u120 120),Z2138,Z2138⟩,⟨(R u57 Z2952 57),Z6803,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z658,(R (R Z4332 u91 91) u106 106),Z658,Z658⟩,⟨(R Z1499 u77 77),(R (R Z5336 u56 56) u120 120),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2345 u77 77),Z6129,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨Z917,(R (R Z4659 u56 56) u120 120),Z917,Z917⟩,⟨(R u65 Z1700 65),(R (R (R Z5490 u56 56) u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6366,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R Z7305 u77 77),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R Z7364 u77 77),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4728 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1787 u39 39),(R Z5544 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2613,Z6450,Z2613,Z2613⟩⟩,⟨⟨Z248,Z3799,Z7510,Z248⟩,⟨Z1134,Z5059,Z1134,Z1134⟩,⟨Z1973,(R (R (R Z5784 u56 56) u106 106) u120 120),Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z6681,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4142,(R Z7759 u46 46),(R (R Z492 u78 78) u106 106)⟩,⟨Z1335,(R Z5225 u106 106),Z1335,Z1335⟩,⟨Z2213,Z5923,Z2213,Z2213⟩,⟨(R u121 Z3037 121),(R Z6878 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 (R Z755 u77 77) 79),(R (R Z4406 u56 56) u120 120),(R u79 (R Z755 u77 77) 79),(R u79 (R Z755 u77 77) 79)⟩,⟨(R u96 Z1537 96),Z5396,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u79 Z2434 79),Z6210,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3386,Z7134,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3649,Z7412,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4793 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5570,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,Z6502,Z2669,Z2669⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3861,Z7586,(R (R Z307 u15 15) u39 39)⟩,⟨Z1176,(R Z5101 u91 91),Z1176,Z1176⟩,⟨(R u103 Z2026 103),(R (R Z5807 u56 56) u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2921 57),Z6739,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4223,Z7835,(R u4 Z555 4)⟩,⟨Z1363,Z5287,Z1363,Z1363⟩,⟨Z2242,Z6006,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6992,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z811,(R (R (R Z4574 u56 56) u106 106) u120 120),Z811,Z811⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5417,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2463,(R Z6274 u77 77),Z2463,Z2463⟩,⟨Z3451,(R Z7182 u77 77),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3716,Z7441,(R u4 Z154 4)⟩,⟨Z1070,(R (R Z4861 u78 78) u106 106),Z1070,Z1070⟩,⟨(R u53 Z1877 53),(R (R Z5669 u106 106) u124 124),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2724 53),(R Z6553 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,Z7645,(R u4 Z352 4)⟩,⟨(R u96 Z1222 96),Z5165,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2082 u120 120),(R (R Z5828 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2940 121),Z6781,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4298 u56 56) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5311 u124 124),Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),Z6078,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),Z7069,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z887,Z4626,Z887,Z887⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2495,Z6329,Z2495,Z2495⟩,⟨Z3531,Z7254,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R Z7470 u46 46),(R u68 Z171 68)⟩,⟨Z1113,(R Z4884 u78 78),Z1113,Z1113⟩,⟨(R Z1949 u46 46),(R Z5756 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4033 u56 56) u78 78) u120 120),(R Z7701 u46 46),(R u1 Z405 1)⟩,⟨Z1300,(R Z5193 u91 91),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R (R Z5853 u56 56) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2956 57),Z6823,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z666,(R Z4350 u91 91),Z666,Z666⟩,⟨Z1507,Z5356,Z1507,Z1507⟩,⟨Z2377,Z6142,Z2377,Z2377⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨Z935,(R (R Z4678 u56 56) u120 120),Z935,Z935⟩,⟨Z1723,(R (R (R Z5495 u56 56) u91 91) u120 120),Z1723,Z1723⟩,⟨Z2560,Z6381,Z2560,Z2560⟩,⟨Z3575,(R Z7323 u77 77),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32864 ok32864)
