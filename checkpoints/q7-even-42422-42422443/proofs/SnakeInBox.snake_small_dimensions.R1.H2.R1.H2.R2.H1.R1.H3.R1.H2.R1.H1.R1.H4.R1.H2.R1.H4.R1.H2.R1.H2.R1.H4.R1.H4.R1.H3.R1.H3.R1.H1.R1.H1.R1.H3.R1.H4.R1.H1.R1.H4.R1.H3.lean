import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s39299 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1720444884832075838) (lf 7305604285601620901902) (lf 90117)) (node (lf 10671579279) (lf 1035914784774340638) (lf 10671579279) (lf 10671579279)) (node (lf 516127) (lf 9297933719155262193694) (lf 516127) (lf 516127)) (node (lf 17114521759) (lf 1080990361923141722) (lf 17114521759) (lf 17114521759))) (node (node (lf 7379454317793767374980) (lf 3309863) (lf 882808890990297108) (lf 7379454317793767374980)) (node (lf 7046897705) (lf 1035930177937129530) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9297942734051098345516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 1022405086409916438) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1543675923) (lf 3342681) (lf 104463939911706) (lf 1543675923)) (node (lf 97318524510375) (lf 139647037456474) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448463) (lf 1135002771931217966) (lf 14027448463) (lf 14027448463)) (node (lf 8523735119) (lf 16845684774) (lf 8523735119) (lf 8523735119))) (node (node (lf 1269787) (lf 94567060045852) (lf 120958090969136) (lf 1269787)) (node (lf 134702591025301) (lf 1144009971319816220) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 8855473085556978401338) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8389566517) (lf 6124985642184786214924) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204363) (lf 3260681) (lf 7010555459613533536270) (lf 1204363)) (node (lf 88521290481808) (lf 954857687928700972) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 8855247890182446678046) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1022399588180606988) (lf 811075) (lf 811075))) (node (node (lf 24740957888523) (lf 3424567) (lf 7305604289999667413014) (lf 24740957888523)) (node (lf 3959808043) (lf 1135020364721520718) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 9371900847131911159852) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1022408385213284378) (lf 892971) (lf 892971))) (node (node (lf 46731190542357) (lf 3424615) (lf 8117360113933724549152) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 1144040758115811430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712335) (lf 9298086853637220974644) (lf 1712335) (lf 1712335)) (node (lf 62129454063665) (lf 1022425979412856888) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102265185853586) (lf 116557292929052) (lf 13960183888) (lf 102265185853586)) (node (lf 11437260579666500304918) (lf 1035930175722176540) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 14430134423) (lf 9371909873022863589454) (lf 14430134423) (lf 14430134423)) (node (lf 8523800663) (lf 7674539165976971395084) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 122887) (lf 3227925) (lf 6125012668180596998164) (lf 122887)) (node (lf 125905692565667) (lf 95666572050478) (lf 125905692565667) (lf 125905692565667)) (node (lf 175925618933792) (lf 8855364983772758523934) (lf 175925618933792) (lf 175925618933792)) (node (lf 130307766132901) (lf 1022399588314824718) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198713999) (lf 3547567) (lf 7010555464011580047382) (lf 113811198713999)) (node (lf 11068262641749675245580) (lf 1135023662652096517) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027415693) (lf 9298194935630231552044) (lf 14027415693) (lf 14027415693)) (node (lf 1958059) (lf 1022421579755667488) (lf 1958059) (lf 1958059))) (node (node (lf 5838675991) (lf 3359091) (lf 6789149506826970382372) (lf 5838675991)) (node (lf 132503030833297) (lf 837756396002066460) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 8855473082258443518004) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367650955440) (lf 1022424880303865918) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478164982626875817996) (lf 131950455947292) (lf 8560226106682844512324) (lf 10478164982626875817996)) (node (lf 11585104751532957909034) (lf 1080980466318344220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777879) (lf 8855401042256591503444) (lf 1777879) (lf 1777879)) (node (lf 16443449529) (lf 90169349013516) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 79791760605869320014184452) (lf 3408159) (lf 7674566191972782178324) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 98964972716084) (lf 127005338427555) (lf 127005338427555)) (node (lf 15369543875) (lf 1035914782559649822) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 1022399588717477908) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3260753) (lf 7010483408616565243930) (lf 5435957261)) (node (lf 130303739076749) (lf 1144031962022789206) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472298791052) (lf 7896134300734210031662) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1974509) (lf 1022425978070679588) (lf 1974509) (lf 1974509))) (node (node (lf 3825410069) (lf 3539325) (lf 101166210285606) (lf 3825410069)) (node (lf 12550824083) (lf 94564040146972) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 9298113878533520130106) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007251) (lf 1044959922079203408) (lf 2007251) (lf 2007251))) (node (node (lf 10551816850933027094542) (lf 837756401035460638) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 103916399665325) (lf 1135032458745249820) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725718605909) (lf 1080981565830021206) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 1148555360443678910) (lf 6493974567954688507918) (lf 548871)) (node (lf 12819095703) (lf 1134993975837704199) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 7822203200455068467230) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 1144046255204073562) (lf 1810641) (lf 1810641))) (node (node (lf 1812062219) (lf 3522861) (lf 8117423157731438084116) (lf 1812062219)) (node (lf 15637749927) (lf 1135009369739460666) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 8855247897879028072492) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1022418280549646358) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 114359544709146) (lf 82814444134824463330082835)) (node (lf 97318524477583) (lf 1080989262411497477) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893165199) (lf 9298194936729743179822) (lf 13893165199) (lf 13893165199)) (node (lf 17114734831) (lf 855780692867924016) (lf 17114734831) (lf 17114734831))) (node (node (lf 32437539397643) (lf 98964972404764) (lf 104465953177656) (lf 32437539397643)) (node (lf 9002857885867424759956) (lf 963869282075574300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 9372026955618059157562) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072821) (lf 7010429357724455305228) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597587) (lf 3195149) (lf 12617629710) (lf 1597587)) (node (lf 11476983971) (lf 1035922479140667397) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044446) (lf 7822257243650597011486) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859779) (lf 1022408384273760268) (lf 1859779) (lf 1859779))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 6493974572352735019030) (lf 9887652990688889487364)) (node (lf 11611234467) (lf 1144027563506122759) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 9298122878036193493036) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 1022421579353014298) (lf 811083) (lf 811083))) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 990895282852692000) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 1135039056553410672) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 9298113875234985246772) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488510795824) (lf 15235219512) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143888236565) (lf 117656804573212) (lf 15570796648) (lf 18143888236565)) (node (lf 11437512784544167936022) (lf 954876376337989660) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 16577650839) (lf 1135020364117262414) (lf 16577650839) (lf 16577650839)) (node (lf 974935) (lf 6051252709085342334988) (lf 974935) (lf 974935)))) (node (node (node (lf 1171591) (lf 3162391) (lf 7010456383720266088468) (lf 1171591)) (node (lf 125906229502117) (lf 1080959577006932014) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 954849988461625374) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1022408384407977998) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6420178585566483398790) (lf 3293509) (lf 990895282181603350) (lf 6420178585566483398790)) (node (lf 11068532857727317475340) (lf 117653784674309) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832771269) (lf 9372080991117006307372) (lf 14832771269) (lf 14832771269)) (node (lf 2056363) (lf 1022438072430329888) (lf 2056363) (lf 2056363))) (node (node (lf 118207768879251) (lf 3506547) (lf 96768029491236) (lf 118207768879251)) (node (lf 1080961229026295952) (lf 86867458637852) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14295916691) (lf 9372026952319524274228) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 1044959920871243838) (lf 958547) (lf 958547))) (node (node (lf 18144022454295) (lf 138547525812252) (lf 114362497499206) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 1026938369496236060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564368537) (lf 1035944469373599828) (lf 14564368537) (lf 14564368537)) (node (lf 135256306548920) (lf 7010555458514021908492) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1384583) (lf 3522847) (lf 7010501419716539875348) (lf 1384583)) (node (lf 1035923583082487942) (lf 1035926877187244037) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412670170696942895236) (lf 8486529181489698734110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 1022413882368851988) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731956877) (lf 3424597) (lf 7969714100451206758426) (lf 9731956877)) (node (lf 8707709976289488486540) (lf 125353386082394) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139599) (lf 7896161322331974303790) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906676909) (lf 15235055652) (lf 15906676909) (lf 15906676909))) (node (node (lf 5973155865) (lf 3441023) (lf 7231979452087373643814) (lf 5973155865)) (node (lf 11363716797751741530132) (lf 1135001672419213340) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726246480931749908) (lf 8855401027962940342330) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 1044959922616074328) (lf 2023635) (lf 2023635))) (node (node (lf 105014166282395) (lf 954849991347306526) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916332548268) (lf 1144040757645852700) (lf 103916332548268) (lf 103916332548268)) (node (lf 1567303803656110108) (lf 9298185951520720978006) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1711436586065690716) (lf 81373390077966) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 7674566188674247294990) (lf 77978150488493595035746308)) (node (lf 2214846493) (lf 1144001175226662919) (lf 2214846493) (lf 2214846493)) (node (lf 34638576082975) (lf 8486285987109820284958) (lf 34638576082975) (lf 34638576082975)) (node (lf 1712289) (lf 9372026978707803340900) (lf 1712289) (lf 1712289))) (node (node (lf 13624254603) (lf 3457327) (lf 107762072190996) (lf 13624254603)) (node (lf 12416589993) (lf 113258623877198) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 9297996777246626889772) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 1022431474689376278) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161191059) (lf 3318163) (lf 127553684439066) (lf 14161191059)) (node (lf 131403519221903) (lf 1144039658134208517) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 9372080992216517935150) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 1022438073504071728) (lf 16040911055) (lf 16040911055))) (node (node (lf 50031738740763) (lf 102263641554972) (lf 891817192441036862) (lf 50031738740763)) (node (lf 3825623079) (lf 1080962874132037660) (lf 3825623079) (lf 3825623079)) (node (lf 119311441748167) (lf 8486457150283939741774) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 81373255860236) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 106501) (lf 3162383) (lf 114358739402766) (lf 106501)) (node (lf 55528357437477) (lf 1135001673023848492) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228325409) (lf 8486340030305348829214) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 1022421578413490188) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774698310208405636) (lf 3522875) (lf 7231844335302459260950) (lf 774698310208405636)) (node (lf 12550791339) (lf 116554273030149) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 1080958476085837868) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1044959918455324698) (lf 1958125) (lf 1958125))) (node (node (lf 117110136316053) (lf 3457387) (lf 8117423164328507850784) (lf 117110136316053)) (node (lf 7583703057) (lf 1144046255808168048) (lf 7583703057) (lf 7583703057)) (node (lf 1974481) (lf 9298122882434240004148) (lf 1974481) (lf 1974481)) (node (lf 132507191877809) (lf 124808529936464) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 51129237069845) (lf 125351036682245) (lf 108864402407486) (lf 51129237069845)) (node (lf 466985) (lf 1035941170838618140) (lf 466985) (lf 466985)) (node (lf 48934106603593) (lf 8855473096552094679118) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 846764700271378444) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 139271) (lf 3293463) (lf 84672327663636) (lf 139271)) (node (lf 8412526040113556504708) (lf 1144009971790233646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9298113863140357341214) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022421578547707918) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3342663) (lf 114359276273686) (lf 7600842271574514024582)) (node (lf 97318390292621) (lf 1026938371710943318) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513037) (lf 7600896323561772761134) (lf 15906513037) (lf 15906513037)) (node (lf 7584194661) (lf 16845635616) (lf 7584194661) (lf 7584194661))) (node (node (lf 963857191877664902) (lf 3187075) (lf 12617809956) (lf 963857191877664902)) (node (lf 3959857203) (lf 1134993975837704220) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 927843783860142138) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 16845930564) (lf 974899) (lf 974899))) (node (node (lf 34636831121431) (lf 139647037456412) (lf 120960238452816) (lf 34636831121431)) (node (lf 103916399583387) (lf 1144031961552699420) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278171) (lf 9371972926716181774420) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056315) (lf 101164465455116) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1384581) (lf 3277089) (lf 6789149498030877360148) (lf 1384581)) (node (lf 3288670247) (lf 1135006071070359604) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 8855473070163815612446) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1022424877485293588) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 3424599) (lf 6789149501329412243482) (lf 10805715085)) (node (lf 34637904994343) (lf 131950321729626) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 963865983809404974) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 124807187578918) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 9059926021) (lf 7674737338654227218470) (lf 14563877015)) (node (lf 103916265447603) (lf 927837185984806940) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307415701) (lf 1035930175722438714) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056371) (lf 15235514460) (lf 2056371) (lf 2056371))) (node (node (lf 10805829783) (lf 86867458637829) (lf 10805829783) (lf 10805829783)) (node (lf 1135011022429913260) (lf 6420241643651337650206) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980353237) (lf 9371981935014948159574) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 7010438366023221690382) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 6494001589552452780046) (lf 1597573)) (node (lf 2214830097) (lf 810742499852582956) (lf 2214830097) (lf 2214830097)) (node (lf 8523341871) (lf 7600869293167915466782) (lf 8523341871) (lf 8523341871)) (node (lf 14564335777) (lf 9372081023002843512934) (lf 14564335777) (lf 14564335777))) (node (node (lf 11476885643) (lf 3473717) (lf 5903651740395191353366) (lf 11476885643)) (node (lf 3154485291) (lf 1026933973798649934) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 9298086849239174463532) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 15234940950) (lf 909421) (lf 909421))) (node (node (lf 12013756563) (lf 3457381) (lf 6494001599448057430048) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 1135033558256893957) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540187664) (lf 9371783757939645825076) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040714415) (lf 11812167728) (lf 16040714415) (lf 16040714415))) (node (node (lf 102815008776339) (lf 113258757996572) (lf 972885284268736580) (lf 102815008776339)) (node (lf 3825524759) (lf 954865381221548060) (lf 3825524759) (lf 3825524759)) (node (lf 14564384919) (lf 963883575995449422) (lf 14564384919) (lf 14564384919)) (node (lf 16443547829) (lf 6493947545257412608012) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1155205) (lf 3293455) (lf 5903633724897170210836) (lf 1155205)) (node (lf 88255274378863047984037892) (lf 927837189676056622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926021652528) (lf 7822347315643144585246) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280612) (lf 1022438071088152588) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81604190059559036492267526) (lf 3440961) (lf 8117288050842128351254) (lf 81604190059559036492267526)) (node (lf 1417261) (lf 1026937272333533268) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 8855464070661142249516) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 1022408385615937568) (lf 1941675) (lf 1941675))) (node (node (lf 954862087049461892) (lf 3441009) (lf 114359947362336) (lf 954862087049461892)) (node (lf 132503030849709) (lf 1144052852877934716) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948497) (lf 1080962874132348980) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 1540195) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 51129505521677) (lf 126452763508764) (lf 127556100358206) (lf 51129505521677)) (node (lf 12416622745) (lf 963886874261880860) (lf 12416622745) (lf 12416622745)) (node (lf 1549287205854838808) (lf 9372026966613175435342) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16577798329) (lf 7969714092754625363980) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 335877) (lf 3391773) (lf 6789122476433113088020) (lf 335877)) (node (lf 6912548903) (lf 954862082686615557) (lf 6912548903) (lf 6912548903)) (node (lf 11953940559313576148996) (lf 8855401012569777553438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022438071222370318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473615) (lf 3490127) (lf 6125039693076896153626) (lf 3288473615)) (node (lf 130304007577765) (lf 1135024762163740677) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906611341) (lf 8855274920576303972398) (lf 15906611341) (lf 15906611341)) (node (lf 7315693613) (lf 124807187562532) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797335) (lf 3416479) (lf 96768163708966) (lf 2214797335)) (node (lf 12550840499) (lf 837764092583575580) (lf 12550840499) (lf 12550840499)) (node (lf 46734814781461) (lf 9371873833230728282170) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 1044959921408114758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696870927) (lf 783713205506916382) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 138546787336220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388745191309338) (lf 9372026969911710318676) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007675) (lf 8117423153333391573004) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646737) (lf 3227941) (lf 7231916391796985692180) (lf 1646737)) (node (lf 3825541157) (lf 102263507599418) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 9372026940224896368670) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227529) (lf 1022438071625023508) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14027071633) (lf 3178841) (lf 101165404979226) (lf 14027071633)) (node (lf 91277957943850287122169894) (lf 138547525812314) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 9371909855430677545006) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1022431475763118118) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 86870344319004) (lf 107763951239216) (lf 12416458905)) (node (lf 103915996995733) (lf 1026916379263352860) (lf 103915996995733) (lf 103915996995733)) (node (lf 8117540287063797563540) (lf 8486529196882861523002) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056518695862450) (lf 16846225512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 87421577519247) (lf 1026907585385365534) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 774706003366477854) (lf 4228341807) (lf 4228341807)) (node (lf 2089167) (lf 1035953265466703962) (lf 2089167) (lf 2089167)) (node (lf 2089087) (lf 82472901722126) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529086) (lf 7674539167076483022862) (lf 155653)) (node (lf 12819095707) (lf 1080950781048127518) (lf 12819095707) (lf 12819095707)) (node (lf 1040447) (lf 9371720695450234617886) (lf 1040447) (lf 1040447)) (node (lf 17114456223) (lf 1135033558256894042) (lf 17114456223) (lf 17114456223))) (node (node (lf 1138699) (lf 3375405) (lf 972880883537870868) (lf 1138699)) (node (lf 11342766245) (lf 1080966174076698682) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9371729710346070769708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022407285433204758) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812111379) (lf 3359067) (lf 107762474844186) (lf 1812111379)) (node (lf 105015240155307) (lf 1035953265466703877) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 1144009971320176686) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 1022418282294476848) (lf 8523735087) (lf 8523735087))) (node (node (lf 32437673631771) (lf 95666437472284) (lf 127555160834096) (lf 32437673631771)) (node (lf 103915996881045) (lf 837768490630152220) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9298194943326812946490) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 6493920523659648335884) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335435) (lf 3293449) (lf 96766553096206) (lf 1335435)) (node (lf 2617548835) (lf 963864887183458348) (lf 2617548835) (lf 2617548835)) (node (lf 140200551768223) (lf 9297969747952281223198) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 1022401787203895308) (lf 811043) (lf 811043))) (node (node (lf 24740957921293) (lf 3473719) (lf 7674539171474529533974) (lf 24740957921293)) (node (lf 3959775267) (lf 1135020364855738446) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 963864884297777196) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1022413882771505178) (lf 909411) (lf 909411))) (node (node (lf 46732801155093) (lf 3457383) (lf 96767761055776) (lf 46732801155093)) (node (lf 1450033) (lf 1144040758250029158) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 9371873829932193398836) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510992464) (lf 1022431476971077688) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102265185853578) (lf 117653515763717) (lf 990910677894529112) (lf 102265185853578)) (node (lf 11437512784544570687526) (lf 1080966172666970140) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 118211661586583) (lf 1026933971449757774) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040503) (lf 7969687071156861091852) (lf 1040503) (lf 1040503)))) (node (node (node (lf 188423) (lf 3277077) (lf 6493947549655459119124) (lf 188423)) (node (lf 125906229436579) (lf 1026916381478387758) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 9298086841542593069086) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 1022401787338113038) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96217938911371) (lf 3195205) (lf 96767089967126) (lf 96217938911371)) (node (lf 11068532859376786292772) (lf 1135023663256404052) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832722117) (lf 9371981911925203976236) (lf 14832722117) (lf 14832722117)) (node (lf 1859787) (lf 1022425977802244128) (lf 1859787) (lf 1859787))) (node (node (lf 2080563219) (lf 3391859) (lf 7010510435711887654948) (lf 2080563219)) (node (lf 797232803100295312) (lf 927828389891653660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839151171) (lf 9298194940028278063156) (lf 5839151171) (lf 5839151171)) (node (lf 1085497268139327664) (lf 1022425979815510078) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478164980977407000588) (lf 138546786828293) (lf 118760409858116) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 1135023662652096540) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14564384921) (lf 9298122900026426048596) (lf 14564384921) (lf 14564384921)) (node (lf 15638143161) (lf 6494001588452941152268) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1106053) (lf 3440927) (lf 7969714097152671875092) (lf 1106053)) (node (lf 783718705347707014) (lf 98965106933812) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14295834821) (lf 1080950779504443422) (lf 14295834821) (lf 14295834821)) (node (lf 131407143297191) (lf 1022401787740766228) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 3293521) (lf 7231844337501482516506) (lf 3288604689)) (node (lf 6936768500368374268044) (lf 1144031962157006934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970471896088716) (lf 927837186790375470) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177901) (lf 1130512369127571492) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893717) (lf 3359103) (lf 855787294433984550) (lf 5972893717)) (node (lf 1482805) (lf 1026915279751708700) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 9371900854828492554298) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007219) (lf 15235416144) (lf 2007219) (lf 2007219))) (node (node (lf 10551816850382935736334) (lf 837756401169678366) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139100906021045) (lf 1144039658134208540) (lf 139100906021045) (lf 139100906021045)) (node (lf 51133398294557) (lf 1135024762163773526) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020088513050675347548) (lf 127552744914956) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 6789122473134578204686) (lf 155659)) (node (lf 12819095695) (lf 1134993976576671774) (lf 12819095695) (lf 12819095695)) (node (lf 4228341807) (lf 7895990176750040891422) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 1144052852273938522) (lf 1810593) (lf 1810593))) (node (node (lf 9597722763) (lf 3359023) (lf 104463537258516) (lf 9597722763)) (node (lf 11879653541) (lf 1144016568860000314) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 9371756731943835041836) (lf 5436416071) (lf 5436416071)) (node (lf 15638257833) (lf 124807187447830) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3490139) (lf 8117540254620284813338) (lf 10134659219)) (node (lf 131403519221927) (lf 1080989263820882020) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714383) (lf 9371981913024715604014) (lf 16040714383) (lf 16040714383)) (node (lf 16175194319) (lf 1022421580829409328) (lf 16175194319) (lf 16175194319))) (node (node (lf 50029725442059) (lf 98965106622492) (lf 107764488110136) (lf 50029725442059)) (node (lf 9002839869819446395028) (lf 98962086723612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 9372080998813587701818) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597603) (lf 3244301) (lf 104463134605326) (lf 1597603)) (node (lf 12013854883) (lf 1035922481221517356) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196232862) (lf 7896044219945569435678) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1022413881831981068) (lf 1859747) (lf 1859747))) (node (node (lf 9887652997286160605188) (lf 3440955) (lf 6789122477532624715798) (lf 9887652997286160605188)) (node (lf 12550774955) (lf 1144027564110495822) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 9371909854331165917228) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 1022425977399590938) (lf 811051) (lf 811051))) (node (node (lf 83418980840614172431630340) (lf 3309929) (lf 12617777184) (lf 83418980840614172431630340)) (node (lf 7583703087) (lf 1144046255204073477) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595473) (lf 9371900851529957670964) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 16845832248) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 18143888236557) (lf 6040027141) (lf 7305793463174249873470) (lf 18143888236557)) (node (lf 1515577) (lf 963883575726948380) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1144027563506221134) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 6125039685380314759180) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1237127) (lf 3211543) (lf 7674539170375017906196) (lf 1237127)) (node (lf 6641602578041397330052) (lf 1135002771930857477) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 8412670147600688250910) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022413881966198798) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600770206283894702214) (lf 3342661) (lf 12617695254) (lf 7600770206283894702214)) (node (lf 11068532859376786243596) (lf 117656670388310) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15906513093) (lf 810743596478529582) (lf 15906513093) (lf 15906513093)) (node (lf 1663147) (lf 1044959918857977888) (lf 1663147) (lf 1663147))) (node (node (lf 711652314142883974) (lf 3539315) (lf 7231952429390097743908) (lf 711652314142883974)) (node (lf 1080961228892078224) (lf 1026907583170199580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14430134467) (lf 9372080995515052818484) (lf 14430134467) (lf 14430134467)) (node (lf 958515) (lf 15235268670) (lf 958515) (lf 958515))) (node (node (lf 18144022454287) (lf 139646432673797) (lf 118760544075846) (lf 18144022454287)) (node (lf 105016045559987) (lf 1035945568885194780) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 1080980466318393428) (lf 14564368585) (lf 14564368585)) (node (lf 1108019664322756792) (lf 8117360102938608271372) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1646727) (lf 3178785) (lf 7305649324896429572116) (lf 1646727)) (node (lf 1035923583015338118) (lf 1035926879268028468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 8855464062964560855070) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1022418280415428628) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715087) (lf 3490133) (lf 8117288053041151606810) (lf 10805715087)) (node (lf 8707709974640019669132) (lf 126450683035653) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 954858784554647598) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 16845668388) (lf 2072813) (lf 2072813))) (node (node (lf 10268893333) (lf 3473791) (lf 7305766428382346068006) (lf 10268893333)) (node (lf 93091568007182266614972436) (lf 1144008871808172060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530389) (lf 9298122885732774887482) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023603) (lf 15235481688) (lf 2023603) (lf 2023603))) (node (node (lf 10805829787) (lf 954849991481524254) (lf 10805829787) (lf 10805829787)) (node (lf 1135011022429913260) (lf 1135039055815114780) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810645) (lf 9371972927815693402198) (lf 1810645) (lf 1810645)) (node (lf 14020088513050675347548) (lf 5682272792713718054926) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 8117288046444081840142) (lf 1138821)) (node (lf 2214846489) (lf 1144001175831429150) (lf 2214846489) (lf 2214846489)) (node (lf 69823216705583) (lf 8855220868584682405918) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836817) (lf 9372081021903331885156) (lf 14832836817) (lf 14832836817))) (node (node (lf 10403045515) (lf 3309873) (lf 114359142055956) (lf 10403045515)) (node (lf 15637815465) (lf 113258758094926) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 927836087278747692) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 1022435872735952918) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403111059) (lf 3514795) (lf 6125057710773940551712) (lf 10403111059)) (node (lf 105015105904783) (lf 1144039658604183652) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 837768492777685044) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 1044959919931719728) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738707979) (lf 113254932381701) (lf 990896384243367998) (lf 50031738707979)) (node (lf 3825623063) (lf 1135006070465789980) (lf 3825623063) (lf 3825623063)) (node (lf 119311441748119) (lf 8855392031758801862734) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549845) (lf 5903633720499123699724) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 172037) (lf 3211535) (lf 118756785979406) (lf 172037)) (node (lf 55528894308389) (lf 1144008872278605868) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228259873) (lf 8855274911780210950174) (lf 4228259873) (lf 4228259873)) (node (lf 64328745918533) (lf 1022425976460066828) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1171471) (lf 3350935) (lf 7305631311597431685142) (lf 1171471)) (node (lf 11745452171) (lf 1026937269984591877) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 1135001672419590188) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 15234973722) (lf 1941731) (lf 1941731))) (node (node (lf 810731505810817156) (lf 3285391) (lf 104464342564896) (lf 810731505810817156)) (node (lf 91882494582086001678942224) (lf 1144052852273938437) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712273) (lf 9371909858729212428340) (lf 1712273) (lf 1712273)) (node (lf 132507057856689) (lf 124809066807384) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129237069837) (lf 125353251864604) (lf 114361960628286) (lf 51129237069837)) (node (lf 466969) (lf 1080977167783411740) (lf 466969) (lf 466969)) (node (lf 48934106603545) (lf 9298194954321929224270) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 7010483400919983849484) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204807) (lf 3326231) (lf 6051252713483388846100) (lf 204807)) (node (lf 8412526040113757855876) (lf 1144009971924451374) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022425976594284558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3359055) (lf 120956346138646) (lf 1187857)) (node (lf 103915460059277) (lf 1026938371845161046) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906611397) (lf 7822257252446690033710) (lf 15906611397) (lf 15906611397)) (node (lf 8389533805) (lf 1022408385884373028) (lf 8389533805) (lf 8389533805))) (node (node (lf 963857191810515078) (lf 3219847) (lf 104464611000356) (lf 963857191810515078)) (node (lf 483379) (lf 1144001175226662940) (lf 483379) (lf 483379)) (node (lf 48933972369477) (lf 8486430117691059191866) (lf 48933972369477) (lf 48933972369477)) (node (lf 811091) (lf 1022431477910601798) (lf 811091) (lf 811091))) (node (node (lf 34636831121423) (lf 774706006252159006) (lf 127557308317776) (lf 34636831121423)) (node (lf 105015911276699) (lf 125351037190172) (lf 105015911276699) (lf 105015911276699)) (node (lf 51133398212635) (lf 9298194957620464107604) (lf 51133398212635) (lf 51133398212635)) (node (lf 1024123) (lf 855787292689154060) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646725) (lf 3326241) (lf 7010510426915794632724) (lf 1646725)) (node (lf 3825541159) (lf 1144013270325116980) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 9298194927933650157598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 1022425976996937748) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11879456909) (lf 3473751) (lf 91269800181786) (lf 11879456909)) (node (lf 26941189316623) (lf 131950455947354) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758518798) (lf 8412679163596036030510) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 1022421580158320678) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 86870478536709) (lf 101166881374256) (lf 10805780629)) (node (lf 101716973740197) (lf 954858784151683100) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 1080966172667232314) (lf 134704738771093) (lf 134704738771093)) (node (lf 1859795) (lf 16846127196) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282383) (lf 86870344810526) (lf 105014166282383) (lf 105014166282383)) (node (lf 138551150149804) (lf 7600833264370896437278) (lf 138551150149804) (lf 138551150149804)) (node (lf 1761487) (lf 9298239994716249522262) (lf 1761487) (lf 1761487)) (node (lf 1139548161054572732) (lf 7305586271203111387150) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 6789149494732342476814) (lf 1138823)) (node (lf 10625473221738958618640) (lf 837764097616855084) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8523341855) (lf 7822230222052832739358) (lf 8523341855) (lf 8523341855)) (node (lf 120960776274080) (lf 9372081028500401651824) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 13624369291) (lf 3522869) (lf 6493947550754970746902) (lf 13624369291)) (node (lf 3020251171) (lf 1035941170838618117) (lf 3020251171) (lf 3020251171)) (node (lf 7047159881) (lf 9371873825534146887724) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 16845553686) (lf 893027) (lf 893027))) (node (node (lf 14161240211) (lf 3506533) (lf 6789149504627947126816) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 1135033558861054054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513271052884099088) (lf 7822347327737772490804) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1974385) (lf 16845766704) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776331) (lf 116553869918213) (lf 990899682778251332) (lf 102815008776331)) (node (lf 7986421799) (lf 963872580610506780) (lf 7986421799) (lf 7986421799)) (node (lf 119311441649815) (lf 8486466157483194499150) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443416757) (lf 6789095450437302304780) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1220741) (lf 3326223) (lf 7969669061156398088212) (lf 1220741)) (node (lf 88255274414891845003001860) (lf 954858787440328750) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926021652512) (lf 7896134291938117009438) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598382910851810972958756) (lf 1044959917515800588) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 81605370651179753903570950) (lf 3473729) (lf 87970996813846) (lf 81605370651179753903570950)) (node (lf 24741897609229) (lf 1035944469373550597) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 9298185928430976794668) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 1022413883174158368) (lf 1958115) (lf 1958115))) (node (node (lf 954862087250813060) (lf 3457393) (lf 118757993938976) (lf 954862087250813060)) (node (lf 132503030849705) (lf 774706000279355420) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1135006070466101300) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 1859772) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51129237020685) (lf 126452897726492) (lf 7674737355146901635140) (lf 51129237020685)) (node (lf 101716906541208) (lf 116554273030172) (lf 101716906541208) (lf 101716906541208)) (node (lf 1549287205720621080) (lf 9372081009808703979598) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16577667257) (lf 87970325725196) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 335889) (lf 3490077) (lf 846764700808249364) (lf 335889)) (node (lf 6912598055) (lf 954862085975212084) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 9298122870339612098590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1044959917650018318) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957263) (lf 3178833) (lf 6493974574551758274586) (lf 5435957263)) (node (lf 103915728511117) (lf 1135024762768031830) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472298791108) (lf 9297996778346138517550) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8389500973) (lf 138001327095844) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 3441021) (lf 7010591501604692099110) (lf 3825410071)) (node (lf 12148170915) (lf 927836086473162780) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076869) (lf 954865381624414266) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 15235334214) (lf 2023669) (lf 2023669))) (node (node (lf 34636696838159) (lf 783713205641134110) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150619963546) (lf 139646433181724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 9372081013107238862932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072827) (lf 104463000387596) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384601) (lf 3309861) (lf 96766955749396) (lf 1384601)) (node (lf 7046766629) (lf 102263641817146) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 9372080983420424912926) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 15234924564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14027202705) (lf 3211609) (lf 855787293628678170) (lf 14027202705)) (node (lf 91277957943850287122169870) (lf 139646433181701) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448519) (lf 1026916379263713326) (lf 14027448519) (lf 14027448519)) (node (lf 8523735143) (lf 1022435873809694758) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 86870478536732) (lf 108863462883376) (lf 14563942553)) (node (lf 103916265447589) (lf 1035923578652311580) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406036) (lf 8855464078357723643962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 5903597691702104670220) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031895) (lf 1026907585519583262) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 8412490003615593103390) (lf 4228341791) (lf 4228341791)) (node (lf 1695903) (lf 1080989262411497562) (lf 1695903) (lf 1695903)) (node (lf 1720444884832141422) (lf 5903651735997144842254) (lf 1720444884832141422) (lf 1720444884832141422)))))) (node (node (node (node (node (lf 90119) (lf 17114783935) (lf 8117261024846317568014) (lf 90119)) (node (lf 105014031999119) (lf 1134993975837704197) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 6862972508620426952734) (lf 4228243487) (lf 4228243487)) (node (lf 139652339712158) (lf 1144040757645852762) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 1006739467) (lf 3440941) (lf 990895282047385620) (lf 1006739467)) (node (lf 11879653543) (lf 1135009369000722437) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 810742496966901804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 1022408384944848918) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812127763) (lf 3391835) (lf 8117459189826991996954) (lf 1812127763)) (node (lf 97318524510351) (lf 1035953267547095140) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893198023) (lf 9298185929530488422446) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 103365904982064) (lf 7449731119) (lf 7449731119))) (node (node (lf 50029859676187) (lf 95666571690012) (lf 855787295641944120) (lf 50029859676187)) (node (lf 6936804533563976614036) (lf 927840484519739420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 9371981919621785370682) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 6789068428839538032652) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597579) (lf 3326217) (lf 101164599672846) (lf 1597579)) (node (lf 11208532131) (lf 94566926204972) (lf 11208532131) (lf 11208532131)) (node (lf 105015844126878) (lf 9371756724247253647390) (lf 105015844126878) (lf 105015844126878)) (node (lf 1876195) (lf 1022405085738827788) (lf 1876195) (lf 1876195))) (node (node (lf 80999653353768227677749252) (lf 3522871) (lf 8117261029244364079126) (lf 80999653353768227677749252)) (node (lf 3959775243) (lf 1144027563506122757) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 8412679162496524402732) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 1022418280818081818) (lf 909387) (lf 909387))) (node (node (lf 46732801187861) (lf 3506535) (lf 101165807632416) (lf 46732801187861)) (node (lf 3288719405) (lf 1135039055815114757) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 954862083089530932) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992432) (lf 1022438074040942648) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 102264984453258) (lf 117656670355484) (lf 14497054808) (lf 102264984453258)) (node (lf 11437512784544570687510) (lf 1135009369000722460) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 16577650887) (lf 1035941170838716494) (lf 16577650887) (lf 16577650887)) (node (lf 7986798679) (lf 8117261023746805940236) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 319495) (lf 3293461) (lf 6789095454835348815892) (lf 319495)) (node (lf 99517413531813) (lf 1035923578652311557) (lf 99517413531813) (lf 99517413531813)) (node (lf 4765294659) (lf 9371873817837565493278) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022405085873045518) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198697611) (lf 3227973) (lf 101165136543766) (lf 113811198697611)) (node (lf 90673421184014633310388236) (lf 1144030862041055237) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624713357) (lf 9298239971626505338924) (lf 13624713357) (lf 13624713357)) (node (lf 1859755) (lf 1022431475360464928) (lf 1859755) (lf 1859755))) (node (node (lf 5838725143) (lf 3424627) (lf 91270471270436) (lf 5838725143)) (node (lf 1080961229026328744) (lf 954849988058529820) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430150867) (lf 9371981916323250487348) (lf 14430150867) (lf 14430150867)) (node (lf 974965) (lf 1022431477373730878) (lf 974965) (lf 974965))) (node (node (lf 10478164982626875768844) (lf 138547391594524) (lf 120959433146436) (lf 10478164982626875768844)) (node (lf 11585104751532957843482) (lf 1144030862041055260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 9371909876321398472788) (lf 14564368585) (lf 14564368585)) (node (lf 135256306680024) (lf 6789149493632830849036) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1187975) (lf 3473695) (lf 87970862596116) (lf 1187975)) (node (lf 8486285992611741450374) (lf 1026919680013271092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 1134993975838195742) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 1022405086275698708) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 3342673) (lf 7305631313796454940698) (lf 5436088337)) (node (lf 8707709976289488486564) (lf 125351037190149) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298741900) (lf 9298086850338686091310) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484325) (lf 1022431475628900388) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825475609) (lf 3383707) (lf 990895283255345190) (lf 3825475609)) (node (lf 31339638464533) (lf 1035922479140667420) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 963872580879171642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 16846028880) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615255) (lf 927828389891653637) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021037) (lf 1080990361923141660) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718605853) (lf 1144031961552732246) (lf 68725718605853) (lf 68725718605853)) (node (lf 1711436586065756268) (lf 6124985643284297842702) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 7010483402019495477262) (lf 548875)) (node (lf 7010483411371519295630) (lf 1144001175226662917) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 783713202621235230) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 9371981942711529554020) (lf 1777873) (lf 1777873))) (node (node (lf 10403029131) (lf 3408175) (lf 7305793440084505690132) (lf 10403029131)) (node (lf 12416524453) (lf 963883579015348302) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 8412553061706957799468) (lf 5973286983) (lf 5973286983)) (node (lf 16175145189) (lf 1022421579084578838) (lf 16175145189) (lf 16175145189))) (node (node (lf 10403094675) (lf 3539291) (lf 118757591285786) (lf 10403094675)) (node (lf 105015240155279) (lf 1135032458745249797) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 9298239972726016966702) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 1022425978875985968) (lf 16175194287) (lf 16175194287))) (node (node (lf 50031738724379) (lf 102258473926661) (lf 120958627840056) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 1026919677798285340) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 7896161339924160348238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007253) (lf 7969660049559096819724) (lf 2007253) (lf 2007253)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 107761669537806) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1080958477495304236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650795946142) (lf 837756398149779486) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 1022418279878557708) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3473723) (lf 846764700942467094) (lf 11610988683)) (node (lf 11611234443) (lf 963886874261880837) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1026915279752085548) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 1022435873004388378) (lf 614443) (lf 614443))) (node (node (lf 83418980840616371656237060) (lf 3359083) (lf 7305766425083811184672) (lf 83418980840616371656237060)) (node (lf 7583703085) (lf 1144046255673950320) (lf 7583703085) (lf 7583703085)) (node (lf 1712329) (lf 963869282344288308) (lf 1712329) (lf 1712329)) (node (lf 13577312604388730732592) (lf 124807321976894) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 51129505521691) (lf 8926216220) (lf 7969876249829001691198) (lf 51129505521691)) (node (lf 466997) (lf 113255738097692) (lf 466997) (lf 466997)) (node (lf 9076770979996205891734) (lf 9298185947122674466894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 6493974566855176880140) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1368199) (lf 3227927) (lf 7969687075554907602964) (lf 1368199)) (node (lf 8412490009117514285188) (lf 1135002772535476270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 8486457123895660675102) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022418280012775438) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 7231979443291280621590) (lf 7600842263877932630150)) (node (lf 97318390292645) (lf 117656804606038) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 9297969756748374245422) (lf 14027366541) (lf 14027366541)) (node (lf 9224444023323630321834) (lf 10738229280) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 101166076067876) (lf 7895918115861830975622)) (node (lf 1466419) (lf 1035914782559158300) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 7822347331036307374138) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 16845881406) (lf 974947) (lf 974947))) (node (node (lf 34636831121435) (lf 139646903238684) (lf 120959567364166) (lf 34636831121435)) (node (lf 105016045559963) (lf 1080981565829988380) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 1135023662652145748) (lf 1777865) (lf 1777865)) (node (lf 135255501242552) (lf 96766418878476) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1187973) (lf 3211553) (lf 90169885884436) (lf 1187973)) (node (lf 1384489) (lf 1080962875541815348) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9298185920734395400222) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 124807187431444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456911) (lf 3359063) (lf 87971265249306) (lf 11879456911)) (node (lf 8707709976289488437388) (lf 126452763508826) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551622) (lf 9298113871936450363438) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 1022413883576811558) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 3506559) (lf 104464745218086) (lf 10805780631)) (node (lf 11363716796102272647188) (lf 810743593928343580) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 117112149942421) (lf 9371909862027747311674) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056419) (lf 16846094424) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 963857190602063902) (lf 88521357582479) (lf 88521357582479)) (node (lf 138551150198964) (lf 1144046255204073500) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353237) (lf 8855473100950141190230) (lf 16980353237) (lf 16980353237)) (node (lf 1711436585663037532) (lf 5903633721598635327502) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 87970459942926) (lf 1204357)) (node (lf 2214846481) (lf 783720902088310828) (lf 2214846481) (lf 2214846481)) (node (lf 69823216705567) (lf 9297942726354516951070) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832836769) (lf 9298240003512342544486) (lf 14832836769) (lf 14832836769))) (node (node (lf 11476787339) (lf 3375413) (lf 120956211920916) (lf 11476787339)) (node (lf 15637881001) (lf 1026933971449659397) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 8412643133699505373228) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 1022438071759241238) (lf 16175145129) (lf 16175145129))) (node (node (lf 12013723795) (lf 3375461) (lf 7010501426313609642016) (lf 12013723795)) (node (lf 105015105872015) (lf 1144039658738401380) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271052884099144) (lf 8855274923874838855732) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 17114718415) (lf 11811971120) (lf 17114718415) (lf 17114718415))) (node (node (lf 85231410240267290920763402) (lf 113258623778844) (lf 12752224318) (lf 85231410240267290920763402)) (node (lf 4228325415) (lf 1144013269854748700) (lf 4228325415) (lf 4228325415)) (node (lf 14564384967) (lf 9298113889528636407886) (lf 14564384967) (lf 14564384967)) (node (lf 16980549813) (lf 82472767504396) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 303109) (lf 3244303) (lf 120955809267726) (lf 303109)) (node (lf 55528894341157) (lf 810743599364210734) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825606689) (lf 9297996769550045495326) (lf 3825606689) (lf 3825606689)) (node (lf 64328208785445) (lf 1022431474018287628) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 43433863553039) (lf 3375425) (lf 7674566193072293806102) (lf 43433863553039)) (node (lf 12550758563) (lf 1026937272199315540) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 1144008871808548908) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 16845586458) (lf 2056429) (lf 2056429))) (node (node (lf 954846693886673028) (lf 3375473) (lf 107762877497376) (lf 954846693886673028)) (node (lf 97318524526761) (lf 1144052852743716988) (lf 97318524526761) (lf 97318524526761)) (node (lf 16174948497) (lf 1026919677798596660) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 124809335242844) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888187405) (lf 125353386082332) (lf 118760007204926) (lf 18143888187405)) (node (lf 3825639465) (lf 1135020364117164060) (lf 3825639465) (lf 3825639465)) (node (lf 12691760790363645214744) (lf 9371981930616901648462) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577781975) (lf 7231844329804901122060) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335879) (lf 3162395) (lf 6125039689778361270292) (lf 335879)) (node (lf 1368103) (lf 837768495663366196) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 963857187716382750) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1022431474152505358) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3408207) (lf 127553416003606) (lf 1140973581)) (node (lf 103915728511141) (lf 1035945568885194757) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832672909) (lf 7896044228741662457902) (lf 14832672909) (lf 14832672909)) (node (lf 7584194605) (lf 1022413883442593828) (lf 7584194605) (lf 7584194605))) (node (node (lf 1253401) (lf 3375485) (lf 7305703377987562766374) (lf 1253401)) (node (lf 417827) (lf 783720896249823260) (lf 417827) (lf 417827)) (node (lf 51132995625029) (lf 8855364999165921312826) (lf 51132995625029) (lf 51132995625029)) (node (lf 811059) (lf 1022435875957178438) (lf 811059) (lf 811059))) (node (node (lf 17044242358287) (lf 774706006386376734) (lf 120960775323736) (lf 17044242358287)) (node (lf 105015911211163) (lf 126450683035676) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191374922) (lf 9371981933915436531796) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1040507) (lf 990895281510514700) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1253521) (lf 3178789) (lf 91269397528596) (lf 1253521)) (node (lf 7046766631) (lf 954865381221548037) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 9371981904228622581790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 1022431474555158548) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 3490135) (lf 8117360110635189665818) (lf 14026940557)) (node (lf 34637904994319) (lf 138546787336197) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920480632667160590) (lf 8855401021365870575662) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 1130507971215212582) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 116557292929029) (lf 12617908272) (lf 12416393365)) (node (lf 101716973740181) (lf 963865983540641820) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1135009369000984634) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859763) (lf 15570108515) (lf 1859763) (lf 1859763))) (node (node (lf 10805829775) (lf 86870479028254) (lf 10805829775) (lf 10805829775)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 2089175) (lf 9372026971011221946454) (lf 2089175) (lf 2089175)) (node (lf 1139548160517701820) (lf 7674521152677973508110) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 7305658328797149446158) (lf 1204359)) (node (lf 10805829785) (lf 927836090164428844) (lf 10805829785) (lf 10805829785)) (node (lf 105015911243935) (lf 810734800385507358) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 1022395190134030348) (lf 827491) (lf 827491))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 846761402407534614) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 1080977169192976462) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 954857685043019820) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 1022405086678351898) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 91270202834976) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 1135033558995271782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540187664) (lf 927840485325258804) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856913457) (lf 124807187726392) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 837756402512576650) (lf 116557158711324) (lf 13154877508) (lf 837756402512576650)) (node (lf 3422871575) (lf 102260621656092) (lf 3422871575) (lf 3422871575)) (node (lf 135804250415255) (lf 8855401038958056620110) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 846761401736445964) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1351813) (lf 3424531) (lf 82473304375316) (lf 1351813)) (node (lf 88255274414894044227608580) (lf 963865986829303854) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 175926021586976) (lf 927828390697353246) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678058756990325784612) (lf 15234859020) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370723237347941498886) (lf 3506497) (lf 7010510428015306260502) (lf 81605370723237347941498886)) (node (lf 26941055082509) (lf 1080980466318344197) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 9371972904725949218860) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1022418281220735008) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 3482023) (lf 120957017227296) (lf 1237015)) (node (lf 132503030849681) (lf 783713199668314140) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1144013269855060020) (lf 5839167571) (lf 5839167571)) (node (lf 8892402629997261095088) (lf 1540219) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10477894764999764770828) (lf 131948911755269) (lf 8560181070686570725444) (lf 10477894764999764770828)) (node (lf 1531963) (lf 1026937269984591900) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 963886874530332756) (lf 14564384981) (lf 14564384981)) (node (lf 16443580633) (lf 846766899294666764) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 598033) (lf 3522845) (lf 7010483405318030360596) (lf 598033)) (node (lf 88859811084653856798556166) (lf 954862082686615559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940565910847266820) (lf 9371909846634584522782) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 131407277777063) (lf 15234875406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3211601) (lf 6789122479731647971354) (lf 2214731789)) (node (lf 130304007577741) (lf 1135024762902249558) (lf 130304007577741) (lf 130304007577741)) (node (lf 990906280788394124) (lf 9371783754641110941742) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16175177957) (lf 1022421580024102948) (lf 16175177957) (lf 16175177957))) (node (node (lf 5972893719) (lf 3473789) (lf 7231952430489609371686) (lf 5972893719)) (node (lf 12148170899) (lf 954857684640038940) (lf 12148170899) (lf 12148170899)) (node (lf 64327672078421) (lf 8486457139288823463994) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056437) (lf 16845946950) (lf 2056437) (lf 2056437))) (node (node (lf 10551816850933027127318) (lf 810734803271188510) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 9224218816401005428890) (lf 1035953265466703900) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 1026938369496268886) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 8117450174931155845132) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646745) (lf 3162407) (lf 101165002326036) (lf 1646745)) (node (lf 3825606697) (lf 1026922978548154426) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 783720899202629676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282128667113555558440) (lf 16845537300) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7674638256168252850316) (lf 3227993) (lf 990895282450038810) (lf 7674638256168252850316)) (node (lf 91277957943850287122137102) (lf 139646903238746) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 1035923578652672046) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 1044959919260631078) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 94560953008133) (lf 114361021104176) (lf 14564139161)) (node (lf 103916265447573) (lf 1080959575597105180) (lf 103916265447573) (lf 103916265447573)) (node (lf 9002984002601856041108) (lf 9298185936127558189114) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566565) (lf 7674485122781442850828) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579287) (lf 1035914782559158277) (lf 10671579287) (lf 10671579287)) (node (lf 8523341883) (lf 8486276979910565527582) (lf 8523341883) (lf 8523341883)) (node (lf 2089119) (lf 1135032458745249882) (lf 2089119) (lf 2089119)) (node (lf 14093884496544902529086) (lf 6493947546356924235790) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 155655) (lf 17114718399) (lf 84671925010446) (lf 155655)) (node (lf 10671546511) (lf 1134993976442454046) (lf 10671546511) (lf 10671546511)) (node (lf 8523341871) (lf 7600842271570151194654) (lf 8523341871) (lf 8523341871)) (node (lf 1810649) (lf 1135039055815114842) (lf 1810649) (lf 1810649))) (node (node (lf 1812045835) (lf 3457325) (lf 12617678868) (lf 1812045835)) (node (lf 12416524455) (lf 1135009369605242938) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 8412526040109193527340) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1022413882503069718) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570224147) (lf 3440987) (lf 108861986488346) (lf 5570224147)) (node (lf 105015240155303) (lf 1035953267681312868) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893197967) (lf 9371972905825460846638) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 124807187660848) (lf 16175194343) (lf 16175194343))) (node (node (lf 32437539397651) (lf 98959536390149) (lf 12617973816) (lf 32437539397651)) (node (lf 9002857885867424759972) (lf 954862082686615580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 9298239979323086733370) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852433461) (lf 846758103201513484) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1335443) (lf 3178765) (lf 990895281644732430) (lf 1335443)) (node (lf 12013838499) (lf 1026915281966759980) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044462) (lf 7600896314765679738910) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 1022407284762116108) (lf 1892579) (lf 1892579))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 84672461881366) (lf 9887580933094851559428)) (node (lf 11745468587) (lf 1144027563976278094) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 8855401020266358947884) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 124807187480602) (lf 909355) (lf 909355))) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 855787294031331360) (lf 83417800140907063963435012)) (node (lf 62125695688749) (lf 1135039056419192944) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948559) (lf 8412670159695316156468) (lf 16174948559) (lf 16174948559)) (node (lf 111225344864161882050265136) (lf 1044959920468590648) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 837756402512576650) (lf 117653515763719) (lf 14765490268) (lf 837756402512576650)) (node (lf 11437512784544570589206) (lf 1144016568389681180) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14430036119) (lf 1080977167783510094) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 84671790792716) (lf 974951) (lf 974951)))) (node (node (node (lf 581639) (lf 3326229) (lf 846761402273316884) (lf 581639)) (node (lf 125905692598437) (lf 1035923580733145134) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 7896161313535881281566) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1022407284896333838) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113811198828687) (lf 3260741) (lf 855787293360242710) (lf 113811198828687)) (node (lf 11068532859376786292748) (lf 1144030862511161428) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832722061) (lf 9372026947921477763116) (lf 14832722061) (lf 14832722061)) (node (lf 2056395) (lf 1022435873407041568) (lf 2056395) (lf 2056395))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 846773497975144484) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 963857187447488540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 9298239976024551850036) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 1022435875420307518) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 138546786828295) (lf 8560226107782356140102) (lf 1302559)) (node (lf 11585104749883086422042) (lf 117653784674332) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777877) (lf 1026937269984641108) (lf 1777877) (lf 1777877)) (node (lf 135256306679992) (lf 91268860657676) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1253511) (lf 3490079) (lf 6789140490831622602772) (lf 1253511)) (node (lf 1035920284480454790) (lf 1026919677798285319) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15369674949) (lf 1144001175227154462) (lf 15369674949) (lf 15369674949)) (node (lf 9076870068535266394310) (lf 1022408384810631188) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 3375445) (lf 7674566195271317061658) (lf 5436219409)) (node (lf 8707655931444491223180) (lf 125353251864666) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 9371873826633658515502) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 1022435873675477028) (lf 1941733) (lf 1941733))) (node (node (lf 5972959257) (lf 3408255) (lf 12617826342) (lf 5972959257)) (node (lf 11363716797751741530148) (lf 1080958476085461020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 102762974708232082422267924) (lf 8486466146488078221370) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 1022438076188426328) (lf 2023651) (lf 2023651))) (node (node (lf 88521357615247) (lf 927828393717252126) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 1135033558256893980) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718556701) (lf 8855464093750886432854) (lf 68725718556701) (lf 68725718556701)) (node (lf 1711436586065756252) (lf 7010429358823966933006) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 548883) (lf 3227907) (lf 7305631307199385174030) (lf 548883)) (node (lf 1318945) (lf 1144001175697211422) (lf 1318945) (lf 1318945)) (node (lf 8523341883) (lf 8412499010814847860766) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 9298240002412830916708) (lf 1777825) (lf 1777825))) (node (node (lf 11476770955) (lf 3440943) (lf 8117450179329202356244) (lf 11476770955)) (node (lf 15637749925) (lf 113255738097669) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 8855274919476792344620) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 1022425977131155478) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013707411) (lf 3195229) (lf 120956614574106) (lf 12013707411)) (node (lf 131404458762415) (lf 1135032459349426276) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 9372026949020989390894) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 1022431476434206768) (lf 17114718439) (lf 17114718439))) (node (node (lf 50029859659795) (lf 102263507337244) (lf 127555697705016) (lf 50029859659795)) (node (lf 9002857885867424645268) (lf 1035926877187244060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 954876376740692046) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007221) (lf 8117234002149041668108) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1089541) (lf 3326221) (lf 108861181181966) (lf 1089541)) (node (lf 1351717) (lf 1135001672419213317) (lf 1351717) (lf 1351717)) (node (lf 4228325425) (lf 8412553054010376405022) (lf 4228325425) (lf 4228325425)) (node (lf 64328477483045) (lf 124807187365900) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 11611021453) (lf 3506491) (lf 7010483406417541988374) (lf 11611021453)) (node (lf 11745452195) (lf 963886877416013908) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 1035922479141044268) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 1022438072027676698) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 117110136283283) (lf 3391851) (lf 7969849211738563002400) (lf 117110136283283)) (node (lf 7583703081) (lf 1144046255204073479) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 8855401024664405458996) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 124807858847814) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944730714125) (lf 9060433948) (lf 107764890763326) (lf 15944730714125)) (node (lf 3825639465) (lf 1026933971449659420) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 9371972923417646891086) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 6789122472035066576908) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1630343) (lf 3277079) (lf 8117261028144852451348) (lf 1630343)) (node (lf 8412526037914533249156) (lf 1135002772669693998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 8855392005370522796062) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 124807187382286) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581174406) (lf 3260743) (lf 104463671476246) (lf 7600842271574581174406)) (node (lf 103915728511147) (lf 1026938369496236037) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832771213) (lf 9371756733043346669614) (lf 14832771213) (lf 14832771213)) (node (lf 1941613) (lf 15235022880) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 3449251) (lf 855787294299766820) (lf 963853893275631750)) (node (lf 434227) (lf 1080950779503951900) (lf 434227) (lf 434227)) (node (lf 963886882651390098) (lf 7896134307331279798330) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974931) (lf 15235317828) (lf 974931) (lf 974931))) (node (node (lf 18144022421519) (lf 139646432673799) (lf 127556637229126) (lf 18144022421519)) (node (lf 103916399648923) (lf 1135024762163740700) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777817) (lf 1144030862041104468) (lf 1777817) (lf 1777817)) (node (lf 134155989614776) (lf 7231952416195958210572) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1253509) (lf 3244321) (lf 6494001592850987663380) (lf 1253509)) (node (lf 2751782949) (lf 1135006070465789957) (lf 2751782949) (lf 2751782949)) (node (lf 47834057990211) (lf 9371972897029367824414) (lf 47834057990211) (lf 47834057990211)) (node (lf 1908841) (lf 1022421578950361108) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3408215) (lf 90170288537626) (lf 14026940559)) (node (lf 1433647) (lf 131948912263173) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 9371900848231422787630) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941677) (lf 1022418281623388198) (lf 1941677) (lf 1941677))) (node (node (lf 12416393367) (lf 3539327) (lf 107763280150566) (lf 12416393367)) (node (lf 11363716797751741415444) (lf 837765192095219740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 121510599237781) (lf 1026922976333479994) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056403) (lf 1044959922884509788) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282391) (lf 963857190736281630) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150198956) (lf 1144052852273938460) (lf 138551150198956) (lf 138551150198956)) (node (lf 2072797) (lf 9298194958719975735382) (lf 2072797) (lf 2072797)) (node (lf 1139548161054703836) (lf 6493929531958414721038) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 90169483231246) (lf 1335429)) (node (lf 2214830105) (lf 783720902222528556) (lf 2214830105) (lf 2214830105)) (node (lf 4228243487) (lf 9371729702649489375262) (lf 4228243487) (lf 4228243487)) (node (lf 14832771233) (lf 9372026979807314968678) (lf 14832771233) (lf 14832771233))) (node (node (lf 13624270987) (lf 3424565) (lf 127553281785876) (lf 13624270987)) (node (lf 1400875) (lf 1026933973664432206) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 8855364991469339918380) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 1044959918186889238) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161207443) (lf 3424613) (lf 90170691190816) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 1080990361923141637) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513254010252492816) (lf 9297996781644673400884) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114718383) (lf 15235153968) (lf 17114718383) (lf 17114718383))) (node (node (lf 85232590831888008332066826) (lf 113254932381703) (lf 891820490975920196) (lf 85232590831888008332066826)) (node (lf 4228325399) (lf 927843783054671900) (lf 4228325399) (lf 4228325399)) (node (lf 16577667287) (lf 9371900865823608832078) (lf 16577667287) (lf 16577667287)) (node (lf 16443547861) (lf 6125012663782550487052) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 565253) (lf 3260687) (lf 127552879132686) (lf 565253)) (node (lf 88253503491431971867082756) (lf 837765197128482862) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969377509408) (lf 9371783745845017919518) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280644) (lf 1022435872064864268) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863667727) (lf 3408193) (lf 7969714098252183502870) (lf 43433863667727)) (node (lf 12550758539) (lf 1026937269984591879) (lf 12550758539) (lf 12550758539)) (node (lf 1695947) (lf 8486529189186280128556) (lf 1695947) (lf 1695947)) (node (lf 1941707) (lf 1022407286104293408) (lf 1941707) (lf 1941707))) (node (node (lf 7822230218758660702340) (lf 3408241) (lf 108862389141536) (lf 7822230218758660702340)) (node (lf 97318524526737) (lf 1144052852273938439) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948553) (lf 1035926877187555380) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 127558584074344) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 51129505521685) (lf 126450682527749) (lf 120959030493246) (lf 51129505521685)) (node (lf 12416622761) (lf 1144027563506122780) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 9298239990318203011150) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577798361) (lf 7674566187574735667212) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 598023) (lf 3375389) (lf 6493974571253223391252) (lf 598023)) (node (lf 56628003282983) (lf 927840488210939956) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953868501719538221060) (lf 8486466131094915432478) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798886) (lf 1022435872199081998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3457359) (lf 6051252716781923729434) (lf 2214731791)) (node (lf 97318390243469) (lf 1080981567239487574) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906414733) (lf 837765194242801710) (lf 15906414733) (lf 15906414733)) (node (lf 8389501029) (lf 1022418281489170468) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 3391869) (lf 8560081975002093977638) (lf 1677910037)) (node (lf 417811) (lf 810742494416699420) (lf 417811) (lf 417811)) (node (lf 51132995624981) (lf 9298086856935755857978) (lf 51132995624981) (lf 51132995624981)) (node (lf 679987) (lf 1022438074980466758) (lf 679987) (lf 679987))) (node (node (lf 34636696870935) (lf 783713199668314117) (lf 127558113624156) (lf 34636696870935)) (node (lf 9224227824150620029098) (lf 131948912263196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191374874) (lf 9298239993616737894484) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007707) (lf 12617613324) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384593) (lf 3195173) (lf 7010555462912068419604) (lf 1384593)) (node (lf 3288670245) (lf 954865384510095418) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 9298239963929923944478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 1022435872601735188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587985) (lf 3539287) (lf 96767358402586) (lf 11879587985)) (node (lf 34637770711055) (lf 138547391594586) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 9298122879135705120814) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1022425978204897318) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 138547525812229) (lf 104465416306736) (lf 14563877013)) (node (lf 103915996995749) (lf 95663551791132) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406084) (lf 1144016568389943354) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 15571116136) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 1026907583170199557) (lf 12819112095) (lf 12819112095)) (node (lf 516155) (lf 7895981169550786134046) (lf 516155) (lf 516155)) (node (lf 1761439) (lf 9372081014206750490710) (lf 1761439) (lf 1761439)) (node (lf 9335178535360133824700) (lf 8117243010447808053262) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 91268994875406) (lf 1597575)) (node (lf 10805829777) (lf 954857684640038917) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866543) (lf 8412526032412612132894) (lf 140200551866543) (lf 140200551866543)) (node (lf 843875) (lf 1022398488668962828) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3408183) (lf 7010456384819777716246) (lf 1155085)) (node (lf 3020251147) (lf 1135020364117164037) (lf 3020251147) (lf 3020251147)) (node (lf 14027399367) (lf 8412670155297269645356) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 1022407285701640218) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3408231) (lf 7010555469509138186272) (lf 1220629)) (node (lf 8781505959783715618958) (lf 1144040757645852677) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884049936) (lf 8855364995867386429492) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 62129722695761) (lf 1022421581366280248) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86871821664394) (lf 116553869918215) (lf 13289095238) (lf 86871821664394)) (node (lf 4228177943) (lf 1026922976333217820) (lf 4228177943) (lf 4228177943)) (node (lf 14430134471) (lf 9298122896727891165262) (lf 14430134471) (lf 14430134471)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1613957) (lf 3195157) (lf 5903651739295679725588) (lf 1613957)) (node (lf 99517413499043) (lf 95666437832750) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969377509408) (lf 8486430102297896402974) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076771388835266596) (lf 16845471756) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 96217938927759) (lf 3522881) (lf 91269531746326) (lf 96217938927759)) (node (lf 59926403915789) (lf 1080980467727859796) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893197963) (lf 8855473077860397006892) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 124807187529760) (lf 1958091) (lf 1958091))) (node (node (lf 2080579607) (lf 3539313) (lf 127554087092256) (lf 2080579607)) (node (lf 132503030833321) (lf 810734797835190300) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 9371972909123995729972) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 2056380) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478164982626875818004) (lf 131950321729564) (lf 108864805060676) (lf 10478164982626875818004)) (node (lf 32439015923739) (lf 1035944469373550620) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384981) (lf 8486466160781729382484) (lf 14564384981) (lf 14564384981)) (node (lf 16443580601) (lf 7010501415318493364236) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 598057) (lf 3359007) (lf 7231844334202947633172) (lf 598057)) (node (lf 127005338443943) (lf 98962086723589) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295802051) (lf 1026907583170691102) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288167) (lf 16845488142) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3244369) (lf 846764701210902554) (lf 3288473613)) (node (lf 103915460010125) (lf 1144031961552699397) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963874826322060) (lf 7822347324439237607470) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980517101) (lf 1130507971080994852) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214797333) (lf 3506557) (lf 8560118003799113007142) (lf 2214797333)) (node (lf 12550824099) (lf 963864884028997660) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076821) (lf 8855392020763685584954) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007267) (lf 1022435876628267088) (lf 2007267) (lf 2007267))) (node (node (lf 10551816850933027127310) (lf 810734803405406238) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224227823600260169882) (lf 1080989262411497500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1035945568885227606) (lf 1810525) (lf 1810525)) (node (lf 2056379) (lf 114358605185036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646761) (lf 3211559) (lf 855787293226024980) (lf 1646761)) (node (lf 7046832169) (lf 1035930177802911802) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 8412499018511429255212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960214593576) (lf 1022401787874983958) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1204243) (lf 3277145) (lf 12617728026) (lf 1204243)) (node (lf 91277957943849737030778894) (lf 139646433181703) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1080959575597465646) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927727) (lf 15235072038) (lf 7449927727) (lf 7449927727))) (node (node (lf 7969822190145161576596) (lf 94566925828124) (lf 118759067680816) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 1135002771930857500) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 9371972912422530613306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 78074720927756) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014032031887) (lf 1035914784640122910) (lf 105014032031887) (lf 105014032031887)) (node (lf 516143) (lf 8855211861385427648542) (lf 516143) (lf 516143)) (node (lf 14430101663) (lf 1144039658134208602) (lf 14430101663) (lf 14430101663)) (node (lf 1720444884832141374) (lf 7010456380421731205134) (lf 1720444884832141374) (lf 1720444884832141374)))))))
set_option maxRecDepth 524288 in
private def p39299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242c48988af12da0f1435388028343068c01081a0a6ef3d343ef8d7d0fba103c709537585b60fba9b9c76d0eca1e3c34687c706f619229b8c3390e1a0c729b7c15b02d2162a91bd1eb0efe48da2c0c3c526ca17722bcc5790ec216029b6c44d088e15da9b5c6db0fd14da61b0835f25d54bee3ee871725f54d9e3eb8353032248342eb93659162230448653638fba1ec43878808a6831ea49a052ab8fb64aaa9b0c94f11e1236648988d8a5eb1bd43d092f4a6bf05f414880fb01014d7646088b0a6b7228c9acc93d12454ad635792b511594ac63ec840f25614d5e19282faa6ab1f641a9840d07814d4e23d8666a6a3258c453934f8faa1ff43a883c0a69b48844aa534b8fb20fdc95852318fb20fec0c8934907861ab4918534987f6479a9a3c4711eb54d1636a92cc91a725544b288d2a57f187c95f53438f3e1bec3fd5341828a0ea299fc4710ca94b8691c92e0a67b18342bb533b8ce21c9299cc96511694cde291850ca66b0c9421e5333896e136a998c4a9010121564a88854a53b4a74030532f8a82162a996c6e10e714cae37a923ca65320643fd53278e1a1cfa992c9310d5d4c8e1088145016e0782959c7d30f421ffa409c81312ad20662f287d712c6259c40c881312aa2414959869f0fd14c863be931f903225543f2531d85621b3298dc46709b548f63eb9239247a4b82983d30711e14c663b187770af548f648187fb10321d1491e531792ca240a970c7d70bb2175c35292e090031f5440053158e022002989c7d30db60c943f4843d2623255c4ac88b6a61f1e8c3ff52398fa6258c4b38819102625544829238a61b044c0a9530b8a8e15240164347a546222a1a2c34700ee0d12984c7030faa1e8c20c87fca60f253c4b444bd897e12f40165305a5924c0e3ea879f26031bec3fe52ff8c3e196297ec4b725a51fb63bf87eca5f7107c40452f985120a0c32452f78c4e18ac13252f5a3de1fea496c819125a1aba8eec90b23ba48ba40ac81512154bce2f292f18faa4bbc3f1921392aa2064481896324254bbe25987010faa1d143a487fb243a1752976c95912094bae25d84b90059487690e8904a5d300a40cf444f8136113c08d802ca5cf0f9437682e4a5cb0cb439252e3a58625a2970c74f0ff54b7e314862b00594b763d087fa8feb17bc37587f4a5b71c9496cc95712b224da96bc3b3074e056421f52d5a3c224d2969c6ef24f94b4637a92cf8faa1ff2966c32d0e514b2e31286e924f94b269518962a5731f5414c92b8a58f195c962c88f2587253c49052c185420be2497c92f0d5d4afe2388658a57b248c49e88f2a57703cc1a452b9880e0c94950c80325420be295bc6af12124ad649e8930a437486c40152b38fae17942ea87490fcd4ac61a983c0a55f0a841a983c8a55b14f42c447fb8faa1fea955c5ed0f261fba954c2a106560be2953c54109661772952c903254725944aa4891927a2242950c891127a25aa94fc2630e26099a94ec93310411976223847e8617013432e830b04c90e3e01e8283044a093a1c2c3850ec60e3a94dc04d050a0c1c13140b180720b6c0585299907e4a5e4a9886ca52b0444087877880b3016c02c808701494a4e1ac83d6a52300ec3c6878f02754a3e308873ea51b00ec0ba8080a5171984251926aa513189c33186cca50f089412652858f1e0e22282c04f0a094a0e142828305c91416282844b08f949fe93f92810906120427d844709b54a0624e849f09b549fe28291daa4fb1f7c15586cca4f71c4493cc4b70d9949de00680010ac2115a93ac00d0002158c22b511384e209dc889526b809a49aa939c04d050e0202938c10d026549be2128717085149b60868175026549ae133802b090149a62d2859f0ef1499e0bc8220a4cb013c2518080a27f44fc3909138a4c70b6c1a552618fbe10a292fc6270fba1ec43bc525d85be493a92dc78f071949661bd83baa4af04341bf8132a4ab493c929c6ef05c949460788220a49f00e4058524d92a621da923c04d248d492e141804d044a099a924c3072489491e133801701014916026828504d1490e2968080a48322a44ac8860a47f1f4c91d85d90786240c3a58819247b25543f5523b8fa6229c4578819102a255448592398bae17643a492378d3e1faa91ac411246702dc0ef52318eae176a917c7d50f46106c401522d895a0202915d2270fd648a64aa8819114e25041e086ab0eb1489e34d86a10eb20f04912c945129e22aa911c10b027148864b288a6a43f47fc3fe521d9026259a90dd1ff078948661d6843aa42f0d641c652158c4a191a909c7d50e0212cc3fd874f0ba9484614e83c4917f25bc21e8817902e22fa907c4a70f8948360c883c8a41705140ee52098fd21a841e0520788c200b2902c24924071894233864ea4031e0436d87e4a3f71f548fd881912aa47dc454881312ce1ffc40087450d321f928fbc3c30e9647da8ffc96723fb256445451fb8faa229c4b183c30ea21ffa8fcc351078147de1e286a10fc947d63ea8903120a2064409895512ce1f8c34c87faa3e720c44a888daa3e31f5438182990ffa47be3578967125f256449751ed86a60f1a8f5c7d70a7e17842ea51e9888e12743c5878d08d1479e3eb8191078947961928703080e10e43fe91e3916a47864b28962a3bf1e4c3fb51dd902a25b28edc44b0909476603a807b0695) (ReplayFast.packedGroup 6 0x8bc31c87e51e57245c4a7895a9d373cac3ee87df084e10c47a64e7d86821f7c1f78f3e91fb3d943ae876527763b4407287c91eda125c0b3851d11be236c4a6895111fa20c42dd85b90aa2160c74d84810052111c7a885611cfa05d409a4e9b8b061f7436386bd1eba011c2c28e9b02de020407980ed1c7e397c28680850c0a071c05d4f018eba1d949b98a810d2a1af43f1873f147a4eec342871b09ce3d9476880e527821f247b6849702ce4f1c2418f011eba03b40238081251a05bc73e8e9b27624ee29e3cf651eda125c2c1938ba71616e29e2c8df0a3d4f0e0b78080a7834f042e1808101da165478053c189ce120c78080ed275d4efe1838264a77b3b6c2dc53bb9ef22a343e453b9820216142dc814711f323e4424c95110914ec63ee81c70c094ebe2e7808095334d644844a8d82f22a6251ec6bd0d8e0124027850d275e1f0c51e8f011519250e4ac89430eb13c067b28f5d09d6397a546c76f0096013c3b285ad151a3db42c28f5c947b012c74d482189d6161454647e3847a330454086950cde4dcc39b93b10a72208451e87650eba1f243be86d70c3a1f443b7928d0afa15ec22985df0c6e245c4a7895b0fc520863b2875d27621f2439b86850d2a18b478d8f6d147a02049468155077205e40b78e7d1da23a6c01980e300863c049dc8267071e00ac775846904ee3d44249856100c2208449988ff27694ee63ee86c90d7a1f7c18d8319041610a26a1c21b1a862132780c7dd0fbe109c2198f4c947b3db478d876f0eca1b2435e804b009201340278e9b1cbe3c0418d8f5d0b5a0bcc2c28a3ca76f4ed409488fb107f254c41f53b5892616ea9d9d39b10394ec639b87c3276603e479593b11e3520e6449891110714ece3e187370d2a3cac78d93af010205ec9d8c4351da14ebe026804b1e563a6c1cc8f00a52f04040a34cc18d7a33049ba52618fba4982414d29710514eb62e7853901014eae1d289692753253c45053a78fbe0fac79f53a58f0a4e8e4a7939f928a1d629c8c94d11f94e0e0208089043602e495cc86b1deb25444184edb91fa350e4a6886e99832a0434286950cde08f49b987dd0eca1f7c3ae873725721f249cf8ef500ea0ee40b7840319820ce42138f4c9983100c316834304a633047a6830d270533063ef83eb19823b6c6a153838c3a1f443b787650d8e1af43ef939927464e0c9c853998f3e1bec9cc85aca7471e7c37d850d273311ac40192e30ca94e463ef83eb1a623b6c65453838f3e1bec401896b12ce24f44ac892311524cfc6ab8c9926f30a749584ef58d2a1a143b2875d0f924e7c39b866f0c3a1f443b786c70d7a3bd419e9383010249941fa830d00962c742d6850d0df61e7c9bc8adc9deb1a5434287650eba1f249cf87df248a3bd49cc8d8319b6101c9c853998fba1f7c21393989deb1f743ef8427163a293c2038ef4a7434d64456539fa73e1f743ef8d8b1a220fe470c8b3927214e7e3ee8b390fbe18b419e8339010233241dc83eb04a6352c76dc2351db54e5e3d28589257a195295cd37315021a543ee92b916721cdc2e7939701014ae654087370d0a1a54337823d0c3a4dcc36385cf0b824ae49cf87a10fa21b1c35e87df0092013c5448b1d07fa143437d937990064de4551539f810203cc30384e0a73b23749cdc95310514ae656e8def01021bec3cf8341067a32a467b825b25714e661fe8f4c9ef305ec54cc0f701012a0611e93730eda1d9435e875d0e761ce43e38a99052203ec5408f79010249cc027866927322c72540ca811ef300f401f8f791dd618c47a84a8181f61d743b287c705220c8c54c808124e61af43b687650cd2013c3be86d70eba1f1c1d587dd0fa21f7c9cc8a8116460ff421c93110fc94e667bc8f010ca63d7277ac25b1de94dce3b286bd0eba1a4c39c8ae989561f12569c0f9010108f611e8f3e95331d943ae87c502fa1f1a11ec75d0eca08f43e386850d261a543e493730d7a2ba4298873f0b8221dc36386bd272e02049328049160e2b4c7ae850d08e22a629cbc0f30c0e1b1c2704ae98eba1d9411e85cf0f912b9e5748ae701014e4612d87dd0fbe109c9c8539580c208e4926d24d10394e4e9ac8898a72309a477a490ba3fa227a11ec23d0d0a1a4c9b987df12164e4478d873710ee4e4c1f5833905aa3bac13792451e014e4e1dc837b1dd609bc7809273067a49129c8c27104ee3c04775837b071d242e35e890b26eb14c439f4ab986fa0fb2485c7df26ea4dcc11e873710ee1f0c7b68f65092e0c8c34982950756242c3e886c70e3638fc01880e1125213842ef8ab90aa21dfc23487e7088e255c7ae8959008e22dc2208167271f018428f9387a70e207a55cd38d1da203dc0bc80810bd62ae29c6c49702ce16ec9c5c51f271323f49c3c94d11bd4e160308821126623fc2dd49298d8e137a43bc6c7007e00e426f423d8eca1af43ae871b0e761ce43e2829101f612ac0be8f79270a0ae416d82d51c7e3bac018827b270e19fc494895310ee08f41b183baa70f123c24a8f5d1ea2013c01f8080a70b1f7c1f753838d921af49398081270301241904879929a21e29bfcb13162a02029b9c76d0d7a1f7c3ae868d26e61cec32482d507d54df60778080a6f7478c21c537992d64d6499f537782fa0202485cdfd0fbe35f45f0818d1d6a1f7c0d0820326ed068e3d085410bae)) (q (ReplayFast.packedGroup 6 0x175a82fc7e525464d42829d1b90c6246ba46bc93d11ad3ed620383fd146d3ec67da8fb1035e437a7dac1a9036a3e7273bc03b007200fc82f8fb5035e438a503d31f114d25164b088170871223e0e589788d5f1f4c98287e48cb315849db46358c6a1d9c35d87730eea1d7c32c8685163619bc01f8873161e1874037806d007600f40388073047a223c4908a31248e1e9c963891914e20e2c3e1857d1586154c5438a07138a414c35745538f061b6430e87d91e020d4c45388ab12ca253c48a89450c6e1d642ac85531ced281e3b3877300de00540318fbf25f6107459a89c5140e052c3ea82111d024e640a28ada923308d448c48a9846a22a2357c03b007239bc71881b51d8118d601f8873161e223c490870d0c6a1964342806f00da00f40388073047a41a486b8a710f1e1abc9239053150e0fdc1f7914ea1af28c43378918a0d3223c4908a310e1a18d432c8685163600fc4398b0f00de01b401d803d00e201cc11e823514e21e3c92386af20a62a1c1fb8f01116223044b7906907161dac8d6506994622a1c78088a712ca22d41fb820f00720eac21b82bd07de3f4a829c06d007600f4158835906420e2c1ef81e724cd1abe44789210c6a00ec01e8fbf219a223c4908a310f1e18d47df8a871e0222ac4a78945114e259448a83530fb219643428b1b0f4e00fc4398b0f0db21c34337861d007608f43e187b922de1abc561873f0c2e15e27dfc06f00da10741104fa984b60eb48ad4931a6b6489231ac03f10e62c3c447892114621c3432c866f007a08f431a921f123229c44988fa9150e0fdc8a94fa9807600e401e835907161ee44e292c720d244540da8fbe926300fc4398b0f0cb219bc4478921146218d448c8a71243e01b4038806f0d0a01cc92386d90e1a187401d803d047a3ea439f8931150e3c044538965122a18e43c18ac320a643361f78384a0a71f0c8664fa9807e21cc58786590cde223c4908a310c6a2464538921f0db21c343428b1b0c3a08f48a28a070d5e00ec01c803d06b20e341e689c504223ea482981af21ad246636c861d0f0a0d3c1d6863906ce246449e8898a43f1b6430e877b0f1e18e45388919069e0eb449e889906cd46ae1f983d68c6b223c4908a310e1a19643428b1b007e21cc587806f00da00ec01e807100e608f411a8a710f1e491c31a873f23560e2c3b5860d0f9146b64049303166946ae518823514e21e3c3d3866f0f861ee496391ab063220241588b35150e1f5437d921ea3571e9c518823514e21b6401d8931150e1f641a98f01114e22ac4b2894f122a25148b790cd158545be30e87830c6e1d6429d85590aa61de41b89082a19b00ec01e803f0afa1ddc858c3ef071924c6036801300c60ac420e831b0d9a13e406546358cb21a1458d803f10e62c3c4478921146208d4538878f0f4e1b64386861d007600f411e863507161dac1ac92c7150e1f6478088b1118225bc357880926022cd2357c92114622a1c78088ad127a24c414e87d90e1a0c0c8a286cd085212c435786fd0bf22a8231ac06d00e201bc039823514e21e3c92386d9163619bc30e803b002a018c00c803f07561f0c3dc92c7256a1e0c31a8ac30afa151456d8481029e43348a28a07028a45bc85850cda35a46ac2c290cca58f0fd4201880916694ad611a8a710db2187495a9133064601bc00a8063060645143668a07029612c49638a87053a4d5451e8436a58f1e9c01c835925f61de459a853b0faa1bec21b88bb117224f44a789231262251432b86af0eb20aec1ce8f92a56b1e9c36c861d22de281c8a28809166a1f5437d92b5150e487e90f8f00a56b0d6415883df249b080419051458606107421186cd150e2cd425887d9053a3c0437d92b49e030a749a54921807200f419c82a705cd22a63c2861d0db20c9414c86390586245c4a78884911f19643428b1b149a1bfc337803f10e62c3c30e823d1e021e9c12d8657123e24844918959129e24f4454888f11464894538924d228a28c443bc32510ed4936526806d007200f4038832306860be414b82a105d60f845435225869e0eb41d1518f8d821cfa8c5c891115945be10889c4a2bf48943ac515d8dfe1e9c12d92c705f93c062038f010f562cd28a6c9651115451601c803d05ce0a5c155934b150d45069d980609edb0c1418683de9ecb01849d980aa9e030fd42038b3519831c2440446598cb200fc4398cc1161d3a6e01e803f2282457c318915c9cfb1c1c3344cc18f1e29c4037803d007e01c41d683bb231e4534318918a8cb3196459a87ab0e121f143068738947b488445a46598cb22a8447ec70b0a4e1ce2478c61d007a00fc8a286570c6245ba43bc29905f1200e3d785c10f89196638087d5007e21cc587861d15021c1c3868b1b149a1e7c203880312d625a449e894f124623c432c87c50b8221dc51e465991fa096c32c4a818a621ce251ec5af0b82171c56d8ac30f424ab247ec7ad0f5e2c6c43bc47115b521ce312878b0d1a191a11ec23d0a6221da418c93d1231207e2e3857c8fc701044a8883101751f4637d86548ebb253440f80608d7b239410d88b310e5147628e938700c108f6780875d0eca4dcc54086950d7a1f8c39f823d198228f49dd86850cde1f443b8871b1da223f43e18e7d010205dc7a886bd0e7e4e9c19c8e9a9ebb018492682369ea31df436b861d0716) (q (ReplayFast.packedGroup 6 0x22841d2490b94360d4c2fa8a23144a1ea40a28191074a242c1e1496393c2274c1a98f010bea22ac4f689f3129e1ea42a0939e91e31f4c01f887315162c4c4788a3292af1f4c5328a55143223c636b877d140e3c02277cfb500c6248431a803f10e600ec01e823d1f8e13bc4b1878f06b20e2c1d589b911e21f4c01d8039007a289c4d9840322a6422c7ed82bd037610e4988936a91e3248420187d30efa1b5c3f2895712b222dc01c803d007e454c7ed86af0872414c15e88f0937300f41ac878f00760e2c1d59119007e21cc1fa841d1f7e0f344dc89f9203626ca4dcc7d30dae1df43f286af12ae256445b843b08720c8c87189ff042226e24b1c23d0c6a018c7da8fc709de00fc4398a650dae1df44b187ad229e29aa4b1c635047a018c7da8fc709de0ac43e9803f10e629943be86d70fca25544b2896312422b848d5806f00e21d8c1dd84030f8e4c0c3428a6a95c30fd49818a6b0c4e3f12277c2b10e1a1f4c01f887300de01b401d803d00e201cc5398b130f1e0d641c586d70efa2734805906f0ed21d9c3d687af0f721eec366924716422b8439c857d09620c842878ac7016613e42f38aa70fd61bf4238895d11ae13ba837c2b106b20f7c00a8013033e0ac41ac83df030227343be86d70f1e1f4c037806d00e201cc57e85e50fd625544b2890320de189c923924ca0df1b343bc84b10a76176a805d119139a10747df83cd2036283a7e3c7ab25f5221e49e88869f6b018c037836300e20eec49083f31f693f1638686850cd20c1c8714fb5807600f474dd151210e0d948c349278b8e15e2447c039007e223a478c6851455223e29884e480c700fc439823d1d36018c3b38627111e33048378fb51e95223e8ad8426911712cc8f540639d361d9c3138635007e21cc01d8039047a223c478888b198210844938063146a276488c83cd130608447e1ce651c4a3ea60d78e9c80c7189c478888b0842018a493c06f00da0882031c06300e24bdc313806d124e3bfc12d8a6b13fe0f841a18a2b13720c941088eba924f189c778911904b629aa445cfc3041e222a447ce9b0c4e18d401f8873047a402c3b3875f00de0d8c03883bb0f8e19bc3e48627007e21cc3078fc520e21d7c3b3806f06c601c41dd87c9007e21cc3138927198210843078fa9079a018c97b801300da018c064806f06c601c41dd888e9f5300ec01e8e6d1db20d9478e4e9b8c6a00fc439823d1f523a6c8a187f900c6005c0388fb504c6109c73e916d1f8e1c0c3e987a304b61ff458289630dae4c828a1ce9b007e21cc031801700e2098c73e88f18806018c038801704c623c47e3ca43148e248e36b877d0d5d23c63e9803b007a23c4535878f06b244643d1838b07c20eac8f28a2a91e31c0c01d803d0f3e4c0c4b1896b12ca24f445a892311e21e3c1ac838b07563f1c107843a91e3299412d88f0a23300ec01e90758f1e485a7e3d30312d624f4491879f0e0600ec01c825b20ea3f1c478911d036a26ca74dce9b00c601c400b82631cfa00fc439916f20df018c038801704c600f401f8a5116262c842138a8b07fe187437f87a704b645a48a182a10c624d2c9d086569d3700e401f8e9b20dd222e01d803d14a229cc59083ff0f1e0d6437f825b071a0e2c1f083ab14660a6419282f9086e4ce4445506f80c601c400b82631cfa3f0c3d58cc1007600f4210906f146a27643c78359071a0f3480d8982a0df018c210870900e2005c1318e7d007e21cc036803b007a41bc3c78359071a0f841a1873b0cde46b412d9119136627e4108911ca35b27fc51589b9064a084489151198efa1b5c30e87d30dfe1e9c12d8657263e2472837ca6b04b6447421089dd0422262282bd0db20ae06bc7d64fc380c601c400b826300da00ec01c803d14a229cc590878f06b2096c1c683e1068628cc4e683251f8641bc0da91189f5318d401f887300c6005c03882631cfa3ea4805d00b041e1e048d687d3080e1c0c3d183ad0ffa46be8f1843aa01701bc1b180710776018c038801704c61e0480591ad9486291c36b914f88061aba805c03b00720eb4892907d1fa245840da914e9f5300fc01c8fa91d37182c30884e4924f01bc1b180710776018c00b826314a22c4c59083ff069e0eb430e86ff0f4e096c74d83a30cde229432b88c1124d3ea60318071002e098c73e806f06c60eec11e900b22de109c5288b2107fe3ea28b7c7ab1982456e2fe8424a29f096c4dc511b85424d2a3f3c7d30fcd43c612d9224a1af0a848fc50aba1b23eac0d79054a017018c038801704c639f40378363077600fc439806d002a004c11e8fc50686402c3d5870919821cec210866f0192067c44790719486246450a500ba1ae2c4a7e2c06300e2005c131806f00da00e400a8013007a0aac1758fc50f56330421083cd02960324447898313b20eb4805488f802a01bc031814b075a223c4dc89ff20170844855900b03aa437280dc211007600e4573488f80760eb412d911b229e43c4447901a9f8b018c038801704c629444e68b21075a096c7e24e7d8d0a1eb473e4fc5807600e4838911b036a3f128a7d0f120e206a488d5145a1c6095419182f895cf41947dd81af21d92b46037806d00e201cc2fa85f915ce2b4454b8191254d445638585270e7d438e34287070e75435e0368071068600f45288a33064a08d48a450698a82) (ReplayFast.packedGroup 6 0x124c93b493b82ea495a499c28d24b124760799262878b1f641e246378c3a18da093c033024d195630f8654847300d411c423b806a08ea11bc035046d116601b845888af00dc22b445b806e116a054c0310151029601880a4814f00c405340ab806202aa0a3c043028d04ae019812a8173010405c40bd808202f205dc04101750976022825c825b00cc096445d806e1172094c0330251244e3ec91ec88eb011c23a4473808e11ca23bc04708ed1ffe3ea87fe90b3256442c482392ca208a476c965123923864b288ec913b259444e485f92ca217a463c933118d20b6499882c906f24cc41b48cf92662382466c933119d203e4a6880e918b2534462484d929a2132420c94d108123064a688cc914b2304452489b9182226a444c8c1111121a6460886890bb230442e48f5922623d2475c91311d5219e489886690b7244c42d492b927a4c9248bc93d127504264a78108912f253c44b48e9929e23a2465c94f122d22ce45988ca920322cc48048e591662392468c8b311a12446488892a9127244444948819222220243dc91110f520364a9880c921f254c48748c392a6230a405c951101521f64a8887c8eb3252c3ac483d92921d62412c9470eb1208e4a08758821320f40844061904a018240ec82300c1206e40e80609023206c030401190220042407c80f002120364068010a437104c38187d5031a0a8490d48b1916223044b792cea58f10540c883c30eae1f541e286ad0ea21a9c967890592ce256448285dca58b1f5498a43c18fb20f021e4c7d907910f0e3ec83c2878f1f641e347eb8fa61faa3f4c7d30fd117663eb85d88bbb1f5c2ee45d58fae17522ebc7d70bad176e3eb85da8c73187431c463d8c3a18f231dc61d0c7518fe30e863ea19b013c86644f7809e13da858c049216114ae371852a89df1f742774cc18fba330295ac6e12229223e370888e847b1f6c11e52a7854e4dc2185c28506154a7e026929e816303cc05851df8fb6477a951c62525f11976027865ca5270aac973528b80964c323fac7db0fe94a2638092dca50f1f7c949527185064a1a936c03b24d94936144928aa48f00ec9385223811a4972131c04d04c50996026826484cf0134133426b809a09aa240c04f09011216027848488ff013c23f447d809e11f2241c04f0905476e02791da90131f744044269809a09a2126c03d04990f7e3ef83de8fe71f6c3f9422d8c5608b2228c62908a104e601d8138826b00ec09a4133807604ca066c0490199034602480d08cdb189c336521f8076488a0a6c04b0299053e025814e82a7012c0a9415180960542067c049019d032602480c8819701240654137807604da0a5c04b0295483e01d813a8c931894324464d8c4a1932335c6270cd519a631386688ccf189c333424b807a092a129c03d04a5093e01e824e84a300f41284469807e11a21ebc7df07ad0f663ef83d887b71f7c1ed43dd8fbe0f72900c7d32401192e312864a8c9f189432747f78fb61fda3f8c7db0fe11fbe3ed87eea28701248a150538fa6414a439c6dd10e524863718920a3f3013497b51e9807e47a2405c80b00211476245851ca3c733d40a28c12a373032404a80970d9946b61cc90c2a35743cc88e81cb203d3316662832b065a3202662cd0d064a33128b7c4810c5211343bc4f939f2640e40d790988a971b1415b82b50ef2152c2a6802ca2d31b148b4465982c600dc32c51698d86027496f514fa256461c21a91748caf1bec32b514381de13e48585131854e03bc07a831b24960b9a27bc4f7219b112c23f50b98ebe1d9c3e250b1812e032a844c049009a0c6a838c6250c921f1c1468ad0a0df1e2c34687c4a0bf1b6411a82c2a0a71f5c3ea8e0aa0371ebc38586270d0a4d4a809c62b0d8a093c173452b868214aa805d02b05e645b2323c78b241e191a40fc7af0f1a16fc3e447cf8f1a207a3e6c7cd0eb61f3a7eccfb50c353f167ec9089036a44c27dfc54d0b853ed62e693ae9f4b06a40da8fa49cfb05c40b787c88b87170c2d64ae18ed61d8c568c7c50f8e05f41dd4a6b9f6641740dd9130940f07ac30d49ffa1d642e40ea901293db006c00e819e93731e342e587c48a571c2c295873e92c7478448a490b8c3e1bfc3d3890a92af0a84481c4131205242e12d865692071c0c478c7d320bd229e01d803f124d228696282f88ffb1df436b87e58fa61f9231ac6271cf913be3d58cc080c7018c490870d0c6a1f4c01f8873047a13bc45088a714fa289c14e83fd0f464ac445888c112de4c0c3fe8b050e02189c34287ad0cd2438c54b87390cce0c0427b9288914f18d44508063124213bc36b877d1206100c3e986d70efa1f944aa8965114e00f401f86af22a623c43429052920724843e987e512aa259445383f50d5e23c431387ad1f8923c65158f0114fd228631a8063124213bc3e9803f10e608f447887ab1982108c4508a7d144e27e478088b11182243456848a18c6a018c49084ef047a23c43d58cc10e1a22841819374914318d4031892109de08f401f88731f6a255c47887ab1982108c1fa870d13721dd43bb86cd0fa618743be8963121612c436b878f007600e401e803f07de0e141d588a1103e14c427285df0fd625544b288a712063c048f58a76921700ec01e890b075643324dcc78f007600f485848a194f217d41a98f01159622ac3d48145129e)))) (q (q (ReplayFast.packedGroup 6 0x4bec12a8d0d074e02dc38281e1086a0bf28f1c5df23c6513c486881526ba257ca2994751b124d243a59499832252caa3ac409296d4d26a539348a8a7478ca27890726c24ea430385df0bea17e420094891ad235542a081450f52163c23584711b021ec4387866d04aa4d041d39453075651d28f1d1e30c1617ac2ef9499030a2fb4a5f840923ee52dc4b3881510021a948f55499a93220542eb92e10a7e3762a4cc95f29321024a558dd8a93352dca4c8beca97f17ac5e051e3838e478aa5ec113029952ee1d6834f074952e6202829928b552262008191291152de4b6895f10021ffc34c87450fd552d60c883fb23d952ce1fd9448a963068487654af8f361de2915c703245552b638887b508f6199aa38c41b1281518e35683c8a89f51c42f994630bd6513aa38c5df0bd651c2a55c77f0fcd52a63ca87f0a94f1a843f554a5854e0ba2a51c2a70639528615386cca8e351c40c88d5f26023552a4fc53f0bad52763d5949b8b8e1f12a4cc2112921525e124838ca92b0d642a59286a92712cc38284f4a8eb1e3c3e454718bae176429f84b31b2551661e78778a3c717d42fc84010bbe17aca279475120e24349b088691f8e478c0c28bc116fa2ecca38877f096602dc3d8870f28b1478ea498b7d23c608440ee5493a92605140ee81e3016e08445d95493979a3674a22c2112889523ea479132a92344cc87683cd2255523e1e690eca76f1e649db548d8fd64b243ff548b831a5122a44c3532891224e44988e2a8231e2ca0854878d521752a42c781275d518e2ef94630bad457605b915ca9071eb4336547b8bbe51ec4a75481881e06340d1547f8f021faaa3ecdb7281a12cc4b392ed0bb251ee0c28beaa8f30d3c3c09468a8a70d4ca2954778db60b0aa38d471179a2ecca398be4a8eb17542eb84b3030a2ecaa39c14508e2163aa38c7a70f5237b28fac78123ea4b82906c16b029547760c8920d0bae1a9c8ee546f84921922a36c25b05f14d6e9ad83a2a8d71e8ca0a54698c3e1e9c9d1546786b20f62a32c40d1b11518e0c88185174551860c2945fa4721ffa957c705255d511620b9444a40b1e5c902545d8f021f9aa2dc0b70e0a0beaa2cc7051212205444888d712be13d43f5846b0d4219b412a82fea8af208c4aa54558eba20d2a29c34f1a29514636582e8a89f150429f8dc0a89b05143d4932ea8970d4c1e15449a4760f0aa23c17102a1511625980b70bb2077ca21c86912195106373824ca87f226c3ac543d850e09a2a1dc81310c150e635685dca86f0c9421c543588be15daa19c359071150c61e681a0a85f05b40a5542d849250ae374864ea8531b9c23454278e321b32a12c3cd0851508e1ac8778a8430ac42165397a72e259aa0fc6d70efa1faa04ac09501a150761559286a8370ad415b930aa833023c9275417847e0b92a0ac53f27f9504e0bc8080a8231eb4335540f8d064d52a06c4092589502e36d87e4a81347d42ea869f0d4a1fac96487faa80b20544b69404a80f1e1c9d153fd8efe17848fb91f50baa259c9fe540588121ffa983d3070b15500e8f085d527fb1a943fd52a38f8a199c2d7846b0b1119ae34186670cd61ac438992a327fa098aa00d2c90fc94ffe389866691d723ac4af53fd844a19229fdc44708f94fe63f293f7a69a0f0a9fac52d0442186a9f9c5cd0d121f129f8c5450aed4fbe0e490cea7db44e489b84eb20294fae1448262a7d305d41dd53e78456098a9f2d29506ea04ca9f1d2ed0ba94f8622b88b300c14f7e25084a30f894f7646c9068a7b744ec89b85852175191e347864688cb1b9c2329214a7b3250c4b353d785620c829eac09301914f4e08993d182de052a9e7c2950d2d4f3615583dc924b0a441dd48d98966150448f892525da236447a85dd09ea07542c753cb8b124d8448353c982ea04ca9e3c2b107ad4f061928436a77f024c06853558dce4d529dcd29502654ede1248386a767433c2c291b4a76317ac30d53af8db61faa8fbd2ed102647da9d6c84910214e9e2f584670a8a16f43cb8576a637148425b86e70bd64c6a9d0c6e726354e7e37587eea733024c065539790261faa9c6c5c70f994e1e34f87eaa6e716bc3e6537191d6246a9b5c6d70c6d4d9e373879726ab119c90a5353a54a1f9a9a8d2a50fd54cfe9a683c4a67303bc067531f89664c7c8f5532591ae2422991c6eb0fe14c8637585f10fdd4c7e48488d709e14c562f88468a61f40540e88ff8a61b1e243e3530585261a5a980c53f25f312cc2ea52638f12498a97bc5c10f914bd615083c8a5cf03b406752af853224aa950c447090124be497891ea52f1e2493fc6eb24c549de4058810a4c717bc3f752598406067a7b2c0311ec93d463e98f50a4af100499145818fb2160291bc7d525e948ae3ea92a0a44f1f4c91552098fa648228dcc049237144c619b9130a027189480952118c3e4e5a29bc53727594836206936683471f640d151f78fa648da34ec69d244d47b63e991f6a3cb1f548f246478c4a191a8aec61f22b9435e072938ca0d31e9499f4fbf809e49fa7d2c7d92419195e30f8656829305247df4f6d836e3e92546c7df1ed925963ec90d692b3010c94b47d18c3e1f424a9c04d277d25461488a8c929f1f5483445c38f5e170a4a6c7d92421252e3e9936a929305bc1dd494788164aba4a0c7d5261d04ee01c813a927b) (q (ReplayFast.packedGroup 6 0x21d613d8874abb705bc0a855d991da2552aebc95d2bab245c39155d380ea052aae8c4670dce566aae7c7a30ff5573694b8b7f0da61bd4ac987a32b9750043fd55c990261f928efd41516e517c62f891dea4f7189c93d54e18c4e4be42ea8b7109625382901c7972405571e3c78359070d571633886f325c9570e1458342ab83564c1f0940b16a956fe2f095bda52e2dfaaddc0fb068556e696786a7078156de44b9510ab6b0cb416152e58daa4b92ad9c6810e0e1ce2ad8c92d110550fea88834f287d564e3bd959316f21df493f8b7eab5f15dc2bc876906fa1f22ac9c77b1306261437395af16fe1dfc3c08b7316da171c2f584670aee193c2bc85490486564aad7c77b24fd547637a83fd2a3956b634187caab5711c4944896b11ae13b2ad4c6dd0d1a19241bf87ccab4f1d2c3a287490ef64ea49b083a50b160eac2d787c8ab4b28f421c55a3865a10e2ad0c66f06461c92acfc46710e556763379366ab37148499952058dde4812520c7fd1481566620d920aab0719bc967832d2b0625aaacbc3830af156561088409117e4b3a520c6d32b1e177c2f385e50fca1dec3c08ccb19f62904675559186b25642520c4670dce193c01e82431482171c2bb85790a92564e09892eb2b11564690b838702ea04d2ac7c6d30fd1563612486e905c9258e4b18636ab174784967493f911224faac4c6e709b6138c90a80f50d221a3c0405587aa8a2db2ac2c6710c6d560e48b8724ab034b543fd557f8dde136c2338b78a8df1ba4a3754958fbe52529f3c68b27ce19b2abec69500c60202a97c7bd2a5d55ee0b787c10f7655e60a79577822e04543bc5575811603a4927951f0192234625b8719294120ee007800b09d602ec23988d1107555ce3898318aae31584ab7c101025555b635886bf09bd520ea41869689cb139435b84dc89b3136426386cc8d7b039435e8516aad70d7c15a83dcaad305cc09a55678ca6097293cc4690dce49e2ab2c6b90d961382ab1c17901d64cc2ab0c1b50251557e9cd88c30152117415c862d04a555761bf8136aab71e64327539591a2214a43ec561088a115a43ac045006a088c9ca825d10fa21d440886790471556622b88b3105d555e25684ab00fe01f41dd878f0f89532603d94c8aaab0d2414882930f99554e3ad87690af5554635886bf09c1528637794a0aa9f22cc423554da44222d421d5395806a19d433893948fc702243f154f1a9e204d43c79294a5b71b4c96d554b891e1d72aa4c07f0691551e90c93112a8b1b4caa1c7810fc91fde37687950fed550626084d10d9954fe13c80350086056c94e4119823202341e781a4904b4d64412553d8c8a11a2a9dc1190ef154e60808128aa6f0a0c13155358ae204d2a99c59b029d54c63c58648aa5f1edc3bc552d821a04d2a67d4cf025154ae08181af025154a627d85a708f9549e04c819e908b21ec4225525888e4a843418468aa47021405d80a7273620caa90c12729c6051aa8fc08b01d2032a9a7d1e124424d3aa8ec7d92a3624ac456896b269d546e3a687552a334b3ca8bd1ff07815456145824ea5b74b6c3f55513851a0932a88c34f075a0d9a998c03f2661543e2a0853d1b9954363cd930b0af9542e34c92ceaa133cac31b55078ea20f0228dc0890175145628a805d0a35238e48888e2aa0b157c0945503903a244433f55018a8214f46e754ff8db61dfc3f254fd8f3e4c0c97187d0a9f7047401654f985420bea950c49d254108de1118236a9ef0b5c12654f5a42a1194950523588220a8491a9241078950861ee942107b14f361a693cca9e71b143bc54ef855653bca2754f182ee483a9ecc61d27b153be3b183dca9db4b243f441e18f5210040a281e109d6163aa75d2c90fcd53a64aa91e128e1539e0b68150a9cb03ac06754e3907e212aa70c7110d995356046819ea8f7227444a466b8bde19aa8f1c093033d19ae8f18bd70cd60844a3d895523c25352a3dce070bbe51744a5860b1a7232c41f0912aa7831c0c967500d83aa403245ec89706d119ae33591e3038e2f5c10886070c1617d42fc8de11b4e10040a288bd26c642bc700815108e201f4241912c917b37840e387a9028a1004108841f19fe495c4318867275222f49e0947b079a4a2c85654df912e53763c383ad069e536e09283688cd7478c5eb91e3038e182c2fa85f91b4e3784108866b26c638042388401028a44b485784850052054a335d1e30bea17e46d38e071bc2177c402841f19fe495c431886126c2204c33585eb1b9519ae3d481450efe14f43f5858f0dae11ac2388dfb1c021e2c33554a78802529aa34c34f28d1536694590aea9af09ec94e54d5a8e238229e0c3e307ca34e465883ad2781534e20f82b125f61dac1ef54d18efe4ebaa67c82d108553361a883c2a99710a487054c980ea0d228f1c5ef23c5531e15883dea98b11342a754c3824a15a2a3ed29d28f9530698b8856a97f046ca59c54f004a067aa53c1450f5252eaa3ec8ff0b6d51ee3d587890f921fc41d586b9074a0d341ee54758f121f12a27c6ed07ca1fc29a4c7890fe1478e8f19349289e361c486935d28a70fec0c8944aa693478c9a48e1b23c6177ca02947b1be617cca3e54058f4650129a4d1e30bbe17d42fc8df31b6e150425985d51212241c486889127524d844348401028a1ea42c7846b08e238543d8870f0cda) (ReplayFast.packedGroup 6 0x4ca029c5ab008e40bc02991e92059014e90f8fe9008e40bc331859b2066160c2d58045203e15840298a5d156e18b41c790170c620d9481b87bf2049014e2b08583000e014c02b83630256531642389010b69487e2d5878f243d52562238468956f002402980570b6a116c533c8c711fd198e2d58045203e011c817924d206e299c8198ab700fa01fc0a780270216198c1334ab794ce40cc023902f008a407c9269037156e57840a74ab78b56011c8178029004e042c24086639fd2011c8178045203e198c3ad878f23d21e2ca4a902d202e15843188ab694cf011c8178045203e493481b85ab02e2053c085878f23d21f043c58fe9205a40941c7901706ca18c453345ab808a407c023902f1cbe39742d581710b3612840a780292aee199424045ab8b564054022901f008e40bcadf8045203e011c8178e5f1cba53140148027022a099c2d1807f090153160b68045203e011c8178e5f1cba053c0a585a303de08ac8158267050a0a1c811842f204916ae022901f008e40bc72f8e5d2bca168caef86652aee53143bc45a38b4616ac3bc55e5808a407caf28047205e08acadf8266abcb0a141439023086a4092af1c86d107e049aaefc045203e011caef902ea4d701f403d926aabbf4934aef95e182de1f32aefc14f249a009c3e695cd850e099aae0c10b02d6053aadfc6610cca1f12addc22504954c863c99320aaff03cc9275495849e0e3c1478668a7fb0d7c15a83d6a7d719b49f58666a3bf193c1479214a0e305dc9234b6d81e603ec26f48d38dc214d407884e08e6b03ac9ea47318e6a1cc436647438a8217720f0d1df17021f7c0f08b7d0e862dd446983590f1e2db45bd879f0df626144c187af0a96100c9678967102641c49f39494a0e3234c1f195c116fd2db63d793fc96ab009c12748d396da477c5c0874316ea07845be959320e22de44698b55046a55fc5bf86df2b0e2dec9a195b712d1561e31a90e328360a14add557f8db208d43d79593240225744ad89551062225c8f08639268619bc5bd87072036199c5b885950e021f34ae583ab0ea20d9a469c74316ea1ebc8ef8b8103c22df4ac986e3289e2dfc36b957f16f6189c383901b0d0a506c333927d16e2143c23584b10e0213b446987e4aaff513c5bf91df17024d0ca79c967295f204c3fe544f8f12513aa0dc7070d0a1ce2838c7af0dba1e2c3469070a7fb189c383868524d2199a9f3c3dd040610b29eec6270f6a23529e6c57d09aa15ea8efc7430bea2dd25b9c6df167b0f8ca5448d58a8a52ba3a1c1e116fa235459e87431702108427747438e86235459e85fb16e22ddc259854116e6477c0c0936b8bba20544b69288a3bf150494b8b7f0f421f54ac987fb2b963ce44b486db27464f345aa4b73a52e2dfc3d091df252e2dfc0f08b7d2b2614c42f58b7316aa41a636d95ca96e707845be86e10ff6259c40987fd16f2119c90182df09c91d0e46a8b3d0e862e04210860326c62dc437e8b7a8e87235459e87010bf62dc23a0c7430d621d0246ad06911aa19bc94b8b7f038e160c0f08b7d2b262ddc2a086e127ba2e0430287a125ba50249fe896b0bbe2dcc418959b08ce114c9b58b78a7bb07845be906911aa19bc3d493dd27cd41a646a929716fe07845be853120d217e45b886fd27cf1a145bd5069ab261b8434c866f038e160c5c086050f42102437d948d096e1ffc5bd85df09b625ac3408453106218dc5bc48d583c22df446a8b7115031b8447e48d5838e160c0f08b7d09ce1814384885f8dc22a021d3c61f20d107865bb95cd17024f9ca79895510be4c5c4ad93612752257448b929716fe1b4c46a87690eee14ecae68b811306261437b84b30bba47ac0c08b730a8a506c5ba83df07ea108459e87a9028a163c235847116f61c3c333866d0cde09543918725074e10d40f054f3a52e2dfc36995930fc953863f592a525f151a6a0592d925c94f7630f85f90bfa2dc459e847127b923565bb95cd1702235425993e6a4bf0d3c3d4882291ab57345c087ab29c24a5c5bf8b772bbe2dd42a088d528d253cc5bd881524be257c3c79586a8d32ddcaef8b750a824a5c5bf95cd17021eaca7088d529e6242436987d70c3e1bcc495829707ba0f5ca34842125162cf40a28e98a9e71f7c2ee91eb03022dcc1ee878d29e52356ae68b8111aa4f9e2fc8b7091ab0d645b695df11aa4a5c5bf8b772b9a2e04abf8b7b27ce20544af9544a7cf139c3b187ab16ea150497c91eb0bbe2dcc2e393f30f8a15dc9fd93e6aaff0d645b68775069a4a5c5bf8b772bbe2dd42a087d72b26260c4c295bf16aa4da496948d5a9c24a5c5bf8b772bbe2dd42a087d72b9a2e04ac986c10d7e1bc435d87150e1e2dc45bd84710c3e1e94a34834d06b2250c9d18b6d11aa247c48395bf09da41a497c91eb16aa143c33885df2afe2dcaa34c7ab0fae564c3ef877907ba1e3c0c08b6d0bba51a448355bf8f4a187c41189552401538694b8b7f0da6564c3f28955262e2ddcaef8b750a821f7caf1878f0f1a2db41f98b7305561bbcadf94e12bc21e945bd55e3abbe2dd45bb929716fe1b4cac987e52b9a2e043d585410e361f7c3d495e306b20f843bc8b55068a0cb478b55e38f562db4af085df0bc22dcc2e3949d0f9215ec14a93e8abc3255498b895b0fae564c2ea86a9069e4e8aaefd5cd0bea2e02aeec02704c5))) (q (ReplayFast.packedGroup 6 0x84421d571387ce52a2b88c68d0cc95c3e384970d8d1a1ce2b85d21d259d546634c86a12a314dde1489376ae13250c44f83a2870305d490783812cc15c1e3248468ae0b1e5c3265703893e13ec2415701840e4ce2b7fc07f00fa098c013814eadfb010c0ae875cadf701fc03c83430e1a0d2ab7cc0ef0a024e661009398adef1c6428656f58c8a093aa82c10302c606c4a8256f385025bc60b4875caddf05a42dd56ed806e23143ae800908ad47ce07996b6800747cc28b40018002000c0cb56eb86ca04b2b74d39b2d555b9e00f8468adcb072cb1a56e382ee04d2916c2932459196e04d80990d9913f632d84fd08fd5b861ad802caa6f0894a9b56df8e1612dc37086cc95a705b456956dd8922156c533ca6708ad508e3ef9422adb71c5c2118808adb30c14b6bc0ed23715b56196940b25b34b6439456d386561c92b68d47f069e515ab67c7610ed21f22b66c49f08fd5b2e0b98220ad9315e42bb879b248d0c7e36f92aa862f0c7c3608316ad8f1be417d56c58bfa17d42fc8c3aad87259c8fe944aab335664434896f245d5aceb5984daa85350a427044dd89ba13843739494ad832574418863ead7f18a43128468ab0b1b44ac256bd81d64e62a38d4712b32219c4b656bb8b0a467ab5cc0f12d6f023492756b58dc20a4c39b933109b55ace377924f09c9451e11a9146aa73055ca9c56b18b4e0532b57d3fb088e49e2af4d5e90cf954ee08d953aad5b06ecb55c0852d55480e3739202ad57035405346498dce1922b54c07b00ee0882b53c03709224a72b52c01d002a05dc2558080905320a405356a389420202b50c0892cb15a7e0ec9658ad3b081caf6569b893e13fc23e56998a1207d4a8f5697a53a23fc2dc56958f5a199ab49c17907755a460e3822090a7051c42989010b715a3e94e968d90e2086a176c1a90392086a171c2e30d720bb2a86c021003a0054013950cad171ee43bc568983ce55d2533ca670b695a1e3308266abc7578c10d5685835e59eab41c4a908d15a0625184808c871e3c321567f81e2493ab3ec0e1014d59ee04380a69a8705640e48d43028d59e614a8080acef0a1c1dd567583ca52f2b39c08501aa02eab38c68d0dba1ceab37c4a108f959b61009574acd7547c20e9610acd30a3c9325667a736230cb334a0f9426283c04056678372115c00680a6aa97011caa55665802a007404056638026006c0405661a52a04d2b27c1fd2c9d597e0999291252959763d787ad09010dce1b9824e826f04dc1ba83810ef1596e1be93c881230df4936408f811e0244366564f8b32593aa9ec4a92a7956ee17b80b885070a0cadd565989d602eab2bc1d505e602e2b2ac1d50a3558be019962eaca700cc0b184972c5d59460f69574a7ab07fc9ea5535821a54d2af5c6e32bd51e4e2f687930fe5593e0b894bcac9b03a49274503807203c404044f989f2140c366564b87f22592b24c3fd053a4d3ab23c7a308060eb49bd92ce8fef0f9c3fb43118dba23f2182c30506221b32b22c1fd2979590e2c2814685970af405442c185821a841655641836e157c76dc21b1db616d2321c643071d58fe0b88599029958f601a815d0086126ca6b54c5820606c40b1855f2163531409445078a0e42c2b1dc50908f908ee1378223047515f62a285bf0f1a15f294cc21b253204a2b1cc49d0a124fea916c0fb245958de01b8493253958d604480b8ac67161474b563181264b7a72ac0d71ca902ae07080aaac5f4a744218128ac5b3a9c0d58e2eac5700f401c82eaac533c7421a8f06aa2b18943159514ac4f039c06c8e54ac4b05ac0858134ac4707d4190562184463d72b0fce6d03523a9ab0dd61b1035587606e80e51c69586e41f812c9ce300cc01b8e70ac3303b41868348ac2f38bc0da8e6cac2b0dfc90f5613808a010472456118116033277ed6111e2609c477e561184fe09d477655e78942579ab07c737279d398673985851cc158360d481030cb12ade0368ab69e8339bc2b08f40ac171d7c3b387c8ac1305cc90748f9828e23e42da4139821a04e2b03c7670ebe1f1ab02c0d52539580e48085ba80af05ac02b48299052086ab00c75f24fd487e312862b243d57fe9108894abfb3a9474f83651cc557ee27f847eabf305640a355f7808e010c74755f58ece1dcc31386290b5a13ec23f55f38d5a176aaf8c6250c560a3c12755ef9e9e15847b555ed8a02547aaf5c3410e7d57a6488881cabcf189c3148595090124c63d383ff1216096c49849899312262c04055e59306261404050178076405aaf0c175241d22ce03088b308b9577e4b3957ba3fa0f0aa99c6250c4e01ac03486969cf354cc71c81b51cf154ce0db81b91c3d51be79384351e253c467648f25086a3c429efc6930e712ba63b3875f095a2ba2935c7670ebe4f7a90fc28d049d40ce7678f29086a3c5a817c3390e7540b614a83baa02f043404692de9cbf1894313807d00f61a5a55bc07701ee03c48094a5d921a4d741e14a3d87ee3c0451e843c8ccb1e64a3740538086014c7fc422b8d621ae418e40539cbe39740238045205e407c11586610cca014c3e287c70b3655ea2d5c6e9242908ae022901f008e40bc72f8e5d0b56099c013822b00a6168c935814e80a71e34029466382e254ca2d5c047205e01fc03d85ab2066166c2408029029d16ae022901f050e0a249b940578216) (q (ReplayFast.packedGroup 6 0xffca1b58398e1a10b2c1bd64d0a1948a642088de8d3b1f4c1fb83530f521a7491487e4b0270d4c3bf9812b06b0aac1f9583383065f9ac18c77f0fa614f4be8582f8d561d541e058138a7a604ac16c19103062f6ac15c2612eb960a61ef83db06b20fcac13c3ff16dd60963188458b0471784a4f582189325a3abbfc5e12efd607e108920ab03b126428b581b86b25d9a17ec04500820bf2c0cc7630ed61f2ac0bc5e10bce2f6a9a6d34d28156056382892aafe7146c0b297f2b0271ea49135811875a0da2ba6c18d2f91253614e832d129a5d34bb9580fa4424c5c2f09230b01b0134027866cb0171b2c173580986561be44a394f9039610f2c03c95b0fcd60169a99300b0071004b8a580199620c9467f57c98a7e5f22bffc5e10bce2f5abfec40528b50bee0e585d50d5a0bea9ced39d0a2d5fee1088185037d5fe619597beab47502c98895a2afef021c06e81ab1051578e081815f2bc55fd601980370ad1192e373864aafe71264a2a57f1831a5f9abf7c1912f5d5fb637b8724afa3187cbe8401191020042bf4c6d91062221cbf482c708a6027c27257eba6b20e9abf4c6d90c6d5f9e1fb944aa6cb4d941e257e59a8610eabf1c02b08c2477abf0c5db2fbf1ab41e257dd88d21392bedc021026907a60f48220afb3221c16357d7a62e176abeac8ab0bb61aa49d157d3831a319abe8c7a527455696150832b2b4a0f0243dc87b00215f3e3378664ae930d6cba457cd8e1e1ec433457cb8fb2241c48693a326ba1aac1e448d988e223641d357c98966176aba4c2a92e915f1e35b86cb05d55c6637782a70c4a50b41249718aa9b0844aa6944a845b0abc130822caf8b00f401c82e2af87060c0c88bd8a92f0094a4b57c1896e1382a4bc029034d1e663cc9496af7f1014108843caf7b01ec03a8342a467084491957bb880a0844870905d035e3ecabdcd2ed11195ede1488342af6b31dc1958c14af6705d4a9657b185560d641f083dca83b0f84a0e57af8a7e5eb625985dca40f1e6490344d7898a135c36654c7883e531abd5c61f2f531e9c12d9708af4f5324bc457a58d621afc26d57a3894e11a2bd0c6f90e495e7e341979d8f5a19a2974c02525d15e6e20e9758af33178c705579780c2239428b5795845e5e4e3c586830c915e1603c8fc580fa0882535cfc514d606dc0dc8f88aef75e14bbd8cc6abd31264af45791a4e20c64190828b2edd5e3e3388e18af1b143c272578ba3b25e2607b8220af0f0a4c1a55785865a0c946875783813602342705781aa76067abbfc53f0bb55df607d834aaef70cac6415779804a032abbbc35f2e620f7abbac3ff182d5dce36a82c6a5ff1bf423888d925fd5dc63eb853f12855dbe076834aa40f1b9c90a95310486481a8efc64f23be092abb6d35925fd5dae20492b2aed3100cb935767856210741ef53e3a5ba15049f18966aa270d64bb3810d242e544c1c4576786b25644126807b051a04d41c457658136067abb1c6e30e7d5d8644888a2a82f0aa4a0b575f82de0532baec71306325684334575b8cde1c92bacc2b1250d228637f832b11415d5e81295db1ff15d56085814caea7072c81457518f46478491092cf0d4e4d2aba7c6d70efa18e2ba6c1ab08795b4e37c96d2ae970ac41ac82612e9308fc11652438a66490aba3c5e5030a4b82ba2c2ab05c95ca6b98956a9143096c4509728ae871bd41969646ae830c9414c905eae7f0a843fe934d269520263d58808ae7b1f944aa922107fa1e8c9a586a7280145168a28634ae770a9c37186ccae73064440087ff0d4e1a943a78580ae6f128c23e533b86564ceab9ac6ff0ce25b4ab99d4e90fc95cc60118027033d5cbe381832b117e2002ad8c327053256c4163572d85320c9c9008889a0be22244b05401a8024b3ab95d543269a2592b94c671121555f6349957cab131e2cac453978da64e5ab8ec6d32e39299e2498a66a533057c94c564182ce5902b57c49d2d5d04de0ba8136ab5f1e3cad7454b8fbe152a8b7c04f22dd4ac63d192b0ade7126cb7956d58da65b52b69c6d32da5350e0828d42ad3f036cb4f566781ba599ab2bc0892cad0bb60ac82ec9077036c41d55a98f1e56a2906c10b241956ae38095aaa9eb1b9ca7a551b8d46546aa45c5e52915404e3599012ae431c3cb9057278dea2002b77c49b2ddd5bae0b096ea95a7012c56956a181b65a82165c0df0595596606d9658ac870574b21556182be5582a91c0d52a45558e14a956290fb123443e557182ba55c2ab3c2752acd54962549524a7e71eb49f951f78bc247dab80c5012e015bd614796f489fb128c27e550d825e5432b35c0e92cd50dce1468372aa6b05dca9a568785125a1a11bc26f046d2ade3598ab6aabb05d4aae43a78dfa0e9aad9c6dd2b6554a624f9528a9df0f94a7757258bce5342a7bc28b29ed503e3c5940e8caf1e7c32b41498f5e05224acc15712b11f463cf87d092a70a144a949478fb2251a09dc173027524ee01d893a923b0a4448e4b6f83c22dbab26c08b2c995c8e0b9952c80a701040295495893a5252b08c0e92c2150b63cc942ca7f712749fd44f7893e13da11ec6b50479197624e865ca4e300f493852b1881e22c495857218f624faab8fc32b128a55129cbd39710015b861ae96e0ae3b5004400571b8656591ab8cd4a1098a0b9a858c16321615c5e19c94a4ae2b) (ReplayFast.packedGroup 6 0x1a5c3e646478f16191a6aec68d0e81191e38487ab0c8d354e10890ec974364546a98d852ba2359c5d08d5d0f42644a6a9cd7117423574ae88d670a7a1dfc2f085f91aa6538436786d30dae36046bc85312e1d57466b88ba11aba47dc4b39928ab2b1284240535f8f5e1f2a323c6dd0d1a59c483786470e724d7c3e34d8381ee0d2a0d3c093034d30c637a832d2b292e866b885eb2642360cae88c31324a2e82c94d5d1186217cc2fa8d53281a3612c93c4cd0af164960c285e50342443ab3cc4ad2cf1574694b95d0b2471c049f1572f880e5cbaae8d5d11b0564862f298faaba357442fe8d84aba317dc6b387a12ba23574c89d4151ae157466b885f71ace1504ae88d790efa1e84c899408aba317acc9095d11aa564866b885f71ace12cc380991327c5647e1a7878712856476195843cb23720048fb8966b2330cac14c9772b22f53b4bb45915a52e360ac89c5e5174164464ae894a86030a14114830104c5643e46b84f4b21b10245d3562184de5882c85c2db23e555de0a8814b0f5e55da3f7c7890fdd4ae60e780d705da4ae4b1a5909a2fe41ec2b09178b20f05cc923590588664622c81c84302556406079834ab0cb0ac4c3258ff8bca34f2c7ec075026562aea4282353156256aa13c2b1284d63ee2a092f8b1f35f6cabf58f7ae9e63d6795941eab2f480c2339596b1e7047c2bf53758dc24dd2c78c1012c5d4d369a68f00b1df150434e58eda3fa204c9a586a10fc95ce620a9738b0c71f7cc3158eb8efe56e2c74c49530495f8e37397e2aeef0ad4bbb569f81125a7ab2bc0d92cad20ee245883a8e7b1b7439e584b8f4262caab1c6e130955276024956286e71e34a4e4227844e0dcab68c7812da1639e3409366b1cb33dc684847119c9521e29f85e1290e1fac34d869f2746241c8f557d58a7e1784bea58e3a3fa446ac20c7b13081638629884e109ca554425c968310bd5ad637087392d6a1cfac6fc50f09c163766f185e3179d1e563ca939eaf335e645f74649aa6e1922c6dc79524fd6366183985ab1af14fc29e8de4b1ab1b94c1e58d38de61c8abeac40d2fa954860809520b1a30a841e053f7a7ee1f9a3acd3a90eb1633e79587eaa8c747f497694628b571e5c2d558cd908254e2b11c1f72c4540be371870d205d632e37a87228e7b1c1c39e48f982ba23e2c5fc51309d921ee01a887b0475568602280430751563633295a12b191e6e3cd85770af6118cc5f5463a8c61772c64c2252de9631e29895b2b18b1f6438182a112551fce3ca87f2b187129c2bf551baa3662cac60cc65028a378ac5fc13101015c4e3769712ae734b1c8ff9738b17b4d744b788af102a150496786a50bb962ee0c6944ab1731b7c88a58b7996206345b358938df6624ac5ac7011a3d5d362f1974cb1671c0496758ad8e0662b2c58c353315f103cc3745558aae155484842d9854e0c6a166c2cd05b21b32c56c70119c9626e29887408c47187c412890a86ab188c1aa882288c31b9c975802d08c2136a99fd5b903064cfa351c53f0d450b1614c83270589199e38387b50d02199abeac3530fae064415f97d53135542e08a81528d471784a85869b0d4661ac3f5571d8dea5c72c55c89706cd61a62f1818530d21feac42d725030a62144aa51e38402478ac54c6d30fd55646148928c871b0d641c6810d2b21629e30e9457283d22f645e895ab14b0a74958548792b625549d19317290d628eabb8152aedb5db4479582babb2242a157c2af305562862f39396b13f179cc09589d82de053a9cbc6f5272d626eaf983c8b1330a24134515f881a0d4c3ec853f03220afc2ee8fa58d5a1aa48af8fa4aa171f4c4a193a312ce256ca8542bf881a0d4c0c897ca85770aec15f892ab12f253c90ed21d25b9625637a92dcb0e71f5c3fd896930e6259aaffd5ff06d9624e0c184152bbe4b3ac48c3270e49623e0598320b02b12ccc0a588d8bce5172c45c6c105d113c628784f0b1131b7490a550baa161faa481c29d0db6240a9c3d3872efd621e4af945cb10b4c5ca4f588386a2515caa158818da224aac3fc0eb019561f61fe91fa8f671ecc3bc587bac92220ac3cc8a511ed0dde1bb8778a8db0a64192946ca86f4c44a1b575582d65d5288fc4072781430688f90c1039e4082c3bc703280152e619294b8a95b1a04a5651c5a12a47542b091c4b0eb47fcbf35873a74661c697694868d571f54355586faa325cf2aa6c3f703065532c29c7d923fa614a0d1c18d0bc6068ac1bc523306e5ee2c36c6f50da65002c35d58b12a956e62f387e6aa37487497c47599156546a355c6ab0eb24e8c9ae951b92d256e2355c6ab2a3561a690e949eb0cf049484a586581860272a75c703080e53ac96758638e1a4c72c30d1a5233a1584843585f8db65002c2ec08501aa02a2b9dc70d2e75616e1428342b0b31f7438b931caf7f205cbdf554980f25522c2bd13d212a06d47f04581831a160291ac18324696156108818321d960d6c1a83deb0a760bc4a1473d8d021cf2c28c53d0d39613e1fd83c4af731b8429197c0a8b75ee4a2d584d889a11f2c25c523096e137ac24c4b303220fec2c05847a75a051ac22c21121bd610e20f93c6b0831c3c33357a186565e82c1fc32b0df21ca2c1ec03f007a193aaf1c1a92bc55f6636d940b064a0a64bec895cb077187c37e84b31255226e44d8960a86f))))) (q (q (q (ReplayFast.packedGroup 6 0x3b042f580e52d0601847a096029cfb1f0c7a399cf0d260a543b387730ebe52749dd87cf1e822b1a2a9ccef0aa6189c315829504ce673435d86c52c46499a2a9ccef1e96673cb0787c3052a19bc31286b30c4e186c2f58e7d00de2c4c59099c700c62b1c1dd87a70aa62cf45454e7d8c5218947a587c3339e583c30d85eb2d0633bc186862b0672189c14a8267339a1d9c3af9981077239f4cc1842907d24ae475f59838d861acc26f86c50eea1d7c8f983dd24fe0fca95cc41d04060fa47278e6d1d164ae47534cef9e96673cb0786930f860a543b386250c521d7c52893bb0c3617acb418cee9e97673c34982950d8a1dd40ba928d33060cf4cea83d719ba0fdc7964dd5852a0bbcce880751baa660c7a599d58d8a1dd49f38426b3a7080c1ee4dd5b39e583c3e199d101ee186c31386250c5217acb4195ef1ba9674631399cf2c1e1a4c14a86b3251a5804abe806302f23f64ce885eb1bab096c6ea59d18f86189431485512d0657bace7c6bb26e9673635d86c50d660cf418d80ef0e7d583e3128627095a583a7a5c3ff1e9533beaf78ceeb397598c9274fa99f52398e0da81ab1cc5667e312862b333d4c5636186250d6618a498a84e0b3931b0c35984deabdf57bc73d59c7924228cace2ce251d760af475b59c39d463a9421a8e9cb1ff352cc7f8b94b3831df4bec594b886a652c75b4e439cfe390c0e78e9c84cb0a2413259bf9d3e3a8c15e8e229f533ea473259bd80e201b41a159bb9e063b5c15e8e2cb3733b7478f83651cdd66de35d86b30e7566d62b899a4928b25143fe578faf1e384aa41c4af2905633ec678636b3671bcc37b8db4b363593418d59af9dd23c5c15e8e3cb35b0a248fc59ab8c4a189ccd4c07900ee1a5acd3c6f328d1669625396bea8df51bc76559a3821645a2b14d6291d7d6686312862b05aa667e145824cb33b03ac110599b8d861acc25284e0aac3002cab059998f9212bc9825631822658c2ccbcf1f1e1610d476044f18e1a13c2a3ac5c128e966566a58bef024a376a7ddd99521da06cc7dd5995835a06e47d35991b32241940dc8f90b32306dccc857b781ee5eda9bec4ab26f9664e36992f0b32306ec7dd598f880e60d619591768867460421991b687b360d41ec4433886644f288bc03b007200f48368fc1036a445acc6c235024a41b2cc5c1b50881662637486832a61661e192832d149122f645e87eab30b16fc3e2598386fa0eeacc0c6930d2a020299bc70b009e012425b9336b2ff11c45d0580d8e1e1ec4c06539f8f124e7acbec4b327c559a63429694a54f517444d836c89e31b8c19c92a70e7e02cc2784663807a59a22cdc4a10cc6166c014847ca6af0a649ab55b98f46100c91253358db6101c9e0832505324cd44b58967110e204c16381b90fd1536e3c094db113656e2acdc6ef2b3519263c586830c9165ee2199194ad47013cb51576184b66584c71891e85ff4d04bb082feb11f0954c47597995326582cbbc16f2c89468e8cd90850ac2468acbac5e3024a5feacb9d3910b755c261a78787075a5c228c5c6ff231565c638188f0b2df1e1ca6d596d882a060c8fd58bd881e604a992c4b331f64c9427a43c98a8262f4a3183c912ce65ae35392ceaf5b1504bd64657a6064b8c32b59698e8a4b3acb3c49f090165963d092ceb2c71d2c3f259618f4a4afacafc53d0f421aaac40c5e3293d501e29f9406afbf0ff43d08541031a1774c5e97dea44f1874c4047558ea61d1c3a68755244d65763be973caa2f0ff4478c8f132ba1d2ca8b595da59e1d14478595b881e5c9acacc6d30fc9655e3a583c6aa0f20544b6890d26ba0ff4a8359558cda19a42259736a317102c88d825b23160be2c9dc28f04990ad61af82b507bd562e04780b0a66b1c0c99a993b116a1d14ac5595389725742ca8d0cb039e40a2ca7c1b706d1653698b91e10bb2175c352874f259d652e15e8e24a57f1bf495f59498f3e572aa04c5410f425022ca3c4b30bb15efe19597bf12c1651620082112a8d4ede1ff971e8f330f84bd883590f324edc90297b2a5eb023401648b18eae1d3c20988b125e9650e3ab874f0e9262ba8ccc78f007a00ec1c54bf1865a2fc2324c7b10e1e19243345083a106158c8cc525385560f8492959418bc2179c5e35621808a5882996c709265964fe2a081910bb9078e0f185dcb27b1d5c2ee5757816e0514bab593ba8164c4499a41e3921a21a40f159398dfe1952c96c61d32595c5e3719716b26f1b5cc4259358d96136ac99d1790c624522c2dc0ed0612616ab5ec1e72d7964c61fe9400b25f039c07082c6a8074c5ca01592d8db24aba405c7010e063342237c46f101564ae287861ab2530c8c9ba592588062502964d2c91001648e2f091eb102a52daa83c8010ffe1a9ca835915854260528afc7a922bd644e072968eaedb5db42c758d3830650043a893f8b1631e84a0a58858a7e1784a7054f98ce20e9a46cc7a511b1515633898d2a5830cac37c87d30da218741fc82a10ffa25744aa89611122245c4959221102e4b04a7c983f2f42251c21c843d04ea036c27486790a360594a2a57ebafd62422b87c5e131095c2e3d198b0a86f50dca05545ba8b6222ab38c5e70fce4c44c0155d18dc2618a919c7010ff5253eb85894e9b0b12ccc914d81880a48ca6bcc95d122e5b4a6b8c5c70f1a1f226b3c07d00f6) (q (ReplayFast.packedGroup 6 0x154c1d682b90d8a1acc7818f271dde57c412c82e72a3e14842738f2301ce145444983329d1308dcb0081f31d0e0d8c735871b0aa6581ccd58e5f044240ca743c1a703020d8cb0082370d8a1dd41ef83ec834f0d8c36286bb03e64224b0082370aa6189c0d38e6b06320c74754924b07e266e2735c41d07d9069e1b186c50d7607cc84485530c4e18ac0d3805716460c6c133807b248e0eb47524b2387e23aa418a8e8c87e300ec31586290126043401641a786c607ccb0082370c4a18ac1f881a700f6093c73543f186c6154c35d86c50c4e0c7418d924b1645069e36286bb03e64224b0082370aa6069c74383f0834f189c0a581a7007a492c96f80931d19069ecdc95fd079a069a1f8d51f06c61aec36286250c4e18ac00a8021019601dc133824f20260c64afe83cd07e13a1e1b181f32c0208dc35d86c50c4e0304735924b0632154c1f68221079a670a735c3632c0208dc2a999b9164757f41e683ec94a71b4c36b8e10907360b4be98b528e771aec362831907123d220f9cd0b0c4a1aec359862b03e620e4c9d873b2ef62c8c78948399a1607cc41c86270c5609ac2a987750ebe0e2c7358e8914a63c2c776842d03de341e1cc8e8694a7320c7448a5114a65dec68399ae9d13154c8194e6b9906294452985531e0666ecbbd90331a0f05cc0789981336d20e664186251a0e154c31582511dae333a0f9cea11a16580468886251a0e1b5c3be86270c5609ac11b855305720f845c08ccf069e0eb478f8f031dde10b41e682711d4a39ac74488bd2a8e3af40f98e4d01b2595c41c8332917b06b40d488bc9cd707bc02b8ebd035239aa750cd0b2c0234443128d070dae1df466e835327f22e040c68d029ca307cc8194e4f8aa63ca268cd9b13375343e2a9960692a766acbc343898c4e18ac1448266846f1d7c3598d0b1e5a1fc42a98f1d046e0eb42a983890ece1d7c667841d184a2e54c7f82111e6a3afc317c6150f910e263ba86c507ba3c7468786270ebe46641c3838919de492c72842379d4218bc74585531e3a343c31286270c5610a40e381fb03de081475396291d7e393c044895301ae3bc405c883510f23cdc69f8d4b1a3254543be8ed9269a08da79bc7750c4a18ac3af9199070e0e24a7b99a28c5f3a842a98f1d0d8a1dd431286b30c4e18ac3af83991de2099c925828925060e1c76c8f37191634fc6a58d190c5e4d32750c553075a3c72687c04b009a343a74bce851d2e194c7474e8d9d4239fc1cc8ea49ca348346874d0b8c4e18ac177826b1ca2109c779825b1a16580470c4d0b8c4e18ac177826b1ca2109c779862504b63834b9f8d0a9ca3154c36287750c4a189c7288e8d07ba555c12d8e0d17d23cecb0082db2f6238646a2877d0dae0d3c1d68ea51c5a06cc0d788bc9e773a3472887750d8a0f74cd0955704b6189c3128e0d05de3cec2a9875f2f7a0d146618ed71a8a0f8c1c585530ece1b0c359875f0f8e1f24abe99b516d93b5e1d682351dad3a36313862b05de09ac7468ef3079a3bc2746ce5105de154c3138f3b04b62c84677842d18ea2fa478f821107323b04746816d2f11394617785530c4e555c79d825b164257ec677842d332e3c2c39a82f31ca157ee313862504b6383417785530d8a1dd41ee83df085a57ec7818ea307320eb47438d4503de0f841f18ebb198638645f481ab338157ee3ba86c507be189c12d855305e60c9466197b11a8a0eb41058e4caaaf189c31582ef04d63bfa687ce8b07323bc2685cba104b63372591c6250c4e342c68786711a0d154e2a98b23243e52762e390b8a68f17dc90652b980fa01fc1dd521fb34a42e27a5cf4b1d8545be247848d1ed13d2e75c86531d9539c636b877d2d82507a6eac6270c565732591cb230aa61acc6ea86bb0e76668439c80fb05221d9caab8625217205f4738937e96472c8c2a990b8964737542a986bb0d662c8c2558738964705f47a58dd50aa61aec35986270c5618a43af87390e761fc414880fb04ce5994b318063005a5a8c5918eff0ca63d6a898ccef2ecd3cee591825b14a537566ea921f06f63cea7a5c5531eed3d16148977c9cfb0df4af04e719eee3d3c3188ee89bab3754313862b0522099c2a987670eea1db4312875f217217342e0916f1eee3d3c7748eff1eb6194c3188e0c9bab154c3b386bb0d8a189435986270c523ddc7a78ee91e2e18c45898e111c1a1c84196832b21723d8c65e8d0702fa555c89892731dfe0c6c32995fb1eb533be0cc819b25bd154e79d82950aa6397c3128627279e12b4a9999ab266233bc48e99c899df154ca9999ab052a397c99883bb06fa0dec1b186250c4e4f3c25684870f8618ac1338ee919de3d8c78b8e7101ce3dac77f8e7b02c60cb4b104cef8aa654cccd582951cbe4cc43e187730f9e57bc6ec4b738bd6483a48cce7b2c1a3aca2a9c7c3339e583c2a987670d761b0c3b98627009601240278b230a1a16b4555934715c5154e313862b052a099c77f99cf0d26189c315829504ce1d9c35d86c50c4a1acc3af8dd51e9633bcce683393276154c1908e7d123205e49dd83bb2afa2dcc7a0c3f7151524666ea8f4b0c4a18acce78cef0672189c14a8267339a583c3e186290c3617acb4195ef0cde2b1c6508dd1330224641dc8d2a9cfb0114ce7960f0f8618943148e6f1dba3d1c7a2803302c609bc24b8e7d0c36) (ReplayFast.packedGroup 6 0x177c2f480f11e4e08822f4c1c7016607fc76395051cca015c085975502d60df409a85831d7a15440b485b4831f071c2ef86c30d6666d4cd2855109c217a40c78e9503fe39942cc81292bb639ca74ac0f102f60882739c1611d7920860598f4f0d761b0c3128627104239cc74e8e95099a3b1406d84d51d9206c475f8e65336a3b1c24b87e30a1a3b0c275851711b63bd4b50969f038e060c0c281ff1aa2368c6d280572eaa0f8c2fa80c3124636a23f1c0db0166189c32e92a109ce145c2d388db03fe1f8a74ace9d0ece1894314875f1c4a3ea40d999b51d923afc2ba8e7d2d061f2a739c8211ce63d3c305999b0d861acc27086192d7e15443138ee10cba1dcc02080b3007e1d7c2bd8fc300d209b48b480ff02163a547568e231d5639fc246803101aa404e0ae8f578b0a51f274ace95036638847198e3703aa161424688f89d2b01047ab8e391ece3a5401880d5091a07540ae93ad2c853f0e3b996bf0ebe15ec35986c309c203e42a88f270c4e3b8432e803f15a6404c0408fc31ee201340d98e2f1c4238a41be83991c593f0e0208ead1c463aac73f848d006203540ae85851d4e0df41c18ea51d3e09e4a3e4f27807e1dcc03e807b00ce01d40bd91f92d7d3b8636186b30a421382739cf4f0c4e3c2c7a788211dc213347938f531d56036c26a8f5703623cbc73999b51f863d54b5f84972262145c0e387e311b53c9e4108f4f0c163c9a7e2c6fb2b953c9e3078ee11e4e036c2458fc5038e07c428b88df11b6213477a96a12cb23ab473f800b2c8547e63cd90129f8b03c48988fc52d7d44c607887730ebe5b2c2bd508981e25b2c74450138ee61d7c231857b02e659940994ee1899a3b847b14f27899a3d8a770c62709ce197402080db09d63aac26a8f5703623cbc73999b51f865afc2a88f55092e05cc07886250c4e3c9c7ac90131e4205a42dd88ff119e147c38d869704da0a3c94e80351dc1404e14a96652cb53f0ecda87670ebe12a42318e7d0f953cee2e399a49e6f1df436b98ce9e5305b4b3a4f278cde42e2791c5c70af53b6602581131a1520864108f4f0ee61d7c76c84a509925afc78ec60d0af53c4e7328ec90376389276cc8211e9e189c7678ed91e1719742f992a09db33b643b9875f0c16183c2bd96bf00d6666c68581131d313b6636186bb016614343b38773027a3a84b5f99a5090e16b430596011eb63d8c06d84eb0a2e237c9c88f6b02ba16147b885b50bce367a750c7730ebe183c7504ed78ece1d7c14993bb00ce5e22750c60b0af53a366ea87ca9d131dcc31286290ebe4f34b4148219e9e00fc35999b5021a3a242ba8e8d1d422084bc192de90433b1476380b30d761b0c025804f1ca23a0428688211d853a860868e890aea1b0c359817303d649442704e8d8c223b3a744d6bf00fa04d2429c15d10a53a1e9e78d709cd7125c2dc4e518ece1dcc025804f0b59393e08592de9c8b5f6c9274d19804255a21f8c04907e1343e313862932cd342e315862900724bd2683c285061247e2052c085014933be18693d496db05e449241e981e205e40f44b2381d6499a55bc1792f111cee072821a8c5f0b7cb264553811602c20ffc1ff0392072c720433380920134190423788020fdc61b40c38186393c1ca842f1dfe07cc78b40c381860ccc11b85530ece1894314875f0f8e1f246b8873705261a4c2e796830d861acc5b684df2cc602c2199c553040b1d9c31286270ebe66643e341f38c4e18ac1428266834f2c8c02686bb0d8a10749c08b228187154c35d86c503e62adc39d80c308520814728831a818708dc0f98ab70e760f340d380c30aa61b1435d90890eea224c5918333172a309469e81851d650cce36286bb21122c8c2a986250c560f8431783331e4e0e24c9d8d188667154c3ba86250c561d7c683946f071264ec199838b241a33ba683c5530ece1d7c68787c907120ccc0bd85c102a233ba317c5530ece1d7c5b58c03196a17940c28eaf0c5e670a199c4350d8a1aec1c4831b2c9a154c3ba875f0c4a18acc9d838b21120cb4ca5833301d605cccc08c7899df341c7764b238eea44c255bc66f1a1d224e8cc8a72818758040d38d4b166a1b1435d81f3211208dc2a986270c56030c44983cd19de0c6418e999704ce03ac03d822091270f846648bef0aa61aec36287750c4a189c315875f2ece31ec10883330716492c126831b00ee01ecb2682211f850cce1c1920d06665934ce2851581d65b2a199c6bb0d8a189c315831b04ce01dc03d8221338607fe74081d51c89030eb008bef034e352c59a86c50d7607cc84482370aa61dd4359875f1b160fbc061838b05ce405c0ff842918f6060c75441ff8d8a1aec0f99601034e352c2a987750ebe08dc59a80c30716362c5f78205063607fc18c42058712343a0ffc6c50d7607cc84496010aa60814591818d1c15030e36286bb21121dcc3ba86270c5618a4925838306360c6421480c3040a07fca7d41a78c4e18ac36286bb03e60ccc18d826700f601dc11b960106c63a1c73581a7069e145411087a7075a1b1435d81f306360954b0085530c4a393475e83a30396227c63d94af18dd0cce11b960103e60d8c7438e6b034e0fcc28a833306c6154c819866f0aa61d9c3af8ab70442173c3e545158c4e2fa463a81851c090cce1b19601046e342c0f98e8707e60c547358e8906c6))) (q (ReplayFast.packedGroup 6 0x3bb421a8eee831f14d4cd5416b9d4a14cc3af87671d1a19cc7b587730ebe3d3c75284a52d7e15ec2a88e95017a1d9c313816b1c7638ac5bc849b009202cc0c787cb1d0e4a341db805682d73bf405e8e951cba3dac0b386251e9e3a9425287730ebe5afc2bd8551007e189c315803102d657d49508e551a16206c7b2939b0572029cb558083010e208496f812f021a0944cdf48218c4a18ac0348049049a2dc2339cf6b1d2a189431381f316f6012c0278e51137626d44d48e971042161433988291c652dee3b9875f1e9e3a9425296bf0af61d9cac887ca905307cc05e8f6b02ce3d3c75284a50ee61d7cb5f857b0aa23a54313803101ba05acafa92a11caa342c40d8f6527360ae405396ab333e021c5b883f11d3d05ae05e80dd02ce3d3c01f810b02d6393c0a58083038e20a25bcc6c50d760c8c18d86250c4e38ec70e8e2905e62de45bd86710a622df2762c5312a653af614a93309d4b3a9405e4eb989ce1812756cbe71d5a2efa758cbb9177e11c45d44ead8bc22f52755c61917713a7e75886271d5a3a7c73f803504f6010ca3e85830b0a4a847554e4f8096393a75bc4970a2e4e242da4ea79e4210d47864ea5841e186a750c6250c4e1a5c38d90d69d2b3d3c05e820f099a186a749c1cb2d413a1e70e8e371c4238cc1f885851c4639b60e484769cbb038c06e8e2a9cab45bc7aa849b1eb138d60b381591d252dc65b895f71cb6395c7238e1d1c82394c24d816704f603747ab4d0b808e011477b4b71806a00c4713498583964e0a469c0e51ca920867b496331eb11f8e08281d711f11866ca098dc88ef041447c40bd817a11dc76745b7852a4a3223bcf4f0c1611da2bac6250c5217acb41447788ee07d472e44779cba3c9ccce418f89fe197205ecf4f0c4a18a441080bd031e11dcb41921e88ef3d3c23b85b71d4215d40b999b50c321d9c31286271d0e527230cc6b30d861384078862709ce197435d86c50e725ad4844804d1ca226ec4d481f72c4611c47a183ff130916de2548767137114660ab952088ef3d3c2528476831f189c273865d007e3b0c2758ec5094a132426696bf1c4a1544b55882b2722063ccda8ec7091a1464740858502ba16da28cc0b30096042c8b481fd2419063e3b9875f1e3902f64108f4f017a063c76185190c4a525431392a1009e1dcc3af8ec52bce169c7638e81092e18649e690170fc63a7230cc5510d861acc71284e12d5615d441598cd1cc91466761862709f619720c7cf4f031e1294b5f84778c3252720c7cf4f0c4e3c2c05986bb0d8618942868baf0d861aec059850d0c4a18a47a7818f2d0611dc28c85eb1e4d14667a784a90c4a189c34b89990cde1b0c998850311a64c542ef851888ef02cc35d86c505260a247868ef706360bcc5b8418f81661aec361818f0a1a3d6435d86250d66189c685418f8c4e3c2a05ec82101663d3c35d86c30c4a1acc313846b031e11dc05e86110a1a3d84685cbb11a162eba2f4c7670ebe1f2a06cc15731e102f623584a9017a035406c85e9099a230471540bd895211ac05e882b2d5618642f4c4a901661aec36185e8817b12a423580b30d761b0c05e81c72a4639b42f4c50d1c6a135479389990a060a4c14485e91e1e0bcc77c4e6d899a38f205ec4a908d602cc7368e95017a021475240bd816611ac74a8e6d095202f4419939b014e3a962f486198ece1894313875f0a6218649e787c88bd312a435d86c30d8a143471a84d513323c9c5b885e90a053a56254803f1dad39b6254803f05de66b47368ef905e63b5c7874e6d85de66b425484cd118239b40188e2905e638aa460c6250c4e2302736ce6d05de66b425480411dda3a54777827d1ce6186477d4e958d7618943138e89a6ea4f3a736c84105e614c47364e73891a5bc2736c6290c4a5a0c2a884a90ece189c3af8697279e4c141478f031daa5bac73499b50f9111de31286271d8a129426484cd2d7e3894018808501aa029ca91882b104e071c77a80bd05de11dccd68eb905e63aec460c737260911de42088c10aa20104765848f1cda3b1ccda8e652a723a0423b8ebd02c20a043ae44779baa3b2c247846b1e9611dc2c195da9cdb123c02087730ebe16bcb79857b1d7a585475b827b2dfa483474045199e6e2ed20c7c821031e11ac059850f0d861aec286851891b714f42b445198c4a2ebcb008bb50efa1b5c3138bb10d761acc3f5895d106218dc3378d0a831f11ac24588211e9e063c28c85df0d86143c35988db09c1342e33887391765236e7a785df0d8611ac35d80b30a1e143424580db0082236c6858f271332264c3b9875f1e4666d475684630a2e140c46f826d0eba5bf40b48e7f1d4a015c1be8ea69a172eb45d485e1121f4a5c5da48db8d8611ac35d80b30a1a26647a7901711b63a2485c48db9e763d3a28cc6c30d7602cc287850d01b6010431286271d3a236c76c8e81175e2ec44cc90171a16399407f8157121e129ccd285512a7258bc421826d0ce6233c76585190e361a5a487ce650bbe1dcc3af857b1d8e157c5d448db81b63894042939d014d17a6144831a831f122c06d851711b63bd4b50969f031d10ae07896ca831f036c044851711b63bd405e82ef038e2374b2a890f11be4e4442081810166143c3628775031e17a41ee8e8b1e5a3ccc21595050bea5d5473645e98bbe1b0c35984e1038e) (q (ReplayFast.packedGroup 6 0x252c72cc5df114d395636a86f50f4600f401f8b0f2e0a100cac14e53807a00fc71888730c9e1ba451640d980860362510cac3112600f401f8ab510e61e2c55f864d0c9e19bc3748a211ca31bd49728e4da5aa5da2561ce4d155e4a5c3fe8ac29c9f1eb434287c49c9b25548f099251125392e3d686851c931e34a4d4e47945a18d45154e319c62289a720c31d253e0c5a54eca9d1242287271dc61d2749224e55788929c671004c0f4e3192422c2a716c6cf0dae1b4cc1e8b0a9c57418c7dc81af21d115fe01d803f0f1e46643bb857e95971004aa34aaf8bd6229a4ced0e1201a42ba449c99d112529763bf985093e729742eb49e98efe1a724d2c77f0da662124cec7ab2db601bc03689a5133a27a41088221007600e400a80130bea067c557814d028a3e4a4d2c9f30f561c5c037806d002a004c40485f50bfa17e41fa841f033e08845658979134a26544c797ef22be0514710d5a7120d2b2e2f18e21293e24349ae8acb04225f9c4f04acb80762b2c73b4e21831a06144f04acba1d6181c71049f38e2e01bc0368015002626b440485f50bfa107c0a68acb033e08844f98a79028a08440c190988fe30dc43f84893a52e224a714c18d034a4142449c89313992c863c5942a958f1bbc173489391262b1c59a85e714e652aca6f895a91272b1c7158795166a1dfc5908b130dae224c5198d0b15163d041a993f91c5200ec01c90951fc206bc4e648938efe4d34a058a8b12aa0d6498b9221112538ae56385df1c562cd4b898a3315fa38b45458e2f87c64462716c53f1e0222bc40a85d7031a2732715c5df158e1dfc5908b13283e255498b922111260d64545934b0d5a47ac57e489386c6224c1d58afd0efe030c01c803f1116608c8f58aa703021ab438c934b2ac62a2c59682b125fa0f7c51983f52b4538a62f389cc9c4f3e1c82d81ab208d38868748561207d387623892ac9bab29f46778a869a1f0f945be4d0b87c24462590c03d007e33bc43997930f162cd45968b21307a193437986e90cde51a4519492d8c3a24b4441905e9a0f1b9c3c5983c99df1e44c6a4b7d854e1bb4b154b7b8bc2603c4aa94aa96f3013402486cb0d7e0c825b8d6ab09d64e72583c19906c25d9a546c03100825812488c1d92c69234e94f94a304c5232606d96a68ae71f6c3ef83ec8ad715ac2b9877890ff0b44a0c46238f4e188a414c82917312146aa2880d92aa1e268f0976883e71e245d2878d173207cc5d3880d172e17cc5cd8829b1622e72406c78b173e1e245d281f3174e1ff44aa91e1281a4a245a085f7173507ce3c58b9f0f122e9436b878d17321dec2fc8b9d310a2e5a066c0cd0c2207ca33ec0bd08a6154e36186b309b512ae16d83f288eb589c72580db1e1d07ce06680bd08a61b0c359860b09b5064e2f58e7c819b0144767405b817a114cce4405180ba02f406e80d710520144b0e8e1d1182341c71d8e29019a38cc222865300b63884b7c8e23020a07240c98475272a57e20c9c0cd1c6616143068e3680b7037402888292c3a230471d80d71c3a341c71480cd1c66194c0c980492c62016a0c9c0bd0c4a189c01e8b050c62389a02dc0dd00a2388c4148e2f3342014406e882901ae38746838e291c4e02f4b0e88c11c7618c40668e330ca61894313805b1c6207341038c6880b70c34b8040519052039402888d30aa63cc2028c0511052230485c405181ae01440c98e53017a20a44608e5b0c561894a7b8e470c6200e406986270956016c72081f31c92194c58393770732393202dc4ab017a035c02881931ca6111441488c11cb618ac31294f71c8e18c401c80d3009605c404082851c92194c02d88c931d1016e02e805b122219f20c9c4fb16e1033627f8b7080a35be4028408b8f460d4c1e44051809200e404592df1052341c460862b0c4a53dc02880d30eea214429080cd05de2a344068b712d3a03fc05e86271cfe3a0c7428e8f1d2e088c22295671742064c43f4b718c4e18a4b66480d905223047bb4193817a00dc3128627044618c440681931bf1230625688c090a321440e395ec90a3022c06988510a020332428c8290116012401c92df0ee61dd409e811d061a214407f88291a0e012406995f90b06343c5b8839f07323d0c78f9643052205d49be8f4696e303fc7798ef7072e590c7778efb05225a92428c829061a0bbc04580b10092341c42888811de218ac31294f70072016c069839f07323b7478f82230522583c0ba825d01023d2424f86531e8520a60718f1690434e6c41f9561014d02f67a78f3b017919ce245929c8aeb123c94e40bd9e9e02f42ba90b88bd303b467744a5838e4f42128c1c72bb5063e076939882d7375468540bd82d61dcc3af8f4f1d4a1294b5f857b0aa202f40c7803101ba06e40d58f671d5e3cd40b383f101223964792804104a23dbc24d82812709094605e816b03721dcc3af8f4f1d4a1294b5f857b03563abc79a8091041e2304788418f82d61dcc3af8f4f1d4a1294b5f857b1d2a02f471c81ad1c4638bc0488e2d0bd2230421a8e2a82d71dcc3af8f4f1d4a1294b5f857b1d2a05ac0c782511d8a19cc946960a8ce73d3c25280bd118238ac14a84351c59094674a8ea51e9e12940b588c107123dac31286270a621a5c9e7826d006202f472e81671e9e1294b5f85510c4e09440229385091a148432e8ea684a3) (ReplayFast.packedGroup 6 0x17c2092c12314ee292451a8889149a01bc036807100e6049450a95e514f20c7c51d4a79824633bc7418a42824b048c53b8a49111229341f2812514f228ea092c12300da01cc038806f2bca28dc51a803b002a004c0928e29147d29e64448123063e293253bc71b024628d44448a4d19de290c036803d00e20d2453b8a15046a0cb48a44a77824601b4038871b0692222452686f5007200f4376929305ce28dc14b92b094cb1b4401d803f0e4a18c483c4a61824a260a52dc03d007e192a52ac6ef0da600e401e803f05c65f1c19184e309be177c28792d93151222652a8aaf14c222240918a5b147628dc20798a11305296e5578a6114b6222252acaaf14c2222452a8a5b8656296a530c77b0efe1df44df8ab494b7222436986f5007200fc984841912d64e5c48b85df2f1a1ca252ac8890e3626b455786f5024628ec50a877f0f4641a2515c77f314126b6091806d007200f403886ef05560d24173488f8826223a4abc81332b1240e2ef87e89113240c44448938e0e59a2444c889112600ec01e803f157e29b49018b0b0dae26b44ab87a10afa2b5a4d6c123083229224abc781024661dc52448899112240e37087e100c5223e150997091132224091806d00e228b41a48893157e00f49018b0b0efa1e3c71681231492494c4ab8a829113224c091803d1112223c55f8a4924062c2c3be890315060d648cc8325080e28aa447c88f0f1e26fc55a877d024628ec19284071206251453b83ab06b24662444c893024622244478a3b14b61c0c19296469113224c091803d157e292453682992406480419288891615223e2f5888e9243096cadc48a7807e21cc31a8b049127100c0388123002e098c3d1877f11261f9c4aa91e1223e4c0c5248635148d224e2f085e713591fbe1a78e3a8d5f341c58545598a7e546a091c8a7112600fc0918559124250b468586af14aa2c9c5878a870f465da430e878306a61fba52ac1230ab2342c490878f114e224c3bf8e2d14aa5cf45414a559126229c40687f094570eac4a247f18efe6562357c55902460f9c5be45598ab2048c45388930d5e1e0c3bf87f11baa38bc1ac8e59233228961d589888fe3224c20198a52ea21bd438086fb126a396472d86eb152e2c2c582868511f91abe44984030ab228941a6812306b21abc67788a711261fc43d198a5259e29f44b3861d2ee229e23f8c34d02460d6435788930dea1bec515835915061fc453f4a2b91261e8c37a834d02460d6435788a70d5614fc51588930df62bb2515caf10fe31dac3c786df0d0a1fc498646af8d5e229c4498a8708066294caf86f50e021bec56d8b271542406c58d4a2591261564091919907561abc4c49297143339dc593498988060cb49bd97688d5f262436d81230f1e229c2a88893002a00643d18403269a5c74c2f86af14f22bc43808aed0fbe0d6454886270f5a1de480d854e937f00f401f8e549313229ca3588928c6f010cb4b455982461e3c453889308061564518877f2e3a394c51689230e1a28945159937316259a450e847b144515660918e2f143628941a988a719de289c3c1889308061e8c29f86aa8247229c44987d514ca18743c18e31024628643d18403069e289429f97712e12259c12a97692606391a2aad37b1001048e2aa8e3114ca01bc03883bb137e2c844b5896912ce20c444b93a923fa224c037806d00e201cc201812314e2343c4c48a5531762982091c8930f461b4437a88a70f0618743ea82ef007200f401f834f075a56e4c8f83690ab2048c8a586371f9e21d406f9646937f2484453803b14da0eb44df812520f915562aa85df1c62229c53287831126507c4ad89552752478454e9769114e224c53687a308060d3c3518af0953b224c38d89211432100cadc892304aa391a2aac88f1c6215544498a9d143221445164a9d94ca155436b8e31114e1e0c4498039007a00fc15386ef09ca1f9417384e30a1e257419184b7122e2a7437a8728953b229c3c18af1326e2a7257bc6f50e4915567188e8d1c623a1c5328555164e229c3c1861d11261e8c201834f25a21fbe4b3977115ed15563f78e311d0e28b44538a650f06187444987d500de00ec01f807107761e8c201834f075a4b444b493a30aaa4632746ca1914e21fbe37687ee9d0f24845188e5d8dbe1fba718ca651c6208d445387830c3a01bc03883bb1cb93a0e01d803d3319397645388930faa00ec01e803f0f460eb4a1f90670ab2452a718ce31252e29c2718ca650db2229c3c18893007200fc7188a6d0f46100ca0087012ac6295a718c8a70f06502c4aa91e116435da44494a65914e224c01e803f1642299467788730f1619345108a7114da19bc50c877f0dea51a2590c893007200f45908d07144e38c415386f51cba2c3c37682e71cff0c8cb234e5d90a2224a590c8931642397467797431cb139765909297161d396e449803d007e33bc3c5864d1cb219bc5614b21807a00fc590878b1cab1b9c3274b219642224cba18b0a964300fc4398e5c95871bd49724a21807a00fc59048a794422b0c2f688a6958728845618e551cb62c2c73bc6e100c5397644984030db648043c0895b0d5e4ea458295b904aa18d272dc03d2405396601f8b0f10e62c9a72ac78d007a00fc72a8e59161e50ac5184e5991261b4cbb48967102639643f44e5591263954bb489671026)))) (q (q (ReplayFast.packedGroup 6 0x18c009871b00e600bc1f38123002e01c42778263084a18043018e4714465d8450e4013824601b41f3806f007600e400a8013111210942bf89e1131e08840ce97ba8aff192c195857e8c9701cc00c8235007e28b4a16973f161515fe1fc8019054208d43c78e2d0c961fa43fe87e50bbe1d2c3bf98d1115a488448b88b508720eac2bf8abf156a1be417e48a786564562444c5fd005d01ce1ff8d0702460ae4cde8325003200bc1f3801700e201cc53e877d128a098c4448a830df251a433797cd14e522260388123002e098c01783e709de109410491ad22b101ce6838299064a0064091801700e201cc32587fd1616098c49688a68c9708d44aa89612442205c1e08439069a0eac8cc40738532006436d823500e6568c3f283ab12aa4664910834d078101ce68380190db608d43a5877f0efa6344ad28ab526ba0eac4b089030afd00be01782350f1e01bc036807100e626fc9bf801907ce00bc54581232e7e29421f3c0190fa608d43c7802f024601bc036803b007200f401f807100e60d6490b919907c20eaccde83e714a228cc4e686db064a0a6457e85e5137e4dfc30e877d0fd625744b08887122e605440b82c705862a9cab18b2d0df2662c53243e7846a1e3c01d803d242e0f841f3864b084213bc357c123330e2884516464b87ce08d43c7803b007a485c1f0812300de01b403880730c965794192897e8c9708d43c7803b007a485c1f083e70246192c50a8a71330d192e1f382350f1e00ec01e921707c2192c108806d00de08840388123002e098c01c832b064a391c516825b09de3eac82a83cd035e4362325c12313b20c944e943e78bfa17e411a806d00de1e3c01d803d242e088409183e1337a0054009864b07ce08d4091878f007600f490b83e1337a00e410889d907fe1abc7c18fc9079a2712357c1b5035641dc1e690428c9701bc00a814b046a01b43c7803b007a485c1108013024603241f099bd00e201ccaf28979132a0ffc05b902120123fbc1e681c91ff90f9e0cf888880c71b8c0314019a52e08d43c789bf00322862031d29700c5006694b8123149a0cac38d812300da01c41a49297005e2cd43d58b0f0e36048c00b807100e60f9c34b870f27d64a5c0178b350bf24a5c0178b35003201cc2fa847c87cf4a5c0388123002e098c526802f166a5f3458d867104b6455a11ad2970246005c0388a710c960f9c3378235164e296c587867113662c6a11ac3e70cde048c036807114e20d2401e803f14b626b411a8a2d142a289c1959932846b0f9c3378a5b024601b40388a71069200f401f86af046a290a357c3e70cde296c4ee86af064e1be414c87810c96295c01c803f2a8a5b544ae89552e5a143c4489221152e55b4bfe964b13f229f421088088d5f26b41f3866f14b6048c036807114e20d244ee9297007a2c2ccc383f3228d0f9e53889dd14720f9c4d68a2d11521aba1f3ca3913ba4a5c52a89ad146222a41f349ad824601b40388a7106924a5c4d68a7894ab35e4aa24a39824629c452b89dd252e29345248a390f021bdca348a15135a0fb452a4a7394fe19c453e46cb8d96137a536c7813151295e2fc864b805e29c45969297166a048c52889dd2a8a257448b96d30cde01b40388349007a00fc52b864b1625295e017812314a24a5c59a954512ba245cb69832b007a00fcc994a3583a6076c85449dd93ba00bc2fe8a7293bb29c45368123146a0cac03680710692004c06489dd150e295c05b9022950f00bc2fc8a7294f30fb4be24a778a82176a538d2971ced28860919987065628524e2c1b503523e624d9c2632f9924b6150918a911300ec01c905690f3096ccb045f18db224b22c0c4130542160222ac5e3260108d6cc39932805f4a5c01741258da2101c381933b25aa4c0a017c235005e048c036803d00e204941a49148824b22240178b270656049211ac889005e2c9c092832b111200bc5938125024601b401d803d007e01c41a4840720f61154538823506ca28c421c8a2111762c3c48b86d132662bda22ac039024601b4038802f06923f3401d907b024a2224593998f0ff200f43c78427242e0f344e281af21ed08d6444823507cf341c58742fd807a00fcc1e864d0d9e5d6a11dd3bd043500be09283e7080e17c414c8703064a1e8c88f896b11220be417e935712de205c15c8123337a00ec01c802f007a00fc8a4907b22f23f348f2843d04f203540428161036a029c415884110f21d74096845504750f9e2f88125064a101c381888907ce1e7c4d986df19de0ae409199bd007a561c8a48235160926ce38d8b1b1cb218d4ba082551106453443b43e7824a17c415c8123337a0c94203871b1112479488f896b12de221c40b9741087a396467783e71365298636f93488be304943818889252e28c437185f1147f0a8495845f1824a1c0c4448039007a2a1c1558d0b05ce39fc53843e78076083c21a911706ca41ea092c8890246293409285f114c20f9c51f8a1494c31b7ca544a3f9112048c52681250be20ae4cde83e3146e62944448123149a1c04c5c8a389477063451f45f1824a048c4448a4d14921bd42f88a1514c20f8c51d4a618246222452681250be2285452486f50f1e00ec01e92171477629451b45f1824601b403883e706925f12092c12314ee292451a8889149a00ec09285f11476298484345f18dbe) (q (ReplayFast.packedGroup 6 0x2bac3c082c5153600d401b80330bca5174953895b12aa1d5c47493170ad263ec55d93a715a906f60de8a45059e2c0c42c8a6911961dfc9028aba91970b3c58181bd148a216453486650cde092437483f905420b1454d8705006e02f40188035119625744aa8917269e5b4c58f8b170a621f74384873f22a2562c7e048cb859e2c0c124995900762c5a42cc03500661e04b2583512bfd06f60de8ba1058a2a6c57584b3136e00c4019818d0bca070c42b885d262e25842ed87490fcd0b3e36b87fd1e5638a20dec2c5153600c401982cf14d20f84bcd83592f62610c4fe8181163e50344b38859136e08440de42cf806a1e041678715ab6e256a167c7810e2a1f9a149d3df05262cd2162caeb058a2c5c29184b71c5e2aec1678a290db638c42ef93a1160638a4465895b1c5938c67178abb006a00dc738931b16050b3e25b82c5162e1c2c01b80bd006200d495a823d2dbe0b3416882cf1f7938be3bf85e10a7e5fd447498069c5300d401b893f8efa18fa38acaeb0bca26da162c71b058a2e847148aea858b1c544ae9959096e1b4c01b80bd0efa1e045818a690dce1e6452b8a29148a38bc49f82c48e2b12dc01b80bd122e1c543be8b030dce38bc52b8a448e2b221c41884b70da600dc05e80350c7e2c0c3738a57148a0b14514927d0e2a2c7c20c971c858b00c401a82c49c5f1be4369877f0f022aec53493670f3219bcc488a289c532c5c3698e2926ba2584716c7fd0fca2c0c3bf8e2c9c532c5c3698031006a446c5228e2914520a74164888712ba1ff4a7f8b031c5b4c6c55d4e29806e02f446887dd163e4b1c2fd89fc94930bd4524409d82de07bc04e401380264df20d3c013034d375600999808c8f004c323479b80261e6a230c01308c1360600992069af3004c9214ad380262b4a687c0132dc1342e00993769a0f004c9164cef802656222a5c0130a95113e009844e96fb004c7ec4b5580263ed259ac0132775254600989508a6f004c29b4b2d80264da225ec01309792c9e00992ea9643004c9854b1d80264b7a58dc01324e52c4e0099264805b004c016408180260202587c7df03412c2e5ad8b6516c213fc59d4b058ed61f2257ec06704412bc657c8add154613fc58e4aed84b62b5a15ecfd7057a454256dc70930711ece3ee87b295af6584971984a84d309a4a1e82890f992afe9a985d6956b18743c2834f12852abe3b987690ede1d84c514aa7a61e076c0e990ba954305742c284eb1d6d2a763bf9670952f1f4ca434a918efe4cfa519c6f9146519ce023867295171f5ca0349798db625e2410c0dd10412a1e0bb94f09507011c73943c98f420f2253fc0352c4129f63c19936929f1e844a74a798fae6452539c781315529c63bf988490f7011443d4a65b02e5e6252dc77f2fa9288e3be8a2294431c2c5104a1d8da22872454c0471151295e3ef9426919301044644a518dae657211bc403046d293635f995491631c0c45848d98336619227fc6fd11b1005e0ab8016897f03bc27f406d897e01b2524c0d72dc9291e314995294871e3ca194a3b8f1e508a1c3c78f070d1cd60f38734947305d40bb87cc85f7073417d44118822602251bc78f2a2528ce36a95b094631f4cb684a2d8cb6496243dc22310f5289e37098e094471f4cc5346a38efe1a8a510c4b7306d2876379933a94375afc93c4a198f1e3d4250ac6f7317d0e363c7838c93f31b54ada49e1830a3602450c3ff11412776201975093b3004c25782931ef1049e0f2920c802f04040934005adda20ac0538005001a005a4e9c2d723e519ce0728672939b44ac2189186938b204c8fe83512a861a841e048d58f5e23524dfc6e90f2e119c901822f04820db4c7984e38026119c2a4930b25d602b427149b38f4262ba4d6c5410b1e524c46b88f2932b434c0ea9034931f072c7fb49858392434a4bfc54512fd260e2a285bf0c0525fe027804b0b7e1ebc2d64979853a655c3f2434395024ad414985230dc21c2c25b97b909b603cc22980bd25fa618c1a1494587de0fcc1e7838b8f1e0e2a496c599288d240e0b795768e634b9c28596d686031b8444986350c4e08f4871941b00320c042828730919b004cb3c48a9891e01c22b5c1770ad653c2008c04500220972239c0d7130902ee41b88cd0176003423948898202590a22dc4450912116a39bc28d06fe2d54aae44ff89fe032a357c7df06b24f72343c0130ed21f14b67829528251936009922d0e6e4762063c0c70e3210749eb464b969231242f38c648c071e342bd457f892212648de452f8a821794a7043e78f5e1e34cc243278daa0a6419382c285fb004c3b8936926390ace84381b51fad08d60fd9133085e44920fdc4353209051e249845682471bbc15680ad05cd03160b7809d92921e3cabb407383f64f4a038c03529ad01be0ae814680db0acc062809c80c722bc9ae881512c2176c34f87e8807f4c5c9109230807b004c040937705261f1a01dc6dd0d1a54c201cc01300964f0a017c77f0bc24d44bbf40198dc21c1c29786870e71005e01b849127c100562fc847c80270f9c11a878f024600f401f8013146e0054521955b0c9a50b436e86af142a29247808683115a291c48b86f305f900561f38123002628dc1a9801500321b5c3be93f91476260a00ac3e70246004c1fb8a36802700541f380731436018c00940158026) (ReplayFast.packedGroup 6 0x23542ae89748a5717942958abc91ab1e2c323885f10061bc42ae8aad158a1e9499447158f1626f44b8868d0c8e567c40189cb133662c44d141c38da6070c38a89151106255471495450f1226c431e88d491b70904271857691ab25f490289868f1317943f44715837a070c3c6871b006e02f401987150f121f743d5837311964f3c2549091252a596c8ce47898f120b3c588471583864d9c47681c30cde1e2438a88cb0f1a171c2f58467240615dc2bc854906fe4f22465c78d0b8e21663d587c88e2b4e9c98d8adf074e2a920e1c03503861e0438a9544838721643698031006a070c19682c1110e25743f485e51335070e42c8a59143e266c42c86d3006200cc2f282cf0fd22acc4af879910b629d40c681c290b31dfc2f0885911d662a20e2c2c9038a17ac46a8aef2b3e232a46ac78d0b8e06f401b82cf15ca119c9b39203274e4c6c2bb85790d1e2b24547848311aa11c452f8383232d23563c08035006655144ad889706de0eacb6748cb859e2b9244cc3fd259e259c8fe88130fce1d2c90441c5859207144d585e7156107164d582c9038a2ac2442c3f92b4907160188033110a071410898eb12b623a44f8877f006e00cc46d85f71591221642e896131d5159e01b86e70f2e119c465919a8abb1794295c77f10b223a44ad98ea85934a5c164436b8806546a164c1bd12ee0dac2d785c70b822b0456c87a505922c942958a2f0a62157458683110dba191c54f8b3308e24ab447a896d0d1a1ce488f870d149515762e38ac1006a00dc3c186d90c7e4dc44bc452b837a25dc295853916aa0cfcc4d45398a720d043a0452b92ee173c2958a9f0b8e2b042e08ad90a7a16bc33786951baa2a6c29b95eb0e122cca295c6e30a56375447e42c98b8e2b042e08ad90a7a16bc0de8037017a00d401982c9145e15744b58969106223a444c8567161a1e1c537866504921edc8368eeb150d15760de88850aba2a7a442c1bd0b822b643d285c7158217342e785af09ce11c4241888512f2239c47092ac910b2b0401b80bd006a1dec3c18787161a29bc33282490f6e2914771966085932b0456c81bd0f4a0b2454f84710c7a22149b092ac8c7b0cb4018803505810b261968031006a0b242ae436b837a00c401a836b0bf22ccc31e8ac111aa28bc5428b25065a4d0c164c2c912d52a161888b0d0aba25ac58b866f150123561b58a8506d617e459981bd15762c9437d92dd12d620c446a931b1619235636888d4957717e459986fb0f3e1b8c18888fd222a2c3433783391496101c9678b1712d518f631e8a858be62b6231ec5f916661bec01b855d12d6259c418888726b2245c31e8b2511322c34542866f25ca28bc29e8b330f3e1f5430f8037017a00d4201991f121629bc525824911a21e642fd84291dbd2a1629e85f916661e7c3ea861f006200d4c8f8a6f0cca28bc19682c091331e0cac2463d806a00dc188870b161a1e0c31e86018cde217a2aec5f926862cca1b5c1bd153e2aec3008a8515b215745868671164a2bb45608b19113225ac1b5928914de2ccc3c78ad496331e0c3d28035006e20c49ac863f257e1b6412d989b145e0ce45254aed86e62ccc4db8a4b0e1a217a2aec55d26ce2b022aec78b0aba4a245998ad58f561f122aec53d08e21e944b5896912ce4d649b092ed257e163c2c4839d15aa1574c7d8af495ab1e9430f977115e90dae01a8033075a0d3c3c3836a950b2aec0de8a9f0bea1f344018b3307561dec3c7879f14de00d40198403069e0dac44a91e13165180655d8a9f037a00d401b8ad5164a2a1458686d10c0218ea542c1bd153e2aec5428ad592ee2b54586878b0c8e200c5998acf15b12b5656a8601922a478447683a715b22c643008a0495ab1f344bb8035006e18ec31e86d90ef61e143c18a2f0f8a29bc560989b0ed20edc2f583410f352aee0de8a9f0cde2b545868aed140a2aec58ccb1712d650342fa8b32962f00d401b883126b218ec48586d10db2292c5928a2f16071c3419c937495db2b54586866f153e06f4576891523c223b4300c3a715b21e9c300923316652bb63378977006a00dc31d863d0da21e0c5928ac10d2a1a4c29885eb0c362bae10e821f01012b56337868d150b2a145924acf874e4b8c9444a85953e06f45428a05159e17f45994acf837a2a7c5428a05080653f423885f715b12a163d386fd0c3e10045678b330faa5da4a7e896b12ce11c448b8ad925ca28bc57a8a85274e2b02542d2ed0a7e5ebcbf7991f03022a14bd88a6e959f17d455dcad909fe2bd254dc6fb08e24842534c145260e48ba52dc7a714b5291601a8037006641ac322908c93ef2a544fb85f5159e13fc57243118d1a0c424fed3610a7a27f4c184a2987561f324fec39d0b1d26de20c8aec92f300dc01985af0b82159c29e8ad891ab00d401b86710c7506f60de92971631232e01880370066119c9018fdd211e0b7c1c191df0046009cc7e925c90b314fcbfa42c9910e0b02162c7a12a3506f60188033058a2a6c0de8a290db626dc16487e512be216c57585e50a5e4bc40e18ad5163e061430089fc859306f451489b70db600c401a885917420a741648883110e48844ae8979031a2baa42cc78114d21dfc55d81bd145226dc36d82c5153600dc05e87df06b2235456a8aeb0ad317943f492a531f506f60de8ba1059e2c0c3cc8a69136e))) (q (ReplayFast.packedGroup 6 0x54e2723c03727c138c6248844511e915ae1bc856a83df07bc930809c9c5b4584138917288b7553c22d4aaf8b422aba142c309050a098a534c7a114d1389e3da85ac935b3ec471348f7a13e43840e78ffe914b22940ec81cd03ae3fb2452c99d039607247f848a3835606a47c8400b8cb21584005800f11e91a8e81184eb22f5180613c827d229115ee2488004857b0af48ba437586b20dd45d2876324fd0dd61ac8601174e1e8c65e834d06ea2e643518b9c86eb17ac3bb876b0ec6171c2bd83751ae1117e22f802c8c030d6430085f9172d18067168359197a0d743b5834d135a2dbc21187170bea2d040a98b9b173a1ea40a28541114a163c235860108e22e8c5d086d30dee19b49ff8255062a19bc9a08ff9114613acaea46018f5215040a288a50ec618042ae8ba0914b1dac1a688ef11ee4bb4452888b074a2e64717c3ab1ae1180630084fe935b0d6c1ac89ac85ff096c23882fe935b0bbc2fe85f5173a2d045cd80b70f5205144d6846b08e25c845d04e2d86b232f41ad835d1c522dbc9b185f50bfa2e84135815317362d0412d8145217938a638b8808997b0fdcc13835907ee32f43b584032db62e9a65ec3f706b210045a04cbb86ea49b265cd13d0362419265bc541279663ea656c29d0db6658c1e04ca583224c5c910943923cd327e55a8966992b1e1ca614c8d964e4b4a045c1910115321e0bc80f9119931fe2a085d685fb1dd417e4bfb8bc2608c95294d096c70a7447843778f1e0dda592c10d29a90bfe05b870526820bfc45186ad321d004e0248012963f1244070851711be2374462939b24ea029a58cc49710a52c5e3b187770aed2c46140803302c2552a04cc09301320c72322c0eb03ea58ec28497788947013c25185b68617059c76d42278c8a089c3bc854508910b36112830b009a19149388b2705992c36089975e9617161408090b096131f4cc4149b386a21e044d94aefaa0e5f7a576d5ab0e422b3a56fc7132f3d162e9b7843b02b2059c2c54ad996162d7a56acffd21b6073c84d43c9831a0f22564c53d0f5251ca562d04921c206d47cf4ac1827a27fc0e481cf20092afe41c8c36957b01f40998478957706bc0d5905c9567125c2dd4ab181da0202556c6f531692a7e25b87110a192a561a787a330e50a2602682890101188e1a78622951f1eb43e44a858cd6318a292c5290a4a020253ac7830c7129be3d6869694bf16144294a59a1ee4424390911086671ae43588332948b1e8c1d14a2f831a651a50fc66f14512866384873e92830c4c8a186cc829714c49d840c5818a4a5c65d40c5995a031465e814b07ea250440c8b6293ef259c4f9c81331d527963c0970a841b584410649bd86b609320a5c0c5197a100c3d18b63018a32f494b8cbb0296327c4be877f0bce1a64a46414ba52e32ec0a5899b8bd646da0a5c5e5195903162fa8ca5195a031463f85fd0bf22fec4de8c94818b17f45fd85f9192a031465b825b195a1e9c97f89e4818b17e4177936313361094062814a93e3539c867499ba6c60bbc8ad85f926c610845fd92710f62189c17787dd192a031405b88a7204a0eb4643878f06b20e2c2b587c8914f0344067802300ee098a0a5cbfb192a02dc1778635114e32e41a2832b22e6408c1cc80d1019e430c01095d2818b0ffc3d5899b08422fec64a80b705de1f740a58cb70c4e27c431a97cd19720d14345832b018a430c81193bf019e43dc07581c9224527c65fd87dd050e098c062802301a23fe40a289e58bea3292453c2ef0c6a32e41a288a682970bbc328825b287a407c9df80d1019e43cc010807501d6052c88e81c9217d26f638b854109661eac40492fb07ea32340c88353028a1ea42ee8e212f950f163bf9386878706342f2840f24760f0ca2483c5102a1d5caf949b9b0ea5da24d5c3510781266e1778cc119720d14c1a498d8ef215dc22980bc930f5b0ccad497db0d663aa4bcc5e3081265d40c2994d10ad0eee03a83ba92ef100c3d1835313ba54644bac9550fd10b6614e95168183030419b82d892e319bc50c493f8df62262254c681311111e6c61857a889312a4224846880730a1401c924508f25bfa2dcc15d091a16142dc491b82ce299a48ac0e12d0923f620191af324923d6aac967c832f04140ea819691db18943c5877891d71d143a785e5157d2386374953091ab07c4baa4751873e163a38ac4132781197e3d686830f161f1a295c7ad0d1226e21e1c96d115e0f0c3ab852a8c7f1d5c1e145678f5a4a8a2aec7ad11261a1423587c50b5e1622295c9f3078a1d44cb54411853a1bd4196987b2ee50d0e9b297c885f31d2ccac42cf8cbe492a164c75505421f4c36986f906561fa44ae895512c2224448b892b2442205cb6382f9307e5e844a38411087a10e406d84e904ea5fca0e2d2a10a1906f616481bd0389070e3d785c120dd06f60de81c30a560b3c58489bd0aba1794c7a42cf8a560d0c37e82cf0cde217c38485670f3e48cc4b588310aba4ca44d8455d806a00dc36b893e868700d401b855d0ace1e7c37d93291362264c36b877d1ce264c42ef83431319159e01a803713962c442f28e708abb00d401b80330bf217f44c98a9513ca179436b877d0c7e5fec42d891a859f139c2ae82cf162217f44fb455d806a1e7c919896b10625d3c40c89b08a571c542f2852b0bd6159a295c52b0d1a) (q (ReplayFast.packedGroup 6 0x91c4704f23ab021ca21c2cf230189094e1c282529eaf06c47b741c5896e55440e284e49e973eec89e8fe10356443a795cf2b2245192e32585e30bca3142790c3ef07da0b7c1c54f1fa34e421c0db912a8c9f09043274f1d9de236542f18da89de32ea45da85e117593b6e06d80e7204529667a08f0d03622962765d99130ad25064a091b89d4f0fcc8a74e9587de453a573c0df01c245f2159c2b32255228e57388a31ece4142743d29707dd39fe94b83ec9cc7398c0d581a91f0932e68879095035e3f8222fccb92096117c8734cb99972117c0d58f8a99733bc483041199476068201ec119007a05dc2e3952c97e36544895456b82ee15aa47bc5fd03411f0686181d122ed081640288f6823300f42fe81a1007a081404685c70c0e18342fe87ab0fba04643e08f212f01046601e85fd0c1a181c102808d0f56171c79087dd02321ef4bc04119807a17f43068607040a04647e385f90bfa0814a8f803d0c0e1834307964f0e364ba4b379841037a453c95d826d234e44acca88bf1036e421a08cc08d0b8e1eac3ee83cd02324ba40cf880902365e9447697a2840b08143e085cd0b8e181c30685fd0f5600f43ee973125d227b42728f211e3e3c74bd142058c1a08143039550840b00f42e386070c1a17f4102878b25d25e8c27242059012171c30785fd0f5600f43ee871b0f8e068465c8205206532e6a9d8cb8886310c48bb4cb987a652cca97457f836a3f3220bc19b06be00b217fc41705fd00f63068607007a32e440287dd0b8e3c84543448f8afe5a3c2478e8697e32fc47658f651d4e5a3a65cc03d0fba1eac2e388090d762a1a4c7cf250362437a01ec5fd288e183c303803d15824a5c2e385fd0bf2547c4c74ac19eee32e484a81ad20a1263e7628f7c807b17f4a23860d0c0e554440485cf252e17e42fe860f0b8e3c2c7be803d131e3d2c74a87c3229d263e2fc85fd0c1e183430385c7252e173caa88809007a3c2c7ab8f7c807b13942538f1f1e163df49fd95510fba1c6c01e8f4b01a2032c74a8fc7062a01dc1f783ed2e32520a01ec4e5094e3c2c7be87ab0e362b044c78e7f1db60b5477784b908d21e2ccc488e11d5a19bc7c7803d066e3e0a7c7c999135e13fc4d44f838e361eac76d82d533123df421281e12492096c8d54f7d96a22d245a289a516850476056811d1ef13dee0d490fe9ef31bbc16986cc9ee312dcb7b4a978efe2a5a721d123086245ca0ffc1ff1c853ace7b88ecf035a3aca7bbccb9035206dc8874cb9997243b27b7c1bb1f393db60d78fd69ed31bbc1744f67836a3e9a7b2c15902ca43127b0d1d1212606c48844f59a03213ac8aa4e8d873e0e648c44395a19e42fc1ca90c495832b047ac81cb1d193d6680181c91fe93d5e81490cb1ea3075487f4f4fa06244240ea90d0932b26548874f4b861a4b9a793c0f300793a567938a5903923a544ff872121a93d26099810f1df93d1e7e68fe30e423f7a7a1cf43220207448534f43839a4fba7a0d07b212e1c848494f3b839640aa79bc78f06fa1f1a786d1d123021c848eb4563a30241ec2b191789d8b3b147869007039e429a73fcad50e423b1473f8f0d0f8610d487c4f0d839607247fc4ad595aa3c340e581c91fdd3c3680481d5215126164c2913c9e1766447854edb868a4bec1f74ac1a16a40440ea90e693ff3b6c87b4985930a443a4c7cf0d1582263c4ff4f0b9e1644f279ac68b01013cb6c1483ee9e5741ec0d490f69e4f44fc8914f25836e06b48234f238ce22d92365c6b90d953c86cd285529e3f139401284bb285126f6144831501f9117e0d481b51f410e161c2928488a32c9c22f8450870b26f41c24f1daa76118208ec7750ee60472788cd0f25093c3e0bb952c97e3010c5f8448f8afe123cb474f0d95824292785cf6d209e06ac7c74f038da615a2731cf9b036a411270fcfa91c4a398c70f81a91c453bf692383d907d90bae35986c505d515ae2b5965e85bb0b4416e86cc9def023408681a49de71adca2846b18d62622a778c1af1f6d3bbe37784e09ddb1bd4cd94eeb8e2e0c6a24ac6b7301511460168b2108a1123e24a848f23753b8e36995d72a893b86023804500824072743d1c7091247025f8c0471d0d23de1e98778914b23dc4524b1d8d7264d208ec11d163916ae0eb90de871f039402181592d4e5a32141c2830b560e3a4cec32b17e115fe072821b10de21c43ae86730afd22964ce88a51ff6076c84c48b3806e1d7441580a7001a4f8201ac0350c6212544594edfa04643dc0ea90c29dbb591487b4edba24607248614aa7954e40ac89981cf219d0016b3e8005105619ec462845c9daf00ccb0d4ea781ca3a9a47ac49111e93b56421882d2d092ac60248ab091ef229447b81d303a23faa765cecb23a6123c8e44ecb8932122c8e740d59d96035407080db1ef503567db80d520213b2e06e80e501ae3df2762d0ed202a075485d4ea781ae40c2752c4e727f52bc6145829107151cb65788a0a8e571cb434c872a9d3f0cb41958c7c9d2f1ff43be95089d2b442489c81c921a139de0af8e769d1f013c24e80809d1b073c85147b58f6a492a743c0411fe53a0e02190129cff43540e790369cef058c0ab90b69ce705640b3903a942f0cb41958a168aeb011c2ba4e71862a54da72dc2f105ea3f92677cb2719dd39663748e558f164852729c95929c6) (ReplayFast.packedGroup 6 0x2bd41fe91fd12d24ea43ea8651082634ec1778351299a26ac0c481870546591c912940f065e00446fe87850a8511be2378ae513ee1bd496e8d4d12ce4bb4409992131d6356a4fbcd551abe27dc9444ae596c61bd496e896710262b925b1cd55213e35ca572c7fd2b1e1794a078d6e90231b4c37a92d12802259c3a5957a88df345c23787a107fa42cc4088dcb1b4e1c044be48118da61bd4a008b630efe1df464e90b71b8d11be68b83fd0f5a171c2a8878f0f4242cc85a8701251247ec4b5896912ce25bc0c48187122e4ea49b091fd1026205c65687fd217a1b4cb8e958f11e21d243a581ad054656842c588fd087a0ec41d583311f5e1f2c572866f319614449c2881108de162285ed8b71bf642de1249988a16b369c36986f532621df4a078da2a1671e842f2818d28bd345e8598aad87fa345c3d08aad2512259c40989c531d63492556d0b530de0d44556897d1a3542d63bf87811a3542ce1a9840f291642a6b8587810efa503c69a50a39366332a209cd3b08263402271c6ef09c535366a698b11aa1083602b820c9a2f1e842f2818d208a47d455643c9aa1e1ea41a9840f07924b3c6e68d171bf9102e6e7840b1a05345e3c193d8993f362c3ea87a91b1635f468b8c9f251142864aa958ea13f1e843809328a13718fcbf050998bca42262a0908925f141b6373906ca12f05049c250958f52096c1ff935b32c1424e2298671034918861d693b68a8718842a193a28817102cc4f50918a82188a164c3f9059122f61fb88bca11f1c44bce508d8f5228c2844c815310d420e3c087eb1462255435497d6a10312cc95b98faa0f3151ca1a5073834e2c1c20e95d127fa2de4593506d88ce1e5c8ef400381b6000c28d506b92d2259cc388a8aa0d34d9c3378f24943f287c79248e38a7a238a833c66f159d418e2ea81ad0bb941861179202a0bf0634bd6505ba3fe5fc282cca1f2f55415e2f398bca03f1d9c80f505584aa65823acc3530eb2291245ec3530da61e041d69547117a4fe2827c50f0e55412e91d97f0904b14f44124b098f022c22824c7d30efe14f4a2b98eaa08b06348224fff88a6069272cd3fb1cb13ebe3d6878b2b59398e7318fae91c71e1c7ff467f893219fc471851e9f53587c75f4f7b8e1a0ce4bb14965a10e3dec895441388263ea44b2480187fa577c40050139f7a0fca562c81512be563a218cfd72026469a04dd35d12c2563a02dc4df00b610c47a0953b01352aee5628abb1f6606a47c449cd939a46527d7d0591f5e06bc86e46bf81e60b5cce5456fa1fe44ac7bd81ad210e15bc8d346b78d6e1afc39c50458bca625a821c76b0f8d40fe3b087690f8d08ae1159326a0771794a4050378da653b2819ce731cee418a818c27304fa4562810c78f3145407e3af87750ee6263225fc4bf004a5a6a3dfc7bf2d154056876901503b244ca80ed97b22e940663418d80a02f040447c5011a022468a327c6e90c9d404e0dc912a838b13740e2489b86da226c3f25011a106156c2af908084a70b5c129500fa3aa434c2c291cca01b12cc9b54f9b8b0a3e6a805c7690aed4016802900a949b1eb4526500ba8ca31e2802c40f200940263bf8d2aa00b106c6194d278efe1df43c08d26a00736548018cec9f3f1b6c7cf50039b8626dc6e950018dea48742ee4fff86a2614a7fec6f5312d3fee36986f505b13fde36d82d89f7b0ee47de4ff58ec21da43e24ff39baa1f12154c2a90059148e29196df2f721b0416897629fe31e34a1a4fefa9922492482c90531653fb6bd8820328393f9e40a85dc9f3b1a4c7ce4fc38d6e1afc39f412382461142286c70b0a46143495a4559815a114229ac0af0a6a156272dc407235e447a179ce5b20e60bcc7f345598dc23f0a20cc4190f3e1562286d6d90a193fae2048fe5b24647dc3528967100124fe3cf893e867b0cec19e80809fc70cfc1a080809fc3204c4a5436b8f460daa7eed3431b493f662f08fb89f9f063403197e69f930fe4c684fc3aada1cfa7e0d41f0dae29e44ae4fbd876e02027dcd2ef24261f9a7dbc3ad11f93ed640c99249f63179cb92941f01893eae258992c9f5347fc38a4fa18dae65227cfc6d701893e7634696e71ba924a62078d728d6b138425c97dc86071b4c99542f586060c3c36642f1a0160bc417a901e83af1ad449481d703b23fe2494d00703b6429a35ad02b219e075488044318d6a24a20fdc1fb086115fe2bf907a886310c48b941cf839e403c85981d521c9073e7ce9001039e42827cec1cb03923fca7cdc9590176213a7c7c67b08b13e2e9068eca9f0b044ca6a4b73a36e434c0ed90348af703842bd4b7189162dc220bc17516e506660cc84168117103c0454e978fae60ea0d2c6d71d2d026e04d81a4904306d44104f8382ae55ba739c15f1ce51a463d79474848f1a441234f7d838e5d5a45ec78111793dde20a98d296e303845b84f6f974219c46be4a35a18228d47f781d1201138e60d681ab1c713d9e7a081a09e3b023c78e4f4787f66432721d17721860e5c8b94235846a390c8bb4f418fbe51620cbc089032d3b560708ed49e3b3de49274f0d9e823c32778cef11e3a179c2f28d8e9e833d040dd8f469ecb0b7c92e807704993c9696892d515ed263e0af8128866b0cdc19a808091c3238482d8f25210923864c79129035243f20e2ca9f0389094e1458252848f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16066b589b706022e82091c22b024634446fb8dbb1c16417c0c6890d26ba251a091c5c9031a048c6cf8cf7096622c42c041238f42048c90d8ce48b93378c38a8d00881717240a543438cde0e9c701422b80221c6c115834319ba35dc6b68d590e0a179425999211212205446b935912be507c6bf887327f6224c5d08471074e6584a4984ed04ea02d433f434384560d0c6b2876f1a9d0d0e115880b068620443d08cd7080e25f46ad878d0b8e393c4db8ba086873544668840710324aca115c22b081633e46d08de5054217940c683f90eaa0d0c7e08dc52b3e37aa205c8e30972340c205911b0f1a171c4568e4f26b2244e43c8e0491c736ac673818d128e06342f288af26ba20544b0941f078a14de6d7959f1b2d08ae11585370e020f0c51f8cf08a6f0f0c6cc422b884e08ac3809045081e612c4b391fd11c6446c29b48e38e02171c38a87a1081e428c44c8a51232a177cacb8cfa8e2b1e8438a98e312cd08ae115878d0b8e0ff47278269216645b4671825b1b4914de207989f19d508ae3d08ef111c61c0c44c40bf8c6a097c9f98e4f0b9e2d5429b833d017e08aa471cce720ae337a45ec91f1026507a38fc5e531f6096ccbc46c78f161f12008c5fd0021176e94084828827018cbf842d98312364a008c01108260b646fa8df71ada36846f886d31bca17940c684b3005e37143c685c70da612cc0178dc52b1e25744aa8831262e176c29d87490bd615dc22984672b0a37aa16cc41300220b646cf8df31bde35ac9a18de3096606344b5896710624bb4517974d0bba177c6e1853b0e921e342e3857708a6119cac28de885b3104c00882d91ad2353c6b286d325e50b6616c8de11b3a37b42f28a2f102a25b4207930285b33bb438f879f05b21636363876f0b1a36f216cc6d30f3e187c45e876f32860ff416c89231612328c6ee92051a5922f64948d988e3f377c3b78d9a8d8f36342c6c3fd12f9104e00881c70d8e104c70c8dbb1666362c70d8e0b054b11c437e87a50c3e1504259905f1212241c46b935926c213d42768a15074e16242c7871f0a2219dcb7e8a791d2e20d415280b888271b1c00884131b72385c23886fd0f4a2cac5978e090a8217942599921264a32dc4848907102a235c9ac936112be13b41d399610b1e507c24c80db04ea0574a814413882635645d08d770da66484484935929f20e9c538852f1afe19bc6b1877b26a90e7629e84710f4a25744ad935926c260c41d39961073a19bc9b9858c8ea353e41d3959d1bfd104e36988e30ad2381420986d30ad222f43a88d3d1bfe4d9c33783a7123e47f478092051969238e6d585410bca0634ac7806312aa4c5c2ed86ad12251d463be94f931da247a363c6c70ea236dc3808d871c0e487482f475180221b1c77687511aae35d42598ba1159e4f8c3378f6f0bc64d9c6b047519dda1e843fd896b12ce25bc4439359102e47f497687a107fa5f7c4a68e031b5232cc56794f90cde37f49b386651b9a238c69d46c78f4200443638ba1131a35cc6aa85410bca11c4c90951b1212241c9ac93610ea265824c6c6fb0f424b744b5896912ce4d64976898d08e2648456794f932c219bc6b789fd26ce356a4c6d2dd10323542408c5e532f91b1e00881bd0f421b1c4c68701102224a62f2889890231c04700892908e229444d9987d314a53f46fd8d392f9e62da363c7a11dda1b4c82286c72b961d243a5877f0f021df44088aad1b92371c56798a50cde199464e4811a51225a49b093a912d6235c3d0840f2b42629495886ad102211c456785890b1e285433b8675212d20466578d37240a37e2363c7a10d8e20424c6d03b1b4d204677888988d8f41146d283fd13660b644918d1d192648146d1401180221b1c6b68de51bee37d42f290a124425fc2363c6c71bc6367c3808d6b081e1e8c82d92ce8d8f1b1c6f0876f1b391e6e3418e5928211b1e36986c71aca4bcc6a746c78f361b1c3b78dbd081e28aa3cdc6f50d8e1dbcb8598a521521df465190b71bb91dbe2f28fb88d8f366420787a3031a20420d1c3232e31004600881a30c7736ec6c58e0b0977417c1e4c90d26ba5fc20d1c1a31ab2362436985691aed068e0d183c91c1212e62f2846f831a412a1e4c6d30ad20f24209c1891b9d0f2636985690b8e1e3457f8afb0f5a071c2f5940f1bfe1df49608d030d3a14ec2bb845327f6069433793fe834736ac2a085e51f9d06261fb989e802311bc3d080110312355c6b087010ff6259c97684551ae9062600887a10faa0ff40c48701309625ac4b3896f110e4bb48fe881720be373470388e31a76253465990b7079106266ca81a31b51061e10b927680231eb43c685c700222a246ab8d871aea1c042a084b325ba4f8c4b5896712de177c48b92ed102e418ca078d7d2e5e1b4466d8403087610f464f83ab065a1f2c648866f0d16104cc6586c70ede143c3cd80af1ddd00460088db71c0e048ea83905e8023171c3c687ad0f421bd43fd896b12ce25bc418888725da47f440b97df07fa25346d48af9305e32cc0088189030e34042f5940f0e2637f4209876f0c0615dc097813108a64fec23183352d2a19b433782610c7608bc09144138e261e343d68627294212ec25c8a4d1a1e0984590898c83131b44a078dfc830f0ff448b889105420cacc1f98c509d25b1a008c7a10dea1fec4b392ed2fbe) (ReplayFast.packedGroup 6 0x4b943378d811bfe571470287130f5a5a547a087c5089a59ba084c41d283a32d436d88a1083a507465a83592ece36ac4ae89170db617ac58085c70676281c704850f0dee4b32050cde51b56340c7f68cb50f2e373c5328cb51a060c9414c86db1b9e5c944ae8887058e0284a3b8961102e256c448877f2a021c141b187d3115a0fd4989843910ee06d40d5839b07320e440848543144621ea456d3591a0622b429886e12836244a456cd03196a0c941a283ff22ed1e5e36d879712ba22862e389fc8f2f0a64192888728ee08bc90187971bfd226629886e109c11e5e3be8dab142a2284704475188e2235c9ac84f5311e6582327c01104820d643a887971fda193cc758dbd193a1e844a59335115a33aa3cbcd8f31d625548f097691b4e0c047ee47518f2e1c047f6881112d6259c48b88130ffa1d446518ddd26ce19bc34692e51bc11d462f587971fda20444b38813113225ac48b83590ea222b620e979b2ece066c11ac40304691d463d087fd136617ac18087511bf226dc67d48998ffa469c4a585c713ed204638095ce8f2f0d645498d990f421e5c649933519c62c1cbb3819b13560cec6d34797a83a1e641fa841d13191d462e3906f2b52554a327c7010b1b25548f095ce855f0ffc12d916a848309040088d3d1b5637941a783ad0b1a340c20e8b07056234f4a6d8dcf0bd61e0458080c30676171c70486f70da655144ae895b26b2245c44b875106d2381408f82af26320fcc1eb458d9a7a0d3c1d68de507fe4254b8f8e0506023822271c8791a890906120801086df2c0c1f9907284830dbc27183f5083a4b144b3881304820fcc2c681f7040644ac0d690fe84834b144b388130ffa25a444b82411a5a2b346ee878128ba62341a785df137e36f2120d2c512ce204c3fe87010f42090469a8ccb12fa26dc692940f1a6d0906380878111321a849628967102651742ef9545311a1ff4456830104822ab4675424195120902271c36f0e02138c69687810f46100cb8e897d280237846de86d72b3e3772271c36f09c60fcc40844e3a512259c40987fd15ca298c69a98eb080634948ca85eb0f2e119c901864f05be138c99e84e495cb4a244b3881312d2225c3c0945d069e0eb4ca78fb684830904581959f19f52ab64db8dc895131bbc944896b11221c0412091452b3e26dc6fc423583d644cc0dc81b71fb6422c058809104690dbe1b783f31b32324c3d0933519c61074408c40323290dbe68e8d9906de338c58188111b4d22c6386937490231e843c088b086df0eb41b7458da8ba252c64243278fae1bf42c642c19b7612cc3eb82c11212221c9ac992d1c26480c9b3822f0cde0c9c1d38e1b31ce3862160c5411b760c9425987d731f6177483181b307fe10f445d8887325a20441604a7b9b3e15042eb8a79902a25b4c924a3f8a8262b467292dd080e0a64192896b12ce25bc44392ed102e10f4831869f058e06e40d59896945f1e8c99a4a15910e1b6c3e9832505325f64161809f045e1b8429885eb240613847d58dfe93fb2c043fe87e91bfe177c9018467048615e4a86813119dd228614c832d1b561bdc36d8887122e646419387290e4a027c117850f0cde17ac272955124064fec6ff9695114238124fbd597018926ce4d99335148233fa4d9cc7d19620314ace96d293572a4c2018e512e3a19bc3be8d811b4526366cc8ce31b461c0c36b877d1131253625983ad069e64947db896912ce225c97690630e920da40db81a9328d236e3c685c70bd6480c23388da928f0eb41a7951106d208bc08f85eb055e480c2bc8df11bd6114cac249298da637142e3878d28ba257448b97a10cde4d9c6f586711be21eb43e583ab276d13ce9448969275225ac46b87a10e02591c912832304aa55cc18b8e0301662b3c238872109e5238e3899694855f1eb438982af191922b645687fd11c6177c2f382410da65514cac8a411a6a34943a28407065641a2120caf31bf6372c3c5920308ce171c12084e30aed238ea2e958f1a710dbe3d087810e06101ca75911f1cb622647788969036e1b5c44b836f20c2368a458c40330d922b64aa91e125125da46f048998f425002408c22f2406384a405cd0520da33b2400c5e50a821b4c511852f1b5d1c5676590711e950f0e38083c280234a5c00843c3831a0f0a345d51d0e52027c25898de8cff44ac7eb81ab21fd16063c785808c773f6c8db81bb2115097e12f868b2f3917261d897968b033ef43e4434382de55e2008c5fb002108ae5aa87c4824727744aa40118bfa0044091822b068618ec6fb4343868616046b58a891aae15041b585e3067635822c6c4710c3e150497c932521022424059829726b241541904581868606345778d9f0e020f0e2599507327a20021a1cde31b5235d41fe984b12ce47f44b5935926f232cc3718339205e438c1a1422b8e1a08ac1e18d771ada35642f29921102a257ca0f8d7f09731a3442f43c39f6a29ec6b28d510f421c04201897d0676356a115c4b90456379458081891b9e0cee2e3870d0dc214c49ba814b27be0cec575422b878608ac38085810f4629446ee959f0b1916061fe984b12de205c3d087010e1a47ec44c81ad325210f2115cd99031229446c7959f1b45048e008822b0246362c6ab858119b5083625985410f42612ca8d896725da17748318181036206cc82e820d1f65)) (q (ReplayFast.packedGroup 6 0x32dca49858f0936095c05a815d270905866dd8d110e0a37dc25985410fae386c195820d19920fcc1a286d505323c144958161210108366888e1b0656352c6fb84b3041a29946ed86ef0a822ce43eb88db1c261ea41ff83ad069e2ad471d88b7120e418c21b420d9a9637dcc7d8909120e4d6448b8897041a085ea6e8dda841b1bbc6888e1b06561c1459c85eb11b61e342e38e130da253e470c852b0f5a35c43e282950cde2bacc958726813f00bc050809f037f367c4a68d30817f0a6425987d7017e1d3c3a991ef316502fe25987d725f2546c484874d255d027e01780a1002215043d0809f037e178c05f8ce519da12cc10683f3042e259c9444217999a1f5c97685dd030255ac55a880a841b292c5278ce50e3662b400c8d0931ca100c3d0984b15ae25ac4b488d726b24d8427684f5074e163c2c480db093609d4b7e93c4817f085c20387d70a821e8405f84b30bc6612c4b392ed0bba06cc12085410966612c4b392ed0bba06041f99829041a3f4c15b967e842f101c15587d70a821e8405f85310dc212cc2f1984b12ce4bb42ee81b30362085c120c9b704810066383801926ea0cfc7f18aeb0815090629886e12836374c115c5c703ee052a10bc5410966612c4b392ed0bba06041ed82b5041a08747a48f8909565844947874120ee0bcc3838264817f02fc69041bf813e028401798ad32fa1e842a087d71a42339405fd11f12d2259c9d495b904b62ad42988db32b6636b204fc0a1005e027c05f8cc5068a0fcc8ba4161921228cc0d985dc818728fc64c40bf817e178c3d085410fae030c6a38d0d1652375c88f86ef12ce236c55a8e0e818712cc2a0928912ce4bb4831972f1f6e333205fcef10dde36dc6728aa3315a236c6d68407065604942aa8db307561eb46b8409f814200bcc56997d315a3484672971b1b6d00be0508011013e030c7da80bf0bca0d64bb38da1083a507465581611bea060425986db005e3714571833a82c30604084c4b32b1e255498b85d8817f0d64bb38181083a50743c781a70bca0424c90881512be507c0b0870d083a06fc0628b150db602fc1938e0c837f1c3425c41618bca1074a0e958f1296331a084c5e5154a2aa464d81091b72058440a895f283e5c9429b416194ee12c4ae841098db61794196894b12ba25544af8961110e245c98b885b102e29dc35686a513f20b1c972872904f6028c24c9797042e06fc0b084408187004404f841d056202842f28391021260a41f98181278e4ff41a680c31a66368465584b30db60eb40178a731b8a41b46f540c3a78e0d342f287d70a8208acc90881512be030c3d48240845715042f28d2319361b6c3d4908282130044050809f072204246d08d3304562c0c6fa422b8f022b8c20e8b07034e1bdc369954512ba256c4188917112e53746e285c7128d042620e8109324220544af890911ae12cc2f2822b09e240bc34c86fd0d0a51fc6a2422bb24220544af8907112e17941ce947f0d9e1b4c5298b3111b653746ec41099a461e0455584f31b7255144ad88970dde1ea41a794dd1002236c6cb40c39296322a04fc0a1002208ac7da809f09c6030c65585e532221b6c67c8299064a12cc3eb8887325a3a5ca3b8deb2f2a37c2061c09f324220544af85e50186252c64140c3813e648440a895f12124d64061878f0bca0424a0f80c510f2330c9f987ad2822613451d44e39fda004204fc5e51fda326c4a58fed0bca25746738c9b05320c944439477045e1b6c163809f122e22441ff839b1b6a1eb418083451b725b4c15e93130cde3cdc2bf439b87fe1bfca364109896617943eb86db275e04243a4890925f108ae05085e50fae0e441cd84e31a66368467c84b30e0a08ac65586db290a0c9414c895d1d2e17c46f898c71bd508ae3c08ae30bca1f5c2a1947f283e1a6c6f5803b0f161a34123959f045e14e41158dc50f3a635ca1f45438fae256c44b93a929ba37142e3878d1c9e37c430f854307fe0d3c1d697a88a871d3c1ff90f089c717942a18ccf1a466484484881526b2257ca0f8d3f1a4621cc9fd889309c5150e84c85e519ce13cc64d86db290a0c9414c895d110e0b0cba0822f007636ba279c5410bca150ca3f941f09e636bc48388732b3e23a42298c951b2d150e37185410bca255498b84f30a62506c6da861f0f4a28c2279c69f0ba90e6e0508391073634cc67c8df52a8a256c44b85e529ba24a21cdc39b1a460e767818d48873717948448ce70c4236e21c8cfb5014109064af878128fe1a6c41e4109a75e1d1c95740a1802202847058da91bc62be438081090f1e0d6412081a705622c1c20e9767283a066c65983910e1a5744258928912d61d4405f8e0287231e3c70587a115f2381c944896b12d24d6448b9361158619bc6c08dfd29f2380c38987ad0ace14ec51d42418212382c6f187a11b52340488f896b136e380c1808e0b1a02101c38090531fda3404703832b122e2244659834505324d5c36a8f15125613a4c1f41099bc636a469d8109056210741b78e0b080613cc70341099a76382c6f187a11b521c046808407223e25a49d489b7244a380c12a86351c165c6c70340a18022090432780a1083a507465a81091b9e5c944ae891706b25d9c0cd979b160e37946d580c30fbe0e44704870d148e0c0442f854f1c0a1efc1ce4391960236ac061878f0dee) (q (ReplayFast.packedGroup 6 0x181c3e286bb0c121acc39f95331cbe1b7412b86d90d0a1b0c3b683ef023a05442fa8429046e3b0475481a91cdd1c8636e86851d651c1e3b386bb0c4a189c3af87c50c361f2425688c11d11095e34286dd0b56181c12b8e1f0ece1acc3af87c90e0e4aac55c47079c3e1d7c3b387c91cfa095a2d5c5ab1c4a3b240d98e9c8dbb068436cc5f700211ae63b6852b0d62171c80f46b18ece1d7c78797b30f911a1605e84530c1618442a9464f8e7e66aa31ac23504410b5e16b95c28be3007403381348bbb0684a9392868b5738e475781b91c4516860fe81a08abb55c4aa7887c8a3b13ac28e45598b52168451d4441840650c21cac395072e1102067c0cf1149150e75a8ed1035a3dca29cd0311c590b8e80a81d3039a401a127c6b105c63bcc965824e8a6f585c75f452b9cf23c4a279c72f0e6628b2278c4f109e616ac8564511a2da3a3486744f5884a4d8a279c1d1039a4272278d127218e072487d44ed8046092a271cf571f0e06cc82344d9aac612dc950850c897339a475d81a91d4511ee23d8e268957125c9c5446584ea15d2113c2f30a6a089c173445187da2592220c39f22c1102e3b18b0487b7674c1eb43bba31a41f40dd8fd087230e448d3439d855650621c8cfd70376421a1b7d0ff210e06c48d3436b899e228a19dc4cf056506ae0d58e2a836f41ec89181b723010c9e178917722b20bdc81142fd8f5e5b3c2d642f38d72463a163c48d092646fa132c66104c900d613d8034858315142d642bb9ce60aea15bc2b7215506be7ea81af21f90aee73b903302ba40e20dac7210a3d06ae0da8f8d035641320dac1b503523e8a15bc2b71f0206ac82042b7836a06a47cb42b5892e4e12157c4970a2e4e2473542418482461214fc6831ca90a6e89390fb035241fa14cc4030f464eacae742698d123cd212bd62d1d7d0906863839922c508d62fb80c2845b45948c982f7204d08ae24b947c842f03cc43f84d8835f06bc842420d80ee0eea0dfc1732cbd069e3d28e1c83331b74b8641878f161a3c23241618a824002061d297003102fe05f80c3037206b47cc40c3a1ea06ac7e540bfa1b644840d98fac816b4784b9340a18b9a342a00cc5fb0031027e10c9796805f1ea43f740198bfa0044050802f0032069c583841d013e37dc6dd8541096602d41ac97670302066c2ee890926b202fc386885f0cde0e9c1808e18817f37dc2a08dbb09661774486885d120e24243eb93591c36030c389941d06b22ce415890190f5a02fcbc88a3b14ca08b45908dda81872ce470c83a70cde3604bc740bf8f5250746648e1b065a1b5437b9361122e20c41ac878f16722cdc59982b10e26159c80c87ad0cde384cbc88a3b0e4e1874913822d0a22144c14d829f164200b46ed84430f0629d49d182bb04620d5c0c381c0816b352c6fb8dbb0966150459c841d05621f5c05a83f330524f1c0c08763033217743d497e3120e1fbc70940b59bee352c2a08b390fae1bbc3d480b5120e225c3f794dd1c26236c6ed40b58dde37dc6dd84b30a822ce420e8b0731f617742ef8a650302376cbb382b50ec61ddc59682fd157a1c4c241855911b2114204fc011003200bc050809f017e02d456e8d9f324a259c97684550676370a05ac0190022028401780b5013d02fe1ac976703021074a0e80b51b3e37cc65487010daa0cb4c92896b12ce245c976872908aa651c2878dc30bbe030a05ac3592ece06042a0900d06b25d9c0cd8181083a5e6c11a8a7a813f004400c836f005e02840df802f0142004400c841d0562150404f80b5305206048068d211b6e5d0c64c40b5816a12cc2f185412512259c97685dd20c60604bb3876b129a34a471788fc816b3bc46db989512d21bbc5518d210f4215043eb88db0fde36b204fc0a1005e004400c8d850f42150420e8d211b6e1bd4c4a989703025d9c1a6906b0806266c6ca4019805e02840088019013e37dc6dd8541096602d405f98fb0bba177c532818102c2376a05fc541120e4d8448493591a2236ec3c787a910f2157470c40b5813e37dc6dd8d11016a29946ed8fed0582332205ace1b1a221c146fb87d706563fb466483450daa0a6478a9080813f02d404f85df0bc602fc6e18531018605867f68161045660a2061c5c7140d02fe2ef85e30a823fb406184b32512259c97685dd030202fa0b0c5310d820adcab2957f26e902fe29886e12b0e400c11585c73052052c15b967f2ac9027e05a98ad013e367c67b840702c232a405f86d906d637a429f959f1b85058625997b103020dac2ec874f102a25b488f409fb15a027a05ac0b51b3e33dc6f984b3080e0cac3d18fed19520d1436a820c816b15043d080b5096605846628345042e343464086d5251245d478a896712de48dc9768817052e17748318181087a0fd479642178a821e8405a8161198a12cc203911f12ce25bc976881720c610f2106cf1523e10586259941d2f620fd40c08904816b28fc7f68c98813f65f4c5680c3283a5ec41fa8181129d006601780a10fae027c6fb8d4b1b763444259870502c202d42ef8a651bb614c400c8cc905320c942f88e13075a0d3cad990951c3100666fb8b39003238642388e190dc2344411585c704d23efc15740b59b7663ec48388971a96085c6dd855131f6241c9b0890926b2235c2a08b3716661e342e38e4f1c321e9423883a732c2) (ReplayFast.packedGroup 6 0x316c0c6840f129d216e0c2841b129e370c6b5853f23b920f63358c76901b19ac63c480b9b9e37946338d7710031034c4f47efb15229b43bf8d248d531b4c35486f5247a5024c5881850f02306a354c5410da61fbc4aa93170baa175c3548185211a30923f7d8a914da40223dfd48d0ffe1dfc4b38fe116b91ee65e78d8517691e5e578976e8eeb17dc00c474d87de1d323b9c7df038e3decbd880ce8edb08443af90ec8ecf1ea40a294a70b1e2e4c238878f1c9e2f9a3b0c8bd074d1d7e0c297c31ae90ca63ab83288ea75facc7d420580161f7410244f190222eb21a3d4d1068e52e214dc29b2eaa13c23a7d28b154d1d3621484f0819f002c21683d90ec6102c481820d019d1cfe21484090e7d1d1e6298c370312317239fc4f12c4a0a6a399c6c115b660a20bfc13102fd1cbe3be97328e4f063484d47218dea4b24ac74707807e25d2362c10d23c51b0e0c28abe8d772fbc5ed8ba72b1e00fc4aa46b98da61e22359c00b02ea4f943df46b180161f7c51d93b88d0f4bec0f04685868a5ec47f7467d8802482a331d425154d193e406958e88a30684228453592d2259c9d488130a6a2f3ca538b928c5725548f085368c53100c9cb4627959e2d32312c00b0f720e022edc8172e2916ae7a3856187fa2d022a9c77f30d914de20497268a6b62a4536877f170d14ae37a8701176514762168f2c8973312ca0f8c5085c70fd417141b5893206d2251c6ef11b511d68ed85da882f0ffca3643f18a8e3fc21a0c3410a69047637c811c84bf1c4c12f4005892200121e2c5831ef90e2618389bc8477059c11d43298f4a5db2175c7610d0d09be06d8aa083ff06ec58f416b8bc20f1208ec3f9255102f62ad891a801702f4308800a817b02f422985530c16002a066c7a51f89002e005860d0cfa181c00540618412576a005c7670ebe1f2400587670c4a189c3af811d0f89002e3b3875f00161f22028d3472b81002e05e84530d861acc26f800b02ea1d9c3af87c50c36014403085eb1c890186005861b0ece1d7c3e2841707120d8cb0a826f057217acb1280cd00c23ba453f8efe80a31aec35980f30c9d002e00590b90d761894359862705d63b6402889d30e7e07fc9e7405182d61dcc05e84530f9e1dd492d805085d73b3c05e89191ed5018671a806084df02f424884931ebd016e2ad93b4801702f47b5849300b602f47b58f631cf6002c71e416ba52e1d7c3b387c902d602f422986c30d660ca426f405180b602f401b84530c4a3dacaf78ecf1dd239ec2498163170e267c5de805104664e120b5c75f0ece1f243e2805b0d76189435986270e7e4f3c243926b02d609bc1b1837d06f60e2405e84531ed657bc7b18f171cf6058c073872f1dad09be35d86b30e7e1d9c3af87c50cc61f2212bc66b169d07fe935848700b602f42298f6b2bde3d6c73d8b0b1d31064e1478386823b2ba429893ce81fb084461d40619d8e0574740405b8d0a018402d86070d7216aa02dc06103fe1a143b386c50eea189c315875f0f8a1f2402d961503261ac4086809107e21ae42a883db05d6182490695cd033e035404180fd12a61c6c75f80bd1e66059c2499613017a00dc9c290d71df209bc77240fdac260354b0a80bd006e1aec31286b30c4e1cfc07e93cf0946121c08e8ec31d8e3aec74091131d050476783872f1c6a02f401b875d270a20ac08e41938ebe1d9c3e4805b02ea1f140ff86c50eea0f741be902c80b71d9c3af80610d0a02f422987730d6614dc2958e1f0c12016a08ece3705963b9a030c0bd08a60474030868503261ac42f5870683271d7c3b387c900c207fc34286c50eea0f740c9870680c302f42298061023b181c306855280c34a5c34282570e0e182436281ff0eea0f743af87670f920ca425c875f0ece1f2431287c50c4e1aec35986c50eea0f741ef83290e7e4f3c935816b090e54cccd582950c560474bd8837b2c9a493cae6847500421cbc030820927a1018605e8037057601844808e991ed616e47ad411d8d761b0c3b683f312920472194c6bb0d6602c4079891d05b6006c9ef901284af4a5c3428707099e3b6415d875f0ece1f243e2829503fe1aec36287750d66189c315862904ae0f5c1ed832923e6274c94d85e920ea198c38d93df067210b42fa96811d7e584c06680bd006e3cc42b08f551dce395c77d826f0a39158606680bd09563a842b08e608cc7189431392b9279d0ca63428707017a095c04684cf1db21d9c3af87c50cde1f240ff86bb0c4a1acc313873f0e664f3ccd58e5f045e57c49258663090e0d8c0b583291cca3b0c763855d1d010ca678387210ee61d9c2d687750d8a0f6c1eb82bb019a02f401b8329083e181427385172f2e237c13888411df63a14ab88e6686531dd436283db0bbe0aec06680bd0c4a084439383291ed600dc229986127091c9e60a98f7181d1c8605e8e911ea63d7c2ae8e7484af1a14383808d099e1d7c3b387c90f8a07fc35d86250d6618acc858f650e7e66ac72f96b724a640b20ffc7210bd61d7c39087670c0e1f243e282950c121b7412b86850e4e17c4b128175026a585473e802101fe1ccc079959109463fcc243874703fe586427847479e663a2c52f8f2e8e671aec36286b30e7e66ac92a47278dba095c3428fa90e4e0b6c74347278dba1a147d492970e4d1cbe13b82711da51c9e3b3875f0e42)))) (q (q (ReplayFast.packedGroup 6 0x304c43c8c708243002c3bf8c3b180e1ea41ff8a9702421e3c51d87c9297e0eacbd88bf32e4a568c4ae8c4111221b84a0d839b187d062e6238c391812150497c8909102a4d644af8879097219246264121869e306207ec7d7188e313460490911835028e04580a30bbe17ac2fc8185082a243443485f5038e03f47e381a11aa503f60c2821101fa278433e8cf681fb19f46cf40cfa97e0812051c08b0bd6177c05181c7034217d42fc818503160c049b183f5019e651c486881510ba257c090818501fa651a067c0cf2912353a0c5c1c7034217d40c2818b03821c242779375084a0ce40ee41c1830a651c40a895f121a21742fa82d902430844ac797fb0382439c8748dc10242038425542d9830a651c486935d120e4d842a081450f5260cccbf858e831717e40c281c70316033c16c842509dd0b660e381a1160607761f798448317366c6c68a5b1a9d033e0c28c7f102a257cac782d91aa9028e2fa85f90bd6028c06785df02130614a2240cf8bbe0614ca3881512be24344348fc7019e19ac277864707ea0844a0f81dd028a33ca067c1850211028e7e381850bbe028c067866b0dc24cb4a0d866f0316366c6c6890b1532527a0c5c405030a31fc07ec90d10d2607a067cfc7014610140c281c7019e03f4a4840cf830a31fc48688172ff1028e0c2818b19c1022e051843701161144067833d1aea0ff40e3875f04220684a6540cf8146114404580cf067b17dc63240cf886e028c22885eb011617cc6d4940d12d2225c6e687af019e002c10887df0f4653746188d3b19661e3c1ac8a3b2f6249a42a686a8819f028c2f5808b0be6071c41e81c3067a033a228c08b014617ac2ef845108fe259c97685f30bee31449808c4288ff649421b4451814610dc04585eb0bbe06142f99405082b651ca4f8d94870362a4a0f945d275e37ec69c87991961089e20a8a910efe1a843538f768147022c21b85eb0bbe17dc2f980a3044e0e04370941b08fe318449f8c2c844f022c2fb80a3034210dc3d785eb08a2089c1f6873e844f002c11e87af0f1e089c3e489030e99114628e83ed0a96114469385d708125c72228c78b0f925784228454b830a43fa28ec78f0f920eac10888fc8147022c2f985f7086e17ac2ef80a307021b840e1941b067a349c23f8c3d18c2317c3808fa088ff1dbc40c9343187d0cf600581c30dc21ebc2f5878f06b228ec11387c50f92152c2a684490bb61a4c1dc864f0a3a1ccc19e937487030e046318c49080628aa1c0c5d50ede3102051c08b0be617dc21b87af0bd6177c051866b03860e04067c00b0fbe11fc06787732ba20fcc596942088ff1b84a0d87af25d2157495c846908fe193c2a681130b591576370941b0f9a1a4cb41847f05fa044c327438180161f7c3d783630f1e15641ac8a3b0f8a1f2493484490702084489a913b20ca42ec2ae91368bb70d64a109729146d028e05185db0c561fba2edc78f0f9210241d597270bb625ba2eac6d325e251ac61c4437811617ac2ef84371c16376c3ba85f318f636ec0c282112602243442e886932ea352ca58800b0f1e1dd463d8e0b0be636ec0c287df06b249a42ea46a9a3c64fb22eacc7b042210040ef80b327d912d6370941a886f022c3d785eb0bbe17dc25a8dcf18ce10dc2ea99451a7917563c787c907562a7221bc5f718ce08446e787af1c121b840e1941b1bfe3814a0f895d12b625849ac8897102e10dca6e8d3c886f1e3c3e287c90cde0eac200890b086e340c19188b0896b022c2f985f70bd6177c25a8c53188a1754c7544b58f5e061425a878f0f920eac354949f102a257cc7546a984225534200912b291e358a113c00b047a1b843d7878f0f8a1f2434983b91f7a3f8c05782268c9f5d94a6a84de8bab4a9498044b5830a12d40e185d5293e20544af941f28ba34fa25ac185096a1dfca4f881512be62a4a2e8d48896b376436984b48bab12d436b8dd0896b06146cb8d2b328e4a94a3f435791d6517a051c1850605022e00580190c0a022c370823d256a1c2ca0d821709b1022e00c85eb0bbe028c0d084b506ae022c3b68c6486af0d5c70544b58bbe12d47da85d518c6175ecb68d728bab177c32744b590161b0c91d8747096a20544af87890da65f9c6c440a38032177c05185d5107a175c3548d3b18ca1ae61088fb68d5300642eb86f50d523144611853f0f0e2a52354c1851ffa370c4bc8d308baf382c6fb8c7b332a543c0c297fb2982175a2eac7df003218142ef85d50d522a143f7895523c26254b93840918a91aa60058c671c12563c10889612256205c1f997f911a2340a2eacfb50032177c406958f12aa4c5c25a86a918b912d60c2885e8147006430285df0f1e216c051883d096a382c6f18c6519661e8461844b586ae12d462d8c010f421b544c4832d0806287a25ac6f5030a3ff46e187a330d10d5e6fb8c7b06ab06140c5c21118fe510c33e40a38fbe00642ef80a30316193c542418b801637946338e09196a0514108832d2176448c8ec957681473ed400c85df101a006430284e720a61ae4ac78a0d142231746298c0312ba25543d485410efe2a5c5fd832d110e4c5c1aa85d506ae062c35686a5096a203cbb992db2daa237c051981c8d73061435c8955262e217ec118c7f1b89216e00587df283a2344216408b90b61bd46f98c770116361a42dc85b186a) (q (ReplayFast.packedGroup 6 0x2c93e425780161b32102c00b0ef10786304808a83bb1b4cc6541c38f5e1602067c185328d022e2ef85eb0116033c5ec8bbb038617f42fa8b49178e07745ce83fb302507762fa8bc70bf22eb42fe8b490efe1eac343870503ba2f5cc54832b12b64b6c9d4866f294e1f143c78b8a83bb1b84996941b0cde04845ea41c38bd62eec2ef8bdb295625548f081c3169217ec27841c3a81a5dac5d685f3178d033e04585eb0bbe070c0ee8bc30bfa17e45a88bb52602241c48693a926c24d7406794531749033e00585f5179e17e45da85fd16a22f0c29f8767159205143d494a717d62f9c2c78b930f621c3c9b18fc708d61e3c51d86870cda21640678aaf0656229c3428ad483bb070c2fe85df0bd6022c0e182050bf217d40f081dd111620544af94aa840b070c04585f90bfa17ac10291f7113e1dfc2fa85eb0f561a1c16a8a7d14e21a8436982570e1213bc323937507ea2d2c191945a85ab002c3d5868717562d0ca538b850f1e28ec42c94bf07565ec4a1b8b5a840b17d42ef8b4517522ee4c7d8907102a4ea44af941f12962ef45ae94a70f322e1a0eec77f03b907865a28ba917722e641fd84b30a820644c2486a1247d07765cb8bab22be2d0a0e1c08b0bd6177c0e18bef178614fc0f08ba523ba07745a841e18bd62f0c5f785df040a2fac0f08bb5053729e498041e180161bd45e1853f0bf617cc5a88bcf245e1e844b58969122e4d840f0871125fa2da4561866f0ace1e3c29a41e180161bd4917896b122e12dc3ef8be7053607844688a5716d21b9cae28be085372f9c37a922f12ce4bb44b5891711222f3c9f1869f0d5a625c3d0840906560494bd0922b05f62f8433786530f1653d489b42058fbe17ac5e1853f17de177c370941b05b22f9c5da879f0df612cc980951b12120fd4204840716a207842fb82b10e1a1d445e741c3811608140e182d50bbe50543cf829b0dc208f4a0d82d917422ec4a83888a853762c414d852b0602646c2fb85aa853717ec2f9829b168d0b56045820505aa070a180cbcd33262eaa16ac7df05aa1b84a0d82d9282a1e743cf906f176229f45ee42d98bd617ec2f9818a85ab62c48fb896705aa14acae742d58bf617cc5a3853704ad070e2f585df03862e64ca191dd1f722d142fd8ba8838717ac2ef82d50d321a7c36986d727c62f045de81c317710b569788ba90be617ec5dc8b450f42502420487810efa1efc5c387991779081604585eb0bbe2f1416a8ba7040a1b84a0d8be906a6526454b8b530f4a17dc5e8420597da1aec369820485ab17ac0458bc50efe177c16a85f3176e222c40a895f05b2070ca0f8be285b362a45f642d58fbe17ac5e285df17a20b64370941b03162fa42fd87a5176e2a5c538834d0db61b5c5b58be3055600ec6ae82d507b50b6600587df0a7e1dfc4e789cb17da47dc36998a9111a22dc477893714e225744aa8bb7110e4c5c2fd949f23d62d4c35686a505b207844688b6b08025134b6a95a3325e16cc2d885c885b31014b69832b0cde0bec3e683ab087d0a6e29f98b123ba2e6a102cb530bf6028a0eec5fb0bee1ee20c5c00b0dc218140c584b72dbe1c2c95a850d2b66085ca4a86ca8317002c370860509b21c2c10b92b4814729c45db408b8016062c051808b0fba17ac2fe85f90bea06840ee8c651aea36a43af821107f648d487090df1a02201c40283ed07de1e3ca5087c50f92131cc6095db0c4a3e4a0eec5eb0146062c04585fd034207742fa8205185a062462a42058016022c2f587dd0146062c2fe85f503421eac102871710120fd40ee829b26ea2c0c10b83ef0cfd0a6e3bf829b1bc23594369818306a64fe214dc00b028a20046b98211328a42ec8108d12840b1094200800b05360fb43c787c50f92576c31288a52aea2aea0eecc4930aa356a0c5c08b0bfa028c04585eb031617e42fa8da90016378c6328dcd0f563f1c680925710ca218c4488897297253746598d3b2f6252fc51d41c19b965fe4675418b8146022c2f585df0bf217d40c58c55189230f43bf8fc7181a1c141ff81c118c61b84323932d2836317c337876118c10706ac7832b12c24b6c40b866f145210e20c5c08b0146177c2fc8fc703ba17ac2fa818b03821b8438484ef0c8e4cb4a0d937507ea19bc191820519e245746ef42058efe04846fc8cfd0dae495ca1d87ea83833f1c3d585df0bea1f743358205028a07040058211328a42ec8108cca840b070467841dd99c607046d386e10c8e4cb4a0d8da30cde3694c15941e83835efcac7418b9b7a363c10881450802062c675841f29b2534a0c5c4010f52051492b886510c6218444893a9102652e4a5d941f193a34943cc8dc682432b2495e83a68147022c2f585df014604840c585fd18a230d40c683c9293d062e2fe87d718a217e42fa8c4309664c044848907112e3144a6e8c2300164d6462d87ab1f8e28ec60a94bf10f25ec46398c010c9264b46364121811617f409080a3011617ac2ef85f50bf2062c0e0888b14e22054369895f03ba1c249ba84ef0c8e109419c8fb083bb30cc0c48c58838330ec0c48c26831711bc6144121811617f4051808b0bd6177c2fc85f50f563f1c0c581211116242440a935912be0704180864903ba507c63541dd958a222a0e0c1c10c8e4cb433781dd1816242c62b41dd874e507c63441c18382563c62c41c1ab1e) (ReplayFast.packedGroup 6 0x5ec411682d881ab1eac660870926ea007c079832307ea08f4370808f0bf217d42fe803b0d261a343378531096a4a5c107860b0c1e10ac06a82930b021d8c3bd878d249e14dc7bd82d105ba109426b84b107ba060407e8ef1238a337c6c889311a3503f60a580fd0e9a1f4c0908ceb189245746e441218c46048439f40fd8e86243443490110cfa03f20a5c1ab029636f20d5c6192389052e07e8ce922ba36fa06ac0f315f9007e298801f0bd6171c0a588991f8603dc06a85fd24ce232a06ac531003e17ac2e395652aa21b84be0814b096a4a5c06a804d12fe181400c9623137626644e884f1136e26a206ac531003e17ac2e395510dc25f040a5878d00761a4c34a8aeb05261ebc302401f80761a3429884b5252e289c2ef82db058a007c305853101164cdc2f880d5134226ec4d7899913a2106427840d58a62012406a804b05764cdc38d82350c0a27b42c182d6803f14c425a803b058a626416d868d144e1a4c33781bd0dc24a5c11e871b0f561c242fe8cc10bea17e404a860b09060354770808b084a012c00f801d00ce17c44f682bb0a9e136481682d90356117c15b8e63092e09cc9c742d989e226ec498898a858b0b6c01d868d144e177c3378531096a4a5c58182c50f5617f466085f525f617e41fa860b03420fbc04585f10e5a26b47cf8647134229c44d742c58e1a4dd416d803b0d1a289c29886e1252e08f438d82d90c16022c0258049003e007402685f105760354b4186cb09be0c8425883f509e60b140d5845f046a12ac2c1860485b700ec3468607144d02c694b905300761a343378531096a0d0405889a9137626644e8875715350b5e0d584ab08bd0b164e489af1342648c4e8428b9426248c4fd422d8a621b84bd288e10a6e4dd2058c9c9135226ec4da89a113321df432d408b8116186a050d29716fa2d54045403b8076626c29886b7058a226407986e109b61ce4386828b016254c4050822d067e2d545b687cc845b5bec3a085c708d20094b3f40b181e60b5a050c53131361b8439c870d0d6e0b1444c80f305161e3c050876b09b608b405882db004a5bec3a085c72e0d02863e280a10f8d08b63c7880300760a2c29884b531361b8439c870d248a2a0435b82c509b6197444c80f32c224cb494b823d070e0a44bdb92671f7a2d5400c8a0709e2118cbd88427055a08b48c88eab1d5a11c4778428b8076626c29886b7058a226407986e109b61ce43868323265a4a5c035801f051654c423485c70f9a0eac4bf9267003213c438189d08517019c034806b0d7d00eec4d85310d6e0b1444c86e109b6186c2e785c70b9a0a2c034801f2f461afc01d428bb13614c4162861b0b9e17347f186b711321b8426d85c701e62d54145953108d20094abf42c58c0e1f34162806702f219fa162c6070f9a626c16288030f1e2492162c5310bd6177c37087390e1a2a0499692970ea20b1400c86048ea3181c2f58a810a624cb494b860b0c0a022c00c89a913a22684c5889ae858b2f3c2788bef176a2f64a87840705891d063e697b70c351cce2e0935e8dcb157c2da469ba2565d4c87f928b17e118fe2e0803c802b17d400a4293a51e1844149873883c3182c30381e085f3591c1d6995b06620a644b78987102e5f9211cd22103220fec31f8ca484471df4cac4143a89e2cf41f186e50f265e6c2ed40d188361e8c3e98781069e0eb406894e928161ff43f287e70d321a6c967829912d225bc0a1889727524e8c40b951106d256e4c01921904ee088c11c8557108a263a068c3ad0f02591c21c86992b9222da04bd1fd10260be47e44095812a025c06846df8f5e1e342a28204863f0c7c36f87db24fe1fd42f793750f2214dc513465b8c3e1e9441283a689e34a5c27885830cb513c65b795bd2b262dd42fa970b170113a618b82ac87ff13a495742ad87fe0ab2213cfed09e2109a156c4030e650aa615682a88177036c27580ba8d8720e45d386c31aed1726b37919e86ef2fb45e68bc131622f5a1a0c6070cfd0bcea5f85c885d31b8411e874105e635743e187b71baa3a54057834105d20b9c224837707d91c0e38184070aa90b5637182d48e9b31946e68de31a7636a470194a730f22b223a3c34f152d1cfe69b8ddf1bf21ea429e94a7156a227a311cc55183a3184606853d0c451cce1fb8cdc8e631e6469746cd876209d45224623869e416431146bb9d3e600204bc09704ad1aa63d595a68d0b5374a3d94a68cff17bc0f0465b96fe2dd45b7959331de2dda327c02127a1191e5d58ba930262e5a315c82111f515660c2818d1869002e005855889e7002c27942178016085a312c00b1ef106fe00581be8687002c1a145d780164ee2291c00b0a450b7600582dc8ad7002c2b542f580160bd22eac00b1e3917260058f668b67002c4a04119801604621bbc00b06ed07be00581ee859b002c166409d801602722d8c00b120516b6005873089af002c26b45a380165a222aec00b14ad153600595d08a97002c3d9453f80162a1a29bc00b2b1514d600595768a3b002c32d450d8016616227cc00b11a113c6005973a89b3002c51d408f8016023a263c00b09f10c1600583048973002cb36447f80165942237c00b2a7511460059660886f002cb574137801604da20ac00b0b450f6e00595748793002ca50433d80165502180c00b25290bee005926885ab))) (q (ReplayFast.packedGroup 6 0xf24b264001a24607e4891807502b246040dc917d1e360604bfb80011f9a174c2e880bb204601bc1ed40bb81ca350c3d48583020a01d40ac873b10da230c43588551dea16bc78c8f151d260224239965522f616240ca87050542139c25093fb08fa23cc477835322f2110c4958943092218cc22c406f827a0124074820b22ee390c1cf9159050e2df2000d12302b206e4306917d0e7621ac42a90f701ca5fdc7e688710086065c0009023009203a408b929d04da2df2009c5512c4a430c0fd917f2302160c2f985f7002645f430d849702325c8c8bd90f7020a01bc425884f273602ec811987f2a3e020c145cfcd15ce085e0d980a683f7071c0fd920d218507ee03a91232e46071c09e8edf0be63464c3f41198c2245f424b85a72186160c8c081fb023241ea0fdc55f202d0466308917d092e169c861859f0b4a17dc2c18f1b02e6017487b84770aa258242d2878f08a1017608c9906802717dc2f985830c22448c0dc801300ba03248618d4303f1004e308912300ea46040fd8fcd2a3e004c811907b01ae59020fdc61103f6448a009c1b90026547c87b902301ae350c02890c284030ab40fdc0a503f3004c87b40a5a302059c03a81b901ba086c43680a522f220fc43588492a0a41ec02890c3020a350cb21858322f605f627d93fa814b124c2ad9666802707ec052829303f606e414580a50402004c03990c300ea085c00b883f10da1cec306917c8027085c03a8b3f02fa45dc80e809120f607e4cbb90c3002e0e7c41f915910da0a1c009821a8403029414581fb037201d4b2782030c1a0804861917d2046056439d886d273620fcb5580171f9a41eca9a8ef7012232ec58e83d6852741ec2e397b283f31e3c78d85830a32430c03985930b3a45dc65e8204814b02940fc90c322fe059c14581fb037201d410182012046035c10d886d107e005c83d8091203902960fc90c322fe059c14581fb037201d4107897b0c365be481180d7043621b4438939b107e005c83d8175012224ec8a4963d2306233407a8fcd057a02920fcd17f051607ec0dc80751e3601cccbb91770b060a4c3c78cbd082a45ec24685b122fe06e403a81f92046035c11d429383fa2cfa009c0e501ae45f4009902285170d8c0fd828b0526430c08982af0b826272157c1fb0526430c936907b0372460403a917f0abe65dc4c181fd16890a4e8bb81fb24da41ec0dc807502020a4c4ac8583073e083495c9159163605f48bf88890cb245ec8bc91e92b7e4a82149d07b02be06e48c0807505250ab62668fcc851707ec1b1926d20f6057c0dc918100ea01cc861828b0527212c424883f10d654e439d855f22fa18348bf428b80ea0d8c0fd807321860fd4936907b0756460478c8f1512b21ea41458557323e22dc21c428b83f601d4936907b00e6430c0af81b92a7220fc436873b22fa5be481180d7043507ee0fd820f229e50c410181fa8373083c0db9181035a43dc8ba809103723f340fd83cd1ded08b6a9e802b2de901d6107807513fe1f042209174839b0f6c7e64117892e122c248917f22f645e4065c5090b2a4fea03ac1c7047a45fc06585830b4e45ec906907b006604542468047042e01d4b4b411581ca037406b917d1f9a5a748114075847a032c2d4807522e614e414086012306190c3e4407580ea1292065c075038e054a064c493091a45e48bd84472a5101d611e81c7042e083c014802101fe042c0898f2b21ee072c0e6902322ee08b4065850b0a0214248be917b008e0454aed815120f645fc78d807d00ea032418a83130a72594c2a88a1b321104568bf84e70b060aba065c11321ee072c811820f02163cac83d8117022a03fc0108029047a45fc0e38f1b019601e403a80ef22fa125c0a885830b5242c42a8990911da11a211ec1c7125908b606980e5019614048be421782b2057c861920d20f506ae0d5861122f906ae03d816d02f605cc0bc815501e245fc83d81ab0abe642426a91808357125c76d9173218606648a481ab1f060d8c8ba925d05be13b20d5c84712022aca0ccc1012a7e0d94c81418b83d6494206cc15702020364094826d108e3a3c48093b522f1052e14a8b12817b111405e41218abe09ba07ec6db14e103563d4874681631c243d5906f0c1a066201dcc4901a2349200fc40912f9006606a85f701aa028400f803b0d261a54346866f0a6212d494b823d0032052c2d785cf0b8e1edc3de87c301fa04845aa8aeb1e4e02bc9ba80b12f4a112417484d91d4d052e29880fd02422bac0454121937626644e88acf1351035611e801f014203543d7860501fb1b8425b870b256a023c16e957e81ab048406a814b0a8a03f20a5c01f047a0f6c09080d5014200ec3468531096a4a5c0a5808b0096006c027806513da0bf49278f7b00ce012c816842d2f6222941568a0b051628020a5c12101aa007c01d86930a6212d437080f10c1617cc0a584db219a0884933816d2d9e170a0a5c68d0cba3e74224816d0b8504860508531047a04842f5818a82431b8429884b51f7e08f4090852314410486050860481fb007c01d823d0f1a35c435993cc81ab007c01d86930b9e1ef42e080a101aa3c9c95a860481ab02842e093370c090286298803b0d2a007c384937501e6035405080670f5633042fe86930cde12d411e99cb13da085c7bd82d10c36109426b85c70a7e) (q (ReplayFast.packedGroup 6 0xa7404d83c081d3182c1a040d9896602ea064c6f50daa0cb414e9649082224d434540bb832208e41fd895523da656445787491fcd02aea108428814b44cc79d910080db023c03640838422060cc1992410cf901fe1a2800080eb1e342e584790af23fd475e96ce80df06b46a1405d8eb6402a028c45b0251004e1a48000801b154409a40018002430c006801322fe059c891816300a241ea009c00d0002430c78d860f224605940af917320f6042c009800d0c1e448c00090c302be41ec0858155029d004e2de859d0b2604da006c00d00ba448c0fc801322fe1834006805d224606e403a801322fe0004861917d01ca5fdc39d85991f9a21ac43688711dea230c467806f09ce01fc104820722ee408c35189112cde4fec17782f70056110c8bc91591192124422c82650a3e19ec8c1407f89ce05c40a6951f005259bc351406f801a017489181b900ea45f439d886b1dea5fdc7e680e50002430c78d851b2046081c1ed405d802602ea028c1f12419004e00090c30026014483d40138b5e00348c080012186047c2af805d02de01bc891861b036e01d408a80c925325904081801280df0004861805d02de00348c0861103e245f424b806f21ee020ca62406f8c2245f400090c303e2017400691810abe2c3403f85f301550176006918100ba541487b80a500dd02aeb5e8eda814b000400290c280ff00048618f290b0607940b681130c225ac42f9917d2d7a1a8c75b406f801a46042af811f0b5e000486191230c3606dc08a80c900de65cc437405d823e003400090c3107e21b402e9123036e0454037405da2e601747e6800d2302157c42389012dde460c4218001218605b4078807f014a12b4569828904da45640229637099a45e2052c001218605b40069181108e24048be849703e21b94041c58302a101fe02e8fcd0002430c78d861122fa11fc76d405d907e21b402e808301ba01fa041c00d230206ec037807f8c22448a037c075043501764238901108620b42d7800d23020004861917d0c36125c0b686e5122a004e2c18edc801b017400090c3009616bc305867e800b044c0f2942e80030014000800d0c1245f2006c06f22fe125c0099023001a00148918075000219fc02785f122f615442c2883b11f101be00286070001004e002800100920d02006c0052246039400085df02b201d478c8f1520f604040098fcd0afe086c94c886b10da21c4424939b107e230c46795f9002e14f43d4834f323e1e1c411893711ce5aac81180490cfe16bc2b28491071e59f405586bd0a3e003436a8f8f2fd9004e002800100260176303917e802741ec002912301ca01d40008f1b0b5e125c00990f7097219fc811804f22f61a8c7cd40138b5e41ec08080e500ea0bb40d4886b1a864a6477a85830b0a6424037917a800b182c308917d1e36001476d8ae703ea0732002c61100ba4604307917f014a41ec002917d21ee01fc8bd8083002603647e681b3010e029c41593910b7103662a8817301e204ec72297130c31020e24b815d21ee041409e88f9038e3b7c24b85b511f64e6c75b84e72a3e020a03fc61100ba4604307917f014a41ec002807f22f245f424b90f7020a04f406c80e911f2071c76f85092d32020ec3f8fcd0106085a074c49d088e45fc24b90f7002658ec23e90231dbe139c00140d98c2201748c0860f22fe029483d800500fe45e48be849702ba43dc415882727223bd42da801300dd01fe8be849702ba43dc082813d0ab65b7447c85b5001a111476f88fb22f65a649cd828a800b45f424b815d21ee160c2c2917b00fe3f3457381b3010e029c413882f1dea239403785170a3e45e4273855b11ea00142219737230501fe2c2917b21ee04f4078969920463b6c76f858522f6160c24b815d02e6010c00184e727f645e42ad807f1626460c01a914901b20a0413a917322b20dfc141960881b3010c0ae803705690096012844b2d6501fe03f826d08fa110c72340a5a30203a402e90f7230206c40ab81050c2245f40948843105a183c8bf8497216216148bd89151f9a03c4b4c8edb03560362037d63927f6408c76d84e72ca90176305861122fa045c811811900de45e4052907b2e4654d42b6917f140e0174974826f22f61274b2e40a58c16460408b90230232055c08080a4822f0464308917d1e3603ac0f385a32d7a3f3427396cb15ce41ec0ab8101031645ec24581170376145c914812883171424b5e41198aa25c8c83d860b230203a62af80bb8c1e45fa037c45300de02ecc8486150ac502ee037907b0202055c308917d1e3603a405d85a31f9a07fc08bc60b230102ee308917d00de41ec0ab810101d2124401b80431db6145cbcb88df11ba09b442088c51f06117422b8363046600348a4955f017503a627396bd2046182c8c080a5814a02ee7e681ab031502960dd94cf2d5901be308917d08a6010c0b99723021a641c2a8878f0c16183c0f596c922fe4fc459297310a8e05748f18fcd20463b6c137917b00de139c23e80792d9501be24880370a2e5e5c46f88dd04da23149cd845d30ba18b411882b9049a4522000d12300021834037917f040245e2000c0010c3501be8918159037201d48c0860d22fe156c249806f2046035c10d886f27224ed2037c60d22fe448c78d96f90a0243dc0528e6d1f9a160c2c2961122f65c0c24f87130a0a) (ReplayFast.packedGroup 6 0x1f7c3cc82b1193a0b5cae7985f12d21d243a593a926c20b646e482db1b7a05149a0858f0ca611c472882bc85b70b6c1d587af003217046e587cb0cde394216dc9890032372a16cc7132f3e50443d6825509b20e8c9a083ab1b7a16447d742d78de21bd437d87011b9637246c784a9295a1a0421b969485a737347fb814f0dea0af66c783111b950aee3fe895523c229446ad83e12f364c2467542af857a2d3c15d8b51055e25548f081172ed22d4a15ec11716a60af427882bb16a20abc4aa91e126110af65a482bd169a0aec5a882af12aa4c5c1698b431116392c5a242d3857a2d34169901b168d0b4e15d8b51055e25548f0811716a61e8425b87ff0a9a158215ec2bb16a20abc4aa91e1022e4d0c5a942bb8bde0aec59d98db167e045c5a98e5d2e862d3a15dc6ed24c50abe169811716a60aec59d940b29fe2d1498d9367274e0abc5a1866f0c4e2d1a15dc2bb167e551400c8b4e85770aec9028b450bc22d2215dc94b283e0aec59d8b4b240a52ac5a242bba8ba2cfa15bc7af05760f9a157c77d281e2d2a026c04d0791045e2fc81170bea232c2e382bd0bbe0adc33782af16a202845a786d316861bdc5a382d70e46143c30d81792fda0c8c93392e52da603ac0788b3b09e255943778eeb294a0b9c1bd967685af19bc1578b51127224dc9618813074e2d3434182d38ffa2d2a162c32b00010af62fa8b47056e2d0c1578b51057a63ec5a442bd8cde242440a935912be0e9ca0f8b4d0d062d2a15dc5450f1a207c3598982856f0dcc08b42b58f1e17ac2bc813120f2005403c93f4822f028408b8b4e855f0abc5a78709063d0abe37592ab022f2d1408b85f91685045e94b8b510da629c45a440138026045a074c01301d101d600980748117004c04541e180260782154c01305510ab6009867e8543004c1a041c38026070a149c0130b010a2e0098c8684d3004c13442898026128a141c01315d509960098fbc849b004c19a423980263c42119c01319dd08c600985248417004c75e420180260baa0ffc01313b10796009864c839f004c2db4197802611820b7c0131b01031e0098d78817f004c68740818026140a035c0131a0d01a6009844e80cf004c59a406580262542027c013097901360098b26805b004c016404b80260202024c39d2ac900760c686d30bca1e244aa93172442426a009c0c7046a27b400e801302de0064063806700ca013c026804900d201ac02580bf140625cc4f78a0f301a17e450089f513ce0a9423889e3032e073c4ed8a0b04b653bc8b88349142e3d62025c0c7046a0074009816f0032013c0248a0313de1bd43d0804b13ce07944f587fb12d6245c54f8f71263628044ed8a1d13f507960b7801d13de27d4c5892971415012e00e87f91d7100760b780190bee280c94b801c803714843024013a52e05bc0ff80bf1416006c00e8013301a17e40e7401383fe02fc00e816f0036276c009804d00920bc4100401d82de282c369806700ca01a403585f50be6283c4fa89e703ca4bc200dc16f017e282c0ff806700ca01a403589f503ca006c2fa85f3141e664c4f3401b82de02fc505801b018e00740098049009a0c5c191819f03ca27d4306860913de08040258197031a278a100c16f00ce01a4032806b017e283c4f787a103fe282c369850f039907fe0b78019018e1dd450141f986763c7a009c01313da02fe11a80c68027184430480bf002605bc063852103f217f44f18a0b13ea07940c6910e83f305bc063806700ca01a403581f9141627d4507876f13cd07e63ba80c6817f004c06381f90db2019c00e80bf03fe17b409a40bf82de006450180c700ca006c03487f7249e0d2c4ea832d017d07e63ed8013018e019c00e8133046a07e41f481ff1e160b4c937833c83ff0dac06341f9818e26b426788e08027031c11a801307ea05bc033806500d201ac507816f0032280c37a850f2e4e25ac4b3891710264d144ea97b113be5514a778a0a802705bc00c8421032e280c00989da82df07e400d801d038e067c0b741fb881623b20fcc06700ca5a42025c04f0096442c88285852149079606385e513e9073e0638a0113de279c4ed871f13e9073637a8f2283731b44a2a41b7a5da1d0a0d5c2f50859065e20f81968353459c1cc9186832f2de4199850c832b46cc27591b082df012c0248ec4818f031c94b89c8818f019c032801d00360124025806902de274400c89c1018e25ec11084092e4e259c409954513160654452819d283a26041a5832d146906560b780c70852031c4f68019138205bc4e880c712f61024b938967102655144c5806500ce0884024804b00d25ec44c0834b065a2b52063c01902de27044e880c709e2101c0ca8181135e1bd4c8d97271342259c4bf92ed13521d0c25985fb1331031e0ca8181032e26444d78019138205bc4e8804d018e266425981610bee26a20cac197032a26420cbc019138205bc4e8976912ce204caa2898b0dea3fdc52887f1130226d490289a0832b00644e0816f13a25da44b388132a8a262cbd8981b03170d1409b800082df019c032804f003a006c024804b301a26ec2fa89a90bfa25ec11085f91332067c23881ce80271c6c032806905de0cac009414f8e023fda0a6c32516cd04de19584f0822b12dc08a4119910a10e43a58957116d045e3c78d0f0409045637782568137))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac402b93c908ce118c03d847b0d2e606216ad5d92815091612682a70dde3da417280af048a012a160c2ff028a11c419442a3a7e2197416041438c260b52064cb6101832f6c05ace51016a030406487a1065a1bd420195cf2e3a262416e896b12d21d2c14083b3087a221c48b93a92b4218f412e93448193030405a82a31ca20cb437a89a7134639349a2840313120b7414083b304ba10f2060c2a301822f3c06487f905b6050cba18b8881830ae417580c085db5a3c0b38159265d0bae94b82eb056202d4157841d05722f64c14818102c212cc2fd8bb485d75da44b391fd1e02085694b8ba484270ae406040b58812084c05a88b484271024151929704262f3c728866f0f4661b42a9877d17724d9c5e4421388121e8410a85530425085694b974317261e3c20486f532ca259c8fe8f01174a3944337832d08720eac10a8be10ce22f9c3d687cb09b216bc29d8a68842b102437a996512d24d843d09297042a14f42a981450b1e11aca0884090dea65944b391fd1e0225a49b0896b11222e945f38ac9082e2ed4278823f8dce08fa10ace51252e19bc10993671785084e20486f532ca25ac4438e510daa0cb43d081cd093261b421e84390c7a1d243a58213042a0a04cb2896927521e8453495a127090b7637a88b7116a204c8f0996928150a8e36a8e510cde1bd43d197430d222894399877b0f1e572c5c9425d81ca6082050c25d179a0b740508bd084bb4a5c16e8b9b179e097415142dd819200645e640c98dea2e6c16e80c9314a2d7a16ec6f517362e241a883fd05f10b0e2fe811681f70ab407d861a85472554aa287f10ffa2e245dc8bc9054648145af42a392aa1ff45e487f117721b4c441832d053a4184161425d87ee0d4c5e78bd1113a488488d97e726963c0427882970d4e0a8c5af871705ba0bac4b0825d102e2f2c21c843b0f4e0c8c1d183a504aa072418c8423022d0baeaa287f10ffa2e245dc920517910b7601e83ab075a2e243c7885884bb257448b88310f562f3c369803d1346269c12e83ab075a0ec41d98faf17122f243c7877d0f9619bc3928723034a18e419884911eb909763288961102e257448b82ef0f562f3c36989a3134e10e421d832f06620b7412a825d2f9a2b7cbae88810cde2f242118723034a0abc248821310390b766a183a085b7513c0608b5e81930324a0e83f505b625acb9342db922e20c4064879917921b4437a82db2e262f3c16e87252e9e0c8c174c22f24a50b763cc8bc92f621f7c3c7867117961c4c3d6974b08de013216dc0c907c20aaca0e83590ff24f9a064c0c9179e2e6c1fe8ffb16be5c74528877f17920a245dc40c997365c4c5af86eb0bde032216cc3072f390b5630b82ac85a708d45b542bd841a499a15dc54906c2081211fc4b70ab9070611a8bd6824703c4933411d921a21a471940ef830a179463f40c18e360cb403f409b8136030466e801919b21bd4278858d1481030606085f919a1030605085f50182334c1b9866f19ae33542fe8c0509fe13d45d040c18182255498b809b1116335a060ccd719b24a5c66d86d30bc21fb204dd29719b5025e38c80c0810703bc2d94069803a0aba027c0971b9e00646e592971b9a00ec6ad804f00d2020c675404f8076356c1a983f70032372c94b8dcd012e373c0278c9d07d60cb404d878f147a177c3d5863f041e00043e48f450c35025e01d8d5b02464a5c6e680191b961b4c01d8d5b111e33ac3fe8dc717761dd415e404f809e1fd46e6404f8032013c6e586d30076356c04b8dcf111e33ac15386f514a227944ee8dc71a4a24d4ac64097809e372c04b8ceb00d31be403440978076356c041c7171012108c2fa8c491b7a020c5dd40698da600ec6ad83f90656025cb95888d126e349408e872504aa19bc33297cd1b8e5cd46e4404f9b9600ec6ad8c9d065a3fec6e7807f065a00ec6ad87171012108c8ba85f518920c3451e820f0d3500ee5dd82d300d25c4c0278ceb007601a45308dcb065601fa034c069009e006416b406985a600ecbd8838d047e1e646e3941d1b9a013c3fe8961102e0aec6e787ab08421364624806903821c2416a42bb85760b4e16c8dcf046a312469285f90bea363c1698dbc85b31e8c0278ceb1a4a08d46248211075a396a01dcbbb05b2373c0278ceb05b608d400c803b1b96373419583e500fd0b6e16c8dcf009e33ac1f183e11b9a28bc64e42d997760b642fa8dbc85b317e46c785fd1892013c67582d31a4a0f8464e92572972224443242d78d7601fa169c04f19d6495ca5393a910c5013e0278fc71b9d013e5dd804f046a3122027cbbb009e372c3d18c3105a63272027cbbb009e1ae4692404f809e071c1f183e11b9a327415e86db0e5e371a027c1c70ff22eec16b8359284206041088a611b9a0af42ed947105b2013c6de42d9821a290c1d588fc85af071c01d8a611b99013e386975906b21e3c15887df0dc60b5419c97172e8a505c02780692cd608143da831a85a74a5c6e682d31b9e0b5ca0e87990032108420f8dc7177631243fe931103810b5e1698dcf1b9a34945dd8235189265140508dca85a7373415d8bbb046a00ea15dc7f91b9a1e646e382bb0efa1b5cb998c4885770f843cc8dc71b9e1e3c99182bb1b990af662487e100761e8c15e8d5b05a60d4c64e90b71776624c6e442bd80761e3c3d18c490812) (q (ReplayFast.packedGroup 6 0x4672039c037055a001c01b861b2df22fc402297b3055e080c4e64045a256011408681392f66461c15084310fe602343ba819d071a274c21a8000808b00dc89590ff035a049a01bd12b02ee00dc0228607234d00de8958f3f0c1a468401b919d1e1e14fc87f8007219607240ac80430f6e1eb43dd91a9037a019412e40379e7e02a430691a1092200dc229912b008e05dc00390cb02b2010c79f81351e1e14fc014802721fe1edc05381c92352123c8cf86bd04fe09d427580728157063c8ba40a98b2e14fa053c7ad2b29027600390cb0f8649340d44073a05245d4142916680e34fec95091e92a4a56fc847405587b60aca023c0dd00e23f5a003c00703e224b4003804700aa01867eb80e100b318448d04055808e001c79f847f00a3184481480db2341011e8d2800703e201647eb920d000e182c8d390870abe01cc87f9087020601548c38169015201848cf8047091a58bc13e827900ca45d48a8919d04a618b4028406180e643fc081800701e201548c38169015205b4b4c809d00a658bc1368281162646a202cc055230e46940b48073015243fc003816d03e201848cf85a7013a5ac446a8029210e54a48d082570062461c8d2816930c20164b1c806520525ba440d406180e643fc043803100aa461c8d280a900c22a0c41580a680c301cc87f8087015201548c3800702da07c413e8281241a01948ba91a900c201ac8d04073800a001a02ac00703e23cfc2d8876300e6015405481130b42549c1eb40a9800e07c4906860b06dd01ce0f895db00e617d4055405580aa40a400381f1055e02a48ca81d9000a43fa054c1ef00ee499a02ac00703e23cfc23f860b241a3f5c8d386110c1e421c8d091a502c6157c02a82570be63ca487f4061a33a61847184055800e07c4327987e800f001c89580e501c603b48cf805532ee43fc1288061028e40a4085815f0151042e10d886b1dea052a030d12b000e0154cbb90ff04a201848ca80e501c646940b3821b10d63bd40859029011211cc52495bb05de45d48b382912bba6272085c207055d0156076919f000e44ac07280e3230e059409791a5013a05c428482072c7212fca8f9755233a61848d08fd7021601542bd417181da467c09791a5013a44ac00380e500a65704085412fa256461c0b280ed233e001c07280e32c9e43fc097821b10d63bd40a390290297146c273859a828f1284103963b005258fa097d64f21fe1284003912b038e072cb1f82e5205103b6097823d0296461c097964f21fe051c843912b02be05c407280e32bc6086c74d886b10de3bd4588860d23524684257828f2d42012c21a902901da45d20a5c12f2c9e43fc0a390872256057c0198171000e03940718251043621ac4388ef50c1a1f0c8d091a92d4219cc232827f205209b48b3917515620c24b7f4147800e5702097c0072b824694246912b02ce011c00380e501c6421c085997721fe094410d886d107e54140934065a30e09e4032410ba34a421c085812d8abe049e15691a6821744ac0199187086a45d40b39385230e09cc13c916722a2089494d89cc800f44ac07280e30b0616642d391a5233e059c2469347210e049c8c3810b025a3f5c21a800722ea04bc8d3406580ca4542097d087234a123479f812f30c2132426984c323422dc481483050b5904be0b3862b0b6904b609393470b32169c8cf912b01ca038c8c39087234a123489581670b06001c8d3812d09aa6182085c127021504b6858830b01fe040c0e394d521fd049e2cc91a50b4e467c246912b0b060394071812d01c6160c2cc85a7233e46942469347055a421c8d291a70abe42c407f93d081cb039406e80d723423f5cb4e9028821708244e640e381c6483402b81fd0412519c36c40e392ca0acc0fe8f8481535704843409d892e0baca9491a080e33cfc07280e301ae46848ba90292c9a1bbc26082d1098e0c14b084065a30e3cfc139827d0502459c8ba91a9059a00a40974059808e014cb1c919e808b06b4a9690fe80730a8478f400982f203dc46380092352052c10581ff233e46748d2823b0ab6003630591a68013231c41b91a11fae038479f8065090e05e4148800922a20bc401c91a5210e58f4865810b013a049c8ca90ff001a467424e919f2d3e40a40f693d0801b231c318800d08b900267eb91a100ca0a44022807100110116463882d106e46847eb80e100ca121c0bc919f00b2129c8ce8445047611642a8862d0e6e421cb42804480b3467c1488059210e01c61bf93e880b3469441b91a11fae0384018817902c615d42329167044a4a6c8ca8059008b43fc022807080b320b441b8fd71eda0164b4f82b930b640a2038d789038e079cb399028808b139c27596bd20510026463882d01c2421c24384a1093a46948ce986102c624f422e8147015218b400482b92c6e49c413a91668073231c0708065090e03dc13d82f1234a058cb1e8a8d00e222a48659029008a467c8b3830900710bc624384a1094e467c8ce8445304904bec64953d059a0d74097928485d71234249919f088e467212bced52a5508ee222848908ad08a622384fd09965a1c330822909ee095a096c1c70475001e019855f0dca42c447d88ff000e20fc94e83b502590b96014963a85bb1dac1bc85d685b71ebc2a2898309b2015a15dc78d0fbe1ebc2a286df0b7e260c9f882bb09b2) (ReplayFast.packedGroup 6 0xdf4003c20d0441000e0018007008e44aa003c00300a23cfc00381f507b5001e0308003801a000c00491a5000e432c2c2919f0b06125c24980208007000c84380072196055c0068011002e0024009800f230e06648a891a50066010c074836f0722274c000827d2709003e0048017000603a4308836f0722281c091400d802e00248d280072196000c843810102ae00dc01c804504da00342da88f911f620fc0958363001e5a4c5f8400f838e000c79f800f07b6182c1c8400d802e00dc00491a5000e432c00190870202214c00381c7001a003c5f8400d8012469400190870abe0032022c017006e00248d280072196000c8438157006618da01cc017006e00248d280072196000c84381570066010cb4b91870012469400390cb0006421c0ab8065233a61842da88fb107e0ebcab84037801246940018497092646848ce84cd09920e4200bc009234a000c8438017006e157c8d3860b0006002401b91a5025a421a01bc009234a001c8658003210e040479f90b11ca6125c249849b091a0bac0e391a1233a46a48cf84cb09fa08a48b3839f073246548c3808305162fc200bc009234a001c8658003210e04040ab80430b0616148cf80110252210c00b96532c6e008602d91a0802f001c8658003210e04040ab80110252211c4808009234a017c2dd40118012469400390cb0b0a467c2c180030aa201c4c304009800e432c00190870202055c79e8f390c1e44ac02380090022008494c821b10d621b4424883f12b2005c29e8787069e0ebc92f9187112a1f0c1b3827b235100863078013800600e2008c60f000600e4004860f2256011c00390cb0006421c0ab803300865a3c008860d23410046004860f2256011c00390cb0006421c0ab848b093212448cf91a9233a004410d886b109225642c1809c8023183c00182b309aa3c7a004c60f2256011c00390cb0006421c0ab803300862fc40e481d121fe465400485e9234200040088013086a1d748c388df0f8606d48d440138c1e44ac00390cb039243fc00491a117e2122c248919f01964672008c27104ee459c7389150801f000c79f80548013001cb7c8bf08007000c8d08611001d000e004801321fe000c069800f01ee0004075902901e23f5c0188011234a125c01084e700f213ac8cf847d0056001c86581d500ee00dcb1a965705de098c8b34037801e000c0788fd7002643fc02288328043001c86581d5020a595441a884d2dfa590c13f8271233e46a492691668007000c008c60f001d000e07491a5092e001c865815d002643fc8d380031fae06cc070967b10564e4400885510b7500468d284971fae03848d3850f002643fc0d9967b105e239428b84e7000e432c415884d020a002400881c72c86467c9fd84e4802343fc0d9800f000e432cab482af00420754c3f90288007469c00990ff001e05cc00390cb1e7e000c09d8e450f1e1fcc377801107b640a40ea80358c960aba008c00f2ad200a48d380090bf607d4778902909d6467c23a93f308f9000e3c685510012003c8d28497002643fc0b9800721963cfc00881330bae00a402e8463006a0f6c81481d504de000c752919e806b001c86581c70bf611dc23e96ba802315442878009001e001c86591a502ba004c0218037009200440fb85fb03ea02848ca90290b0a036c8cf936d27f65cdc8ce91a9006a45441bf8397230d01262a891a5092e43fc00390cb1e7e0f6c81481d508ee16148cf800309ce4fec15a8604806f0d6402483dc8027004c00781eb2d95004e00780132e46641c3c7800900f2034c07b80eb01e200048148fd70062183c2a880072196010c8d2815d092e09bc8cf936d090211f427380372f2d004e00785eb2e450026007800900260164c8397230f1e182c9f84059a1fe00248ce8013234a124c00390cb02ba160c007860b234e156c2da805911f63f5c022d39b00dd004e2de8f3f01510026007860f000e432c8d2815d0b06003c02180451fae00c400986112342125c070822b0b6a019447d88ff00124e6c000806f04ee43fc49d9150802715440078f3f2ad200a401081112c121ebc009406f810e184430591a1234e038410b4045a34a003c79f804500b2154409d95690f1e1ebc180405980b2160c0078007219611dc47c90ff01fe07aca6a4059800e432c79f81c707b640a45928f50808b003c24b8058806f09fc13891a90cc2459a007c0370aa2001c865912b02b2010c02382a1234e003c7eb8431008a15c4306919d23421244459966710da237410d85170a3e07245f884e7065e02ac87f4045a256011c00390cb02b2186c02296f921fe0724bfb405b82fa4672022c007219644ac0ac902917e2086cb74886c801f44ac02380370aa2001c86581590086003c8d0861b02ee15c42e285bd233a124402d90ff0ade072435e804509ce110c22285c880b7003c8d080370c3615c48ce85bd0b8a05dc89580470aa2001c8658159008601142218445233e11f42fd8b24808b124422b8e47118609b446e804b0a3e03cc1978000801f469c8958047006e154400390cb02b23cfc30691a5008a01bc87f84b917e213348ce8a670926003c47c40458c1a469401b80072196160c2c2919f09f6127c23e878d26d900de00390cb2256056401b91a5008a01cc87f81c9008e350c10d85830b0a21bc8cf80e92722469c30d817d00b6))) (q (ReplayFast.packedGroup 6 0x474458c91d480134a5c00581e10012009600989948013002c2f985f70b0601647dd86110c1e00240128fbb005605cc0d9999d1efd00967dd802b02e6667480340099f7600ac0b99789000203740af80b300823d3c0b280310366000c8538049002200243c7838321f20bec300910709d604fc012910c82cb3e540ea8fa680b34a5c0f0951f00a6075c76286110c1e03c47a7926702ca443487c90a7200e125c06d842b02d203c41b790510066157ca3e8059073209f487790f300020b7cc6c4165836210ac0b1d03d03aa3fa2015c02b20a206ec7d3415f9d6a06cc71f400ba52e17dc0f081010bea05b4bc296a9002202040058237241a10a431d40aba52e07840af85c10bee31942fa8c7b0be64a5c62183c3186a02ac357894d1845057e94b85f718ca17cc62185f518f6314422a881512da2042085d2970215040e94b810282b7245c82797e882b322fc3ff415386e2102a09dc13b17a1053e202977480c7255403140cb8f3e032a0a6c2ef0425052e94b83f2828f07947a2938c827702d45af403982f22a3c01c41378e36062a09ac7a1039904ce1f0800282634efc009412f8bca06149a88c7e805305440a9807b0052009c1318074825b0d4c20085410322518c430867c80c71f9c3f487490e961a8403183c682570d4c20685411f4a64fc2a082be82531b5c5ef408f898a1892011d67f0046510404741278f1e0dc410240bb81762d72091c7271855011e38c8046823304646b7818318bd04660c2818d185d044e14a819282230f6c762410f8cca082ca16410b87de000a081c3ed000503ce18b80f2814b0b8c0524101a41a2b0207cd921055d01be2a2854a80af1eb4724400782f2001a015c1b303623e42012c4972f2d004611a82212f0a5aa404080070022232c907860f046a4a5c01287ab119603e4bc288590f9a1e2c074801933521c3c01585f500ae19849f5402b80565f7202bc8590f161f342fc87ab119603e4bc280e9003266a4387866d149a1372012c2351f8e03a40d08024802308d411080eb2d52001cbc48011320e015c099920f021e04449488027020215cc0df86df0f5a099c0378efd021610b2037c5ed00dd04060138235284210a40808263253e099c18e87ad0d920812080c4e90481004600182352f12001cbc296a904420204307929707da0fcc15585730f9a03a400c81030a6a00443e487ad33521ba417382cf0202042e1f980970c09040e11a83f301f25b3c30197850f161bbc35a4101885a00da012c3ed0049001e11a800681ff267400040ad815a065a079c32709e103b65e68de10bca37ca073d65d0f91039624b969681c7065481540e1855a186a06fc5c70115037607380df1fbd02ee05d801916cd03063c693f0817703745b580bb0bf22d6a05dc0dd16d6139c07080bb26ce19bca0785fd15b102ee07080dd16d6139c2fe80c10f6202ea060c38515b102ee06080dd16d617f415784b326422da438d80bb16b201b697d806c81c303742fa8b6a81bb03749b3866f2636503c5ad8b65159e4e9c5af40dda52e2da4062877d00322d9c069d76912ae259a065c6711e49030600c8bd716c203049908019000601b47e383ee81571e343d782db054502a62339203048615e4a868131046502763d08541280625543f486990d3e4f8a02ac7a3259e25a49d495a112de205c4b5891715ee1ca421e855500aa059412e407da52e01f45c380a7170602745c28083172a2e4c0a789dd16ae25543fe80a880fb2e2c05585e100f902ae5c58083172a027414d8b84814f01f40418b95171602745c2801917221b4ccc98a710bbe2e1c2e3878d014e1dac3bb9319162e1ac40ba845308ce1e8cc0c8b8d246619bc3be8962814f2e2c00c8b9101062e5404e8b850da629c45c387e1014e13c415887df09661b7c5c4989502c2259c0c0881307ba0fcc11180a985122e32053cb8b013a2e140418b95252e2e4c0549993014d02a694b8b93171617845c38083172a02745c28407258a25ac4b38917102600645c896d30cde4d9c1118b8c813b0274053c0191721027604e85df0bde2e4c81b80832ed22e5204ec083172a00645c8809d1706029c5c980b5289e2d5a053c0191722020c5ca86f50da602a40538b890f42572a053cb8b0152029c2f08b87013a2e0c00c82ba81531dfc3be8b8726362e32053c0191722020c3148b94813b00645c88b8b01062e54bb4896723fa204c94b8b93296a021e2fd82ae8107021c00c8b910bf22e149cf8b930da6020c5c38a711715020e00c8b910bf2021c9cf8b930f562e1404182af0bea00f45c488cb06e60fc45c583ab0cde13fc06c8b8f17061c3c03a8fc70d0e229c1e2408780322e442fc8b850bde17ac5c98b87134a2e2a041c1c7058501f694b8b9280f344bc8578585225901de3d586c680eb19b4b9b866880e701ec03e8a6f147101be3ca9321241d01b61a2800109e204dc0a64065858e470c24491ca80c31d8c821405f9d8a0aba01cc17900710176195811880b701e403a405982b6066202ac4030d9901463fc85aa80871e8c02140498ec60b72023c51d00d9011625b81c48087103c3ac403982f6359a01bc3950a21009627181ae8027004c11a8f7307b500862238024802f004c11a926107b5003e3af800e802732e47a5817301d618d2008c7af25ed003e2ac8c64801b00ac00a400982f2) (q (ReplayFast.packedGroup 6 0x3a4bc296a903e61844307810b0dde01445d387ab10b2019c0bc808109c23bcc499849480a300e4307861100322e8cbc282af172e07cc10a87f900a2214403e837508523d3405e80a103860bec07580e2817b160c0a289f0807307cc10a85f9174e14842f980a1017a03cc08585fb2d525e140748b9d31622e6400c82890dde5f0401c808081e702f429080e0817b17cc05085f9174e08542e3882881571eac343404996c206a42f080ba801738a42fe84ef0092002c9b185f50bf20192024c00b26c617d42fc80e9015603d405e816900922eca05ec0b701e604145f285e5017903d60b384f1009317940c2813116e6443c794804881e702dc0ff80ed179a02f60989034815703a400593630bea17e4609817518e2310462c81170bca04c48db903505ee0296cbc98fa80cb08946314037855e2ecc5f28bcd03fe13c2005c5fd014a17d401e8117001600dc15680651e9500de2fa80a526c6045cbd380ff01565ddca0e94e704d6001c01b40ab814a5e9c00081170bf217d49b1832b0136302c6088c0d13ae0a94603400b8016029408b97a7034202ac003941d01fd02ae2fa8f2926c65cc407940658bea00f49b1806501c203c40558f292e6209ac9338036815717d401e806501c203c407493630fba02acbd396cb24ce2964b54978504021a5c3d581fa815702941574065814a17d401e86110016000c2fa93632e0603d426680650c2203a43ee81170202134426085d50d8202f48db91d5221e434c80780ab0fc502f60808035162e0f7c05e800f035a17949ed8c54817b443485390ed220e440c2c280bc812302ac623400b8bea00f405280910bfa0ab430d81171e3e3b2cc85800b086502462fa803d0bfa0ab405293632eaa2c9447b9777022e10c404880f384d600da052c5f5007a03a42fc81c700b24d8c10b80a525162dcc30882292eee5e9c974826b064e1214079808b0802038a114c5f5007a17e40e380590342085a02cc05929ca0ab207fc5fd01fd08966f08cff1b4e07fc70040a58e9e029210dc5e51819076e8c4902503b6431210bc0a529ce075a024c049014908360a58002841705f43bf8bdb302e6012104cbe3041219c45f442098cde015a103cbe30153171c054420387c201f20ffc25b0dfe0b0207bc0f72aa907f61a79810827f2f6c02080c30bee01060048041027e006c070413f98ce0844020813f0542171c02798172279010600c8e0903fe0024061804103fa32d2020c13f18ce651469e85c7051217ac6ff87fd12c2080c40b804084071e3409f87690f5a3814849857683ff00240618c671bca07fc65a813f009e605ca55800312b625549d49221294e60cc69e83e11aed07fe00c81fd8572382419680012f1608d45ed41f78fba1eac2b5402b805632e203fc1d500fd07d6a0f98a91bcd07c605a81a883df1f4ca3c40dfa52e037a076d29701d9003e94b800e83db4a5c79041eba52e0f620f2d2971289078694b982883bf4a5cbda41d5a52e33120e8d2971411073694b8a0483974a5c4e141c5a52e34020dfd29718b506f694b8cf683774a5c62141b5a52e30520d7d29717b106a694b8b68833b4a5c5e74199a52e2f0a0cbd29717cd065694b8bea83274a5c4e3418fa52e31920c5d29718a1060e94b8c7a82fb4a5c5f7417ba52e30d20bbd29718e505d694b8c7682e34a5c672416da52e37ca0b4d2971b6d059e94b8d0c82bf4a5c70d414fa52e361a09fd2971c1504e694b8e06820b4a5c70a40dda52e308a06bd2971801030694b8c6c81734a5c5f040b3a056036c8d940aba52e17d4b628c5518b2269462d4035a52e00d2045d29719c617946724089830a0d5a02cd33929ca186a009d6f92d7a186a005d297324e00d2004d2970bea17cc0f085f70012002c009800300925af4b98943100b2642cb5c8f8501e25aa493388d3006d0166024800528625af4b9881a1161e2dcc2f285e300b218ec15b92970812376a02cd723320e024435796a904ce00da024c003286201647c58ecb0d8a2a9a009d297001600242f981e10bee01240098003286201647c58715154e5be40454059aa3e3e145534013a52e004c02485f51c164a5c1078fb71a75012694b85f3002636a42fa8e0b001617dc00481a1161e06043c7835905f61024108940d12da219c0ef80b3000650c4a47861101c5004e94b81e10bee002458781a10026179c15b803a80274a5c00585f70012068458785f50be6078400c85c10f5e0adc01d877f070225544b091e1102e004c020813930ce34f2020c78f0f920eacc01401380761dfc204940d2e3a369a005d2970bee00240d08b0f0bea17cc0f0800b18ca319c61e87010026006415b8c6300761b4c3bf858d0fd5004e94b85f700122c3c0f082b70c95002e2fb800903422c3c0c080ab0bea17cc2fb85e52472002c9708303268620544af945d1296507c020801300323082009c78f06b20bec00940418bee006463540138f322ff43338bfe8017179462284b30bb220544af945d1296507c6128c030f3231ba004d297001217dc005864b0b7a07840098f4b011613340604013a52e00242fb800b0c9615142de81e1056e180c215815e80174a5c004800b03c2434c02092970b0617dc00481e10016434c8878105002640d404485f5227a035cafc884f106e02e4177842d236e101c0a74041a21e04142c186110c1e) (ReplayFast.packedGroup 6 0x640ba80a1036a02b40ef89170df21b44392866f143a05dcbe6984100024d8caa4800d253502b6157800b07ea242445d80a1036a00640ba85f900ea063c25985f5037e63ec3a181ad323902862fc8fc70bea06fc03a818f02f612ec157408fa9ba0aba03ac075184e0fdc0dd8019188201a461e4075803231040dd808f183202846228fc70266084c03a40a18032310415781bb0da65da44b388130f1230f2047c019188206ec3109545180e25547e391e12ed2311202fc5f3011e028402f8c38814317cc047877f0bc23ee4201971d00323102047c403009e30f43d1870112fa0aba02fc76f055d017601c981b02a2017a01dd76b1f6a259c4f9803a8083005c020800b0842042a020c2d3002f017400b804116d601d42048fe5008202ea02ec04116c1005e00b804100ea002c1fa805d00722d7405585f916b602dc5388705263e1a8436786d30a1e516c5b383231431010603a804100ba06142f2800b0006042c1e6808981d2443a020c0750082023c05084090112013cc75895523c25dac9628ca30be6324a050c13f00ea06140478ca131d6255498b9880811f010403a808f014204fc1aa8caa81431024a5b8721102a5d1c00c8cb0808301d42f385e5009e01040478ca32ed625ac4b3935910261ff4062846726ce1b9c98d866f19260e9c14f8cae811f023c04bc7df012b03a415b408f801200f2040ce8709b2052a024c5e5009101e64ca94e51309005e2f5800b00ea01742a888cb0bea576c00180bb2862179400b899480eb023c5fa807917ee01d43fe80c526ce503c98d866f17fa2fcc1d38a99012901d603a8c0312aa4c5c040809580f22fdc03a8c0301f20172047c08f00ea300c02e85e10efe3e7c3f58955262e222c040408f80ea300c02e80b117fe1b4c53880818bf22fca03cc0750bea300a03ac2af1f6a2fe2037c3cd0005017610685fd16c22fe4108840102162d843c7835900ba22ec45b935910261ff4c7580c5009e4c6c9b3940f00de324c3378caf074e328a02ec3590f561e3c3ee843b087a0eac191805d0d76107c1588717298e0c7423791e280bb1eac26c83590f1e02c442c8003207e03140fb897080b71b4c36880b880ab187430f80b90cbe065a025c0951ff100e601e803900320654025817d02061bd43c78055014217043d788030f920a541d583b9018e0d4c14c80e1027a17dc15781a108522c8c0eb4055807a00640ca804b02fa5da44b391fd0072015488d84f080ab00f401c80190096040c0ca817d02165da44b5896926c24d643c783fd00aa016c05c805d121e53e40cb87ad27e61e3c3e483b9054e0a4c19b80af048a0dec563405d89f217ec2148f4c80b7061c33290b70cde065c5678657121e095404b84f90eca0a4a02ac3530f4200640ca86f50b5e171c0cc853d14d21aac15787830bf602e448790b7034e065a025c03d007217d405087a90bf2243c00583f50f561f6416181af028a12cc021c12b1c4264fa01ec03d0086012c00c8bec8097010c0018103007a0204085804b04162f12025c5c7051217ac5f182091ffe56ba021c0030206042c01c80190086012c5eb82c30f5617d43c787dd11960d0c0508039038e05140c881a1214d012e3d587dd1196049c2a4854705520dec1be83b90756171c00583f500ba13c438b80e92b5e016c047824d158d010e00c85f501421eac3ee800302061e3c0408039008618fc0a982050a760b0c06c89e9009d010e050803914ba2f0201ec039003200f44f2807c807b042c01c803d008629449028bde808700f401c8bc10efe5c2a01ec0810e0200e41fe84e702161b4cc8b976911e2177c4b58967052e4d6448b88130ffa1fc4cac8745007a2ef43778247216e50b433282490d1e2efc32e866f0cae1954bf681dd04aa3ac4191850f2e920b9c05780ad0292012a01ec5c700725da44b3881332b21d14040870107fa1b4c47891fd23da0efc3fe8969275225ac48b99170bbe042c14483f1007a26c4b9c82af00aa17dc14486d30072223c278870111e2171c356878f09ce02845768bdd0f5a097c389807504aa010c1d483ab086a04f43e5866f2e6e1a240ee82830a1e05fc03c8389015e09a2043c6d30251020601c810b0032020405e970b14a227943bf807d01c6021c02740e3807248145e98087ae72021a05ec3fd17662144b8e8a5100fa1dfc5d792051751020600c810b010202f42fc8bed0bf2177cc0b8bc505120824acd8fff17c502f600c803917662edc31f85f50006028473f878f10b20edc1dc80c7058603845d6820f0259020601c8353003202045d989930179020601c8019010102f64cb8bb70592002c2788423055e52645d640818bf22fb4ac7895524425f9c2fc85fb0d8501462f094aa807b204c4e287fd00fa48145e94039803202f45d387ab010208540288039172e07cc5d186f7007a1f1407085330a5a19bc28782931dc601f205ec039172e020405082152512259c4098019174602d45ac8b9d31622e6414487fd173d020610a803900322e8c5ce8b970bea2e9ccc985e117324e9c5cf94f32ed1014602880810bfa2e9a040c051043a087c08581030c1e00e45cb870103e6573c4b5935901024fcc5d080bd0032043c5d18b9f29f217dc05040bd80722e5c0f987c90f9a1ebc33783a70141020601c8b97052609940e187ad0f9a02848338ba080a3)))) (q (q (ReplayFast.packedGroup 6 0x6d4024807526ae3c241ff40518ca201dc3d1840300324b444b7881712d24ea401f80d7065a18b412a92d701ae01dc37a87a308064b444b58917268a25bc40b832d0daa3c940e881cd016a262421e83b1043257a201fc00f0f3203741d682af007e225ca6e8289031500fe03b8403117225a421c95cf2e4e4c0c191870102ee01d401f8050801f00640bd80771372003c01c403b8e3600ea01ec71b007900de38d803681071c6c04840798e36051a039c71b00e5007e38d978a8033006400f406d8e361e5a032d711003d017e38d990080b31c6c6c140518e7a007a025c71b03bd012638d834480871c6c8ec403f8a4e007a01dcfc7007e17e401d84f1003e010c02485fd00a22b1402540518da601d42b485f51815012e01d84f1019e03bc2fa8ce0809300ec00f85fd00060b5c60683e1328a332a021c03b038a00ec0b884f10ff217f403b8211019e061448688690cfa17d40de403f8bf200ec3fc85fd00163f1c2fa80ab011600fc10d8076807f007c01f81c50006651416b83cd2f62332a01fc5e5030a12cc0de811d0e8500f600f81d5065a005a01dc2ef003e18fc1958001006f03dc07d955480531b44065402783ce068200fc043005200f40288027030a010c2f28029003e00dc01f80430dae00ea01bc051004e010c2f2803700521c1c3f48955262e03bc2fa8d68806f00a4024805e805301240288027008600a402c8bed12aa4c5c07780091be900a602881c70f561f7c01380430bf23f1c2fa80650bca03b40368bb3006e13c437781450e1e00a405b804a80cb01440e380270006002ca1885f51f8e17e40328037030a0222032c7ab00a2071c38780290cd601e200fc01f0092376402880270086357c0c883fb0bea512c6e088ab31de0514354404980a2010c041806500922f7c043872e80cb01443d1841b004e0194021408380a21e8c20d8027003e010c5e080658bca5182028c065046a01445d985fb00cb014403a85f90161014603282af0086019400f8c4f004e17943b78c790bea3164c908909102a4d644af941f06e631ac337868300a101962fe8027003e010c0328bc10ede3762032c4e7008617dc0618bed0a562f3496e89670092204c3fe8bde80bf3624013804300b2255491097f10079016602187fd003e37640248e1080a30e9c638403b809235ea013c0270382318a013c0511c12009c6f0804300765daa028c01f009e171c0138de1038e232c2fc83ab1b4e01446b98fc719fe01641e24051803e013c46583ab00160fd40138de1028a1ea41a983a5113e47f4c198bd6804f007c021804f0a8a009c0e08c630f5e136469c80d10bea04fa01dc967102600ea013c5f51ae6007c02780431c1225dcb8585df0efa260c0138dfa8077007c02780430ffa01246fd401f80ca01442a8804306ee007c03280a5008662c400f8065014a017c2a88043044e00ec6b9401f80ca017c00f80a529d2020a00fc05f038e019480280390086179c03280a50f46017c3bf948d0d32007a041c051179a010c2f3877f275e329c0fa988d0e61019604180511bc2019401c808300be010c4008d7280cb020c5eb804300be020c0e381450bf21eac7e380510bce1a1467f8da700ca34e41a3870f0052005c07483e12191020e02185e100a2017c5bd8083014e35a47e385f919ea04246ce40a7830a010c08e80ee8107029c028805f038e1544021803901061eac2fc84d9176652fc07e97b1002d029e028805f0086029c06a8bcc814f0614cba885710ba4c5c4b0816a814b014402f8551008637d470480a51a920ddccba94c101dd0296021805f1c1201446fa855106ee010c2f081c70efe0614b87812f2476005c3508a53309e1e646c44051814a17d4704804300a2255498b888b0be636e2052c04300be3fac3bf97ff0fce25548f0940d0be6369a02fc551008602bc052805f0bea31e2052c2af014e02c462c8043031230cc2fc80751f8e0294638864918d629f463140a598663f1c6098c5904b6029463140b1855e010c63c8fb518c502be0218551015e17f40618376815f010c11a85fd17da2f5c7ec85ff1765029ebff80428093009c23385eb124d009e98d828926ce503c9d3866f0086009c6588cbf192e329c0248752804f02c40579367281e4e9c3378043004e34bc69c8d411a3e1d4c2f280a6804f010c36d920326ce0a3c057824b004e010c3c0940f015e4e9c9b3866f017a247c4b393c9119603146fa93431bd9031602180c51b7203346d840c5874e4a2470b40bd8f025722058d40f015e4e9c9b3866f008602c45d08d151ad2323c6aa83a70f020b52058d40f023e02bc9d393670cde480c11780430fa602c436d829d017a34bc69c8d411a3e187c37e83a7096624ba05ec6db023e480c117878106a2226a058c043191232fc64b8ca70f020d441b69393074d02be2f580a88087010c00481948087010c0ba80c30329010e0e380af0086057a057c13902da06540c282111c66566443086a5036d010e2fc87ab02d205b40ba813900160fd40a285410966010c20f8167032a02dc0c281e280871f5c0a287a90086053a056c5c1055902869d991b080ff3c34b5b8a5880ef00340c14063802e035a01fc03f00c501ae2fc807480cf14bc2f28122801b028400c817503be1eac006878b0c7e01fc000807701d2091ca64954900ce01ac30d400d8182) (q (ReplayFast.packedGroup 6 0xec00d817d026607c200dc0170072006c0018047079a00a41f08137009200b4196800100860c3402e40298052017c0064047802e00e4001800d008e0d64a8583cf00fa3d0c565404780520034023805f80fa55144ad93a9294d011e00b8039001a006ca0e8137009200b4158832d07be000402194bd008e2a9a014c017007200ec00d8bd0802f00e42f980290bee025c01d86d30006005c5ed80a317890156310807c805300a40be85f70b820074278803903e2017c00684092ed2259c976896900721f7c0f881af121e02540cc97af03021e8cbd8807d275252ec1a78363001a5ebc54581c900aa0af4766405f8fbe13e2028ce3b0171011e8f1810d00d9006e00b8002801708d4005943100161834308805f003628e43e69247076e031a00dc60d046a2c3c308800b00be043400c84ad0dba0f4c01d801b022610b40cf800f008e14a411881cf052601cc32095c680370144005c00b046a002400d405f846a50c40fc40598c36037c787405180de040a027d4a700f901060b28f7e802f00e405a885100fa0f8400b402d805a0102026c1c7020204447a54049802e06a201fd3330c090016812918903b607640e990f9000a449201bc1b102c500d6b278662805300ec01c400f80121812006c019001a003c01a803b00523094aa2895b112e00dc0478c52806f003401a803b0052003c612954512b6225c3c081fd023e5444117895d1062480c637803f006e31d201fc029006a00ec0078c25001a55144ad8621182e1e0444b9511045e07f408f920318de18743c689550fa61eb412f8ad10cde0694229857d18ba497c29d87ce806f00343c081ef2b0a14ec22987ce80530034007802901a600343c0877f183500a63d180370dea0034369800f08063944a0080630efa1e040144037880619bc007800d2e3a1df43c0877f183e4d9c60d4035801e040a00ec2ef006e0b12007c00d001e00d40248c2f0ffa2554910931712ba245c3be803f186e1f7400c86d3003a018c02697a1013613e4616807500160fd415785f500cd01360078035009230bc01f8c3700321e3c337867117421c3c026401d801a003c01a8049185e1ff44ae8917007e30dc00c801d0f1e57145d0870f009619bc026d6952f3a18fcadf404b865a1ff44ae877d02b61a9ca344049801e00d401f8c370f561f7400680190da60074001800b100e109405486e718521dfccac895d122e012433786831742669c379806303461c92024c78f0f8e0deca98403f8ff2006401a801d001e003411b971d0efa1dfc61780a9185100d6001801907c2018c01a802d00c60cb4000807901bd00d6157801d00060f84031832d005a000402180351e9663e45604035a3e654b4765401d803a177c007800d006a30b42fa8c371f7217cc03a401d801e00d46158c2d001e00342ef809d186e17ac61494ab12aa4c5c00e40358542000c1f08063003200b6196801f0001003e00783bd02050076c7d806a801f003c01683bd001a5c2c1fb8353003a319c62985e10d864fda00ec3f7001a003c01a875506a617d400c82af003a020c02787a92091003e0078063240a00b401f835307ee0abc02483bd001a317c08c85e527ed01263d582af001a0d4c1fb87dd0f1e003c03186d72e7e4fe40c68c0d0e2e0124102835b06ba0132024c00d0a76151434e8c54807f00b401f800d0ffa255491083bd13ba1b0cbf3403f801a5c2c637402d805a00343bf877d001e018c01f8c4b009e0fdc0348064807f00343be8749077a00fc62f82af0bca0464209403f805a003c9028062805b00343bf87810efa003c0318c1b00530a2460f400f85720ef4085400d803200fc060800f00ee100c3d187d525a2259c00680dd156a1e1429d802902ee00b40c587df0f5a1e34102835f00ee0374ba1806305561e8c20192d112d24ea4adc8255075a0d3c44b86f52c8e0da4191804b023e55cc12f85c7279a0f2c127402d80ee1e8c20192d1001a03741d6834f12d2225ccb782ae805301dc20187a325a225a49d480dd2976259c3ea8ab5020e56e43c283ad069e225c4b5891726b207440e680290ce206e412c83310fa2122c2c3984702ae0da2006c00d00ee1e8c20192d112d6245c01f80c1001e1f7c3c7835900a20ac401686df0c0a1c6402487ad02ee571408a80628093003436f860509ce06fc157807725a225bc40b896926c225ac48b86f503a20734102853b09f2035c1968ac3268a162c0ac867b0cf2027a016c0770f46100c968896b122e20c401f80c10da2003c0c5804900be05dc016866f1586016202fc6d12b8a19c402cc06305d229d2016c04900a2003c1ac878f00ee00fc3ef87ad0e2600b4bce97b101ae49c44c483ab07161f2c18096e280a3003c006842d036a50740a680d6805b1f7c3d6878f08de0d64102871311c65e742268261005a0264a1880028093003c1ac878f001a01dc3d18403007e0304368832300523c940bb866f0f5a0144a0e80d70092010c158825f278e0f7c02c805f016a54b417980ad14d50146216830f05b100fe03b87a308060064968803f01ae0cb436a8f250cde259c976805100ea4d9c0c5818f08aa0aba028c0770f46100c00c92d112d6224401f80d700a205dc1cd81b5047e003a028c019001a00fc06b80770dea1e8c20192d112d6245c9a2832d0daa3c9433788910faa014456f908f085a) (ReplayFast.packedGroup 5 0x1454591864506de00ac017862f0ee20e2c2b94011846a03a4006801d2f0a5aa400494e7004a183c10b80531e9e00dc8538eb5221a401c0ae849700220dbc015802f01e21414010848108fa005493387110852189401183cb07160832008c0db02e610acbc480111f4e0004018808500060e0c8778277005900de0068037036610ac020402f801a00947b0802b07b600dc8539051221a441c0909006801f0114007401b8c1e0f541e680e9011a006c0f496b905c21f34521822d007d002e3088235001a050c005801c805b450416540298076068200ec5430099006e0789254802f006401c801b005210742788137002e000c3108202802f005c01c803b003600a420e8137055613c41fa81c70fbe064c0e5819d02fa1e84bb4832b12d625a44b3896f122e4d8440b86ef005a065c93d879b121e016c05c81352f42187433d86790a2619bc00e8057035e16bc0cc82ed265e1e0cbb88393087d00b601c803b02fa5da44b493a9003600a420e813709e2049449080b90f3201f2014c02f002e00b40ce81af0a8200e401d817d03e2507403e976912d21e843ea8029121e12cc5678161032e06040f5834d0f360142017c017007200ec016817d03e21bbc0ce81af0a825da44b7881712d24d844b5891726b20aac3d080290036071c3ef84e724f613e40cb84f132720cac203846d0e56162c35e843c805b00a401c803b005a0ac4017820d03c20604064804316d62fec5e285eb0096081a017c017007200eca0e807d2a8a255498b885117a2256c3c0802d0fa600a45ed8541008e06040f5834d2fa200bc92f8be917c61a0c7ba4047802e00e401d8bdb17a21f7c024402d805200e4278813714aa507403e4029807200a401684f1026e507402a402d805a00a400d8017007200ec3ef97670302011ca0e807d2a8a21444aa8bd117b64c5c024c4f90e8612cc5db4047802e00e400d802d2ece066c58380290cde00ec09d820d01921e3c2a0816f00862f8c111867112b62fa49b087130f52159a021c017007200ec09d87a1016a505405d402d807200ec1ac87630ed619bc568807b00c22494000871d050e00a41068247055601f436988512a8a0cac5f1895d09e219c448b975d17d100a63378017007200ec0ce817d03e21e8405a9769283a25a403e93a900522b84030807b051a249420195b92976454c000814106620cac43a4029802e00e401d817d2ed225bc40b896926c225ac48b81f1055606743d081cb0326006c0e387df07be06040d7854102c21a7c259890f0dde49ec27c819709e219dc33a84072e5e60fc2c599128037005c01c803b003605f4bb48969275200340ce804f0072))) (q (ReplayFast.packedGroup 3 0x3c01d839d007e5b3c205860300e200541eb80053216488c3008001085e422c0198053236a46cc05980a101c9005611a96b90dde0024074803f098a183c0789267001e5b3c3018b0f0356006a007c08d0206525c05f81ed0471001e0088235034208d4bc280e90026183c004800b0076001c55b96cf0c06003a003c0e900220e441e6863b0002001c21783ba800f000400883d1079a08d4b548013000e0f84b988e410079004e307823500222c3c074800b004e004c39a80eb0b46024c283850b05625b2c9338391033e0f3408d8eef003e079403f8081059e0c62008c235001a03a4004800b003a183ca7397850022) (q (ReplayFast.packedGroup 2 0x611a8011001a004c00381732f120004c838009001e0df42178004801f00440039907046a04342ee4009801208d4008928b002603a400397852e461544c83878f0c1e002c8da91b3219e40ac137800323620df49b680e6800f004c3078009046a0044945800d01d2002c00380f12d721bbc110926702aa) (ReplayFast.packedGroup 1 0xb8019001608d4074800d00222c3c014800101c2000c78f8ecb097200d2001c00b000200440748058800308d40088029046a004400094250005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39299 : (runProg 6 (evenMask 217) (s39299,get4 s39299 0) p39299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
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
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39299 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3235 u47 47) u64 64),Z6925,(R u1 Z4 1)⟩,⟨(R u111 Z746 111),Z4104,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 (R u27 Z1559 27) 32),Z4919,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩,⟨(R u111 Z2446 111),(R Z5828 u109 109),(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3505,(R Z7129 u30 30),(R u68 Z174 68)⟩,⟨(R u4 Z990 4),Z4404,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5071,Z1815,Z1815⟩,⟨Z2693,Z6174,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z389 1),Z3732,(R (R Z7369 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1156,(R Z4648 u109 109),Z1156,Z1156⟩,⟨(R u111 Z2012 111),(R Z5290 u109 109),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2820 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z599,(R Z3980 u78 78),(R (R Z7684 u64 64) u128 128),Z599⟩,⟨Z1330,(R Z4783 u78 78),Z1330,Z1330⟩,⟨Z2188,Z5577,Z2188,Z2188⟩,⟨(R u57 Z2953 57),Z6735,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z6973,(R u65 Z28 65)⟩,⟨(R (R Z805 u78 78) u96 96),Z4150,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1595,Z4948,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5962,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z236,Z3575,Z7181,Z236⟩,⟨(R u53 Z1038 53),Z4546,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5156,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z6242,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z453,Z3787,Z7430,Z453⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨(R u112 (R u102 Z2058 102) 112),Z5371,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z2878,Z6506,Z2878,Z2878⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4012 u78 78),(R (R (R Z7758 u30 30) u64 64) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨(R u27 Z1362 27),(R Z4821 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u111 Z2228 111),Z5724,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3011 57),Z6773,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3415,Z7055,(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,(R Z4224 u109 109),Z897,Z897⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5008,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2599,Z6034,Z2599,Z2599⟩⟩,⟨⟨Z317,Z3620,Z7229,Z317⟩,⟨(R Z1097 u30 30),Z4581,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1954 102),Z5185,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2745 117),Z6314,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u27 Z503 27),Z3833,Z7490,(R u27 Z503 27)⟩,⟨Z1224,(R Z4737 u78 78),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z5408,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u128 128),Z6570,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4036 u78 78),Z7806,(R Z676 u30 30)⟩,⟨(R Z1469 u30 30),(R Z4864 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5757,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u124 Z3094 124),(R (R Z6805 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3462,Z7076,(R u4 Z158 4)⟩,⟨Z956,(R Z4282 u109 109),Z956,Z956⟩,⟨(R u102 Z1744 102),(R Z5031 u109 109),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2649,Z6102,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z347 4),Z3692,Z7298,(R u4 Z347 4)⟩,⟨Z1121,Z4618,Z1121,Z1121⟩,⟨(R u102 Z1974 102),Z5259,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6374,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3879,(R (R Z7587 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u121 Z1280 121),(R (R Z4760 u78 78) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5549,Z2151,Z2151⟩,⟨(R u121 Z2933 121),Z6666,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z730 u47 47),Z4066,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1531,(R Z4892 u78 78),Z1531,Z1531⟩,⟨Z2354,(R Z5792 u109 109),Z2354,Z2354⟩,⟨Z3158,(R (R Z6880 u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3259 u128 128),Z6934,(R u1 Z11 1)⟩,⟨(R u111 Z750 111),Z4115,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R u32 Z1563 32),Z4927,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),(R Z5834 u109 109),(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3534,Z7141,(R u1 Z186 1)⟩,⟨(R u68 Z1006 68),Z4416,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5084,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2700 124),Z6190,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z410,Z3738,(R (R Z7387 u64 64) u128 128),Z410⟩,⟨Z1161,Z4677,Z1161,Z1161⟩,⟨(R u111 Z2021 111),Z5305,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2834 117),Z6457,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z607,(R Z3986 u78 78),(R (R Z7704 u64 64) u128 128),Z607⟩,⟨Z1337,(R Z4790 u78 78),Z1337,Z1337⟩,⟨(R Z2210 u47 47),Z5583,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6739,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R (R (R Z7000 u30 30) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4169,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z4969,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z251 u38 38),Z3591,Z7190,(R Z251 u38 38)⟩,⟨(R u117 Z1056 117),Z4551,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),Z5163,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z6258,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z462,Z3794,(R Z7449 u30 30),Z462⟩,⟨(R u32 Z1187 32),Z4716,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u112 Z2065 112),Z5380,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2883 u64 64),(R (R Z6530 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z653,(R Z4016 u78 78),(R (R (R Z7768 u30 30) u64 64) u128 128),Z653⟩,⟨(R u27 Z1367 27),(R Z4849 u78 78),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u111 Z2234 111),(R Z5730 u109 109),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6779,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3422,Z7059,(R u68 (R u65 Z115 65) 68)⟩,⟨Z908,Z4238,Z908,Z908⟩,⟨(R u65 Z1694 65),(R Z5013 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z6050,Z2608,Z2608⟩⟩,⟨⟨Z328,Z3639,(R Z7253 u30 30),Z328⟩,⟨(R Z1101 u30 30),(R Z4589 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z1961 102),Z5192,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2750 117),Z6334,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z523,Z3840,(R (R Z7511 u64 64) u128 128),Z523⟩,⟨(R Z1233 u96 96),(R (R Z4743 u78 78) u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2119 121),Z5414,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2917 57),Z6594,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z706,(R Z4044 u78 78),(R (R Z7822 u64 64) u128 128),Z706⟩,⟨Z1473,(R Z4870 u78 78),Z1473,Z1473⟩,⟨(R u112 Z2281 112),(R Z5763 u109 109),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6820,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3467,Z7086,(R u68 Z162 68)⟩,⟨(R Z968 u91 91),Z4293,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1762,Z5042,Z1762,Z1762⟩,⟨Z2661,Z6122,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z361 68),Z3710,Z7302,(R u68 Z361 68)⟩,⟨Z1126,(R Z4628 u109 109),Z1126,Z1126⟩,⟨Z1981,Z5268,Z1981,Z1981⟩,⟨(R u117 Z2786 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3883,Z7597,(R u4 Z566 4)⟩,⟨(R Z1311 u30 30),(R Z4766 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2161,Z5555,Z2161,Z2161⟩,⟨(R u121 Z2937 121),Z6682,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z734,Z4082,Z734,Z734⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4897 u78 78),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2370 u38 38) u48 48),Z5805,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z6900 u64 64) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z6940,(R u1 Z18 1)⟩,⟨(R u32 Z761 32),Z4119,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1567,Z4932,Z1567,Z1567⟩,⟨(R u112 (R u111 Z2489 111) 112),Z5859,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3540,(R (R Z7151 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R Z4522 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5113,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),Z6210,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R (R Z7397 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1165,Z4689,Z1165,Z1165⟩,⟨Z2036,Z5312,Z2036,Z2036⟩,⟨(R u117 Z2844 117),Z6478,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z615,(R Z3996 u78 78),(R Z7734 u30 30),Z615⟩,⟨(R u27 Z1343 27),(R Z4795 u78 78),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2217,Z5712,Z2217,Z2217⟩,⟨(R u121 Z2977 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3382,(R (R Z7026 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z877,Z4182,Z877,Z877⟩,⟨(R u32 Z1612 32),Z4974,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,Z5994,Z2576,Z2576⟩⟩,⟨⟨(R Z275 u78 78),Z3596,Z7194,(R Z275 u78 78)⟩,⟨(R u117 Z1064 117),(R Z4557 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5168 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6286,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z482,Z3806,Z7457,Z482⟩,⟨(R u32 Z1202 32),Z4720,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z5388,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z2895,(R Z6546 u30 30),Z2895,Z2895⟩⟩,⟨⟨Z659,(R Z4025 u78 78),(R (R Z7781 u64 64) u128 128),Z659⟩,⟨(R u32 (R u27 Z1399 27) 32),(R Z4854 u78 78),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2244,Z5743,Z2244,Z2244⟩,⟨(R u121 Z3036 121),(R Z6783 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3428,(R (R Z7067 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z915,Z4250,Z915,Z915⟩,⟨Z1706,Z5019,Z1706,Z1706⟩,⟨Z2613,Z6066,Z2613,Z2613⟩⟩,⟨⟨Z333,Z3651,(R (R Z7282 u64 64) u128 128),Z333⟩,⟨Z1105,Z4598,Z1105,Z1105⟩,⟨(R u102 Z1966 102),Z5224,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2754 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3866,(R (R (R Z7530 u30 30) u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R u57 Z1242 57),(R Z4749 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z5534 u109 109),Z2136,Z2136⟩,⟨(R u57 Z2922 57),(R (R Z6628 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z711,(R Z4048 u78 78),(R (R Z7839 u64 64) u128 128),Z711⟩,⟨Z1481,(R Z4875 u78 78),Z1481,Z1481⟩,⟨Z2302,Z5778,Z2302,Z2302⟩,⟨Z3105,(R (R Z6838 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3472,Z7096,(R u68 Z166 68)⟩,⟨(R u4 Z976 4),Z4306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z5047,Z1782,Z1782⟩,⟨Z2667,Z6138,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z371 68),Z3719,Z7321,(R u68 Z371 68)⟩,⟨Z1134,(R Z4634 u109 109),Z1134,Z1134⟩,⟨(R Z2001 u47 47),(R Z5277 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,(R Z6410 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),(R Z3894 u78 78),Z7612,(R u68 Z581 68)⟩,⟨Z1315,(R Z4773 u78 78),Z1315,Z1315⟩,⟨Z2177,(R Z5561 u109 109),Z2177,Z2177⟩,⟨(R u121 Z2941 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 Z738 111),(R Z4089 u109 109),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R Z1551 u78 78),Z4904,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u102 Z2391 102),Z5810,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R Z3206 u128 128),Z6908,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z6959,(R u65 Z23 65)⟩,⟨(R u32 Z772 32),Z4126,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u27 Z1571 27),Z4941,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 Z2498 112),Z5868,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3568,Z7173,(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),Z4532,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z5146,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),(R (R Z6230 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7411,(R u65 Z430 65)⟩,⟨Z1177,Z4701,Z1177,Z1177⟩,⟨(R Z2053 u38 38),Z5339,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2848 117),(R (R Z6491 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z637,(R Z4008 u78 78),(R Z7743 u30 30),Z637⟩,⟨(R u27 Z1349 27),(R Z4816 u78 78),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u111 Z2222 111),(R Z5717 u109 109),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2981 121),Z6767,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3388,Z7038,(R u68 (R u65 Z62 65) 68)⟩,⟨Z887,Z4210,Z887,Z887⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5002,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2582,Z6014,Z2582,Z2582⟩⟩,⟨⟨Z302,Z3616,Z7198,Z302⟩,⟨Z1076,Z4568,Z1076,Z1076⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5179,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2741 117),Z6298,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z491 u78 78),Z3828,(R (R Z7478 u64 64) u128 128),(R Z491 u78 78)⟩,⟨Z1212,Z4732,Z1212,Z1212⟩,⟨(R u112 Z2076 112),(R Z5393 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2906 u128 128),(R (R (R Z6565 u30 30) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z667,(R Z4030 u78 78),(R (R Z7796 u64 64) u128 128),Z667⟩,⟨(R u124 Z1436 124),(R Z4859 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2267 u48 48) u60 60),Z5749,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u124 Z3087 124),Z6788,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3452,Z7071,(R u4 Z150 4)⟩,⟨(R u27 Z926 27),Z4273,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z1735 u38 38),Z5025,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,Z6086,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z340 4),Z3686,Z7294,(R u4 Z340 4)⟩,⟨Z1115,Z4613,Z1115,Z1115⟩,⟨(R u102 Z1970 102),Z5231,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2760 53),(R Z6362 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3875,(R (R Z7577 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u121 Z1268 121),(R Z4754 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2145,Z5541,Z2145,Z2145⟩,⟨(R u57 Z2929 57),Z6646,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z719,Z4054,Z719,Z719⟩,⟨Z1496,(R (R Z4881 u78 78) u109 109),Z1496,Z1496⟩,⟨(R Z2319 u47 47),Z5785,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6852,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3491,Z7110,(R u68 Z170 68)⟩,⟨(R u4 Z984 4),(R Z4390 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1799,Z5053,Z1799,Z1799⟩,⟨Z2678,Z6154,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z378 68),Z3725,(R (R Z7352 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1151,(R Z4644 u109 109),Z1151,Z1151⟩,⟨Z2007,Z5284,Z2007,Z2007⟩,⟨(R u53 Z2810 53),Z6426,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3974 u78 78),(R (R Z7666 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1320,(R Z4778 u78 78),Z1320,Z1320⟩,⟨Z2184,Z5572,Z2184,Z2184⟩,⟨(R u121 Z2945 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z742,Z4098,Z742,Z742⟩,⟨(R u32 Z1555 32),(R Z4913 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z5823 u109 109),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3211,(R (R Z6916 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3237 u47 47),Z6926,(R u1 Z5 1)⟩,⟨(R u111 Z747 111),Z4108,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z4920,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u111 Z2447 111),(R Z5830 u109 109),(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨Z175,Z3527,(R Z7132 u30 30),Z175⟩,⟨(R u68 Z999 68),Z4406,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5072,Z1816,Z1816⟩,⟨(R u124 Z2694 124),Z6178,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3733,(R (R Z7376 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1157,Z4673,Z1157,Z1157⟩,⟨Z2013,(R Z5291 u109 109),Z2013,Z2013⟩,⟨(R u53 Z2821 53),Z6450,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z602,(R Z3982 u78 78),(R (R Z7687 u64 64) u128 128),Z602⟩,⟨Z1331,(R Z4785 u78 78),Z1331,Z1331⟩,⟨Z2189,Z5579,Z2189,Z2189⟩,⟨(R u57 Z2954 57),Z6736,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R (R Z6981 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),Z4154,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1599,Z4950,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5966,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z242,Z3577,Z7182,Z242⟩,⟨(R u53 Z1041 53),Z4548,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),(R Z5157 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6246,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z456,Z3789,(R (R Z7433 u64 64) u128 128),Z456⟩,⟨Z1182,Z4708,Z1182,Z1182⟩,⟨(R u102 Z2059 102),Z5372,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2880 u64 64),Z6510,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4013 u78 78),(R Z7759 u30 30),(R (R Z649 u78 78) u109 109)⟩,⟨(R u27 Z1363 27),(R Z4822 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2230,(R Z5726 u109 109),Z2230,Z2230⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6774,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3417,Z7056,(R u4 (R u1 Z90 1) 4)⟩,⟨Z899,Z4230,Z899,Z899⟩,⟨Z1659,Z5010,Z1659,Z1659⟩,⟨Z2601,Z6038,Z2601,Z2601⟩⟩,⟨⟨Z321,Z3633,(R (R Z7237 u64 64) u128 128),Z321⟩,⟨(R Z1098 u30 30),Z4582,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z1955 102),Z5186,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2747 117),Z6322,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u27 Z505 27),Z3835,Z7492,(R u27 Z505 27)⟩,⟨(R Z1229 u96 96),(R Z4740 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2097 57),Z5410,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2911 u128 128),Z6574,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4041 u78 78),(R (R Z7811 u64 64) u128 128),(R Z677 u30 30)⟩,⟨(R Z1470 u30 30),(R Z4866 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 Z2278 124),Z5759,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3098 124),Z6806,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3463,Z7077,(R u68 Z159 68)⟩,⟨(R Z964 u91 91),(R Z4284 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 Z1749 102),(R Z5032 u109 109),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2658,Z6106,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z351 4),Z3694,Z7299,(R u4 Z351 4)⟩,⟨Z1123,Z4620,Z1123,Z1123⟩,⟨(R u102 Z1975 102),(R Z5260 u109 109),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2783 117),Z6376,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3880,(R Z7588 u30 30),(R u4 Z561 4)⟩,⟨Z1288,(R Z4762 u78 78),Z1288,Z1288⟩,⟨Z2154,Z5550,Z2154,Z2154⟩,⟨(R u121 Z2934 121),(R (R Z6670 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4068,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1533,(R Z4893 u78 78),Z1533,Z1533⟩,⟨Z2355,(R Z5794 u109 109),Z2355,Z2355⟩,⟨(R Z3179 u64 64),(R (R Z6883 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z6935,(R u1 Z12 1)⟩,⟨(R u111 Z751 111),Z4116,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R u27 Z1564 27),Z4928,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 (R u111 Z2484 111) 112),(R Z5837 u109 109),(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3536,(R (R Z7144 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),Z4418,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),Z5087,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2701 124),(R Z6194 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3739,Z7388,(R u65 Z415 65)⟩,⟨Z1162,Z4678,Z1162,Z1162⟩,⟨(R u111 Z2023 111),Z5306,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2835 117),Z6458,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z608,(R Z3988 u78 78),(R (R Z7711 u64 64) u128 128),Z608⟩,⟨Z1338,(R (R Z4791 u78 78) u109 109),Z1338,Z1338⟩,⟨(R Z2212 u47 47),Z5586,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6742,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R (R Z7008 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4170,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1603 u96 96),Z4970,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5982,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z254 u38 38),Z3593,Z7191,(R Z254 u38 38)⟩,⟨(R u117 Z1058 117),Z4552,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z5164,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z6266,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z464,Z3799,(R (R (R Z7452 u30 30) u64 64) u128 128),Z464⟩,⟨(R u32 Z1191 32),Z4717,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2066,Z5381,Z2066,Z2066⟩,⟨(R Z2884 u64 64),(R (R Z6532 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z654,(R (R Z4017 u78 78) u109 109),Z7769,Z654⟩,⟨Z1394,(R Z4850 u78 78),Z1394,Z1394⟩,⟨Z2235,(R Z5731 u109 109),Z2235,Z2235⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6780,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3424,Z7062,(R u68 (R u65 Z116 65) 68)⟩,⟨Z911,Z4245,Z911,Z911⟩,⟨(R u65 Z1698 65),Z5015,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6054,Z2609,Z2609⟩⟩,⟨⟨Z329,Z3641,(R (R (R Z7256 u30 30) u64 64) u128 128),Z329⟩,⟨(R Z1102 u30 30),(R Z4590 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z1962 102),(R Z5200 u109 109),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2751 117),Z6342,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3841,Z7514,(R Z540 u91 91)⟩,⟨(R Z1234 u96 96),(R Z4745 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u121 Z2123 121),Z5417,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2918 57),(R (R Z6598 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z707,(R Z4045 u78 78),(R (R Z7826 u64 64) u128 128),Z707⟩,⟨Z1474,(R Z4871 u78 78),Z1474,Z1474⟩,⟨(R u124 Z2282 124),(R Z5764 u109 109),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3102 124),Z6825,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3469,Z7088,(R u68 Z163 68)⟩,⟨(R Z969 u91 91),Z4294,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1765,Z5043,Z1765,Z1765⟩,⟨Z2663,Z6126,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z365 68),Z3713,Z7303,(R u68 Z365 68)⟩,⟨Z1127,(R Z4629 u109 109),Z1127,Z1127⟩,⟨Z1984,(R Z5269 u109 109),Z1984,Z1984⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z6400 u64 64) u128 128),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3884,Z7598,(R u68 Z574 68)⟩,⟨Z1312,(R Z4767 u78 78),Z1312,Z1312⟩,⟨Z2166,Z5557,Z2166,Z2166⟩,⟨(R u121 Z2938 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u111 Z735 111),Z4084,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R Z1548 u96 96),(R Z4899 u78 78),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u102 Z2385 102) 112),Z5806,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R Z3183 u30 30),Z6901,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,Z6942,(R u65 Z20 65)⟩,⟨(R u32 Z764 32),Z4120,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1568,Z4933,Z1568,Z1568⟩,⟨(R u112 Z2491 112),Z5862,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3550,(R (R Z7162 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),(R Z4524 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R Z5140 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),Z6214,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3763,Z7398,(R u65 Z424 65)⟩,⟨Z1169,Z4690,Z1169,Z1169⟩,⟨Z2040,(R Z5332 u109 109),Z2040,Z2040⟩,⟨(R u117 Z2845 117),Z6486,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z619,(R Z4005 u78 78),(R Z7737 u30 30),Z619⟩,⟨(R u27 Z1344 27),(R Z4797 u78 78),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2219,Z5713,Z2219,Z2219⟩,⟨(R u121 Z2978 121),Z6749,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3384,(R (R Z7030 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z879,Z4186,Z879,Z879⟩,⟨(R u32 Z1614 32),Z4975,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2577,Z6002,Z2577,Z2577⟩⟩,⟨⟨Z281,Z3613,Z7195,Z281⟩,⟨(R u117 Z1065 117),Z4565,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),(R Z5170 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3823,(R (R Z7460 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1205,Z4729,Z1205,Z1205⟩,⟨(R u112 (R u102 Z2071 102) 112),Z5389,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z2898,(R Z6550 u30 30),Z2898,Z2898⟩⟩,⟨⟨Z661,(R Z4026 u78 78),(R (R Z7786 u64 64) u128 128),Z661⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z4855 u78 78),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2246,Z5745,Z2246,Z2246⟩,⟨(R u121 Z3037 121),Z6784,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3430,Z7068,(R u4 Z145 4)⟩,⟨Z916,Z4252,Z916,Z916⟩,⟨Z1712,Z5020,Z1712,Z1712⟩,⟨Z2623,Z6074,Z2623,Z2623⟩⟩,⟨⟨Z334,Z3680,(R (R Z7289 u64 64) u128 128),Z334⟩,⟨Z1110,Z4600,Z1110,Z1110⟩,⟨(R u102 Z1967 102),Z5225,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2755 53),Z6350,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3868,(R (R Z7538 u64 64) u128 128),(R Z545 u91 91)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4750 u78 78),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2138,Z5537,Z2138,Z2138⟩,⟨(R u57 Z2926 57),Z6630,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z713,Z4050,(R (R Z7842 u64 64) u128 128),Z713⟩,⟨Z1485,(R (R Z4877 u78 78) u109 109),Z1485,Z1485⟩,⟨Z2304,Z5781,Z2304,Z2304⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6839 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3475,Z7098,(R u68 Z167 68)⟩,⟨(R u4 Z978 4),Z4310,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z5049,Z1787,Z1787⟩,⟨Z2670,Z6142,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z372 68),Z3721,(R (R Z7331 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1135,(R Z4636 u109 109),Z1135,Z1135⟩,⟨(R Z2002 u47 47),Z5279,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2807 53),Z6414,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3898,(R (R Z7642 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1316,(R Z4774 u78 78),Z1316,Z1316⟩,⟨Z2178,(R Z5562 u109 109),Z2178,Z2178⟩,⟨(R u121 Z2942 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,(R Z4090 u109 109),Z739,Z739⟩,⟨(R (R Z1552 u78 78) u96 96),Z4910,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z5812,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨(R Z3207 u128 128),Z6910,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6960,(R u65 Z24 65)⟩,⟨(R Z780 u48 48),Z4134,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u27 Z1572 27),Z4942,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u112 Z2506 112) u128 128),Z5871,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3570,Z7176,(R u65 Z219 65)⟩,⟨(R u53 Z1030 53),Z4533,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1838 4),Z5147,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R (R Z6232 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3782,Z7412,(R u65 Z431 65)⟩,⟨Z1178,Z4702,Z1178,Z1178⟩,⟨(R (R Z2054 u38 38) u48 48),Z5363,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2859,(R (R Z6492 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z639,(R Z4009 u78 78),(R Z7744 u30 30),Z639⟩,⟨(R u27 Z1350 27),(R Z4817 u78 78),(R u27 Z1350 27),(R u27 Z1350 27)⟩,⟨Z2224,Z5720,Z2224,Z2224⟩,⟨(R u121 Z2982 121),Z6768,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3390,Z7048,(R u68 (R u65 Z63 65) 68)⟩,⟨Z888,Z4214,Z888,Z888⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5003,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2583,Z6022,Z2583,Z2583⟩⟩,⟨⟨Z303,Z3617,(R (R Z7201 u64 64) u128 128),Z303⟩,⟨Z1082,Z4569,Z1082,Z1082⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5181,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2742 117),Z6302,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z492 u78 78),Z3829,(R (R Z7482 u64 64) u128 128),(R Z492 u78 78)⟩,⟨Z1215,(R Z4733 u78 78),Z1215,Z1215⟩,⟨Z2083,(R Z5395 u109 109),Z2083,Z2083⟩,⟨(R Z2907 u128 128),(R (R (R Z6566 u30 30) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z670,(R Z4032 u78 78),Z7797,Z670⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4860 u78 78) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2268 u48 48) u60 60),Z5752,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 Z3088 124),(R (R Z6792 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3456,(R Z7072 u30 30),(R u4 Z153 4)⟩,⟨(R u27 Z935 27),Z4274,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1736,Z5027,Z1736,Z1736⟩,⟨Z2645,Z6094,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z341 4),Z3689,Z7295,(R u4 Z341 4)⟩,⟨Z1116,Z4614,Z1116,Z1116⟩,⟨(R u102 Z1971 102),Z5233,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u53 Z2762 53),(R Z6364 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3876,Z7579,(R u4 Z554 4)⟩,⟨(R u121 Z1270 121),(R Z4757 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2147,(R Z5543 u109 109),Z2147,Z2147⟩,⟨(R u121 Z2930 121),(R (R Z6650 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z722,Z4056,Z722,Z722⟩,⟨Z1497,(R (R Z4882 u78 78) u109 109),Z1497,Z1497⟩,⟨Z2320,Z5788,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6855 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3495,(R (R Z7117 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z986 4),(R Z4392 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z5056,Z1808,Z1808⟩,⟨Z2679,(R (R Z6166 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z379 68),Z3726,(R Z7353 u30 30),(R u68 Z379 68)⟩,⟨Z1153,(R Z4645 u109 109),Z1153,Z1153⟩,⟨(R u111 Z2008 111),(R Z5286 u109 109),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2817 53),Z6430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3976 u78 78),(R (R Z7672 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1325,(R Z4779 u78 78),Z1325,Z1325⟩,⟨Z2185,Z5573,Z2185,Z2185⟩,⟨Z2946,Z6716,Z2946,Z2946⟩⟩,⟨⟨Z743,Z4100,Z743,Z743⟩,⟨(R u32 Z1556 32),Z4915,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z5824 u109 109),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6917,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u111 Z3256 111),Z6928,(R u1 Z8 1)⟩,⟨Z748,Z4113,Z748,Z748⟩,⟨(R u32 Z1561 32),Z4923,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z5831 u109 109),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3530,(R Z7133 u30 30),(R u1 Z176 1)⟩,⟨(R u68 Z1002 68),Z4413,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R Z5080 u109 109),Z1817,Z1817⟩,⟨(R u124 Z2697 124),Z6182,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3735,Z7379,(R u1 Z398 1)⟩,⟨Z1158,Z4674,Z1158,Z1158⟩,⟨(R u111 Z2014 111),Z5301,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2822 53),(R Z6453 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z603,(R Z3984 u78 78),(R Z7688 u30 30),Z603⟩,⟨Z1335,(R Z4788 u78 78),Z1335,Z1335⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6737,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R (R Z6991 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4158 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u91 91) u96 96),Z4951,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5970,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z249,Z3579,Z7184,Z249⟩,⟨(R u53 Z1043 53),Z4549,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),Z5159,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),Z6250,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z459,Z3791,(R (R Z7443 u64 64) u128 128),Z459⟩,⟨(R u32 Z1184 32),Z4713,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2061 112),(R Z5374 u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2881 u64 64),Z6518,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4014 u78 78),(R (R (R Z7762 u30 30) u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1364 27),(R Z4824 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u111 Z2232 111),(R Z5727 u109 109),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3013 57),Z6775,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3418,Z7057,(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,Z4233,Z901,Z901⟩,⟨(R u1 Z1663 1),Z5011,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6042,Z2602,Z2602⟩⟩,⟨⟨Z323,Z3635,(R (R Z7247 u64 64) u128 128),Z323⟩,⟨Z1099,Z4585,Z1099,Z1099⟩,⟨(R u102 Z1957 102),Z5188,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2748 117),Z6326,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u27 Z512 27),Z3837,(R (R Z7500 u64 64) u128 128),(R u27 Z512 27)⟩,⟨(R Z1230 u96 96),(R Z4741 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2112 121),Z5411,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2914 57),Z6578,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4042 u78 78),(R (R Z7814 u64 64) u128 128),(R Z678 u30 30)⟩,⟨(R Z1471 u30 30),(R Z4867 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2279 112),Z5760,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6807,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3464,(R (R Z7081 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z966,Z4290,Z966,Z966⟩,⟨(R u102 Z1750 102),(R Z5034 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,Z6110,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z352 4),Z3696,Z7300,(R u4 Z352 4)⟩,⟨Z1124,(R Z4625 u109 109),Z1124,Z1124⟩,⟨(R u102 Z1976 102),Z5266,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2784 117),Z6378,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3881,(R Z7593 u30 30),(R u4 Z563 4)⟩,⟨Z1302,(R Z4763 u78 78),Z1302,Z1302⟩,⟨Z2157,(R Z5551 u109 109),Z2157,Z2157⟩,⟨(R u121 Z2935 121),(R (R Z6672 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z732,Z4077,Z732,Z732⟩,⟨Z1535,(R Z4894 u78 78),Z1535,Z1535⟩,⟨Z2358,(R Z5795 u109 109),Z2358,Z2358⟩,⟨(R (R Z3180 u30 30) u64 64),Z6888,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6937,(R u1 Z14 1)⟩,⟨Z752,Z4117,Z752,Z752⟩,⟨(R u27 Z1565 27),(R Z4929 u109 109),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u112 (R u111 Z2485 111) 112),Z5856,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3538,Z7145,(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4520,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5109,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2703 124),Z6198,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z418 65),Z3741,(R (R Z7391 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1163,Z4685,Z1163,Z1163⟩,⟨Z2026,Z5308,Z2026,Z2026⟩,⟨(R u117 Z2836 117),Z6466,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z609,(R Z3993 u78 78),(R (R Z7729 u64 64) u128 128),Z609⟩,⟨Z1339,(R Z4793 u78 78),Z1339,Z1339⟩,⟨Z2213,Z5708,Z2213,Z2213⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6743,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,(R (R Z7015 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z859,Z4174,Z859,Z859⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z4971 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,Z5986,Z2560,Z2560⟩⟩,⟨⟨(R u102 Z264 102),Z3594,(R Z7192 u30 30),(R u102 Z264 102)⟩,⟨(R u117 Z1059 117),Z4553,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R Z5166 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),Z6274,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z466,Z3801,Z7454,Z466⟩,⟨(R u32 Z1197 32),Z4718,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 (R u102 Z2067 102) 112),(R Z5382 u109 109),(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,⟨(R Z2885 u64 64),(R Z6534 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z656,(R (R Z4018 u78 78) u109 109),Z7771,Z656⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z4851 u78 78) u109 109),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2239,Z5741,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6781,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3425,Z7063,(R u68 (R u65 Z117 65) 68)⟩,⟨Z913,Z4246,Z913,Z913⟩,⟨(R u65 Z1700 65),Z5016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6058,Z2610,Z2610⟩⟩,⟨⟨Z330,Z3645,Z7257,Z330⟩,⟨Z1103,(R Z4592 u109 109),Z1103,Z1103⟩,⟨(R u102 Z1963 102),Z5206,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2752 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z541,Z3854,(R (R Z7521 u64 64) u128 128),Z541⟩,⟨Z1235,(R Z4746 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5532,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2920 57),(R (R Z6600 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z708,(R Z4046 u78 78),(R (R Z7829 u64 64) u128 128),Z708⟩,⟨Z1476,(R Z4872 u78 78),Z1476,Z1476⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5766 u109 109),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6828 u64 64) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3470,(R (R Z7094 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z970,Z4298,Z970,Z970⟩,⟨Z1773,Z5045,Z1773,Z1773⟩,⟨Z2665,(R Z6130 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z366 68),Z3716,(R (R Z7306 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1128,(R Z4630 u109 109),Z1128,Z1128⟩,⟨(R Z1998 u47 47),Z5275,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2788 117),Z6402,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3885,(R (R Z7604 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R Z1313 u30 30),(R Z4768 u78 78),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2171,Z5558,Z2171,Z2171⟩,⟨(R u121 Z2939 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z736,Z4086,Z736,Z736⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4900 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2386 112),Z5807,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6902,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R (R Z6945 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u32 Z766 32),Z4122,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1569,Z4935,Z1569,Z1569⟩,⟨(R u112 Z2493 112),Z5864,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3563,(R (R Z7169 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z4529,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),Z5142,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),Z6218,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z427 65),Z3775,Z7402,(R u65 Z427 65)⟩,⟨Z1172,Z4692,Z1172,Z1172⟩,⟨(R (R Z2051 u38 38) u48 48),Z5336,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R u117 Z2846 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z620,(R Z4006 u78 78),(R (R (R Z7740 u30 30) u64 64) u128 128),Z620⟩,⟨(R u27 Z1346 27),(R Z4798 u78 78),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u111 Z2220 111),Z5715,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2979 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3385,(R (R Z7033 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z882,Z4190,Z882,Z882⟩,⟨(R u32 Z1623 32),Z4977,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2580,Z6006,Z2580,Z2580⟩⟩,⟨⟨Z291,Z3614,Z7196,Z291⟩,⟨(R u117 Z1067 117),Z4566,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),(R Z5171 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z488 u78 78),Z3826,(R (R Z7467 u64 64) u128 128),(R Z488 u78 78)⟩,⟨Z1209,Z4730,Z1209,Z1209⟩,⟨(R u102 Z2072 102),(R Z5391 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2901,(R Z6554 u30 30),Z2901,Z2901⟩⟩,⟨⟨Z663,(R Z4028 u78 78),(R (R Z7790 u64 64) u128 128),Z663⟩,⟨(R u32 Z1405 32),(R Z4857 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2264 u48 48),Z5746,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 Z3039 121),Z6785,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3441,Z7069,(R u4 Z146 4)⟩,⟨Z917,Z4258,Z917,Z917⟩,⟨Z1726,(R Z5021 u109 109),Z1726,Z1726⟩,⟨Z2634,Z6078,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3682,(R (R Z7292 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1113,Z4601,Z1113,Z1113⟩,⟨(R u102 Z1968 102),Z5226,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2757 53),Z6354,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z546,Z3873,Z7571,Z546⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4751 u78 78),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2141,Z5538,Z2141,Z2141⟩,⟨(R u57 Z2927 57),Z6634,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z716,Z4052,(R (R Z7845 u64 64) u128 128),Z716⟩,⟨Z1487,(R (R Z4878 u78 78) u109 109),Z1487,Z1487⟩,⟨(R Z2316 u47 47),Z5782,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6844 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3488,(R (R Z7106 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z980 4),Z4381,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5050,Z1789,Z1789⟩,⟨Z2672,Z6146,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z373 68),Z3722,Z7339,(R u68 Z373 68)⟩,⟨Z1137,(R Z4641 u109 109),Z1137,Z1137⟩,⟨(R Z2003 u47 47),Z5281,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z6416,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3934,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1317,(R Z4775 u78 78),Z1317,Z1317⟩,⟨Z2180,(R Z5564 u109 109),Z2180,Z2180⟩,⟨(R u121 Z2943 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u111 Z740 111),(R Z4092 u109 109),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1553,Z4911,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2433 111) 112),Z5813,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨(R Z3208 u128 128),Z6911,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6964,(R u65 Z25 65)⟩,⟨(R u112 Z791 112),Z4146,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1593,(R Z4944 u109 109),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5954,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z225,Z3572,(R Z7178 u30 30),Z225⟩,⟨(R u53 Z1032 53),Z4538,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R Z5149 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z6234,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z436,Z3784,(R (R Z7422 u64 64) u128 128),Z436⟩,⟨Z1179,Z4704,Z1179,Z1179⟩,⟨(R Z2055 u48 48),(R Z5365 u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2866,(R Z6494 u30 30),Z2866,Z2866⟩⟩,⟨⟨(R Z646 u78 78),(R Z4010 u78 78),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R u27 Z1355 27),(R (R Z4818 u78 78) u109 109),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2225,Z5721,Z2225,Z2225⟩,⟨Z2999,(R Z6769 u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3405,(R (R Z7052 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z890,Z4220,Z890,Z890⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5004 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2584,(R (R Z6026 u64 64) u128 128),Z2584,Z2584⟩⟩,⟨⟨Z304,Z3618,Z7218,Z304⟩,⟨Z1088,Z4573,Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5182,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6306,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,Z3830,(R (R Z7485 u64 64) u128 128),Z493⟩,⟨Z1218,(R Z4734 u78 78),Z1218,Z1218⟩,⟨(R u57 Z2086 57),(R Z5396 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2908,(R (R (R Z6567 u30 30) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z673 u30 30),(R Z4033 u78 78),Z7801,(R Z673 u30 30)⟩,⟨Z1447,(R Z4862 u78 78),Z1447,Z1447⟩,⟨(R u112 Z2269 112),(R Z5753 u109 109),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 Z3092 124),(R Z6796 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3458,Z7073,(R u4 Z154 4)⟩,⟨Z940,Z4275,Z940,Z940⟩,⟨(R Z1738 u38 38),Z5028,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2646,(R (R Z6098 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z345 4),Z3690,Z7296,(R u4 Z345 4)⟩,⟨Z1118,Z4616,Z1118,Z1118⟩,⟨(R u102 Z1972 102),Z5234,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u117 Z2780 117),Z6366,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3877,Z7580,(R u4 Z555 4)⟩,⟨(R u121 Z1271 121),(R Z4758 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2148,Z5546,Z2148,Z2148⟩,⟨(R u121 Z2931 121),(R (R Z6652 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4058,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1498,(R Z4889 u78 78),Z1498,Z1498⟩,⟨(R Z2321 u47 47),(R Z5790 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6859,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3498,(R (R Z7127 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u4 Z987 4),Z4398,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R Z5065 u109 109),Z1813,Z1813⟩,⟨(R Z2690 u60 60),(R (R Z6168 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z384,Z3727,(R Z7358 u30 30),Z384⟩,⟨Z1154,(R Z4646 u109 109),Z1154,Z1154⟩,⟨Z2009,(R Z5287 u109 109),Z2009,Z2009⟩,⟨(R u53 Z2818 53),Z6442,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3977 u78 78),(R (R Z7677 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1326,(R Z4780 u78 78),Z1326,Z1326⟩,⟨Z2186,Z5575,Z2186,Z2186⟩,⟨(R u57 Z2951 57),Z6725,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4101,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1557 32),Z4916,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z5826 u109 109),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨(R Z3233 u64 64),Z6920,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u111 Z3257 111),(R (R Z6931 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u111 Z749 111),Z4114,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u32 Z1562 32),Z4926,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z5833 u109 109),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,(R (R (R Z7136 u30 30) u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1004 68),Z4414,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z5082,Z1818,Z1818⟩,⟨Z2698,Z6186,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z402 1),Z3737,(R (R Z7382 u64 64) u128 128),(R u1 Z402 1)⟩,⟨Z1160,Z4676,Z1160,Z1160⟩,⟨(R u111 Z2018 111),Z5302,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2833 117),(R Z6454 u30 30),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z605,(R Z3985 u78 78),(R (R (R Z7696 u30 30) u64 64) u128 128),Z605⟩,⟨Z1336,(R Z4789 u78 78),Z1336,Z1336⟩,⟨Z2204,Z5582,Z2204,Z2204⟩,⟨(R u57 Z2956 57),(R Z6738 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,(R Z6997 u30 30),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4166,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z4968,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5974,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z250 u38 38),Z3589,(R (R Z7187 u64 64) u128 128),(R Z250 u38 38)⟩,⟨(R u117 Z1053 117),Z4550,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),Z5161,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z6254 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z461,Z3792,(R Z7444 u30 30),Z461⟩,⟨Z1186,Z4714,Z1186,Z1186⟩,⟨(R u112 Z2064 112),Z5376,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2882,Z6526,Z2882,Z2882⟩⟩,⟨⟨(R Z651 u109 109),(R Z4015 u78 78),(R (R (R Z7765 u30 30) u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u27 Z1366 27),(R Z4825 u78 78),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u111 Z2233 111),(R Z5728 u109 109),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6778 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3420,(R Z7058 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨Z903,Z4234,Z903,Z903⟩,⟨(R u65 Z1689 65),Z5012,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6046,Z2607,Z2607⟩⟩,⟨⟨Z327,Z3637,(R Z7248 u30 30),Z327⟩,⟨(R Z1100 u30 30),Z4586,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u102 Z1959 102),Z5189,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u117 Z2749 117),Z6330,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z515,Z3839,(R Z7502 u30 30),Z515⟩,⟨(R Z1232 u96 96),(R Z4742 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z5413,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2916 57),Z6582,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z705,(R Z4043 u78 78),Z7821,Z705⟩,⟨(R Z1472 u30 30),(R (R Z4868 u78 78) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z5762 u109 109),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6817 u64 64) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3465,Z7084,(R u68 Z161 68)⟩,⟨(R Z967 u91 91),Z4291,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1755 102),(R Z5035 u109 109),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2660,Z6118,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z353 4),Z3707,Z7301,(R u4 Z353 4)⟩,⟨Z1125,(R Z4626 u109 109),Z1125,Z1125⟩,⟨Z1977,Z5267,Z1977,Z1977⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6382,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3882,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1310 u30 30),(R Z4764 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2160,Z5554,Z2160,Z2160⟩,⟨(R u121 Z2936 121),Z6674,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,Z4080,Z733,Z733⟩,⟨Z1544,(R Z4896 u78 78),Z1544,Z1544⟩,⟨Z2367,Z5803,Z2367,Z2367⟩,⟨(R (R Z3181 u30 30) u64 64),Z6892,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3321,Z6939,(R u1 Z16 1)⟩,⟨Z758,Z4118,Z758,Z758⟩,⟨(R u27 Z1566 27),Z4931,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z5858,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3539,Z7148,(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),(R Z4521 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z5111,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),Z6206,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z421 65),Z3743,(R (R Z7394 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1164,Z4686,Z1164,Z1164⟩,⟨Z2030,Z5309,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6470,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z612,(R Z3994 u78 78),(R (R Z7732 u64 64) u128 128),Z612⟩,⟨Z1340,(R Z4794 u78 78),Z1340,Z1340⟩,⟨(R Z2215 u47 47),(R Z5709 u109 109),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6744,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨Z35,Z3380,(R (R Z7021 u64 64) u128 128),Z35⟩,⟨Z864,Z4181,Z864,Z864⟩,⟨(R u32 Z1611 32),Z4973,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2575,(R Z5990 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u102 Z270 102),Z3595,Z7193,(R u102 Z270 102)⟩,⟨(R u117 Z1062 117),Z4554,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R Z5167 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z6278,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z476,Z3803,Z7456,Z476⟩,⟨(R u32 Z1200 32),Z4719,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u102 Z2068 102),Z5386,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2892,(R Z6542 u30 30),Z2892,Z2892⟩⟩,⟨⟨Z657,(R (R Z4020 u78 78) u109 109),(R (R Z7775 u64 64) u128 128),Z657⟩,⟨(R u27 Z1396 27),(R Z4853 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6782,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,Z7064,(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,Z4248,Z914,Z914⟩,⟨(R u65 Z1703 65),Z5017,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z6062 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z332,Z3647,(R (R Z7264 u64 64) u128 128),Z332⟩,⟨Z1104,Z4597,Z1104,Z1104⟩,⟨(R u102 Z1965 102),Z5207,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2753,(R (R Z6346 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z543 u91 91),Z3861,(R Z7522 u30 30),(R Z543 u91 91)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4747 u78 78),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2131 u109 109),Z5533,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2921 57),(R (R Z6626 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z710,(R Z4047 u78 78),(R (R Z7832 u64 64) u128 128),Z710⟩,⟨Z1479,(R Z4874 u78 78),Z1479,Z1479⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z5767 u109 109),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6831,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3471,Z7095,(R u68 Z165 68)⟩,⟨(R u4 Z973 4),Z4305,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1776,Z5046,Z1776,Z1776⟩,⟨Z2666,Z6134,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z367 68),Z3718,(R (R Z7319 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1129,(R Z4633 u109 109),Z1129,Z1129⟩,⟨Z2000,Z5276,Z2000,Z2000⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6406,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R (R Z7611 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R Z1314 u30 30),(R Z4770 u78 78),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2175,(R Z5560 u109 109),Z2175,Z2175⟩,⟨(R u121 Z2940 121),Z6694,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z737,Z4088,Z737,Z737⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4903 u78 78),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z5809,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R Z3205 u128 128),Z6905,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R (R Z6958 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u32 Z770 32),Z4124,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u27 Z1570 27),Z4936,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u112 Z2495 112),Z5865,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3566,(R (R Z7172 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨(R u4 Z1836 4),Z5144,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6226,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z428 65),Z3778,(R (R Z7410 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1176,Z4693,Z1176,Z1176⟩,⟨(R (R Z2052 u38 38) u48 48),Z5338,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u117 Z2847 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z621,(R Z4007 u78 78),(R Z7741 u30 30),Z621⟩,⟨(R u27 Z1347 27),(R Z4815 u78 78),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u111 Z2221 111),Z5716,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2980 121),Z6766,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3386,(R (R Z7036 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,Z4198,Z885,Z885⟩,⟨(R u32 (R Z1627 u30 30) 32),Z4978,(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2581,Z6010,Z2581,Z2581⟩⟩,⟨⟨Z301,Z3615,Z7197,Z301⟩,⟨(R u117 Z1069 117),Z4567,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5178,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2740 117),Z6294,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z490,Z3827,(R (R Z7473 u64 64) u128 128),Z490⟩,⟨Z1211,Z4731,Z1211,Z1211⟩,⟨(R u112 Z2073 112),(R Z5392 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2904,(R Z6562 u30 30),Z2904,Z2904⟩⟩,⟨⟨Z665,(R Z4029 u78 78),(R (R Z7793 u64 64) u128 128),Z665⟩,⟨(R u124 Z1435 124),(R Z4858 u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2266 u60 60),Z5748,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3086 124),Z6787,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3451,Z7070,(R u4 Z147 4)⟩,⟨Z924,Z4270,Z924,Z924⟩,⟨(R Z1734 u38 38),Z5024,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2635,Z6082,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3684,Z7293,(R u4 Z339 4)⟩,⟨Z1114,Z4606,Z1114,Z1114⟩,⟨(R u102 Z1969 102),(R Z5227 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2758 53),Z6358,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3874,Z7576,(R u4 Z548 4)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z4752 u78 78),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2143,Z5540,Z2143,Z2143⟩,⟨(R u57 Z2928 57),Z6638,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z717,Z4053,(R (R Z7851 u64 64) u128 128),Z717⟩,⟨Z1495,(R (R Z4879 u78 78) u109 109),Z1495,Z1495⟩,⟨(R Z2318 u47 47),Z5784,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3489,Z7109,(R u68 Z169 68)⟩,⟨(R u4 Z982 4),Z4382,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1790,Z5052,Z1790,Z1790⟩,⟨Z2673,Z6150,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z377 68),Z3724,(R (R Z7342 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1146,(R Z4642 u109 109),Z1146,Z1146⟩,⟨Z2004,Z5283,Z2004,Z2004⟩,⟨(R u53 Z2809 53),Z6422,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3966,(R (R Z7659 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1319,(R (R Z4776 u78 78) u109 109),Z1319,Z1319⟩,⟨Z2183,(R Z5565 u109 109),Z2183,Z2183⟩,⟨(R u121 Z2944 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 Z741 111),Z4097,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z4912,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u112 (R u111 Z2434 111) 112),Z5816,(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3209,Z6913,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z6970 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u112 Z793 112),Z4149,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1594,Z4946,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5958,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3574,Z7179,Z228⟩,⟨(R u53 Z1033 53),Z4545,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1851 68),Z5151,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z6238,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3786,Z7425,Z440⟩,⟨Z1180,Z4705,Z1180,Z1180⟩,⟨(R (R Z2056 u38 38) u48 48),Z5369,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,⟨Z2871,Z6498,Z2871,Z2871⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4011 u78 78),(R (R (R Z7753 u30 30) u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨(R u27 Z1358 27),(R Z4820 u78 78),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u111 Z2226 111),Z5723,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3010 57),Z6770,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3413,Z7053,(R u68 (R u65 Z65 65) 68)⟩,⟨Z895,(R Z4222 u109 109),Z895,Z895⟩,⟨(R (R u32 Z1631 32) u64 64),Z5007,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2585,(R (R Z6028 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨Z315,Z3619,(R (R Z7226 u64 64) u128 128),Z315⟩,⟨Z1095,Z4574,Z1095,Z1095⟩,⟨(R u117 Z1913 117),Z5183,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R Z6310 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u27 Z499 27),Z3832,(R (R Z7488 u64 64) u128 128),(R u27 Z499 27)⟩,⟨Z1221,(R Z4735 u78 78),Z1221,Z1221⟩,⟨(R u57 Z2089 57),Z5407,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2909 u128 128),(R (R (R Z6568 u30 30) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4034 u78 78),(R (R Z7802 u64 64) u128 128),(R Z675 u30 30)⟩,⟨Z1464,(R Z4863 u78 78),Z1464,Z1464⟩,⟨(R u124 Z2271 124),Z5756,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3093 124),Z6797,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3460,Z7074,(R u4 Z157 4)⟩,⟨Z950,(R Z4281 u109 109),Z950,Z950⟩,⟨(R u102 Z1743 102),(R Z5030 u109 109),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2648,(R (R Z6100 u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z346 4),Z3691,(R Z7297 u30 30),(R u4 Z346 4)⟩,⟨Z1119,Z4617,Z1119,Z1119⟩,⟨(R u102 Z1973 102),Z5258,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2781 117),Z6368,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3878,Z7586,(R u4 Z557 4)⟩,⟨(R u121 Z1279 121),(R Z4759 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2149,Z5547,Z2149,Z2149⟩,⟨(R u121 Z2932 121),Z6654,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4060,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1499,(R Z4890 u78 78),Z1499,Z1499⟩,⟨Z2348,(R Z5791 u109 109),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6873 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3500,(R Z7128 u30 30),(R u68 Z173 68)⟩,⟨(R u4 Z989 4),Z4402,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z5067,Z1814,Z1814⟩,⟨(R Z2692 u60 60),Z6170,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z387,Z3729,(R (R (R Z7361 u30 30) u64 64) u128 128),Z387⟩,⟨Z1155,(R Z4647 u109 109),Z1155,Z1155⟩,⟨Z2010,(R Z5288 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2819 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z595,(R Z3978 u78 78),(R (R Z7681 u64 64) u128 128),Z595⟩,⟨Z1328,(R Z4782 u78 78),Z1328,Z1328⟩,⟨Z2187,Z5576,Z2187,Z2187⟩,⟨(R u57 Z2952 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z745,Z4102,Z745,Z745⟩,⟨(R u32 (R u27 Z1558 27) 32),Z4917,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u111 Z2445 111),(R Z5827 u109 109),(R u111 Z2445 111),(R u111 Z2445 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6923,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39299 ok39299)
