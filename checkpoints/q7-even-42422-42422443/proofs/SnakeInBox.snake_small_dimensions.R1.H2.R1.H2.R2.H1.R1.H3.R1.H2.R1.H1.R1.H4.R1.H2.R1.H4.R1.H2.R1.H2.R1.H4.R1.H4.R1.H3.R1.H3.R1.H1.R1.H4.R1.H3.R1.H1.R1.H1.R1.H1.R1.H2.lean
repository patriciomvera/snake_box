import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342673) (lf 114362363281476) (lf 90117)) (node (lf 10846892702916925472774) (lf 1080966172666970140) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 9150548944137946316878) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 720652913172807692) (lf 2056395) (lf 2056395))) (node (node (lf 1646737) (lf 138547391594503) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 1080962874132037676) (lf 131403519221927) (lf 131403519221927)) (node (lf 123709085573325) (lf 9298276031209849946212) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023669) (lf 107761669537806) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 927840484519739397) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 9371873826633658515502) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804653068439) (lf 15234940950) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905573990584) (lf 14765178902) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 18143888236557) (lf 16644087928) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 9298239976024551850036) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 124807187071036) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277083) (lf 118758262374436) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335429) (lf 3359079) (lf 14899871824) (lf 1335429)) (node (lf 3288670245) (lf 1035941170838618140) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 9371981930616901648462) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 7969840193544191967244) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476885643) (lf 125353386082332) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 1144026463994478636) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609772716176) (lf 1022408384273760268) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 693635713455046676) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 1144013270325116980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16711622825) (lf 8855473078959908634670) (lf 16711622825) (lf 16711622825)) (node (lf 12691900407449987383320) (lf 1022418281220735008) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1139548160517701820) (lf 120956614328346) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10805764239) (lf 1135030260460388448) (lf 10805764239) (lf 10805764239)) (node (lf 47834058006599) (lf 9150548933142830039098) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008066820260004) (lf 13959651408) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391789) (lf 101166881374256) (lf 3391789) (lf 3391789)))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 16912449564) (lf 3959808043) (lf 3959808043)) (node (lf 122609573945543) (lf 9372026971011221946454) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114734831) (lf 14899314700) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961593089371192508422) (lf 123154228576300) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 17046683692) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 1022407284896333838) (lf 14564237461) (lf 14564237461)) (node (lf 2007221) (lf 828743702276407316) (lf 2007221) (lf 2007221))) (node (node (lf 14429642899) (lf 1144026464464650316) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 8855355988668131672116) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 1022418281489170468) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 103364830920736) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164750401552) (lf 1117019159478976519) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486430125394151096454) (lf 9372080998813587701818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 5460875833932270125068) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 114361557975096) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3416479) (lf 598023) (lf 598023)) (node (lf 90673421184014633310388236) (lf 1144040757645852700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125265038) (lf 136355548954736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 999890386271125518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 963865986829303854) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 98967723868206) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419557713690646) (lf 1022431474555158548) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2023655) (lf 14899380244) (lf 2023655) (lf 2023655))) (node (node (lf 14563877015) (lf 1026938371710943318) (lf 14563877015) (lf 14563877015)) (node (lf 174826577149998) (lf 125356405981236) (lf 174826577149998) (lf 174826577149998)) (node (lf 193520556769360) (lf 1022431476434206768) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260687) (lf 6936768495413189017636) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 139646432804892) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 8412724216084984234060) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 666609717644263436) (lf 892971) (lf 892971)) (node (lf 3342661) (lf 122058408001596) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3277145) (lf 14765555780) (lf 155655)) (node (lf 11745435815) (lf 927853678659469340) (lf 11745435815) (lf 11745435815)) (node (lf 100344827885064449117683724) (lf 126457662455886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 999889286625263628) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 102263507337244) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953480082866342) (lf 963872580610506796) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132506252353743) (lf 9372026979807314968678) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007219) (lf 118756785979406) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 963869285229969460) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 8486466139891008454702) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 1022420479841370138) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 7674566195271317061658) (lf 2072827) (lf 2072827))) (node (node (lf 33537051025421) (lf 16912449543) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 7600977394952135344186) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 15235317828) (lf 827491) (lf 827491)) (node (lf 3522845) (lf 11006705700) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3506535) (lf 14899937368) (lf 1597575)) (node (lf 7046832169) (lf 14362001436) (lf 7046832169) (lf 7046832169)) (node (lf 8707800064226900869260) (lf 123159664394326) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 936825693676224524) (lf 16980484301) (lf 16980484301))) (node (node (lf 24740957921293) (lf 136347495137287) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 1135020364117164076) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 76972458229772) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 7674566191972782178324) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 1026922978548154426) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 7527109350565335220276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 122060555894810) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14966546583) (lf 1080989263820882020) (lf 14966546583) (lf 14966546583)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 124809066119256) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 11811668016) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1080987063388209180) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 136354475212896) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 666610817155891214) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892722831) (lf 131950321729580) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 1144039658134208556) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 1022431474152505358) (lf 16443285653) (lf 16443285653)) (node (lf 8121147479) (lf 103364025614356) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 1026933971449659397) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 8265069185507607035956) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 1022435873675477028) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 990906277968871456) (lf 3178761) (lf 3178761))) (node (node (lf 15100813465) (lf 1144050653250650119) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 9150512914241415659596) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 990869992742436876) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 122058139566136) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 1135043453861691420) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 139654620758136) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919390896) (lf 999895883829346318) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 11678048302) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 7600977388355065577518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 15234924564) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 87970996813846) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458905) (lf 1080981567373705302) (lf 12416458905) (lf 12416458905)) (node (lf 12685090977) (lf 138550545711156) (lf 12685090977) (lf 12685090977)) (node (lf 1585320401054597152) (lf 124806381764656) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195157) (lf 990893084097576996) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275619) (lf 927840484519739420) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335817) (lf 8486529206778466173004) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 6493947545257412608012) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260743) (lf 122059078811710) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 118760544075846) (lf 286731)) (node (lf 15503515811) (lf 1080976068271767580) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 139651802185806) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 990888684440387596) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812062219) (lf 229381) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1116994970222805036) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 9298276037806919712880) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 1008905281503756340) (lf 12013723795) (lf 12013723795)) (node (lf 1515701) (lf 125356003328046) (lf 1515701) (lf 1515701)) (node (lf 1777753) (lf 138003474497562) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 90170288537626) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 17046683655) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512800755716) (lf 9150503897146556252218) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892579) (lf 124809469542470) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 101166210285606) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 1117010363385823260) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 139646903238684) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 1080981565829988396) (lf 12550840499) (lf 12550840499)) (node (lf 14832836819) (lf 124809469067276) (lf 14832836819) (lf 14832836819)) (node (lf 16712114405) (lf 6789140490831622602772) (lf 16712114405) (lf 16712114405))) (node (node (lf 10256777027746147745798) (lf 963882479369502796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711950553) (lf 138003474546720) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388959) (lf 7231862355198526914592) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122056529363094) (lf 1117018059967332359) (lf 122056529363094) (lf 122056529363094)) (node (lf 118211393167559) (lf 8855446063959214129210) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 1802339) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 108863462883376) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1035953265466703900) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606491847) (lf 131956697071716) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040714415) (lf 990876589946519566) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 810743599364210734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93091568025198314593337380) (lf 1144040757645852716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098997070428668052) (lf 16845488142) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114800375) (lf 107762072190996) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825410069) (lf 1080977169192976462) (lf 3825410069) (lf 3825410069)) (node (lf 68723570810909) (lf 9150512901047276126260) (lf 68723570810909) (lf 68723570810909)) (node (lf 17114603743) (lf 16845668388) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 122060555943968) (lf 3293449) (lf 3293449))) (node (node (lf 15100813457) (lf 112155286667292) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 8855401037858544992332) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 6051198665889813790732) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244351) (lf 107764756545596) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 11677319212) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 8855473106447699329120) (lf 53331750395977) (lf 53331750395977)) (node (lf 974965) (lf 101164599672846) (lf 974965) (lf 974965))) (node (node (lf 10805715085) (lf 1080959577006932014) (lf 10805715085) (lf 10805715085)) (node (lf 12416606359) (lf 9150503890549486485550) (lf 12416606359) (lf 12416606359)) (node (lf 135804250415303) (lf 1022408384944848918) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643491687329514818043960) (lf 990895282181341206) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 15033475168) (lf 1269787) (lf 1269787)) (node (lf 12617973936) (lf 8486529193584326639668) (lf 12617973936) (lf 12617973936)) (node (lf 123710025179345) (lf 1022425979412856888) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326229) (lf 936838887815757860) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 1080962874132037660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 9372026965513663807564) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 990876589812301836) (lf 1941707) (lf 1941707)) (node (lf 3391821) (lf 120960775290942) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 972891875701358672) (lf 548899)) (node (lf 2751782949) (lf 963883575726948380) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 9371954909019137376334) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 990893082486964236) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 123151744991239) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 963882476215304236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8265082710607389065360) (lf 1022399588180606988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 6493947549655459119124) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 1080962875541815348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 139649654702126) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 16845586458) (lf 66526963769417) (lf 66526963769417)) (node (lf 139104127525053) (lf 101165404979226) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10478020867438799912972) (lf 1026943869403299936) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15369576645) (lf 8855364999165921312826) (lf 15369576645) (lf 15369576645)) (node (lf 57731139018789) (lf 124809469624400) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227943) (lf 114360350015526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3506539) (lf 1089541) (lf 1089541)) (node (lf 828759099802173604) (lf 15301640220) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12322920481182758551566) (lf 9298167937122211463254) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735119) (lf 118756651761676) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159649513604) (lf 112159112134700) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466531) (lf 15301640236) (lf 1466531) (lf 1466531)) (node (lf 14832836805) (lf 16845471756) (lf 14832836805) (lf 14832836805)) (node (lf 2072821) (lf 7674638249566820237332) (lf 2072821) (lf 2072821))) (node (node (lf 14429659287) (lf 1035940073407561804) (lf 14429659287) (lf 14429659287)) (node (lf 1126003273486385306) (lf 7600977391653600460852) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136904298930377) (lf 15235022880) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204511707358) (lf 101165807632416) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1318945) (lf 1080990363332509798) (lf 1318945) (lf 1318945)) (node (lf 127007486173379) (lf 9371972912422530613306) (lf 127007486173379) (lf 127007486173379)) (node (lf 1108016365720846502) (lf 1859806) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522869) (lf 14899609648) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 1144039658134208540) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 131956831289446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 7674584203072756809742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 927837185984806919) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 1144050653250650156) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 1022407285298987028) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 118757188632596) (lf 17114783975) (lf 17114783975))) (node (node (lf 5973155865) (lf 1144027563506122759) (lf 5973155865) (lf 5973155865)) (node (lf 139100906021045) (lf 9150548929844295155764) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587343) (lf 124805710676006) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 10738270240) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 126450682658844) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 131955086458956) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 7231790286609372577804) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178821) (lf 118759872987196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1384581) (lf 1089543) (lf 1384581) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 927840484519739436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 101553901283135817486237712) (lf 9298194966416557129828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 122055320649742) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 1135002772535476270) (lf 14027071633) (lf 14027071633)) (node (lf 16577257623) (lf 8265069182209072152622) (lf 16577257623) (lf 16577257623)) (node (lf 122609976631447) (lf 1022435872735952918) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905708437688) (lf 107762206408726) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12550627475) (lf 16107044869) (lf 12550627475) (lf 12550627475)) (node (lf 103366442483872) (lf 8855473082258443518004) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709890961569) (lf 15235219512) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277079) (lf 7969876235535350530084) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 918836583665713180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 8265105228598277226574) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 6936696424625011425292) (lf 1958091) (lf 1958091)) (node (lf 3408207) (lf 852030) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 999917877686108228) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1116994970222805020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 9298122896727891165262) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056363) (lf 87970325725196) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 8925839388) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 1135006070465789996) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178595533) (lf 9372063007504822370404) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056437) (lf 108861181181966) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 927840488210939956) (lf 1812111379) (lf 1812111379)) (node (lf 135251876954262) (lf 117659421818926) (lf 135251876954262) (lf 135251876954262)) (node (lf 135804116066455) (lf 16845553686) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 14899396630) (lf 1024123) (lf 1024123))) (node (node (lf 33537319477275) (lf 16643981319) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624729795) (lf 9372026952319524274228) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 15235252284) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391773) (lf 120957285761060) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597573) (lf 3408231) (lf 13959495760) (lf 1597573)) (node (lf 3825541157) (lf 1080977167783411740) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 9298239990318203011150) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177933) (lf 990895281510252556) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624369291) (lf 126452897726492) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 963883575726948396) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 84672327663636) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182728842672787832836) (lf 918836587491065914) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 9298194936729743179822) (lf 16711622809) (lf 16711622809)) (node (lf 15101272279) (lf 1022420480244023328) (lf 15101272279) (lf 15101272279)) (node (lf 9335178535360133824700) (lf 10335272986) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966595735) (lf 1144037459580928096) (lf 14966595735) (lf 14966595735)) (node (lf 56630687899719) (lf 123157785346106) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 16846028880) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440941) (lf 846773493948710960) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155205) (lf 3457393) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 17046683676) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 125359358771296) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 9396092940) (lf 16175194319) (lf 16175194319))) (node (node (lf 81605370723237347941498886) (lf 123154362794028) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638579237) (lf 1080987063388209196) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449493) (lf 1022413881966198798) (lf 16443449493) (lf 16443449493)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 1761431) (lf 963883578881130574) (lf 1761431) (lf 1761431)) (node (lf 33539064504349) (lf 9150503893848021368884) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229)) (node (lf 3416479) (lf 10737926176) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455625232) (lf 1135033558861054054) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466154191170060422) (lf 7896134317226884448332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 5903597691702104670220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 118759604551736) (lf 3309881) (lf 3309881)))) (node (node (node (lf 139269) (lf 3441021) (lf 139269) (lf 139269)) (node (lf 90673421238059478307651596) (lf 1117024657037197340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057660081) (lf 747675610448707598) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 11677319173) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 7600896323561772761134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 1022435872601735188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 9932963860) (lf 2023639) (lf 2023639))) (node (node (lf 10805780629) (lf 1026938371845161046) (lf 10805780629) (lf 10805780629)) (node (lf 174830805049402) (lf 126455917625396) (lf 174830805049402) (lf 174830805049402)) (node (lf 193520556769312) (lf 936845487771353136) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293455) (lf 7674638258362913259556) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 11677319196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 8855446073854818779212) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 81373255860236) (lf 909387) (lf 909387)) (node (lf 3162439) (lf 14899707964) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3342681) (lf 14899773508) (lf 286727)) (node (lf 15503532199) (lf 13690830876) (lf 15503532199) (lf 15503532199)) (node (lf 12249124497688531386380) (lf 131955220676686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194661) (lf 738667311682322444) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 113258757996572) (lf 1138699) (lf 1138699)) (node (lf 1071953480082866318) (lf 12482723884) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 123709085573265) (lf 9298276032309361573990) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 14765113358) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 12080021509) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423310975000) (lf 8855401021365870575662) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 9076770979996205891734) (lf 1022425977399590938) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 7969714100451206758426) (lf 2089211) (lf 2089211))) (node (node (lf 18143888187405) (lf 16912539772) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 112162668904506) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 843875) (lf 16845930564) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 999895885439959078) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3228009) (lf 1818844) (lf 1204363)) (node (lf 7046897705) (lf 1008923970718318620) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 125358687682646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 120955674804236) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 136348502523932) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 14362001452) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1022425976460066828) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 990879888884105236) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1080966174076698682) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550600218) (lf 7600896326860307644468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 1022431475360464928) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884832141374) (lf 14765211674) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 14966546575) (lf 1080989263955099748) (lf 14966546575) (lf 14966546575)) (node (lf 98531217785703672605851654) (lf 136351925076026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 15235481688) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178801) (lf 7674728336952530599984) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 1117015860944044060) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 138553498501216) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 136348368306220) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 1080990361923141676) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854691524) (lf 1022435872199081998) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800679) (lf 120956211675156) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 1026933973664432206) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 8412643138097551884340) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321431) (lf 124809469263908) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 999913477223612448) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 1144052852743716988) (lf 1319057) (lf 1319057)) (node (lf 4899528773) (lf 9371873843126332932172) (lf 4899528773) (lf 4899528773)) (node (lf 66527500754985) (lf 78074720927756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473723) (lf 14899675192) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3359103) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 1144050653250650140) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412361) (lf 139654889193596) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919390896) (lf 792711606722494478) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805715087) (lf 1008901983103090734) (lf 10805715087) (lf 10805715087)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1022401787874983958) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164312) (lf 90170020102166) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563942553) (lf 1117010364258517078) (lf 14563942553) (lf 14563942553)) (node (lf 12685025441) (lf 139650057355316) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212121) (lf 15235153968) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227925) (lf 828752498369429540) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 12080021532) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 8855473095452583051340) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 6936669403027247153164) (lf 1958125) (lf 1958125)) (node (lf 3293511) (lf 120960238354494) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 14765572166) (lf 548875)) (node (lf 15503581351) (lf 1117004865827602460) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849485) (lf 8412724217184495861838) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 999895883695128588) (lf 8389501029) (lf 8389501029))) (node (node (lf 9597722763) (lf 1089564) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 1135009369000722476) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353737) (lf 9372081032898448162936) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1026919680013271092) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 131953073193006) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 124809469181978) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756220) (lf 990888685379911706) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020867438799962132) (lf 17046757502) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758931139) (lf 9298077849736501100602) (lf 13758931139) (lf 13758931139)) (node (lf 1859779) (lf 124807858159686) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 103365233573926) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1135024762163740700) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 138552827412566) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210991) (lf 999913475881435148) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017453136398098436) (lf 95666437472300) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170915) (lf 1135024762163740716) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 124803965845516) (lf 14564352197) (lf 14564352197)) (node (lf 2040053) (lf 738671709728833556) (lf 2040053) (lf 2040053))) (node (node (lf 1252047977019793414) (lf 13691297868) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 102816351084699) (lf 8855274923874838855732) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272217) (lf 124809469231136) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678942) (lf 90170691190816) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122056529363086) (lf 1135032459349426276) (lf 122056529363086) (lf 122056529363086)) (node (lf 127007486189767) (lf 9298167921729048674362) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 1859804) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 114361021104176) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 1080989262411497500) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 136354743648356) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 6493974567954688507918) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1187857) (lf 810743599498428462) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 1135039055815114796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269451923604) (lf 1022399588717477908) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130791) (lf 108861583835156) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893717) (lf 1117005966212005966) (lf 5972893717) (lf 5972893717)) (node (lf 68723570745373) (lf 9371873829932193398836) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579599) (lf 1022418281623388198) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 120957017325600) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 113254932512796) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 123158993305676) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 6493920523659648335884) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309887) (lf 108864268189756) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 34637904994319) (lf 1080959575597105196) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192781) (lf 9298240000213807661152) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 990895281644470286) (lf 958563) (lf 958563))) (node (node (lf 11879456909) (lf 1116988373152940037) (lf 11879456909) (lf 11879456909)) (node (lf 12416508055) (lf 9298077843139431333934) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1022418280549646358) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 103364159832086) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 32437539397651) (lf 15033491552) (lf 32437539397651) (lf 32437539397651)) (node (lf 12617973920) (lf 8855464075059188760628) (lf 12617973920) (lf 12617973920)) (node (lf 123710025179297) (lf 1022431476971077688) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162391) (lf 122056797044772) (lf 3162391) (lf 3162391))) (node (node (lf 125906229436579) (lf 1116991671687872540) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980291) (lf 9298276018015710412876) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 693631315408535564) (lf 1941675) (lf 1941675)) (node (lf 3457357) (lf 14496235582) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 118761215164496) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 13825064988) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 9150611994532729618510) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 999900281741705228) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403045515) (lf 125351036682245) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 13690830892) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855378520966094717072) (lf 1022401787203895308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 6936669407425293664276) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1116991672560844852) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 8855446057362144362542) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769369) (lf 1022407286104293408) (lf 66526963769369) (lf 66526963769369)) (node (lf 1139548161054703836) (lf 7969840201240773361690) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805797015) (lf 1035951068658057312) (lf 10805797015) (lf 10805797015)) (node (lf 15369609413) (lf 117660227125306) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280612) (lf 124808529248336) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 14899527718) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106501) (lf 3285391) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 15435874332) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758518798) (lf 9371954913417183887446) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735087) (lf 122060555780108) (lf 8523735087) (lf 8523735087))) (node (node (lf 112159850864772) (lf 113258623778860) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466515) (lf 16107044908) (lf 1466515) (lf 1466515)) (node (lf 16443482329) (lf 1022398488803180558) (lf 16443482329) (lf 16443482329)) (node (lf 16980549813) (lf 990888684977258516) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 1080976069681348684) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 112162266251316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 16845635616) (lf 136904298930329) (lf 136904298930329)) (node (lf 1148555360443678942) (lf 7969840204539308245024) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 53328528777241) (lf 1080990363466727526) (lf 53328528777241) (lf 53328528777241)) (node (lf 127008023044291) (lf 9298239979323086733370) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 2056414) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3178809) (lf 11812012080) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 1080990361923141660) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 136354877866086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 738668411193950222) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 963865983540641797) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 1144052852273938476) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1022418280415428628) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783959) (lf 122060555845652) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 14362386518) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446862) (lf 15235072038) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162383) (lf 747687705076613156) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 131948911886364) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 136353133035596) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 7674512144379207122956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 122060556173372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646725) (lf 125353386082309) (lf 1646725) (lf 1646725)) (node (lf 97318524510375) (lf 963869282075574316) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553901350691461298454544) (lf 9371981942711529554020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 78072305401870) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1144009971790233646) (lf 14027202705) (lf 14027202705)) (node (lf 101167016493206) (lf 8855364992568851546158) (lf 101167016493206) (lf 101167016493206)) (node (lf 118211661586583) (lf 124809334931478) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 108861718052886) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550627467) (lf 16107217008) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 9150620987438333214772) (lf 1597507) (lf 1597507)) (node (lf 123709890896033) (lf 16845832248) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293463) (lf 107763145932836) (lf 3293463) (lf 3293463))) (node (node (lf 1026919682161262724) (lf 12482723868) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 927853687049044106) (lf 8412679181188222074958) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 7674566187574735667212) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 108864805060676) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 972885278631592004) (lf 548869)) (node (lf 10847144904496058220550) (lf 1135009369000722460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 123159127523406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 6936714439023520940044) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 98964972404764) (lf 1646745) (lf 1646745)) (node (lf 96218744414351) (lf 1144013269854748716) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573321) (lf 9372081021903331885156) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 7969930266636251168782) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 927840484519739399) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1022405086678351898) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 10067181590) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 16912449541) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 9372062981116543303732) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 16845865020) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473693) (lf 14765293604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138823) (lf 3424615) (lf 14765719640) (lf 1138823)) (node (lf 7046766629) (lf 1117005965339246620) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132676) (lf 9372026966613175435342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 846753702739410956) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 131950321729564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 13825065004) (lf 16174686353) (lf 16174686353)) (node (lf 5839151171) (lf 1022418279878557708) (lf 5839151171) (lf 5839151171)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 12483338298) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 9298239972726016966702) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 124805307678752) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 114359544709146) (lf 2089087) (lf 2089087))) (node (node (lf 14966595727) (lf 1035953267547095140) (lf 14966595727) (lf 14966595727)) (node (lf 56630151012419) (lf 125356808634426) (lf 56630151012419) (lf 56630151012419)) (node (lf 1099004218327990436) (lf 124809335472216) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457325) (lf 103365904662576) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 1026943867054456860) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 126458870415456) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 7674512145478718750734) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961593105863866925062) (lf 125353251864620) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538930286629) (lf 1135030259721961516) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 1022425976594284558) (lf 14832672917) (lf 14832672917)) (node (lf 8523817079) (lf 990895282047123476) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 963883579015348302) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 9371864822732938641460) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 1022425978070679588) (lf 138553499295948) (lf 138553499295948)) (node (lf 3514795) (lf 107762877497376) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164750401552) (lf 1135039056419192944) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489772093574) (lf 113263388508236) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 6493893502061884063756) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326265) (lf 120958627938360) (lf 3326265) (lf 3326265)))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 90673421238057828838834188) (lf 1135039055815114780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 91268994875406) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5436088337) (lf 11678031918) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 7896044228741662457902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110882003) (lf 124809469132820) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 6789122477532624715798) (lf 2039929) (lf 2039929))) (node (node (lf 12416393365) (lf 1035945571099918422) (lf 12416393365) (lf 12416393365)) (node (lf 174830805049390) (lf 131953475846196) (lf 174830805049390) (lf 174830805049390)) (node (lf 193520556703776) (lf 124809335144496) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326223) (lf 792723701350400036) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 1008901980485435420) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 9298167931624653324364) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 82472767504396) (lf 909355) (lf 909355)) (node (lf 3211591) (lf 12617318460) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 13154189380) (lf 548871)) (node (lf 11745419427) (lf 1008918473160097820) (lf 11745419427) (lf 11745419427)) (node (lf 12249124497688531337228) (lf 136353267253326) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389533805) (lf 90169349013516) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 117656670355484) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082833550) (lf 1008908577555300396) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132505178579145) (lf 9372063008604333998182) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 14899331086) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 9150548926545760272430) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061472918) (lf 1022431474957811738) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 990879889286758426) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 17046683653) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811075) (lf 1022431477910601798) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 792724800862027814) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1802344) (lf 1335435)) (node (lf 11342766245) (lf 1035945568885194780) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 126458199326806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 9395748876) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 138547391594524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 1008923970718318636) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 7852564533) (lf 720657311219318804) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1116994970222804999) (lf 1237015) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 7896044232040197341236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 1022435873407041568) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720444884832075838) (lf 14899429402) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14966513807) (lf 1117018059967332357) (lf 14966513807) (lf 14966513807)) (node (lf 98531217821732469624815622) (lf 138550948364346) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 16846094424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 7969876242132420296752) (lf 3211569) (lf 3211569)))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 837765199679471754) (lf 1135030259721961500) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 139653010145376) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 7305586271203111387150) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 138547391594540) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 1117019159478976556) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679371776148) (lf 124804100063246) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523800663) (lf 122055723302932) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1035941172919189582) (lf 5972893719) (lf 5972893719)) (node (lf 33538661785629) (lf 8486430114392524308532) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862863) (lf 124805576458276) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 114359947362336) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 98959536521244) (lf 15100813457) (lf 15100813457)) (node (lf 5436416071) (lf 117661435084876) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 12348883000) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 26941189349391) (lf 1144052852273938460) (lf 26941189349391) (lf 26941189349391)) (node (lf 62128917192783) (lf 8486529217773582450784) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124760752) (lf 96766553096206) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879456911) (lf 1035923580733145134) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 8265060175009817395246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 1022405086409916438) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466164280) (lf 96767089967126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14564139161) (lf 1117010364392734806) (lf 14564139161) (lf 14564139161)) (node (lf 12416589985) (lf 8855446060660679245876) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212113) (lf 16845766704) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 1008905279020367900) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302231115) (lf 9150621000632472748108) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 7674539165976971395084) (lf 1941731) (lf 1941731)) (node (lf 3342663) (lf 122059749982270) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3473761) (lf 14899789894) (lf 286739)) (node (lf 8486285992611741450374) (lf 1135019264605519900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 8855446074954330406990) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 792710507210866700) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 229383) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 1144016568389681196) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 1022395190134030348) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 82473304375316) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1026919677798285319) (lf 12013756563) (lf 12013756563)) (node (lf 1515689) (lf 136351119769646) (lf 1515689) (lf 1515689)) (node (lf 66526963769431) (lf 124804905369626) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065690684) (lf 96767358402586) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020867438799962124) (lf 1026943867054456837) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15369543875) (lf 113262180548666) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 15235334214) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 11140579366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1144031961552699420) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758551622) (lf 139652339056726) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 114358605185036) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 98964972404780) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170899) (lf 1144031961552699436) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 9396051980) (lf 14564352149) (lf 14564352149)) (node (lf 16712114357) (lf 90169885884436) (lf 16712114357) (lf 16712114357))) (node (node (lf 1252047976952643590) (lf 1026932871938015237) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126003273486450858) (lf 9297996781644673400884) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16711885001) (lf 124805308022816) (lf 16711885001) (lf 16711885001)) (node (lf 140204511772910) (lf 91270202834976) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 122056529330318) (lf 1144039658604183652) (lf 122056529330318) (lf 122056529330318)) (node (lf 127008023060679) (lf 9150611983537613340730) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805189808295) (lf 2056412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424565) (lf 118759067680816) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 1117018059967332380) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405532684431) (lf 138553766936676) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 7674566188674247294990) (lf 1974385) (lf 1974385))) (node (node (lf 1140973581) (lf 918829990421299246) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 1144046255204073516) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854576788) (lf 1022401787740766228) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130775) (lf 999913476418306068) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825475609) (lf 1135020364721520718) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 117659824472116) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 1022425978204897318) (lf 14967038159) (lf 14967038159)) (node (lf 3195149) (lf 14765260832) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 360476) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 125358016593996) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 6936642381429482881036) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 114361826410556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 837768490630152236) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 9372026976508780085344) (lf 53331750395921) (lf 53331750395921)) (node (lf 958515) (lf 846754802251038734) (lf 958515) (lf 958515))) (node (node (lf 14026940557) (lf 1116988374025961518) (lf 14026940557) (lf 14026940557)) (node (lf 16577405079) (lf 7896134300734210031662) (lf 16577405079) (lf 16577405079)) (node (lf 135804250415255) (lf 1022425977131155478) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 120956345892886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 32437539397643) (lf 15301910628) (lf 32437539397643) (lf 32437539397643)) (node (lf 12617908384) (lf 9150611980239078457396) (lf 12617908384) (lf 12617908384)) (node (lf 123710025113761) (lf 1022435875017654328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211543) (lf 11006361636) (lf 3211543) (lf 3211543))) (node (node (lf 810740302977712260) (lf 1135006070465789980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980235) (lf 9372062994310682837068) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 84671790792716) (lf 1958115) (lf 1958115)) (node (lf 3490125) (lf 1802302) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 14765654096) (lf 1138821)) (node (lf 3825541159) (lf 1008919572671741980) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 9371972923417646891086) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 101164465455116) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 125353251864604) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 1008918473160097836) (lf 11879702697) (lf 11879702697)) (node (lf 8855446076609906966672) (lf 1022405085738827788) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 29139004465171) (lf 1116991671687872519) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622745) (lf 9298167915131978907694) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 1022408385615937568) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703804) (lf 990895282449776666) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805797007) (lf 1080987064797626464) (lf 10805797007) (lf 10805797007)) (node (lf 8412634141899923931268) (lf 8412679170193105797178) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 13959454800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 11140923430) (lf 3309863) (lf 3309863)))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 16107044892) (lf 3154485291) (lf 3154485291)) (node (lf 122609573945547) (lf 9150621006130030886998) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 120955675148300) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 117656670355500) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 16643981356) (lf 12550824099) (lf 12550824099)) (node (lf 14832836757) (lf 1022401787338113038) (lf 14832836757) (lf 14832836757)) (node (lf 2007269) (lf 96766955749396) (lf 2007269) (lf 2007269))) (node (node (lf 1237139) (lf 1117004866700378188) (lf 1237139) (lf 1237139)) (node (lf 1126002723126591642) (lf 8265060178308352278580) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9150593986187843141784) (lf 1022408385884373028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162371) (lf 990895282852429856) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777233) (lf 1117019159478976517) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023109831) (lf 9298276008120105762874) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108012517094375590) (lf 1859688) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3211577) (lf 103366441533496) (lf 3211577) (lf 3211577)))) (node (node (node (lf 204807) (lf 3375485) (lf 204807) (lf 204807)) (node (lf 90671650296583557193433100) (lf 1117019159478976540) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781587041621250719886) (lf 138553901154406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 90169483231246) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214731789) (lf 963865986695086126) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 7600869301964008489006) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022420479438716948) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089207) (lf 14765162516) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 14362402902) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 9371909858729212428340) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843297) (lf 1022418282294476848) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 91270471270436) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 136347495268380) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 138552156323916) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 990873291277369356) (lf 909421) (lf 909421)) (node (lf 3227973) (lf 120958896373820) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253521) (lf 126452897726469) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 12080021548) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461164236816) (lf 9298240002412830916708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 9529966606) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135252279705766) (lf 9150512897748741242926) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804653068487) (lf 124809469149206) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521802424) (lf 114359276273686) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 16107044871) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 1022435875286089788) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326231) (lf 114360215797796) (lf 3326231) (lf 3326231))) (node (node (lf 1026919682362613892) (lf 1008908577555300380) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1679437) (lf 8486466157483194499150) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 7969714092754625363980) (lf 1859787) (lf 1859787)) (node (lf 3490127) (lf 7969930296323065118788) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3227993) (lf 118760409858116) (lf 90119)) (node (lf 10847144907794660253702) (lf 1144016568389681180) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12248998395249496195084) (lf 125358150811726) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023323630321834) (lf 7231862344203410636812) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 98965106622492) (lf 1646761) (lf 1646761)) (node (lf 792729753094504590) (lf 918836583665713196) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595529) (lf 9298240003512342544486) (lf 132505178595529) (lf 132505178595529)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 927840488345157684) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 8412679163596036030510) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191327264458147414166) (lf 1022418280818081818) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 6936696432321592819738) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025429) (lf 16912523388) (lf 33537051025429) (lf 33537051025429)) (node (lf 8338874188302428700867) (lf 9372080995515052818484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 114355853721662) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3490077) (lf 14899511332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3457383) (lf 122060287049816) (lf 1204359)) (node (lf 3825606697) (lf 1135020364117164060) (lf 3825606697) (lf 3825606697)) (node (lf 8117504253868195217548) (lf 9372062995410194464846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 103363488743436) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 136348368306204) (lf 1155085) (lf 1155085)) (node (lf 1080961229026295952) (lf 1008919572671741996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761491) (lf 1022420478901846028) (lf 1761491) (lf 1761491)) (node (lf 8121131061) (lf 6936696429023057936404) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836931263069331460) (lf 12483354682) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 34638710399003) (lf 9372026949020989390894) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 1022424878290599968) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884832141422) (lf 118757591285786) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10403111055) (lf 1035953267681312868) (lf 10403111055) (lf 10403111055)) (node (lf 56630687948871) (lf 126456320278586) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 124809469689944) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 122057602351152) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 1035951066443415580) (lf 11745452171) (lf 11745452171)) (node (lf 131406606508239) (lf 131956428636256) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718439) (lf 990873291411587086) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745239183) (lf 126452763508780) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 1080989262411497516) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482261) (lf 936826794463068174) (lf 16443482261) (lf 16443482261)) (node (lf 8121147495) (lf 846758100785922068) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 113261777895476) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162959) (lf 1022431475628900388) (lf 123710025162959) (lf 123710025162959)) (node (lf 3383707) (lf 108862389141536) (lf 3383707) (lf 3383707))) (node (node (lf 1319065) (lf 1144046255673950320) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 8412643151291691417676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642343) (lf 7674485122781442850828) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 14765457464) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 90673421238059478307602444) (lf 1144046255204073500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412365) (lf 138555109113976) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990128) (lf 7674638246268285353998) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5436219409) (lf 11677319175) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 102266258800686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 124804502716436) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 7969714098252183502870) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14563877013) (lf 1080981567239487574) (lf 14563877013) (lf 14563877013)) (node (lf 12685090993) (lf 136351522422836) (lf 12685090993) (lf 12685090993)) (node (lf 1585320401054597152) (lf 124809469362224) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 96768029491236) (lf 3178773) (lf 3178773))) (node (node (lf 29140078338083) (lf 837768490630152220) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564270277) (lf 9371954907919625748556) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 5903651734897633214476) (lf 614443) (lf 614443)) (node (lf 3227975) (lf 120959567183934) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 114362497499206) (lf 155659)) (node (lf 127005338427555) (lf 1035940071326973980) (lf 127005338427555) (lf 127005338427555)) (node (lf 121510062301387) (lf 138552290541646) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 7674638245168773726220) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 117656804573212) (lf 1812045835) (lf 1812045835)) (node (lf 1071952929991475342) (lf 1080966172666970156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353741) (lf 9372081023002843512934) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023635) (lf 9530310670) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 12080021511) (lf 10403111059) (lf 10403111059)) (node (lf 1405189058262794264) (lf 123156980039726) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9076798001593970114710) (lf 1022435873004388378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 87971265249306) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537319477261) (lf 17046741118) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 8855355991966666555450) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 1022435875957178438) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 96768163708966) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1818728) (lf 1597579)) (node (lf 11879653543) (lf 1080981565829988380) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898083468) (lf 131955757547606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 107761535320076) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 138547525812252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482931) (lf 1035945568885194796) (lf 1482931) (lf 1482931)) (node (lf 14430134419) (lf 1022435872064864268) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 87970862596116) (lf 16980582645) (lf 16980582645))) (node (node (lf 1252013892092182534) (lf 1135009369605242938) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916399648923) (lf 102266661453876) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101272265) (lf 124809335013408) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902529086) (lf 10335617050) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87971266216078) (lf 1117018060839911524) (lf 87971266216078) (lf 87971266216078)) (node (lf 98531217821735768226848774) (lf 139650460008506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798886) (lf 15235514472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 107763951239216) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 1144037459110920220) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609439694991) (lf 126459138850916) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 82472901722126) (lf 17114718383) (lf 17114718383))) (node (node (lf 13892968591) (lf 139646903238700) (lf 13892968591) (lf 13892968591)) (node (lf 93089501971846011145191444) (lf 1135033558256893996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854691476) (lf 15234875406) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986798679) (lf 9932619796) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 1035941170838618119) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 8855364995867386429492) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101321423) (lf 15235055652) (lf 15101321423) (lf 15101321423)) (node (lf 3260681) (lf 118757993938976) (lf 3260681) (lf 3260681))) (node (node (lf 1843361) (lf 102258474057756) (lf 1843361) (lf 1843361)) (node (lf 5973286983) (lf 8265105227498765598796) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 5903624713299868942348) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162431) (lf 12616974396) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 963865983540641836) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412305) (lf 8855464099248444571744) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506990543024) (lf 828740403741523982) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14026940559) (lf 1035923580867362862) (lf 14026940559) (lf 14026940559)) (node (lf 12416606375) (lf 8855355985369596788782) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 1022407285433204758) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466033208) (lf 101165136543766) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576596) (lf 1135024762768031830) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442483872) (lf 9298167918430513791028) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025212065) (lf 1022420481854636088) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293461) (lf 103365099356196) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 1026919677798285340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214667) (lf 9298194953222417596492) (lf 5302214667) (lf 5302214667)) (node (lf 2056429) (lf 7969687071156861091852) (lf 2056429) (lf 2056429)) (node (lf 3375437) (lf 13959299134) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 13288407110) (lf 548883)) (node (lf 1384489) (lf 1144026463994478620) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 9298167932724164952142) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 96766418878476) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476770955) (lf 1105948) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 927853678659469356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906966728) (lf 1022398488668962828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 5903651739295679725588) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 1035926879268028468) (lf 14161240211) (lf 14161240211)) (node (lf 1515673) (lf 138550143057966) (lf 1515673) (lf 1515673)) (node (lf 53332287348761) (lf 15234973722) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664395965) (lf 990893083426488346) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10478020865789331144716) (lf 1026943869269082208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840344261) (lf 8265069188806141919290) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1022435876628267088) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 108862791794726) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 15033171996) (lf 12416589993) (lf 12416589993)) (node (lf 100949364581849158054887438) (lf 8855446079352376918102) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927759) (lf 999917873928011788) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 102263507337260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 15033172012) (lf 1532083) (lf 1532083)) (node (lf 14832787605) (lf 15234859020) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 91269397528596) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 1026932874152804428) (lf 1253527) (lf 1253527)) (node (lf 1126003273486450842) (lf 9371783757939645825076) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711884953) (lf 10738229280) (lf 16711884953) (lf 16711884953)) (node (lf 140204511772894) (lf 96767761055776) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 122056126677134) (lf 1144039658738401380) (lf 122056126677134) (lf 122056126677134)) (node (lf 118211393151171) (lf 9298185936127558189114) (lf 118211393151171) (lf 118211393151171)) (node (lf 1108016365720846534) (lf 15235530856) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473717) (lf 14765391920) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1135032458745249820) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491791) (lf 139653278580836) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454063665) (lf 87970459942926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 927837189676056622) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 1135043453861691436) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1022405086275698708) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 114359142055956) (lf 2040055) (lf 2040055))) (node (node (lf 5972959257) (lf 1144027563506122757) (lf 5972959257) (lf 5972959257)) (node (lf 16980091067) (lf 8855401024664405458996) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 1022431475763118118) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 14899478560) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 123151745122332) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 126457528238156) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 666609714825691148) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 990910677894496316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 918833285130780716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 9150621013826612281444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 103363622961166) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1116988373152940039) (lf 11879587985) (lf 11879587985)) (node (lf 12013854871) (lf 113261375242286) (lf 12013854871) (lf 12013854871)) (node (lf 122609976631495) (lf 1022431474689376278) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905708437720) (lf 10066837526) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10404224881745549475850) (lf 15436128358) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12349472928) (lf 9371972909123995729972) (lf 12349472928) (lf 12349472928)) (node (lf 123709890961617) (lf 124806918635576) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227927) (lf 7674728330355460833316) (lf 3227927) (lf 3227927))) (node (node (lf 1026913085091496068) (lf 1144013269854748700) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893198019) (lf 117661569302606) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 6493974566855176880140) (lf 2056431) (lf 2056431)) (node (lf 3359055) (lf 1818686) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 122059750178896) (lf 1204357)) (node (lf 7046766631) (lf 1026933971449659420) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 9150621001731984375886) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 7674692288364302270476) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 125351036682247) (lf 13624270987) (lf 13624270987)) (node (lf 11879702673) (lf 1135019264605519916) (lf 11879702673) (lf 11879702673)) (node (lf 8855446076609906933904) (lf 1022407284762116108) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9224480056518695862450) (lf 990876590349172756) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1135006071070359604) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 9298185929530488422446) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 1022413883174158368) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054572732) (lf 103364428267546) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14966595739) (lf 1135030260326170720) (lf 14966595739) (lf 14966595739)) (node (lf 1630279) (lf 8855401027962940342330) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 15235416144) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375405) (lf 828759095439196208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 16643981340) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 9298239994716249522262) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 14765096972) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448974183116652550) (lf 1089580) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 16912449580) (lf 12550824083) (lf 12550824083)) (node (lf 16443449541) (lf 1022405085873045518) (lf 16443449541) (lf 16443449541)) (node (lf 16443547829) (lf 990893083023835156) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 1135019265209892940) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 8412634130898297126964) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1022413883442593828) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 846764697855688736) (lf 3195139) (lf 3195139))) (node (node (lf 1297054836503805968) (lf 1117019160351539302) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7896134315035445444742) (lf 9372062984415078187066) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 2056296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227961) (lf 122058139222072) (lf 3227961) (lf 3227961)))) (node (node (node (lf 335879) (lf 3391869) (lf 335879) (lf 335879)) (node (lf 90673421238059478307651620) (lf 1135033558256893980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 139653412798566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510795824) (lf 7674593210272011567118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 963865983540641799) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 7896017207143898185774) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022425976996937748) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 122055723646996) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 1008923973335646294) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705583) (lf 123157382692916) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 936845486160740400) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 138546786959388) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 139651667968076) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 999880490532110348) (lf 893003) (lf 893003)) (node (lf 3260741) (lf 14765490236) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384593) (lf 136348368306183) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 1008905279020367916) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858317001) (lf 9372026978707803340900) (lf 114912858317001) (lf 114912858317001)) (node (lf 111830139851395718072385586) (lf 7674728318260832927758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 918833288956182580) (lf 1204243) (lf 1204243)) (node (lf 135252279705750) (lf 9298086850338686091310) (lf 135252279705750) (lf 135252279705750)) (node (lf 122609976533143) (lf 124804636934166) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708208312) (lf 118757322850326) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 18143888236565) (lf 16643981317) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9150666023434607001652) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 138003474776124) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3244315) (lf 999917875538624548) (lf 3244315) (lf 3244315))) (node (node (lf 1368103) (lf 1026922976333217820) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8855401038958056620110) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859755) (lf 990879888347234316) (lf 1859755) (lf 1859755)) (node (lf 3244369) (lf 936856481612562500) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p30463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46ae0e78376a35318ec394c7030e5142ce0a890b2a3370114024919a8f671ecc16883050df1469e35486130e231c0c38851a58b22464a8d1c6d1230546863db919f908a1e928cecf6f1d920b247de519b8a6213328ccc0430092123c2175197830a3412389c7030e2541261209048a32b3abc0c28e02a3271b4c8bd51919e0e07fc1488276a31f3abc85dce03030a3c3a783c63f0ccd37e60f68f668e531c4485d87288ff721143fd4deb8f8e37e40c28f068f8f05fc0c58dea8e8f1d1c3e3518d89ce1a7a40fc2d1103e21143db518b903a21543d151738d6a45ca8c4c5fb0cd545ce0228047055e45ca8c3c2191ab14616122828ea307190439a518186320bf28bfc31906ed45f63599176a2f718fc2dc51798c8a0a84333517786321b5c37c459f8b1e1ac42cf5175908a207a8b9c31905d145c63c881c2a2df18d42d6474d909a1d340355141a28201aa8b6c81d10aa218a8b5c15f011145a627584f30369459e402877390b21dca8b2c53b011145260b49148a2c713744a25161838245368a687768ed3216c3b4515f868a2a328aeca8522b70d1454a51598f1e07128abc299017e1ec44068762a15704040984755a1561d528aac4950111454e02b80590605212642a88490cfd201e4268806a2a31e2c3adc8590eb5453e403914d909a1e3a8a5c85b0ea9452607b80888d071a0c34583190df1451e29b86faa28b14843a7c06b0e9e20228a0d1410e99450e4039141909a1ffa89fc055051d1e564268794936f26d44db8088a27b03bc044513b82da022289cc2a50546022226ac64505151336266868709a941f6385907ca26f1c2c36c86470e6942fe38490bea23317cc2f785eb21b3446439a480390aa200a418c5e90cb2436441848338c6211a42f4883308691ff640c87fca26b402c2cc8f86a26703ec04447cd8fae1f32413c845104d44c62a8873890d717bc2f586dd0e691ca643587c70cf31c143948679065144be3f8912d90c220423fbc86d0fed42e62c590b8a2571b2c31a8726a25309148725127874e16b2892c689057a132c1c98036a1ff091487f471d8c421c72891c61d015641b2890c2b72181447e3c8911d8e9e01aa3dfc84d0f7d20ce41988610ff11f0e40687c2a237188c33251198d220cd288bc62f0e4d444e2a09112a22b1914335511386ae1c7a41bc8370bd11c7e38686b90e3d1cce36d8732a2230e9c80a47438e86217a887c4690cbd443615b90c68e8f1d1c42e8710a2171c341228338a21309143035107819e117a882c39b084943ee87d8802902f1a2434e84ce8e5b1c14396449d893a1fda3a2c745102d41163869044a207092c0bd90e4a203151481550ff86ae414281ec70d2079434630d90d0895712a42558036a1fb050c0d850338e1a40ca286c6e302860c0a283c50d0d1e141a87dc85510e10fe61fc83f7006d43e6382870f218a1c1436586350e5116c62c585b0a1ef164432483bd0dbe16fa87ac22d0b4143b631090eca1e716442ca8214a1db1c341ab90eca1e31d1c41885e8a1df17a442e886d106143b635c871c867b1c3419e50eb87ea0fcc01b50e9904a21c2873c5930b2a00da872c70d056e0cf2871c6cd0e4d1fce42287f2a1c3184423483ed0156102a86fc65b21bb217c430883ea1b740e441e50d990da20f286bc62f21ab1c1439450d38b1e1adc31285a0a1a31c54867c85d21931d1c86450cd819e432e122828aa19321ac39350c78dc6050c17f50c5a17621aa412c8551049430e11e829304ed40ee81d85e8a1730e9c2d8472f8e5e42e413b50c18bf617dc19a45e78bc2179c32f826d08711c9e3828726a17f150435c871aa17b11b42b050bb90da21723d4c8450f5142e63d4884510e542de36b90b586321bf2859c30f00d61f043a7c83b0e9d42c615d869f02260bfa857c37f07810bb6023822d03ae07e2171c2e30d120bb2856c7692157216c3c650a981ba06fa086c10d02161a7a05ac645017602d43118099048e181a853c2af05fd429602282af057604aa851c6e1206d428627284ed0d3d427e0228165011142762c885b30c0d426e0eb81f6a1331b04173509783ba093284ac3df07c21092849c64907e2181a848c05904620222847c10902554236113830aa1170044000822303dd42260848165025542061108011000209540f79081052d13de27e84f70d3d421e1f08441093d42167ac86571e99420e02180b4a1031eb43c9c85b0f25001e0098007000201ac1d487490fc721643f1507f8e161b4483ec64f0e6941ee38486250d6e1c72191c3210646022283cc31906e541de3288462a0eb21b43e35073838e04dc0da5071a0b6158224ec86d101d125e24b8081093941be0a181b6a0db119c1f6840aa0d70edc01b506988ce1592825c61d2095410e35c9042a083162435686172081410e15b870d06ae410c38e506782861422832c58f0b3d418e3bb884d0ebd4186371869ea0bf0c7c173505d856e1a7a82dd039101d41661588334a0af1c2438f50558b1e0e6c2d350538d56186c1a78710a0a31c3415b8334a09f1acc37d504d90de1f2643087c8a09702ac132504985560ca2823c7090e39411615b82450669410e2f98334a08307b42ce503f88ce158281ec2b7066d40ee43088328e731c2c39c503990da21aa81bc5910c96084c2df503587060f1a819c6dd0e7540c61f683a70869) (ReplayFast.packedGroup 6 0x1cda92ec093006d496e30d870e964318ec59052138d56484a92cc6d10d6b1ad418f86faa4af0ac419b50498c7a412292ac24b0671494e1229228a4a30d443558712a23f447c0df524f873e1382926c6a32399417e35a905ea497472c6285249a4922e041a18bbaa4930d441a58b32a48f1a0434490c10e6949169228351069a2b4a922cb8106a62a02921c081073949061c984caa47f0ee401b523d80fa128291dc6510c0d48e6269816b07ce14f291bc63506a6216291ac2b10d3d45061ed822b228211e2919c7430e1d48c630986a90e1d48be124824b095548b604b9082a457219c3c38194a4530d5482c52278db24896323873aa447204440785dd8e8640e438785dd0e4d48861cf85b6a43f4314388521d83b607d290dc37f077d43668e6846721b2219a90cc6470db20f8c2db52178c8e1b642db52159e9a3d1c2198e56a4270d4438852118716483e3ea806aa41b189435b871aa417215437592099032213a1cbc627072e4192903c30505c947a631291e8a40b1acc29a86faa4071d0c4285201891616128ffc6a50b861bb28fec21f0e9947ee0b2812aa3f3091419a51f7821a04aa3d8c74b0f620a6281dd03b205d47d63e7838aa3e714fc2c351f18e7e1d72173c6b505cd47be09891ed8ee61d028f5c6bd20c947a635b9064a20b12041f886270a7e44128f3c6272209479614f829d0111478e3278738a39b186438751cb8c4e1af41cd9064909b119c426518186ae41ea8b7c625217d455e31490468e67193439951498a2a40a2893c6290a861c6a892c4eb0a7943663a28560a1a308cc0fe429b8e961ec414d50c38a2a1baa855c6d120cf193439d5049847a20ba22dc5f908b540ee7e586e9205140c61bf83c290db40ec41147b38d5a1eca430c2bf2249216e06c915690670fb441945e78c7a179a397c7050e5d216638190d0816b010c05a48558d9e449a429c70b21b1213631b90309097103c8e648458b16472a421c6e320cd1f1e0c687c690771c1c8244839809e42aa41bc58b22dd20d611b914890570adc8c048218c66430a195c7070655048601e81208b5b162c2d641f1807e07c20f7c03f03dd0e36020838c871701041c5438f80820e3a058c03b016102b601d80ac815f00ec05740b3807602ca098c04f026104d602781348267013c099412f809e04ba092c03d024902fe02680be8187013406140c1809a0302062c04d0189080e0288202840b0144102420180a20802093c03d024d0e460208390840f01441034123807a048a1d5c05307550eb602983ac8753014c1d443af80a60eba395c7050e5516be2c585ae8f4321843d0478390c21e0a3f8c8610fe1206e430881a903321b4410401b9076006a3efc83b0fbd1e6e41d879a8eb320ec3ac476190761d823f4c83b0fd11f9e426882a8fbb21343ee4799909a1e623bbc84d0eed1dae426876a8faf21343f347b98fae1ee23d3c7d70f4d1e263eb87888feb20643fa478790321e1a417c845106d20b64228842903b215442947b590aa1ed23f0c85510391f563ea87e0901b1f54417480b8faa202a400c7d510011fb63ea87ec8fb7203441647d3901a1f4a3d8c80d0f611e76406879c8e7f216c39f47cf90b61f6a39ec8590e791d4e42c87ce8cff212c33f45e9907217a23a8c8350bd101ae3a9806a8e971d4403547498e9601aa3a0c74900d5006e3a0801a8e7f1cfc00d43298e0e0ca2196c70706591c3e381870e8e2b1c0c38a459b8b12166a2cec5890b39472602d91c8a36f164c8db51a38e16468a8c1c70b230545ee2c8917a9fdb120c7f651b38c4646ca8ccc62323311c76384871ca067193c81947338e161cca8f0c0f3210543d62c790f4a15f016c85750cd8ca243328efc63921c541663869058a13708b484d5089808a4222847c045211d477604a9082842b016410a43c380b60f0a1e3c05b078d0f0602d83c0877f016c1df43c580b60f1281ac05b20691cde38587368e6b1c2c39a473b8e161cea0fbc04703ed02e602180b883c716540f143878b260e1a095c0450255034602a80d08b7f16442df40b7808602da05dc043017516862c785a08b4b163c2d245bd8b2216f22ddc5910b7516e62c885b88b6f16442db41f5808e07d20fec04703f907e602381f883f7011c0fd439d80920e7219ac70d06690cde386833686731c3419c433b8e1a0cea829c70320a5168e2c785a28b4f163c2d347238e121c8a390c7090e411c6e384871aa3831c0c8e0459f8c3e167a879c05921e5476e12c82551c191cf639e801aa3b3027c30351d79f763ed43748fa0870b0f0c2c983850d3d475634f8119239d474e25684af006d47467a08fd50abe3f628e7c5ff0bfa029487351cd887a15b424c51cb8c6a16ba8e4c3830781471e342868d0ded464e2c882132325471630b81ed04bd470e15b850ca3831c1463551bf87da119c21c51478d66451a833c54b20cd3e5673e82711f2946f678a81811c2d46ee761817f1e3146e636a86b30a4e1bea591c63b0c6a2c8a380c4a709a11bfe37f86810e0146de1f183e7070d459629c9164a36b05fc0c58df09fdb190c1f8845e9fd33b6c0c58e3a9cf339e47f684331fd115fe2c3819f0afd46ce32184830cd546c635985350ded1d1e3818746a35f09048d451ad8dae46028d4c35f235144b61ae83708f4b21143d2825e8ad315a442fd12d10bd)) (q (ReplayFast.packedGroup 6 0x12d43b744c980a63a0c0288e65070a3a3c2da815f19a2333c34486bd05e60bb47388e5d09923a2425984c30edf3a049ca8e4a870b057c0288e6500a63a0c02b8cd1199e0be417b82f31ce20e1427984fb1d121af41768e5d09923a3a1c2ce7100a239940298e8320623a041c286bd05da397474784c90b323a2448a84c30edd0e160298e83206239c40288e6519a20e1404383e3240a3a249c78e8f1d0239742d2939889931af435993990dd23a0448e84c90edf0b247254503820e04aa0afc0511cca014c7418cd1199e1b0496b887f0a06057c0b08e711d121ba4747450390fe140c3b786c100a239940298e8300ae334466782f905ee0bcc85883850d3e39c42d9820b042212a474783bf0dd23a2425a853d05d2153c023808907f2122c22f487f8a0621fc3b786c100a239940298e8300ae334466782f905ee0bcc8588e7d070a1a7c1098211226e12a447b803713920d7c496817b25c70d5481e45038d8201442818e648edf4e6c0298e831d1e0f8c74482c100a23994004805d00be392c092876f0f860bcc9718e70a7371b040288e6519a2333c17c82f70d3e12dc74553998dd216644d853978fbe20229cac2c90b322452281c2f905e61be227dc4fb0a061a7a96bc4fb0a064b5a9c9c78f03854e460ad815f1c960b24738538f83ae07d2893c6b9224d4e3611785bca7170adc37082fea7130af41248334a70f058c0954ae988e611b4574538582ce423a9c1c6d10e694e0607c80fb06e94dfe07980fb08514df633186610c0d4dee02b8055036d4326864884ea6f308d40fe5377894e4aaa9bac4d10842133a9b9c621248f0d649235287894e4a1a9b8c6d705fd487e90f8726a6df1ae438e466fa27219b633785eb0cd94db6311848f0cc921562c58854a49f04b4927536b8c824a329b4c70f26cf480c375520b8c62162c2e3920a9033206442e536590ca20b432c51598e9a45629b1c6d720b94d862e686eaa6bf1ae4823535d812a0ce2849c59121254176386905ca6b740e489550558d7a41529acc2af26af1b8c17f53558a861c829a9c6eb241216b29a8c6ed269f2074420534d8c4242fa900c63f0cc907260e4852d0b0919fe0f6867f22ea166a0e6c1cd24014d2e1d391df10e61fec21a4843894e210a9a4c70b0dba4b7a82bc35b20ad4d1e317860f08e619629a2c23f06514d0e148865aa6830e6c2cf533f8dc21a7a99ec6b920ad481e439887122ea20742cd86ed03ca481a99dc69105c94ce63068714a6674ccc439481b903620fa961d2c310e14cde2e6859b0dda4cd640d8850908f1e9c4235333905a196a998c60d0e2a278c1a98a70a65f132c34786fca65b1b5c18990a6a65718343875329a1b61c9a993c60d0d561c3a992c39b09a54c8e24b84a101de118a990c0d7037d044e37982f30b71044608981110d3d4c7e04980e921054c7600b800f086603041d4931b8fda1d92107c20f2633192c144531782020492217c5eb0bf210a2213c42f0be2109a98ac4230826181a090c12106161f0c3b7477187960df4091877107154c4e01d80e10e814c4606e803b009e04043a48769261f062c091530d820605fc091530b8aee19aa230c7ed0ef9116e22d8460a613157c8145307810614f2982c0fb09414c0e03e853ca603107425052ff8602128297ec12f002a080297dc6b30da21be297cc6810d1e133a97bc5eb0bf210aa3b8c7d50ee14bd60b5853ca5e7195c81752f1810e01fc24f52ef8b820e3286fc60d21bd4bb61e8874ca5d70abc96352e98dba1cda973c6e10c96084c2dc52e58d761c8a180c411083e181a17dc3010d220bea971c6e9061912ce25984bf0d3d045608a869ea5c3040409152df855e1a7a96ec1db03f14b6e16d812aa5b311141e242f185ea0bc434f52d785ee1a7a96ac44109fe0efa969c095016d4b4604680c1015e1d768a5875ca59f04849538130a5770aec01b40c3811a030a33dd2bb0ebd19e681c90750cf119de3838677105e1f2c43986788cef19dc33d92cda1aa4b2e8268328a0d7474c95a8505027e41aa964c23303f1437e86f870ea58f1b5c17e52c5a23a01ac3bc87ed0262005c1d452c3903a1bb2960c63b161d4afe082812ea57b02440604fad87b20f4c7d652bb8eee04ba95cc3d91b354ade0ea8204a56b474c28452b38d3a1422818c3df20614ac640e8870a55f339c1658d4ca55b186c38a52ab8e1a0adc83042ada18a1c520f3c2ad03ce0b4a954c0f101754a9e3b48774a54b03a405d52a38c7643525e8c46717a14a8615b82fea53f089488e529d8d461c4a945c2b725164a3294dc33706721a442fd87348eb31d643b65299848a0cf294ad11d25294a5e5b68c6f03da2b0a94ac8090a3d4a4e36b86b4a523084c1814b998c321c52173c31305cd2e3e5cc8467171d4a3e326928d8dba1cd2945c5fb06794a260f283890b4d4a1e360869e8e5f18ec397528586ae17cc82852838c921b7c1de85b6a50307b4356859aa4ff0c441579098a4fb0d1441d42e7855e0b9a93dc31124f30d541b950b58dae42d293bc31106e5491e35d9046a2330d5c9239119208d49d636e907ca4e71b1c42452718d760d6c823526f85720852936c319237149ae0f682d0a16b1acc85a52698c26186c5634b419682119c5a752678e861c42932c32f0d3d430639b87390d224302931c62724c31afc832525f8da2) (ReplayFast.packedGroup 6 0x172074c0e927614d563149354a4370f7c90d50af87be42ba84dc047213551be32880cf051d0ad615a946ea9271ac48bb52258aae489289dc2372275524632585baa72f05341be84dd071e4e5c28f548f81ea02eaa46c6bd0b49522e1f084410789522626e81050261017e02f851ca88b1ba418752c58dbe16f2001c05309ba4b149e880032889521e027814d0e9949860fa926103ed521635885a0a3b303b406893cd23b1520e328845ca90308aca3fc1590e991afe84d93ef0d7e0e5aa3ec1590dd21482a3dc0410fba1d34006838aa8f303cc8ee54778592049aa3ac0f5083a4b4aa39c0a30142181aa25c6bd289551c607c84a0a8df0acc01b546d889251ae0778498a8d3190c1f886230c0d508ea11838aa46b1c3491a546787da1012a32d0dd0cbd518e1f083c08cf74af4082867aa6071d6c3b980c1001e04ba146c08126050a1e14685fb050d0e163128384a8ab1b5ca2a505f85620d5482f5461869227f2a2fc2b728a9517618890a6a8b713747e954598d120bfaa2bc0f123b9515618c82fea8a71a8c90f5451a106109aa27c63f0b6d51367818ee1230f04048c352e1828e4b82a25c61f0b410c3618693d3025d045e1df93f50785045608b8114a88f0234a2350558c4e4152a1bc275286d512608590c6a88f035405754458ef204c2a21c3d7223951060ea8200a87f01041e9911ca7374e6c057543d87c60222a1dc09127d950c601d80e50292013ca185393a726316237ac6f30dea0432a1cc05322b14ede07a93b6a86f16ac103543582fe0702a19c2c927b150c688e942f8ef204baa16c053273150ae160830aa85304c4a13c4610759509633d8dcc889705ac225533f8062085415d933ea8474e5c28e5421884202daa0fc0f1016d50760789082a837023c0575161829245840985419829608aca0bc12f061e4f4e3e1877aa30f051c9e99186a82b17c42315413811a035406054118c3e199aa07c3e3077d503625a84c305e1502e1f4857d0a794bb602992eca813007c0138088a80f00740128088a80b013c88f540387d203e424c540187020e729ffc00f015d4ff609586b302194fee36a86d307854fe6029837d24214fde2459164a7eb19242dc530d829e4c329f9c2dd2111048e04b80990c0d002601e81c50f1a1e3c3b4874d0012048a9f8c275017d4fbe116938ea7db10cc06053eb84e202fa9ccc03d27314fa601e815307b24e629f3c37d0b560eaa9f2c54126791f96253850e8897010c0788088887f10fc22586068e670f2c1be83a907161f3c3f245538d461c4222ac5530e65113622684550c0d09f613e82830c0d4f8e26e81308bc3095c0584267806a0ee410a425d84ba1784133514f8382453c28e53e18e964f7e3e1830aa7bb1e7410253db807e053402783dd253d4f66111830aa7af00bc06853d5894e149c35984d0a7a74a9c09153d18fd2447400283a88f8b038c3e253cf893e1264311842ca79b027413e80d0a7970f7c229921aa79309fc10a802d01a14f1e02083d52239373604880be8f8f1f1c6e681831ba9329e653818f0306326a9e2c4dd19fd4f0e04d90e69adf343c2af8d0c99bb33746a08d6f0596336a9e0c0d719914efe34c8685071213429dec147230f04040974b758d1a1a6c1819153027a473a5b8c58f0b222dc45ba85c716e534f669e91871a9907be00a81eea777055c0a78ce2a73344743b681229a134e640df4ca79a12060465353b9a23a1ba49dc52c98b1e16549644b7f81ce03646644b7b96fe2dea66ed3bb19ba0b1466c53bb858e0b246a153b98f820c329dbc41d016d34f6112821f1a794e5606e80e51959292e9ca8a4aa76b0b7c0fc53b39b36157c6d453b1812603429d7c685208d33461f18cd0a75b36642af8da6a757338c2af8ce0a75334ac0bf8d0c99a7337c26e8cd2a74f36f4496c58f0b2224b29d2c57b0e35459e0988cfda2ce1472496c92d19fa4e8e2e385cd14a12dfe2e08b7ea743035488e539fa11e01bc2da450382b6140a9cec75b017d4e6e3aa81c0a7331e2c3b9812e83f3163c2ca81f8a72b163c2c88a470b862912638d39318da173463853938b86171c637485b80a209c442d4d278b32349a9c8c14902614c06029804f19e94b5e05b90b1805604aa744c68d0d3216442c9850b0a1211041e04e7d9b7a36ac3748d7899fb163c2c88a5394b6170c5294cd18b22164c27583c2910f2214443808894c736ac6cf855f1a71297620a83e5073916d602285b493931a3434d82fe925b163c2c8891d94aa298c2e08a5c922b15642ab83e92606127a47bc209047121fe07a93008f8b1d349c9476f81ea12620fcc23503f11d3e6c88da709ba33f2391c22f042916d6084809521cd165e65b818b19d1132607d849e870b1adc391415f8c5e1b1486a405d809e017472741138e9e1472088c74b0f864232030c5eb0be60a2a02fc7e91011017602980511d0639941c285b30b6a132402e86f702261be202ecccf19a2014473280531d060e142da84c902be044402e8e8905ee082c259938f0b490176088859700a239941798e71070a3a3c2d4805d00c2017c37485db101a1f14187411182be014473282f31ce2333c66880531d060e142da84c902223a3c1768e5d0ede3a24374891d27220b240958e4a8edf0144732815f05da39746678cd100a63a0c1c285b509923a3c17b869f0966))) (q (q (ReplayFast.packedGroup 6 0x189493855b7871247a2a85c6db2a1556d62328584a13f0c6c84f52cf82024b3a194c241065132463078c90a9af18c423694d6877b1b7c1de55b386fe0e72ad8c76b25c156be321845cab5b0fa41468498ab5711b432f55a988e6183c32f55a78c5e1962ad2c0dd223d568e3078a9eab4318fc3345167829a459a3cdc6190f35567e2fc842ca5134a2482553618d4a4d825e3c46d08e62f1aabec47316715316352957ca6db188c24783e7298a4db2acec05702724552540d59d15020d0c4ed559d86820d1c4f8559b8a2a1582a59c1cf2965566615091aaab1b123cac655978b8e21521dec3bd0a1d5656321862309061992ac9c62122f1564631c90d4ab1f3b247578183031e3a8c9698de2ab1b188c88a558b8312380aac4c63f0b75561e62c9283181507262a581c90b0a14ac89c55858dbe18fc1da85b6a92b0a84a4a5583869a560611e8293221d55fe7898872aafb1734a55557b8bd64bdc21683e5093d55e611b909eaaef01f41535575876e0e1aab9c2571c7d55c63178639182955be02b8055035d550eaa1815ea4430fb49108434aadb0904aa0524786b241642f99246aad71c1c11f8f1387da3c4aab4c6c5222d559e31790e28bd3185c2f45565854246caab1d47302f9558630582932502462e8c591c4a9e31b84a78555f812a507aaaec2ab05a5556e148830506ed55668e9850aaaaf0d0c1a38a7ea22b0a8488a5555aa3a38e2aa9c2ab0d8a4b32aa8c17f1db14b361af863b04824b32aa7c6110c1e2a72aa6c605051519fe36287050b12173433f554b8c421c82aa4d09b05f5551e157831105f95516123828eaa8721bc3e49344aa8318f41f690f0aa7f06e41bb553d85420a1aa9dc0cf036954e68a68132aa6f186ca9ac63b28a554ce30f9064aa63186ca29552f8c721c9aa96c5c3108953862c594e0aa57170c94045b18c6a16c28d4c349047e186c8d4552986be4a8aa93d04527120852a92c6dd06aa517481e81a92181548e120832c98db173463655218c1620ba9e4c22f27912db611782a6967b2db459e52bb85724aeaa8fcfd91fca1ba47de4b6d96da11a45a4551da91e532433555198db61a7a16bc2d70d3d35f66be9518aa37011c02282eaaa3353d471055178c821ce2a8ac0b92962092c8725513819e0a1a8bdc6e122f554460da81b101360342884c6452211543e343850eaa1b3d5476e818b1c7d542e2ab873686630cc430355098c46120ca675507890654161f88428a0cf15648334de7a8e65362565c1911bcd2b1e56385c3159553fe36d864f29fd540e4168814aa03156491354ff8aae1ceaa7ec049008e169a0a0c141095e0462a7dc6e105f949ce2c592728f731ee443454f98d2a1a64a3454f78d1a0adc872817b22a605e487354f5824602e2a79cb190426317aa78c6490b6d53be1ed874ca9db1b4c2db479b87da20ba2dfc05900b616fa100c2010f361de2643c62d190d53ae0438214a9bf05c4a6f54e983ae08522d7c62d0b8e1b1c2d7539ba2a20702047c08f01ba06049cd54e78b8e1b1c37654e58c4e168aa69c58b29a5519e2349466818f031c07e54e38b1618dc41754e18c6e43c2a6fc54b21f9537604a817ca9b7211c32f54d9822a05f2a6bc60b0b9a19623e9c7d30ef5206e40d8658a9ab08c414354d38d9e2122a68c7e10ea1533e1f8842aa21f02ac30e82629d8b3b14711818b1e793c4e30e882e9d77064479e4c918c62443a643c5c70cb531f66488c7d0b86321a645c5cd1915384675d8f13030a384299bc60b266d53360c6818f1bc1532e09180b6a99303cc05d54c78bd653162fc8424a987411458c54c18c66196aa5fc6d30b713c5e09191e09d7f01ac40084769c333afc78b81851c3152f602d83bb006d52ee15b90c7238652e61188214a96f03d48ee531984264c62948c6e1252131ee2e38c7aa96b015c02a81b4a1eb43d410a54b38a9e033c0d951078ca2441aa58c095017152be878883ca95b3dd412d8e2ca6771a0499d54aba2ea20b42cd82550cb552a61229058a94f184c354859aa94b4b0c0af54a38c42460c3409046a66718bc305815f0b9a4ccaa50c23d2389527e30a858903da08f41a690f10f3e412aa4ed121251946468c891a4a93717ac3408734a6a34d4432d535d81560d3470240978172025c9ae5499869e08f41499053292f47143d3c7a710d145562499154a92b073c1ba534585560d049a25489860a0dc2004c14f001150160a49404a5ff03d497f506b8aaa41aa430c69d10c1000e1e78002a8470f54a1153f987964fe2186c14b06194f4602993d082430544090520b8d9e482a419c60f10654e5e1e79396a88b0564a22548187ba52028b0c10522c14f660a493d8a86f087ca1b533fa1e64cfaa29c6c528a550c60829430a86b0524a1a531d81b64c72988c14926214c860aa9320a69718e49a5547d829a522235fc0470d7d51de1ee947ca8770544a3b540b81b650ea2f0c0df0bc14fb606d93eca7cf0f5c9f353e3829a4f8a9e4c0ed27914c3e0a7930ea5a3035496841c98a9607220e6c54f039947fe36391fea44b1b64912540382d6502a975c57d28050c4e18992ea90ab18dc42a52018c3e480296ac3e125a9030e06a80c2a79b08cc0fb52698c1a49a2422c6cb108920e60a38838906f1b2c41b482b8dae20aa9cec0d905321eae9ce87aaa76303b49e6405d809a) (ReplayFast.packedGroup 6 0x17fc2fa905116fb0d9c3334b77970a2ddc2e18b7c94cf17cc2fd8666897f298453585c714cd0ef606e814f031606fa118c6452195050688191c30462084415b8143252243fca7b910d0dc6454c38691d3255612fc19b833d077a0d9c1b48605035e4c7c06880ef1812050426184c71e5640948168f011eaa38fc80e83dd286208a47db4c098422474c3719559297a00dc2598386897f43fca7b91c30462084437182b722a6474c95595f3028644340bc90892ab252f401b850f033e12fc25d838721d652c460451ff9d9e3af41398e4a98133b747808f552c9638fa118d1c3221a08c4a93835726ee4d6c604910d21fe53dc18295f32a1659845b58ac118be47fc62b5661894e1af49555377a6b63024912950b18d14d6e87f94f70d424dda604d1c3221a0c140ff86e302863024365966126b6598ab30d2252cc2318460491c3221a08c4a93833f18ce599e36586352ccb183490f566198121b2c31a91c3221a08c4a9392252cca59844218c4906ce19b42329071a0e21c9ab30d1c30dc6050c0ff9660accb30248e1910d060a07fc371814326b61b2cb31c6ef2cc314442d8839f2cbf129c285535b98124d6c427513d87d244f2604cc5d2cbe0adc8e1910d0462549c19f922521fe0c143719153028657941b383690e26218c42e881d2072316c36296610aaa59146045661836a1bbc28885070cda03bc1f08088acbf316488691c30462549c19f922518b6596c62e565d9f0e3ee412b8e40acb718bc30694528b6344ac87485b0acb33ccc70182571e6d55663718211297a5562b2bc777026559567aa90250abe4072b29cfb31efa095c71a52258632443287fc2b7244a53fc4c78143252225dc365863521fe261c822833f10b222fab28ccb719d2062c69c5621808a010c0238eb51c1a062c79950ffa1fe489647288bf2be644348e1823121e601dc03a807b244a5934b1088ad069a247ab26c34f06a6221a912d1c3221a5944b26802104620854912898eaca344348e1823121e65882b27c3d723d9593688683190c76261c30d94531301592e0c59186aae7010c0238f852ae63eda830d2bb20c150562f59414a6d31a8c9b45649a04240542198e8ca6970fb49a556479c6a3c940c28ed6ac8b18e4af1564390de1d0c91855bd8c2644ac2e095bd10e5590632185f1087a1992adfc3e307d21162883d10721de56faa5dc3512c511ee61a892510f720b4a1dec1430aaa439415e824b2976474c1de563f80ae016c287563d8dc60ae434f563b89ba3c0ab1cc555036150f602d943cac6f0adc89481a9252142ce43887b510e6467c8ba8617047e0aac1a086ad03da4a0412f82d12c020b4c2ce83d7045242cab1ac35b27c958ce1a4823f06be1ca631d8728ac63186c1a98710aa4304b40ff82faa9b70d3c90f45498a924ba2a44c291067e52223fac60f0c660a4ca6d910e8bd31fd42f450ef87c20f0a31bc6cf0c6d32461498c908e8f1624a9045df8b12184c87791a6881b1d1c1964407881a177c20352cba2ea4a02394c7292c6219d49655631a1aa19c4394562fa26e0852b16c671222d58ae36e86c106b60c44aa382e520f6426ab14c60d0e21589e3888675065917a62c48707047e17a2b12c39503ea523215ec2bd04920cf2b11c2b70d820c441aa82e4a45748ac82956218d724dda85cc35726a918de31b90b8ac3f1b3490f48538c82214ab0ec6192425586e04a8036ac3306c404d81b4ac2f1b04023804505d1585684d85b8abe70abcaf95613a6d6318ab08c6412235583e2e18854ac1b1b241d3863726a5430e36490c2aadb1c1cab6560b8cca199c07d8498ac13181421256079f5e16647b35203a406154ab02c5cd0c660a4c86f494fa5ce253a9a9c5c326a5580e1af9332ac03099406f825ea7bf4f7c3bd55ffa04215f47ab4ae38c7218ec57155fd8a2211942c3411181ce0442958c6c52ad24ac49b04a318d9a28c2396c62f0e5957ee2e08854abf303ec24d523f8c92084422f8459019a48fa1dbc3b70a1d57de1888376a6d31b1c30685c726d157d630685af10321c3aaf9c311218d1f063e0830a8e6f154439b52c38d8a4b0cab44b018c6218cc5804c818b8e1704640504f8a62413aaf8d56908e641c2af7c4592bdb0f8c1e155eb8712132a898d0bf0bd644c2855c559215557a6236860d0ac2217c38755e78aa24ba2af2c137062e0bfa83bc0cf220e41dc24283c2abc71b1439355e182d602241f183e908b512be257817c9087148c42152f7a5ee577e25c842eabbb00b4018817ca0df155483755db819e117297ec7770f324bf2aecc08d017d50d606b943522a23732aebc163211d57561f884830849574e015807d0255574628a90d8a94f15b4900523b848a48ea8b6d4a722da48c2ae2c6232b89573e0809398aa57185ca9551098e1a442275dc18b1d7551161159444a63b0f3498e532183064c82ad0c61f2b41564636695908b631b2c2d855078c46541aa7bc5ff29ed4a0630b9280ab9b188493852078d4a481a40fc617250207b440f53358c46199a8ffc6170b864a0499a91feab97544407681b4ab930d0c1a38a849fd33fa47a855c787d21262ae2c48f0cd5570e0b09510a0af062c96846bb8d76415aa7ec62529f957062e695baa25f44bc2b055bf819e41da972c35b25c956f641695baa69f17349b0934f2b7718c42368658ab73)) (q (ReplayFast.packedGroup 6 0x81606a803b02c603e402683cf1a4a521c67d8cf3276a42446778cf103aa33c43cc8cf5040934960b180f90b1e165410b808900b2335e0fb8d3c93a7164421890af0b1e164c69484331a5634cc1f28a5d177e0e7464e83fd288e1d5c3b58cd7098234b464e80d50076274c69a4cd78d1a17d434c868519ae133c970857119da13bcb4541eb99d636240f58d251a5241ac2c7859307be0e742c89031215e02f42fa85fd08be13fc67691c7084234ba8e3c3fd0bfa17b464e842b288e13143ab95b119ad41ae6948591215e11046994d259b12163c2c98d2507ca2efc1ce83fd20d64b44655506b8b1e164c1f2839d0b2242bc241903107fa2efc05e906b03364b447448527125a32ca692cd89017a17d42fe8d2508ba364c2fa858f0bda16445109683143d34962fa85fd0bda1644857845f19a219948e393a683d733ac05e8d890bea17f42c78591073e07ac692845d1b36288450f85c12d1e288a6d7cc1f2cc2306a692c58f0b260f941ce83fd25a234926a5c1472b9d1d8e3ce87629a4b2efc65b4cfb879e51fa4e9c3d10f32013434c86850a2252042678d21276a346c112948719da0bcc69294371a3907ae1cf8ceb017a17d42fe846508ba07ac6c48d2f09720e7c4e98d2d073e1a3434c8ced0a16137450c49d38b2228842c78a1f0d1a1a1469a92030b86289417986fc83d73624b448d8919d617f41cf85f5017a119422e81eb13a612e40cf868d0d3214140cd874f1431274e2c88a210b1e287c2fa85ed2d0636ba0f5c5fd073e17d405e846508ba362444580490bda473c67d81eb08565a320f5cd89073e17f42fa80bd08ca11744458049239e33ec34686990d0a1a6c34991d501fe036c02684b903d6068c6d341eb8346274c2c78a1f0b2a33949f4821703d607dc6a54cfb873e1a3434c84c1020e142c50c84c51b4a137467d569986921c42b46c6990b1e164c34293c3a7860e72b41c5c10cca288a675cd892d0633acb468d2f0b1e164c210839d010202eab46cc9d15a213146974cebad063624b468db3098a33aab4bce7d18c25a566de95591b3d33ae6c480bd1b66344c67596950bfa29742fa845d0d1a5a5c2b7968aad2f33940c28cb0ad2b344c25c868d0d3214140d1850aad271a348b1c5f50e69344e52e80490bea17f434c869b0b22016c8579031239e117c26284ff023133ae6c48db314ba343425c8d0f017a012434685f50bfa1a6434d86930d0a11746858433098a344c28591d522c633aa689c1a31a255a4626e9166ad1f17d42f68664a0d717fc2fe80a500921a3434c869b0d2616442ca868500b640c48e7813f20d613048ea568d9b125a2607896891b655a2e39a855aad13108405d4bbf8b1e164c1f28bbead075a0c6dc56879b3210cc6c852438b1e164c04a842124865082b42c057021e586ab41c19f1a711d763ae80ac96ef0f8c5bb56818d1a1a6402b805b0a15497602a925cacff09cc9ce567d82ce59ee1f4853c98e3163c2c88c70a1cf041c87356738bda59cab3cc1ad0a1559de1608502aceb1074a4756738d0a1c6ab38c6990d0a132a877c5910b2643ba5e7caad01562f3ab37c3110a05586e2ca85930086586ab36c22f04fe43caa19c78f0f7e0544a19566b8ed24c32b34c09323c1598e06b80e3198532162fa85ed190a199ab30c5c30b82318286ec65b21ba58a28cbc68d0d0a1be289fd19700b217d42ff913f232f1a6c8cb4bc18f1606fa503ca0706a20d0c5e04a0794da0d145034cf599e233fc2d58cf4ac972b544f055618a62471a9cfcd571b19480e9018d28a5734ae41ee83db1b2d4ae695c8da894bb163c2c98a5c9aaf366c2d58d56a40734742d58d349ab736f46ad85ab1b29465e8ad9298a2bb36f46c485991a9d349e6938d34a2b705e40bd90e695ab2b545e08353140d2b561a4834714d907e63428ad503f21c7456cc5f50bda199c19dc33b15b12df6a03908295a3465c564c18b030233520fccad115922b540fc8b7d06220cec9018d8096fb2b445648ad50bfe0c4419d8d8120a245720fccad115aa07e419dc5f50bda2df20fccad1159217fc34d858f1b02592c0fc8d4d22b64e7c19d915d2ac22e1a8aed15d069e0d2459b515b95922b440fc8d4d1b0217fc659825b15b62a14828915aac970c44568520383f24abc5c351a1a4061bb28cbd19719ad32162c88595190908c61508230990b0a8c150821498130a841bb4bbf88320e725bbc5910b2613cc1e14ac995922b465688ad515b31a3434d82a3054243cc17e4ac995922b462f68ad50bea199a564c305190a2b542c78591052231ec188836716ee30245688ac9069e360a568cad90b862e9c8d08ad095b32b645df91a1869e4682647c53f07393216342858f190a164464785c322ee324a693cd271a354ebe2f693aeaac332140f68ada82430b240904ad595aa31ee342917695ab2b5463d8dbc991b18b43188c2085a30aac1a282d09907353c6b58257196d31ee2c88c7b0b9a17046464c7b8b1e164463d8c82aab3195c6b554bd8b1e16549e651a185561ab411f81ed238a468416853c387ce133a644c00f261d2e0e39182fc95ab2b545c14c7f821e4f0a5c1c58f18fe1644644868d0d0a1be463085c31b792b562c78c7f0b22322418c831118c207e45c185c31a9a07b456a537786a2514a9adc3e9093d470e2c79660a21b08f4ab04c098bda) (q (ReplayFast.packedGroup 6 0x7ac5f592a5272900166c48db314ba07ac37e8db31b12297495c8009024e10ac002804b03d6055c182847d0fae0ebc65b874922961dac43d84c519bd21ee52e84c519c233542198cbb035633923ebcd8914ba13142108ce119be10cc9528cba88fb36cc6c48a5d25720024093842b009607ac0ab803d00d61d34400878f0fae32dc2108113228a26c4372847d0caa171c5b847d783d607160c581c48ed70604a0d43af807a00fc01d887b192d012e6aa82f3260100160f581571b122974024858f075e21f44d884770ffe20043b588070a42012c00284c519be00f4986806b1a1601349808c7f198900163eb92ed000a0eac2e189950a7e24d24d8c1eb02ae362452e8d8d00a613746cc8cf70352343445484c519c122a60bf89c090fb362452e81eb0dfb034c5f59395012650821d7c1570a3a20143f186fd01ca038c5f58d8d1ac20ebcb368d568dfb1474404911b27a23632215cd891b6629740f5858f0b22164c85783df206210c41ce84d7098a0ff4210853f0dfa4e5421546fd9b6636242c7859307be0e7421084c514ba07ac9d6855f2756344c656442b82ae147488d880b195a338401d818b113201aa093c1eb02ae36246d98a5d0b1e16442c98d9b2766039409390af07be40c4218839d09ae0ff488d412783d6055c6c48db314ba4ecc0938cb30856366c07292b91b26014c01d9158824f364c02981eb1b1236cc52e8d9b01ca4ecc0ab92b9098a339c01e887c801336246d98a5d257207ac2c7859320d6049c00486fd1b52366c65993b301ca13142108ce7073a00f41ef8d9300a621f6089874916f21da4b42930d1a291bf66c48db3024e00240f5906b14ba4ae42c78593098a1bf46ba8d73194a336c2af80e5084200f41ce83df1ae2014c089874909ba1da4679930d2d0a341a37ecd891b662974262887d024e002434686850dfa07ac83592b9136236cc6c484c514ba07ac4de8d9719c632bc072924311521d24b358d6e937b36cc6c484c514ba07ac0dc86e9137a157c9d58cad0842490c95293a91ade2fac4e0c103273126f66d98d89098a29740f588a9189203945f5853f254a32b243ec68d0d0a1bf42fa858f0bda164401e8be919c652f4374866910f926c66c48db3024e002434686850dfa29742fa858f0bda164402689bd0dd226c44e086652cc126f66578c8f199522a66d981eb1b121d240358769101651dc6718caf261a490c6874127824e08a411582251aba52f46a041279aee089c1118d69297a3532004c9bd03d603746c48db314ba4ae4093842b098a0024673442b83d636240c584c519cd049e6d981eb1b12049c215818b098a336a215cd891b66297409389bd03d6037401d868d0d0a1bf483592b9149650e46b84127937a07ac34686850dfa41ac6c48db314ba4ae4093842b098a338a215c1eb01ba00ec6c4858f0b261ba4624842b098a45140298cde824f26f40f580dd00761a3434286fd20d636246d98a5d2572062c52581270dd222a48ac4127824e363a525c58f0b260f7c1ce853f149526f60f5906b1b1236cc52e92b90b224eb49d989ad275626f46ba822b024e363c81884ff262233e2093c22b03d6062c06e803b0b1e165402987490ed2049ca1d82c103f635224dec1eb1b1236cc52e93b3135a4eac0c593ad01ba00ec83592b90abe35cc11589bd1a26363402987490ed24b840d48cf69a2707ac6c48591206213fc9888cf6937b07ac0c58d891b6629749d680dd014e16446b789bd1b1a42bc2298d12937b040ca1649ad9b1213146d9487d937a59844d6487b993e4ed4652404b8096163c43e85c30b9621ec035487d8096163c2c889a710fa174c03550e780ae439a88dc3d908ee450c28e4ca381c603746514d5580a601446aa506b82ae05546ba4da7842e43cc69e4beda73637325f5c0e527812fa601e803f19b12de66d493c51b252dc62c7859117d62fb42e68be893a716445b889d32cc217345bc4cf1820a459a675d66d1b4d323e21092a483d707ac69c8ccf034a36e2638d5591b792dee2ca859300aa024c01b86990d3606840ce811893a716445bd8b70899f31c4624442b87be323a102c665274d07ae6c48ceb03d6274c2c88d89086242bc34685f50d320814b43842b0982133c0d1850b2d15133e2678591086242bc835956119e141ae2c78593073a17d488d44cf8b2210c48578bbf099e34d6b47892c899f1a348d8442b8d36164421890af2d0e067c34c868d034602f402486930d0a10ac8a991d48857164421890af0d321a1421584cf0d1a163c2c98421073a5a3c5df91b1125910ae2c88431215e10acb434cf1925a2efe6cd84331b2510ae25c85fd0bda163c2c983e7073a10ac0d180f102d60124678868d0d36454a102cd89040a1a6452e8685099e2efc1f280f920d634d28e3c147259d41ae02c8da78d1a1a6c1814d918bea17b41b686669a6b1a6434284cf02d60124678ccf1011133d6046939c99e30c544e44bbf87ca15f45df819b00ae02f402491cf027e05ac34291770a7908166c48bbf017a01241028057020e066c8e742059b1213042c7859307ca0e741fe8bbf01f2164421890af0d1a1a6428582050eae511c6788cb0840b36242608591086242bc1f28bbf009233d41024d259ab62592102cd91196208146d34cf58982164485786990d1a142c1f280f919e315d424f91830ab5) (ReplayFast.packedGroup 6 0xd048c54523808a012429184cc9293183487c49358d6e53f244cc2af0622585a43ec6c1055e546a43dc6e30fc9201e0768b6c90030f7cad947eb81a200bc016809d013e4274a7583c08faf05e415f92988ecb03bc1f0844527ae0f023acc27f089a4f242d991d88dfb00ec02693a08dcf195c1ed87b08afb01fc04190b12105151e06d943e8a4308bc17d44db82923422034d14d037d019625a84c30d3d017e4e4806902d2019402f80d3000a0e2434c86852106523c012802b083a134c265812b07d2427a032c06900be019426d854700862dea23dc47b0009136e032806900be010c2fa869b0b1e17b42ca868516f614849e6836b05d23374332919713a6333406d8d9a88ef17b4342836b208d0196034805f09b6034c23b81630d36163c2ca868500ca04ac29093cd06d60b9226dc06900be136c032854786da14865bf8cc301b6358226dc05f01a611de015908280d3024c346869b00d211dc26d809300be00ac9db8d2e89b7017c03281ae88ef017c04980050712163c2c8859508ee586c032805900b632fc06c8d1f279a349c90189a688ef0014049805f08ee34aca3a810908f70e24342847a88ef024c06d80e7197e33ac68f41eb888211da034cd2b01b6039c65f8d1f2cda0c0a032c0430b2a164c92e405f996e017c06f80d51986024c68f81a51acd017e4e48cb701aa024c02f966d06da32fa02fc9c903d6017c26d90ef012601940348067000a14841b68d2d1a3a480c694837d09ba0eb4a1487eb002a4f72290c9c901260db467644db8d1a1a6426d850a83d732dc06f80e1012634ac1ce8d6080bf32dc0708d9f00be034c1f4852103d6127c6c889c883d7151c65b80df01aa07ac6614547873a14860498d3880bf32dc049805f0a4215f42b88d328a4303846cf405f996e0384346869900be142c284854708ee367a02fccb7012600141c486990d0a1484373875900be1bf467647599a5a15ec6d2405f8aba037c06a809300ca01a40028759197e347c694966d06fa1374901805f07591d6600283890d321a1437ec57b09951b9e65b80e1012634ac373856f1b311b9e00283892ce1148665b80d501c216442c990ef078e33242298d9889b70f84744447da77e00121cec36d1391024e03480d3000a037406b8093073a4e5464a966d1966328423e8cab06fa16ac2908c990eb2326c08284db0dce0eb423093908dcf11f46558005071217f426e8cb1195e11242b883e9097a4f3a26dc39d01ba148464c8069272a035c64a80932cda3284659847d195616ac373800506fa01540698c970dfa137465783e909b51d660d58cb08dfb509c41c46e7800a163c2c88047134a166464f4521873a037406b8c95035a32c21cec0d7073a333a26dd13b139111f6222847688f71a6426944778b22164ca31442b86fa0ea21d7c065025d0e76b34809284030804097409381c60394b318ca31ac2024c9db8d6483d711246b341c5842e08a41128476800b362400284b91b65049e8a5876908f5012e06e930d0eb21daa004c3d122390016002821700120ebc0254009935a001410b80091b1236cc52e92b903d6163c2ca8593024e08942158421073a0f7c0e282f303ee33646a38cef1a8a157c0809690885700140e289ad000a049c1128009042e08a423b806705e610aa23bc58f0b2a07dc69f442b8b22165410a82692cda0ebc66c8c9f19de3304aec906327790ebe2c7859503ed071610b858f0b2a335a093c9ad000a085c0048d891b6629740f5858f0b2a4ecc67381f700ce07ac6c48d3d1b4e3534134822105e635a467f966d277a33343bc94350ec23454aec92431965012e6d482251a9100166c48db3098a001467181eb277600241d7804b1b1236cc52e8d9701ca4ae44548d0f024e490c6574127800a07ac6c48db314ba4eec6718d9701ca0ebc01e8da91b1e4bb43c7812703890ebe09381eb1b1236cc52e80051b2e039400483052572163c2c88593215e0f7c218839d098a14fc1fe84212776338c23b8caf075e062c3ff88990e99049e0028d891b66297495c81eb0b224eb40938caf085640c427f84c519f24c449d5442b8012049c0028caf1b1236cc52e92b9009607ac6c48db314ba4eb46cb80e5098a4eec9d59311115233e40d48d6e824f07ac6c48db314ba00146cb80e500124ae42c78593098a10849dd93ab073a02041ef804b11524b4c6b740059b1236cc52e81eb0dfa07ac002855f001236246d98a5d257210ac02581570b1e164c093803d0e9201ac8a587690fda11f41ce8081136222a46b784db25a632b226dcd8d261e4c4400b8cf7075a0bcc9cf447d9b1236cc52e81eb0abe0ff42108cad031611ee64480ae824f07ac0028d891b66297426293aa816f1d248a5876a800b00246c48db314ba4ae4215804b024e07ac0ab8305000a0ff4262847d016e0ebc3a681130f1e11ec64b8cd319ca06a456481c088f7012c0ab8305075e451408988a91a2e11ec0c58cab09ba32640d48cb088f71b9469a40b79b66362452e92b9001210ac2c9858f000a0ff4262847d0fae0e74040804b024e07ac0ab83050bea17f492192a5016e1174045847b007a22a43a68d0b197a1d7c9f6447b82ae163c66f8cd5197610cca05875f0eca201c3a688010a3a148401f894908f6136c37393368faf012c0f581571b1229744d88ce1007a044a23ecd8914ba))))) (q (q (q (ReplayFast.packedGroup 6 0x40e42ef88dd222d22f646b885d2072177cab3898121fe55a447291731212526445e4981808e41544ba496bac5a4caa4b3c6a319324caa4b0c473203923962ef862f21c625aa443c88711af177c3068893117e0d4c38a4887910e226448648d184a62392443c865233e177c12988e51126560c45f45df8bbe221c48c86ab04a623c431d88d1239a217481c90751386235c49548878bbe45cc63086a30d8a094c478863b11a2433c8e645df97d6094c47288bf1132259c4688619008a01242ef8b7b069e221c36286cd135e4f544b048878c76487a2efc07700ea01e403d964d047a18ec468870500ee01d403c807b234e177c4329175130202ac1ff9041110d26068d38865233e234411e861904ca07b448649678d521aac5bd48dd84a6011402486c50d9a23d49ea88dc91a3234445f491b8c7e53b2394c2410e51234644c917d192a094c46888f1132e18ec8d4885d125640e446bd0ff21c6259a468c8d1069e186c12988d7127a54d446a48d7a0a6217481c80430092541c4c09645069e186c129953511ad234630d825300ee01d403c807b11a2246c31d964d28a5325635186ab12352dee5f5891293870d7c93e499784a623c402391a920a624acb118918930f445c4bbd0c5265525c60a182fa92b71b0418f86f89287233449a88c4925f18bc32d425384a61acc8bb825290f352344d947c5815638323d6c54123351e560ff91a48cff013c6a545d18d524732291c62f2cc9094e02180470a4619fc45f87950d821af41298997136607b42e8892f06821eb41ae8e048f5b02ac45645d1917e1e5412989970d7a19fc4d981ed1302148c0218047115a02ac70496371386170c70542538f2a1b044868253117e1e54360867f06ba148c35e8043008e25d45f4889284a709144c087950d7a1b0435086890a4622fc30e82530aba47e419e833f0e2221944339175233e1e1c0b8803910f224344ba8893250207b4055922b0ba2174c0cb825d029e1f123cac67f130e22fc4c086a30f2a414c94e890d0692494c49247958f2a22fc5bd89810d8a0114024886510c621748ba881d20721bac3768511060a134434e9617121a4a044ba956917d625ea3cac049008e52344c0894312e919fe4c0825316f601140248935269a150426685110cfe232495888c48cff094c5bd89810a46187402480450a821ae426984a3269a24d4b1a911312ea25ec48689250d4a0aac33f452384a6011402180470092148c49e90550a7e1e544d7452384a61eb44998045008600e40118047009201ec82a853f099a109c8cc852308ca15c424089a9077e3904aff902f1dc2402c80a814f01ba175c9fc47ad84a601140218047009224cc29f8795899a109c2b89135205d094e3ca89331302094c3d689438b864b9c4bb47ad92e22dec4c086c504a6256c3d68942933b010c0248e43201a100481147ad92e22dec4c086c504a618544bd895b225625dc10987ac92b71a944389643103a430c45f895b094e26724e9d03f133f416cb22499d90e621c48ba881d0d4a011402492810dd6144426889978d821ae448f493f85424332460c245042651ba3d6c0cf2a79185630a862f0b9a274a129c7ad0f2a2dec38280750086011c024807b118231244d7893d0d7a169c5f5860918c2128412988ca91832dec49f8997126a2fac4cf899d0d46327c460493f96f61eb43ca8075008e012403d8975126a1af42d38beb0c12128464a893f117224ec3518c9fa4b632664b7885c992b1c1402180470092325464c89c504a718bc2398e351efa40046ce865907fe094ca574c998d8a011402486a3249a218c40e86eb2186144426884a712b5325646688c9249a18bc2399364991f18bc30789d388e6196441e896fa07255a23d6c047009252344d7896f1352171c3d6496f8092011ca4689af0f2a24dc4b79593136525be926885d20722dec89587ada5ce26923cac79513021eb431191788f5b011c82a87ac92ab18e490f49478b8e26923d6c97b0b9a25d23cacb7b0f2a26043d6897091770d3ca2947ad808e415489380430092541c3d689d30d461b144a386eb0a2222ec4ba49478d4648cc4284943ac8a251a45dc04720aa274c351804500921c3c8b6886310ba207481c90c32c8a250c45d84a703da134436089028f5b1b140228049133e26cc46689550d4a5914439887122ea207494086eb2186247c288896f0d821c023cac98112f6011c7c480451dc6010c72191270f2a011477180431c8622b4817818503163cbc0cf8f588f2b2dec31786c507fa09a4351860d19124cac86f886304ae037c1108297103a1ebc3d686ed0f2a452c84580b099131a8c16582c923412fae02380490d7a187c2d34b7b96f6263a5f4c1ed26b92dee5f5907f16f6419c03b8045009201ec3408be897d72dec83f898112e22fac4c38c8f00921a3c023948d1911323e647907f00ee0114024807b09a253fc29e4c8f97d6261c83f86810d7a25c44c08c8992ea251c9188865105a184cae0918312f52dee022804920fa478c340868f16f615ac2684beba0fe01dc022804900f61ae483e8be98d1e1b6c29e84d096ff1a742694b7b808a01245b8c6810d1e134a52ecdd51d4e060474d4a4b84b622d2494c929126a24ba4e9c6130c3623123aec08d01aa1d74aec49bd8d4a4d4a4d8c58921e21e7c8e249ad808e0124a724995a502) (ReplayFast.packedGroup 6 0x94c03c82a70c7a0fb403d801f07fa126c0118045008e01242018437110609ac11e88851ac63eac75c8f631abe0b2c7898865059909ae43b8795119209ac466440390ee11a44bd42cd808e01d403d8877003e0ff424d8f630046011475c82cd1ac61e54024840313621c4443c4885808e09cc12b8f709107010c70782731c5110de03a887704a601e4153863d07da01ec00f83fd0936007406880230f2a01140218047009239fc6e38e591c8a399c21c840304ae0b2c16687f924ce2332135c60f00461c0c355870f08d2183c31e83ed00ea01ec43b801f07fa126c396801d04a60344010807910ca21743fd882d0cbe220c21b8cc7073e550490b826b042a397a441c4690c1e09cc1368d872a8121f6302842880ef0a4ca50401f803e21dc94789c7004621f403b89a3119e1e5400f89cb0c1a094c47d863320a6526443289b5105a197c23989ad128121f600f825311f60a4c46740778f2a007c94789cb04a623ec011807700ea010c024807900f621f44a0848107e210a44678627069e08f48299497136d21f600f8877251e271c0118795003e272c12988fb119e221c458402390ee246400f892100ea008c03d888310fa2444442890920ce44dc24f8903077e245c23683a7201d221600f950b124121f643e8883803e1b74490487d803e1cdc4904877a6d61cb23e6c7a720951e563e6887d0f2920ee7d28e1704b63d9a3e6c35b0f291ece0c5817f1bd11eb616289468f471ab49354795921a449c449893512ea010c02388bf126607b43e2472d803e263a382c6c126910b162e685c3137109de310866a82bf185c4d8403986be20ea00fc15f11321e8c01c88d10f9a21dc13b88c91196007c1628357116e0d7c39642c58d5e01d4021804900f6411c7138fd10c5222e42008fd50f5a128200fc01f02be09dc46588d1007222643e68877058a1c1200fc277008a010c0238eb51c1a007c7b781911105007e3d18277003e220a13bc8d1007222643e688770f461ecc11e81ed04ee1e5243bc919052622d23e6c0390f46226403a825300f20a9c02180470f9a22d47b38e1704b63e941ab888511fe150cab947cd80ea00e41298079054e057c02280470f9a232c7b38ebd05920c647d047cd91a200e43d188990f6601d41298079054e011c6fc47b380ea094c03c82a7126a011402180471352231448982931ece3af470b888905923e947d08369113a062c79b415f8f661e8c0af835700f200e449a86c51132234431d825300ea011c15387cd10ee2314489888d1ec20d3444e488d82be1e8c468863b11321b1403c8039126a0d5c3d9807504a60a9c3e68877122623147d28889808a010c12d82cb1ba521de02180470d4a182c2e68f6526a238547d182c514951ece3d987cd807225ea3d9c8d1052622fa0afc6c5113223440af8045008e1f343d98293128622dc45a86a50b9a0d7c1f594a5058a0b1c75947cd8d8a00e4468892b12320fac1a188a48f67226401c88d102be094c03a8079054e1ecc4a19603116d1ece3d1893511a2057c3d9892912260d7caa147b3808e17349998f6506be07b447e47a38f461ecc01c825300ea011c03c82a71ecd1cb641d87cd10ee1cb2382c3190e091e8e0af8039138a1e8c4684881830a3c521ffc6b107fd1ece0af80470092233444c891f03da21e23d1c29311990ffe02380490b4900e60af888d0072226448f83ff0072057c45680450086011c75a8e0d2c420614788819f1f0d0ffe0f683fe807300e444688d102be010cae682770f46095c7138357110207b43d989289103234402188fd0f670d7c71647a3911a00e413b95cd11a208f40238f6f06ae1e5447e835f1ee91e560238f6f06ae24d4468863b003e2274444879506be0aac33c83eb0d5e1b0c3d9401f86ae010c0238e0d008a3ad400f801d030a05f4788479591a22224aa988a684ef010c02391da8073223401c827706820d34444888d007209dc1a6833f11a2010c02387950e0a40f4a5687a305963d9c706836d1e66053c854878b0ee64ef477582f31eba09d40d38e5c8f47011402180471d6a096c6f14795808a011c16282c71d691c1602280471eda0b2c761427780720cfc43e890c8073057c13b803907ff2fac4d943eb85564b3201cc15f04ee226448f888111a2223411e8045008600e402381ed238a1e8c3f0904125020f5c1f58f671d6a38341b3836b1eda58847998151045656921f5c0471edd09de9b788d10c76223411e8899126a057c1ab83eb122624a41af934505561f2c96687a90d8a1b2c13b89af0f2a26921f5c70511a218ec446823d11320d5c02180470092185c1f588d7110a07b44d88e0d07fe3dea442c8d1047a18ec44288fd118e443a1f5c25300420074446870511a218ec11e88990c420d5c1268709121a185c0218047009207b44d88f671a9e0fac9be842891af234411e863b11fe248c8e288c786be19e43cf488d82be22349b788cc917b18843579046911b057c46695cd0c420cfc468863b116a0d5c45b835f04820aac41d92cd0f961b1436587a9119646444634887a0a61e9cac1472986be1ca22efc4732035057e2ef8253008a012444388d710ba40e444688d52ace24c49ea893d02be0d7c87f8922911b260435488d710ba40e42ef860d11ba223445e8925069646ba446d567008a012444693d52ad2229a46ec8d710ba)) (q (ReplayFast.packedGroup 6 0x96e12d859915712e3e0408087054d2e260248b8f176101260248b8d08da2e22671cf151e4a195c7974ce184b61d7266fc041007e00ec7034cdd8aee571a66dd407281205f2357c6af22ed336624791f299af21d43a2906899ab0d0c1f54cd381d206ba159c2b303ed332e93487149993426c174432b84820d7c195485f8aca217c38a4cc78b824a0226cc6c9104a207493985ad09b21baa661c34d1529330697285eb2c2932c6923911919622daa65fc18d1c0532f615f8179066d32ee35287e1103a166c37681e5060a0b92658d18106ae32c488c8357197a315c6348a43069a32ec9b78c64997b44645604cbb8b9a4434a614cb3847a1fd2658c6af250a411a657c6291c4e523c7ea4cad810a48f2106d1070c0a0fe4106946e995725dcab34ca58c6a2162121c2130485328e220855a964318d43178b2099430b7428147ab84aa03641108273052e42043d54c9f8302136a090c10302413266027947d079e47b24e2c58b074e20ca44ec0e50dde1bac44e91408dcf18c423689c4803317c42fc84130246507a005c00b003201ac3ea838e8b770abc172420184521b9a008c21b25fa1d7c05f800f00220802123c94329a9090e32485bb0772033c14782470486253401b813d252132561b8823305c932261f0844528d531fe275855a97db1b4c8d841f383e643d25f5c22d29d12deeaf29073019a25325bad61912992c0683194129497082c8bd49cbabca24a24e3c6b909a10eee0a190a30426192c94883bb129a032caa2440781561fcc8cf9289080d27162b095030cb127060e581c7011126fe14994c0937300c40fa49b7806a26d6255838693674d8c49d90508f731aac3dc49b18c1a0ab4ab349a58d5626922cec03f0082184c2ce4409807601041f6860f08d210224d7c85521d2477a4d6c0f3054d26a629890b4934b00fc01e83452ab91676354859c9347052c48993d3211905de0828176875f04143ad8773075e373200ec01d21cd267600e913c932f007463f4995803a44fa4c7c01d22b5260600e943c92f700748304975803a48fa337c01d0cdd254e00e95e092a30074ace41c9803a07224a6c01d2575252e00e94f6928f00748aa42b5803a0ad24a1c01d2275250600e93f6927b00745ba493b803a48ba49cc01d256924de00e91d2926b00748f24933803a4752498c01d239d24ae00e9164906b007441a4929803a44e2430c01d10c10fe600e83f8924b007487544ab803a12aa491c01d212100de00e8036811300740444323803a0c8a490ce2704ae3dba1fdc0a307f5247e3859518923349d4b174917803a0fa48994913829604ba488c54f20ed243630b94c488af186c22b4759acda1d62093c0dd024d136e08284da9213014c67d49038d46581247fc6a52c190b3623482cc91fb1c3491d4547809a151a47dc23f132923e630d969891eb1654b1e48f18d5652ea476c6a32be910ae1e5842a900f09fc40348e58432510246ec0d71b99235e36e945c91ab0abcb1544ad895a55d2468c62f1601233e06a95d8919b1b0491a42e58d820b92175c6c105d5232e0278f0291930a741048286918f1b0490348c58c1652aa45fc5f92af51e6e381879a903f1ab440f4003829a000a45cc04127f122de3079466916b0b849f748b3880210da458c353069e27da456d2cb10e5229e8528064914b17ac2f8845c913b055c0aa86ee88af08fc1a49626889f115c227860685d31b041744899803a4aec2864893855e1b8c94340b7807602da446c0d717d922260a8818b286642a21d4ce1d1c861ba471c40138ec21fa406080130751221e110826f288122161be83cb071d220e01d80d50e8121e606e80e51c691f4e09787d306c121de37086e30d1e1a0481883c507c6132a3d6c6e30286142a3cac2fb24de0bfa3b5c0cf0ca24612396c6c50d96316a21bc0dd0ed5100e01e803b1b9d0ffe30586c90a2a4d3a169c6c90a2a4d82168c6310ff611a491042cd87da18c421a411381ce044a162c611047a0a4c12f4265868208fc15581ed0d5a185c432886310ba45d48cf87b520ea410412f960104ca0b44169832d07ae089c0c28151138109ae764818b1c4d094e017803302f901ee04d817c80f300fc94f401f8302007a03ac14d026101262398469172d011e1228288808b007489d86f88087187ca424023803a015c8b540218c4618fc2468664803f00ec06e9404803b2264135872d00461e541298045008e01ec89b80210086007447c88d511da183400f88f50d8e3b8c6448f888043011c02485a52936168a00ec02100f2094c3969137042a00747fc82751f39010e396913700f609ac43b87ad00ea007c4df85c1135d007e396801f10ee010a03ac9390b8224da00ec01d00ea094c00f80d11cf6008403c82530e5a44dc10a801d00ea007c0688023008a011c7318e5b1c9209bc16582c91cd639d41b38e6e80f721dc16683ff13521cb489b82c518c209ac49d801f008701d4021804900f6497c9c185eb0bf210bc216856d093d0b3643b83ff059a26a21ffc26b10ee26b449d42cd90ee1e544e2802322da07b4464426b803e09ac43b895100ea01ec1fe849b0e5a44dc4a682cd07fe254c2e3899c859b007c135894d10ee254403a807b07fa126c4a585c1133909ae03a807b10ee007c1fe849b04a6010c023807904d623c423482a72ca622ca135c07510ee) (ReplayFast.packedGroup 6 0x37ec25d84b10972369434f4dfb88f63ae26f9c8cd1d6500460a5801090fb0a2c030887c9bdb0fd40524c9784da31e45f086a918a51ece3d98e2303023c723d9c1831bfd1d5e3d987570cae325a664ccc92a8d37767128e00992f325c6ee8ea08f673a643d981811ba537760c58df29bb7201c17d47578eae37746ed81811d3937760bf818b1bd91d5e7848dfb030a1d5a6c4c5ed0bfa1092159c2b3213135864928d610eb90b8e9c48cbd1b110ace15982e29aeb4e2401b4ccd83162ec25dfc04f1c51220e4418e891ebe08947cf45cf85ae173a565d1b51d3e06046ee4a5d977e33323e3c7c714ba35d45658e969d331ecc74c4e25a99a38940c58ec69bc3021c9834c9b82aa22e22b4cc7918da18342b48714992f05fc0c08de095a32b4464e8ac99592325c0bf8c9a9d57019416c8eb29bff063c6f84daf9bfe062478649f394d2280c1a289f299a333446a04c139cde0bea5f0c65518f209b463695e91b5d2f1e5e38c13178e11a45f0410d82ce043496d80649c7b3d4c71e818f1fb9398e7568e631d553ab6762818f031a3772731cebb1bfd380679f8ead0322380248ec6551239396e72d8e62976319545d88ce708da282248ed3a312393b061f183c49d7312cc2134a9982fe2a62759c16723ed3a9615782e89b0f37543b34c8d8c5e323247bccff11ee022215fc2bf006d26d66c38c488ebb26d401b426d8b9a171c627425184a209b43ae4a999c8a42b49864a97952e2a741ff8a989917183430895a2990318349b28e9098f332046458c789d231aacb144e7fa59208cc90e869e9bb300f4020803b1bb1173e0fa92dd1cfd0bbe177869f0bfe173a714c0531c51398e7318e9102963a926e8c655167a11b4abe48839d12220a63bc03d007e00ec6e84127824e1e322eac3e32249173e14590f28b93173c2ea85c918ed39d673a822304563e0a758c55901d12dfe3448b7e9d5317ccb044ea78dba1e5274dcb8f1a6614f2749c1df006d396e0a78e5a8f270524a9c81be81670f5c2cc879301653a261148221044e39ec7b547579d5212f47a440ad811a00ec3a680c30eae0a4c05648839cf6220a73fc5950d3d39ee10b938f1b21220e111822b1ec9030e441875b018539d67b482251f8939be02c822f01111f763ee8ec1044a3ac23eec22304563aca3c9c7dd0ead142e3c9850a8fbb1f741c84e0f8456383a735c0e101ca380a726c6551c9a31b66368c489cb3039472c4e678a4a0222731c151029e051c7724d1580aa3452459cf151c2e22cc7d74e5580b20222186c1050619394e729902307a2403a729c3db079a405a6fbc0d501c2399a6e3c233046e0b8a6e2cdc51ca603546fb4dc39b8e395407080db1b8539566fd80d51ca9371e06e80e501ae371a08cc4ab09a604646b04e5f8dae256a72dc15502923a4a72cc0d71d0d31b62e38c6c9c9b361c2e68bc6976b08cc11b82e888af183432f883f0f921d0c8d3962915721a8c22b8bb49b8b037406b8dc4938b08fc4e24e498c1a1a8c86e4af99b0e4082325c64b0b7d2ba632a8ae915f22bb21efc05b07be0222722c14f037d2b362e685c1159902ce12b80b29c5301347264e1b81b2037c6e14bc181821d6c5e04e159dc63814782400980a60022707c3dd2771382e1398d8e934704144d14e078dba0abc17e48a98c4657523efd17905420182006c14f261a22a43b6800d0fbe0e2a702c53d09ae37f641c92a725c137e61f184f302c214f26f5c041242137a626e89649bbf1a5c34582fe9bab1dcc9de4dcf86da0b949e6802d2839325618d8c949b53013c07391ee9b4b17b42fe84289b3710cca058d99a63610aa057c0e10e821d343ad87572826119c0574d979bfa06247854d919b22087411582271f1936467c8821b1f41363e0df9151017d2d7608495628f7b08aca774793835214120f7c22327b21eec3de87730f2607bc0974adf965a2d741af8ade9b1b051c9ef93bc9b13495401b47c794ba063c3e34d8798c211cc2368bc891f71b7c285481f85560d0447d955b103d35d60c381891b9d29766f58a5c802309c40084d73830205fc6f14d71a03a38fc20090089adf39b42198fb09acf372c2198e309acb392c2198ed29ac7088c1138f66907720ec490d1db124122064408e169ac30e4c01b4d5fa18a496a6aec6a32bd1355e1f284a09a5b14e46964cd785aa42224caccd72c8923f64ca88fc9a97183c3f995b70809352636085910dc24b7a132c86522ea099494042d78d820b5a6a3c61b2c65267602a899c9a8b07640fa4cf187b233c22fbc5f70c0211726a0c5fd0bea11721d5c43328164c6c1d54d3f8832523a69ec157229d11e61ed84789a6b09fc8ec499f933e42f2699c0832aed34be32895da9a5b14ec49a91aa9a5705fc77047f5847a11cc3fa4d298abe3c92693caab1576559c5604aa788e62a9a68fc1c702dd345607680889a27037c07180d91bf606946e34c9f9d5e3a8c6f18c9f1d29343eb0c817c9a1b3ce47e1855f1f81342e6ef8e1b05923822684c49701f903ae07580ed06ed341e1f8864908b933fe02b805905f533ee9bd81b7036203ac0444cf99dc205fc7ab41db83b607ea245c19d06e912162458485011133de5e28c07168e2fa45524cefa612408257ccb1b08d22be2675c55b034a2292673c47308ce288a672c1891c812ec65248a0d08d22872553c469154d))) (q (q (ReplayFast.packedGroup 6 0x1494294909d094215549bd808920de11140d080cd0fca1a04345869116e2046420b843f03ba076411c509f8d72483438d84d3280217ac40084589c2b247470a509d87d2425e07c849ea12306bc27781b2a1171a04a875085abe60d727d1cee11f463f2a840c253078141fe815819f06ed2c0671f8edd1d163c045808838a0ef3bb48e38ebca0d703bc9ad50618bfa17d422f48839cf6220a82dc4ed09ea06d281fc70d24c940c6386832f131e1a7a804c1430369382e0468e0a9d6340347588fae9fbb4b447474fc58d661be27d5ce5725a2380a7d1c2c91f0d3e7e81092f31f713e7634b869b1d551d5e3ab8e8a9f331944aa6948290374fec1bf8b708b37206c2cd4f918d7a4c92142c285212d3e3681b949121364cea7c1c07f03ed3dee86b8f77a1b624ba7b8c5930b2217f42fa95ee9ed717ac2f982889e532534a7d4d899fb63ca40c18f50884b362475585ef0c0210927b4ce3b1e5206047a84f65a45a0cf26bfc6cd0e4e43ec2704d119afe060c6884f6387e222942124f6182124e14158817c8fbb140c0d742d7927643920efc05903be358215fc2170fba0b5c96e42b5856a0d7415e82be9d27016c9fa83b91d253d7e994865e9ebb182c3088ab89ca3429417f4e47997a4b8c0954dc99c8e37240c28e509ea748b419c4f039eaa38fc0c08f2a9d373a6c781449b87d2126a7a4ce011e6d3cfe25d94d89e13036c0738e6c9b5f17d425984bb1b5d3b9629f8582809301249744acd959a2ae2656c3e91959038606f80e11f6537de06f8df684d709ac7a04e959ea637fa726d18f1bbb35cc7848ea2893703bc24d4dc59bca062c74a4ccd844608747ae4be197c23712553c18f031a378a54bc577092d24560a781491d2922fe1eb83d11ff515667958edd030a38fa136c07f25e222fa024d6930dba09b438584c31d56154432a917d00920a346f0819f20fa0a9c1ba426d809215648be826d0ad60a348ee426da2fa012432a819f0aa2245454b826d22fa01242ac83e70a7a05b47864a97a2fa1544024828d25a615622b8d275042915662b8865522fa154448a8559051a22fc94645718aa219548be8049033e44dc6668aa70ae215641298f3f097247a47728f491d76393454b835b1bb9333632a917d0092067c2a2857119993d4e753818b1d713d267ac8e4d1e993cfe35c920d0e3617ac39a868f27862dc274dcd631f992a9e2a8917d0caa15c4553816d0a7a0f9c88c85451d422dc483e8e9a954f012489b81a922fa37845534dcb81ae03746e54f33a30e3af2666c55919993c4e0c58e169e1b51e41bb4eef9e9a3aee71a818b1dad33367aa8e3f203a333476e40498aa20122758c65720013a5e0bf818d1e3d1d563aa84369d0f051c0a88eee9c4b0fc4a414e1b9d0e3eea64fcdff19c638940bf8e96983759f4260842692671a1434d869912652f860718e1a8f570e6c313937e8ee3327c78590ba85e306140c38e2684db531c5b88734809319548be891500923c34024865522fa44dc8e585591d820bc43d589151d8a0a3489383fd0a223ac41b9894307ce09b47718f2f1eb2405c806814f020605fc3b8426d84da24745f08c7918da3a24354846d18353ac68be87ab03460db46f08c97a26e2a9a3d5c65522fa24540248f0d24ea1b74024865522fa44dc8e582f11bc22454b4a828d0ab2449c38585110e6a22fc758837506e23aec1f394c7096212ec34f831125ba325c3d58fe51dc60b2c7c447ab992e3f947dd8ff91d1e1eac7c44f0d898212f4a63928c85e31b741784f0b993e05fc784c18b1be9012e7218ee31eb2012c7974f039f9a3eec8119017201a3c140a580e711710bc6024917d1e0641f432a89151bc20a3439a82f1054e0dda45fd5df117d0bc62fa870b02da14f41f3842f298e3ac425d84b105e13c0e6f08ebb03460da490c8aa69d8f3c1477686571df93a1e7c785ab1f6136be2f5959e80233ecc7cc8fc11dfa3a1c06c801095970c7c172486b808200fc7bb4757a5a238fa024c0490ad612ec3ab886a8093154456587570caa15c42ac929b1fea3f7c795901d064e0122565c5310a6a14dc3ab9079159603dc1b68e6f03460bea565c6552156125c75047b38f6636bc79e4931805e57b2435c54510d6411a3abcacb22fa1d5c2a8836706d6059c29e92191d8a378425a94c9126206b45534931835e140c08389310e093ab62618eaa9d4f385c72186571c692b2e3ab865522fa15c4b4a84c30e161b747554aa7a4ea3a9a3abc757159645f42b586551d592a5e32a89b51ba239345e38049103e2a9c54b4ec580e601bc29e47579d8e2b2c762917d0ad619542b884b90ab237fc8f48f03254a1d5c89b8ee49e0719548be8acb0ae25a5476384b109761c2c1bb82f185e206ba763cacb22fa15ac76284b9051a19542b88ebb2432156467191e901763b1c772cbb1123a408a763d6471c9a3b8c0c28e429d733ae475e4ec5959615ac2a24acb8aa22b2a756d2751d352b2e8be86551d5a0dac2b8855929922b2c74c4ebb8ae64bd22b8c3e90ae232b6656853c9d733b8c32b8ed69d5b3ab42b88ea09d5b45f432a828d1d3a3a8680e8fb70cae40b274fd6071f753a761f484a09d332ec480e4e979d7a195c7714e899e9a3b5c0bf8f2495972b2c7aa4e299dba3d540bf8f2a9c4b338c6ff817f1dad380675e817f1e2937fe8428f369bf7) (ReplayFast.packedGroup 6 0xdac98283f108620ff407d846505220cfc288841b082a12f42d18045002a12ec81f81a708c61784315845718f101160b08e6f00ae13d41b380450d120bf208cc1c50232195400783e909920dac2168167071910b600783e9038a03ec737800f06ce0bea1c6ce290aaa51320e2c1190caa13bc27990ad0389078627a90ba838b003c1f481190caa132498280fb038a0d740f082b71ec9078638684f503c20adc25941e187e210b42f990e4838b058473784f52a8d046632a800f07d24c142a18655001e0fa4982841b10fe13241b583fd01f6119419f85110976149c2538529097a39bc02590f7239615a4636891d037a42442aa80cf2ade3c2c3b28dbb09ea04fc0f0869e801f003c0e286552d2a0fa408c887f0b1e16442ca86af06b607ec6de8c831599071608c800f0d1a5a541f484bd0caa21fc63880050b1e1644342833f0a222b241c68dbd196e07141eb89970ad21fb469c49979a024c44674438d8caa5a541f4887f097217d42fe84d709de2ddc4cb932308c60ff484e8d6b1b7a34e46748d95029e0e32564c655001e5a541f4811910fe31c42c78591067e144429384bd193e2b242b48dbc993f163c2c8891d1b792f861648f66910311cc7ee48399f2a09bc1398e648dbf4004399900e8cff3e847768d8d1d79195e1e683aa8bdf3b3c71681851e45173e4408ebc8887082c17d443f8bde1804214440f82da0dda1c5cd2b1e59080e1be83cb07590786207841520d610fc1c380cd03c200da03cc079037d02ce0c58e1c815b3c4c75e40798f161e343b9914b00f2511c8758e4e80f3378c41c8de4801f046432a833f0a22135c293838b08ca0fa425384b9001e06e484e947108624a0c2aa83fd0836472c2a185691b7e4034399901709e613c42218445036e51cc718400f8232149c1c5800f0caa327c2a28709092e4a0c2188e9d01de034c03f84b9094e12ec1f484bd10fe135c03c84f51bf2173c056867f2cb22b3203cc38b001e195424b85551d3a03bc0da40158ad23d62007c119097214a425384bb0a4e0e2c1f484bd0caa21fc19f84d707fa472c2a18015093e4bc406982030dbe050c03c800f1bca3c147768ef91a06371405985cf1dd5003e32a83e910fe003a101c38b0232149c29484b92396135c0a183e9097a195443f8df700f100561fe83e9097a195443f84650a22135c218928304062f8470586570ad202b4279801484070ff41f484bd0caa21fc22282031bba069c6fbce15002b3714007c00f002937760258ddd1239327e25c91e90a89220e0c58e2e80f301e477446578bc23d621c5c143023212f429485250716149c75c8ec71c0a195c95494b1193d195e08c84bd1d72051c08084d710721dd43b4812505821dcc3bc85290a4a3814027803d09723a9c74a818519c606746fb88831d023ac21c5d0ab07fa046426b8ec71f3e13ac6ff8421097a3ae441c8e531d621dd43e7838b06fa403c80b86571f6137fe7cf8ec70a4e046475385250a5212f475c8dff1c0a067c769c18519c537fe26b8ec71d7220e43b9878b1d4e0ef46ff4eb7a63e47740db4eb59e124472441c36911053a0687387409c6312ec81f8f3e917f20e400987788fdb0da437c42039bfe195483584311f2102c6029874900d61f3c3f68202815b19fc0568e171f623ebc0588e6c8cff390c80b900d01623a3a056cdd9117e08a40568007029e378c7688e4b016310ac046931b0181001e02e874d000e1d043af87e3018210ac74040ad80ba3b4c71880b11d06053c05645e19c863b8c82b8e8e880738c405892d11d050e3645f822901c6014c6ec87410e921f8c3e7900b04070df497783ac81633b4c0c58e3080f3100c0278e031d5e3d6479b8f45028e20e411480df2c9d00560a4804f1d7a385c7dd8faf107203740c583d70ef241dc03c867f05823d9c10f82ed1f1d003e071814907fa195443f800f1c863b8c0c590ee801f038c0a4804f0caa21fc20a8dd907fa08a485490f11bc63b441eb874b0e921d043ce914b0f9e1dcc098800f002a005c05885e1071a0a4c75a85c12136080c75b50f18292013c41c818b0ef2510c71750a981c6052432a887f07fa105485490ef1bc542a611480e3029220e433f877307ae1e2c8548e2ea1df06fc875c78b0f1a1dcc8a593ff0261439ea1f83d72045437608280690261435e8b4845a8eab1d5485450bd89d6365285dcdb51d5942c631394cea15b449c35c84971d3a1c6c0779414a15713bc7cf49bd8d8e26f27cec6891f39344e0738d128147028c0be50a3829204ca4dfc611137d148630695ba850b0c54290421984324ada04ec09d050941860a3931699a33344830507f8dba4a8200cc6010031265e02a8996895b0fdc25640b781ba02da100c0e704013f7660c846917cd08e609190828233046411c836905ba130c260850327e6195484881b10aaa13b48358425254a3a667818e98847304641b482389f233d1c3998f44847308e475086550a4e129c83580ef1d3a4a0c1fe8f91263e049ea86891d1c863d647718127077908e608c83691d4208e4a5b90908473543411c4e0b88624a0c48e8fdd1c8508e65f08ff51c7e3b747aa8fb71d16053c7054119847204642618db51b663aaa837c7092ce63aaa250c1a31f7111ee89380ba882f449c952423989da40aa0ecc5ef0c0210b208cc65520fe0ddc0e58ea108f6)) (q (ReplayFast.packedGroup 6 0x27f64fe903d13fa269c0098fdb14fe27b43609051014224ec9208c1294ff3d447ed94b11c76063c51b49ed96de29fc4f64c9fa4ee0d024fed27713f92f067a88bc1031e0424a6e8e3a93fb269c00983411fc5269e00989a70d5e3124aa583850e4218246268c471886279635285cd0c5e55a49618873060a20b49a1836e915b173445649a78026269c81e8ce7263e1ecc52789fd0ab606b406789e5193d339e4eb8f3d1fae055c78e8e7301ae070c3c5875b19ce4af24d3c1ab002606a467a855b0862269c51b8a7f062216ec9c5836f05f608cca934cf593ae06a44d38ce78862156a53fcb6f06a20d4c53f49d793ae2ece5d98ca386a60d2c5464bb3958a0d1c5d949a79fae3cf40ab8f3d1de239cc06b89a70385327e22484531fd63c847f88ef51fce137467849e586be279263ac3112a9216ea4ebca4d28c2275a61dc6c9187527b64f6834f13ad2dbe5628a4d069a2dba638c6d728bd0d066388341069e457a638cb6f16620d2453f4341958a0d045d94bcba006409c2cc8f7e90c303d4430948e96eb4ac455c4b01808200fc7984013acaa0dd400980fb06e608dcb37802307ca1332009d02b0ab6004c0d784492ca9218691683008027004c0d4902a802740acb2a8b0110c2156c0d58ca308620dcc9c083752af20f245e5801290c3042404a94b102fa4e2460988611ac20e4c19a8ca31d512c06815855b035610c458083fd16ea398c3ab4b75a96e5952580d65516ea156c21881ab19464094780901309ba2c025bacb752ca9304e9c48cbd006d281626e88be94034fbc6a2946e8b6307fc2d840139eaa40947458f012026055c06b81bf09ba004c3c844cb8d1e132a4faca0513ea0d044ef49db940229941a489da8b472ec42d14bcb9fbe2f1e7aa818f1c7d2f067a8818d1db52e067aa818d1db92a065408a0096ef1a04a2c4b3395022a3c1a68b32966f183430889de940f281c59b834b170d27c692489f114ca0d145004b7581ea4b4a2b4c0eb0ad12c9636b8794959b084c17d4ac98d824b7a4d3d3030f15265e06b8bc0931f056470748f59baa1e2a1c3c3e507c20e1a444c317062a0222441c349069e279a376c6c521921bb2440c311211121fe0758c748923184c90f448d89221234044487983524cb23f6c3a718b91dc67668fbf05923dca399c5f10bf219aa397c5ff0d36263c19e4723a63e02e4a47809908bd1c6e54580ab17151b7e7708e4103163d5a2f0c5450972541a0ecc1d9097a3da22e4cf2d1c82061477045bd8d8a1cba2dccecb1e42061471545a399ce28422cbc6210e3515a65f88467184913ce114822104363d6a277c62720c913a680a902f0b563e6a259c3e90cd112b611482271f91116673d8e7488af0fa43364433800a0f5c1e58d928413050c10482fa885b2eec5c083eb1649001e1e58433000d109602a805b08b5100e108803687eb10bc332438d99fe24a21c5cb7505fd02c61f6949e80f309cc67a404b8aaa125a022c1e5290900566ad89a6801f003c02294bd0b1e164419f836706d6465c6de85c9009600546d9404b800a01042c7859109ae353c6bc8d391b7a367c1128155012631b423980b1217a36e200ac655232e144423283e910fe4c1425e91270b1e164464f8597002901161c5855500960e2c0228079224e1ae425385250e36427c2f585f120de13c422c40798caa003c022838b06d612e403c880700aa12b4066889887170e342ab838d0096003c1c586b90a52149427584ed09de139438483670e3617ac67f88f505f616dc49a8722871714441c685270096150c007870909ca1c5c25c91e907ea53242768eab06d601141b3835b1cfe0e2a1fac655136a03ac9588bc6816702cc761438d801e0dac2948525071a13d41fa94b512690fd61b595ca871b003c1b58529094e1494b1f89350286572a1c5ce351e9a3b5c7e088891ef90afe2a28f0284db18046f341e187ea0342075c8811fba11b45e5407ba1463c02025c04b0aaa4404025800f0a5201141b58079250603348f085550a4e129c1f892f708b213cc27881b100f612e421f8e3080f3155486b404b801e0dac1b380450096532403c80eb00aa1494294893501a2026c2a28e9880f3003c02594c906d6011426b916920b607842778545217601e20f0c00f06d64022093c5250a52501a03cce8b202640742198b0080971494007804506ce0dac03c80eb00aa135c02584ef09da13ac0d585270a5224d473780e9239616f409384bd0986130421241279c2a049c73587708097003c1b3836b00f203ac02a83fd0caa149c29489351cde345407480d12b96472c136809b09ea16e402584bd03c1012e025891d03b30e2c8c741c59dc2062c72041279e9a3bf443c8ebb0f2501e609384ed09de003c1b581af28f201e426084bd03b23ab203cc00f06d60114a3c8dc309d613b427784e507fa0d9c26b8e5b038a01e4a8684bb097240fc6ec842f087e3e4436f8de71bf6100c31383cd000e1ccc44182be80f301e47d541c59b86485403c8ebb1aca062c6b34127801e0dac0da800f09ea0dac02281b328f24214386832f1d5a37ea08cc60d28ca4ce2022c529008901ee8e583fd036a049c084908f06aa01ea022c00f07d201141b380fb18250116007865507d24c1489384ef2056003c0b08057122e08cc27a84f3271a0fa408c84ef09d251e40b886550992) (q (ReplayFast.packedGroup 6 0xe147628019081e05e40bd9389006e12ac1fa82a10e66398c9c28167245214f430291b68e670a3476285450bc235842ad8df92a210fd61b7816d0a7a0fa439991b686770e148be8de100320fd438486b90b2e188487684b107e61dc4321836705420cecab1810f267e0bea3b8c01922fa0e141fa90ed2b9a1ae42cb85432bba0fcc1b382a11bc207d412984bd051a477466e855b2a22503c0d38771114a31341af8b0e914b2a345988cd117191dc673c877116910fd68be828d23ba0e1400c840f06aa4e14a8683f3097215142f086230ab622941fa47c58ab60762207d17d051a47742078019183645f414691dd081e0e1400c950d2cfa13040b38d710a7a2f9c5c68be5153a115c6a382a115d9103e8be828d23ba12e41c280190a8a541c2ad8c1887e7115c207853c870b28dc1c2904307e50e168be83f3051a00643e2833f26aa0e145f180bb0f652f8e1f9917d0f8a0cfc1c29355051a006425e80bb0f8d0e168be83f30f8a0cfc9aa828d00324b4c5f18709070a398c9c284b51c7a35246364be3a2fa0a341f987c5067e4d549698019097a32fa3e2d17d07e60a3400c87c5224e2f8c25e8e4d051a11ea5f1c0bb1e052f1e0b385d48f8b0fcc8be828d0032449c96987c50d764e14a8647c59bc25774146912725a61ae462484b9097a09ac1ad871903ea41945e38be315864a5c3e24bc7989a144495891eb18850fce51b8c9f1aca0fcc97189ec87e7359400c917d1d8a0a3464f817b02f20cfc8ee938906e60dd45e380370956250c2a283f3236d359e6b991949acb45f46b28c489837306ca864c9fa2fa312464f8d65989a359461c82ad18e5359694e885d207255a46234c9f80320cfc64f4cbfab1e064465f4d578e1a37ca694cec91e8205fc78f4d0ba37a3cda195c32b2b2133e66258cf586a62ada156c6cd0c5e1c9c1568c4a98331b7c60bc4bd2055305667c8f2c97f338cc76a818b1e952e5e951832ba09a0caa5c0c0ad1e6d2c965c08fde93af12f47ef48a5a96a0fa407d84c90542570c494445d8a6e14d449a438ba96a0e2a00cc019114a500c1b6866d08ee229400c940306da19b41b492f507ce0f8c22e819f207a156c675935f23d60c44a78834118da3f9222ec8a5280600641b6866d08b9229618c8018818701340614019803224c4a01442584e609d47c542c78c86109448d95bf0cdd00660e582c713ae0064592817902f605ac336891b06d60a8c9c48981114a4bd476283e70eb92c969bd816b0cda246c337836b05c633d419b49d7858e006445292f508ae0dac7f1936f13ad246e2f885f90cc9229616381cb114a06740cd816b0cda1f7c151898112362c92452c2c7003205ac9bd85350cdd0b1e16384778092311a163c019058e10940e5917d25ea37844a980cf08ee0dac22e4477971e0dc208bc45b07c63dc412981172bda16cc136c45f0be209b2163c019114a11dc5cb8cbd271205ec5fc92f51d8a0f8c1f38d610eba17c430285f923d60cd482c86911ec216dc1634bf988ee2e5c0cd8c70972f11dc0ce88a5003245f497a8de107c60dc45cb907b267a4d5425e8b8f05664b9c163cc6d203e3b7c7f08fc9058e2cf25cbcc492c9228745fc8c19172e305460b86c92ae20d2c35196648df31a4437c4cf58d3a46da23bc8a5207a22941b8801922fa4bd467a870908ee4d7c99e93550d7217ac2f885f3096246dc5c792a925ce342c0d093c905f5342e9bd81b7051e02944a682f90d3d33d64eb8fe299a302ac68548a586d6006422ecf9f188d006622e80188bef0fe43ae4019803206940b58cd112624bd46f085d507ce229467a935f114a47ac0e58d291c4a17da694c545205a53c46364cf5ac8256ba668c019033e156c024929b188e528cb0889d7177f15147ef45f7854e0dc200cc01908bb45f4a01428b9f32156a00cc1a519ea156c66884310bee0a2c1b5819f034605ac0e58d57003234a462492f5097217541e4845708f62efc675845d23d6151432483fd18da3a3c7718fcd20463eec7828f2f01b600f474389a3060e3afa636cc4918da4e4a156c60d0559355e2fb828b06d6067c0d18d2925ea115c6238eb91d8e206c8c34d29897645da11cc0bb084608e2498c6d71f89206e75c8ed31d4d17de25e828b99ea17dc145855b06d606940b58f990baa0f8c40d8fc48517069467a836b02d624c42ad86511f320a2c2ea86031a5124c6668855a8bef17dc49884c1084e0dac0d1816b1ca21b5c97a84571d4235c45f14d2b9e023f1c7db89a31e5534a636b8eac926333d4498855a9a2b0cf41ae493183463454694816b1f8a17542db89309a2b192469489319f8a37843ca45f799ea0694078855b1a2a130469585f71f8a1b4c9548f6312625142695d4c72551345668a8d298dae1a3c34092389a2b33d468a8fc50bef06942ad8cd101e205ac97a85d507ce33ac2fb8f632995345667a855b034a11449548f6307ce45f497a4cf580920dac62391a308ae4bd2677cdcb01aa395a16bc6b305ae4d8a673c00507123692609c23505f52f0611a81f496df2d9c28a8b5494ff021403e849e934f1acc4d34a459a523c3a4feccef1ead2796048967e934f355c997424d83ba09ec12647218be6462238fc0e501ae3a12009c01313fa269c38f86af1892552c1c287210c1227946c48a3693cb27945e08fda93cb293c52289e51491) (ReplayFast.packedGroup 6 0x3924388886510c6209c416881d09b216bc2d686590222539a166c2cd18c610341668477181e31744d785c718cd11de64686cd0e4e21cc4138c0f18ba57eca498c5485cf1b5c94988a705cd0b362068829059a31843518ba918160d2c31c847728a6314430c91cb17b10b3664682cd174e20cc5ca42cd8c1a1b341a5884723be514c90f887318b61aa43fd83a718a60b348e58bda908f1b341c28c0c906726bc2e38baa905326a400c48238dae073c18c907922fe33fc14e829f12561ad41ae440d881a30d46198c2f173618341a5872910434b9c581440d881a006240ccb6919aa2c5a3fec86f0e864cc23e3c5cd0ee3472c62b440d881a1dc46358bad0d9a1f1c8ef88730f52318c3709547042607fc58b835f10422afa3e3cc230dc2551c31781ff04262bfc1af90d510e61ea44108aa88ee310346358bad0d9a2da466a844fa5ce2c5a206c9a9081a113c5d7844f18ca0d2c2d4860d182231a437095470d4653cc38888650fe61dc23e2c9bf15811dc63b88c57158243843d2d1cb17bd1dc64818ac0889f113c5ca91df17562ea43518976889f1b341a5844f18c21a8c6058639243e186c55d444f86961834394877123be21bc3a1844f26611dc62278af68e672d3c66a8afa881b26a43998baf13521ccc0e792e706962dac6328c1116321aac155860d11e20904432885d081a1fcc0b887711c523c0c2818cd28ee314fc5ef83ed08d255b420581811a6d1cce39984ab1752596c5d5473386961b3439992e70a451cce1a58cd50e5218345b245239626596c58a44ab86a2025e1a58b2e8033025c947809726d60cec50e8a2b149212ac5238019074e1abc6249597224e20a450687fd0599006619d84ab145600642914553ab2e20642a945239492291c50e90b5149a18343188c490d46565c2e38823104a209c3a1884110ae1c4432d948929cd0cee04b833b2232025c9b58097251e30a404b833b09561b7483e8ba3188e31146028b0f0e0e162c1d38241224e20cc5e944aba26e025a19dc0970dba0cec8c180968677311c625833b0a46312404b86a3251e1ccc995433b8a46312404b833b244e54042558c4a8b1b48a449d88cc8957183435186d90c8e58dca9289ed161e1c4425588648a470cec04b84a9a4be31c40d4928a8677312c19d80970952148c3b88c46894b163425288488ee3183462486a3251e1b74aa3821317661c44399c865104e1f12291c4a9012e328c62486a3188e1834587871110ca209c36e928f0f8a191c255c82d09563012254c33b012e006492c433b812e0cec1a08523188e312c04b928f16be4b9c254452398924a3c6238c4b161e1a8cb148865105a209c36e87c5180a191c255c2d117a612ac4df8ab6895717348e58c42895323c443287fb104e30a46028c45074e57ec1668c4323962f4a1d1c649297d025e04b8a3686b30d7c5cb4097812e3132156d0e10fe6219499c423b84de18da04bc3a3055a025c11d835926a908ee15683a324a633e411d8ab684c312a4920423b84c230a204bc23b055a57341d182ad0a8a00641aa92e3012e148c1a9902b134212aa291ccf51589025e1d182ad06aa4b8c04b92530a8a00647118fdb179e067c13088c300250ab611d83a321da30a41d1823b156e0ab4122864504620a848668289263e156c9f7965c8957067c00942ad956e27b4130d2c10d9a1c9c4378c4b0e864ab211dcc4707460ab4291835929524b8c0bd935506b24e2455b954f06b2416411d86af189225cc5878bd309560a4c055870d2c4635240f28c4504c2211c6434523855a148c1d142d7856e252c16b86d722a5148e1ab918127124d5404b81fb0a462ada312c5cd2501148e5af8bd317d2310a156c3a3055a148c61b8c39155a0d4c99c8865233e18949298b048c4b30e45568353186e0b140f296228a47311c15683a324a60e8c156894b0a460ac419f831124f632541b885e183960a9a291c62f0d9a148c58e8ac52c4608f43938611052607943d288728a471b343608355062233fc4d9838518910ab66148c4713da0ab2203c625080d103e234934a87472e8c62683a30a4657342f08c490a460e8caab840f0e66564c5874523989a148c1d1835b26aa17843b88347156d1dc61d1835b06220abc17281e518922adc623823f17a6412c4b7879e8a47178462495570a461dc23e2cc29188a565c602477196be0aac3538c470e0e18bc6148c450b8e136443895688a474b9c291473387d62d7a291c5e11892103c2918b5e8bc31abc1d1452387d62c3a248c58b09220fb44364491854218dc0ff8f6b22f10e8e1d18ba288ef1b34248444f8dc2084caa343a3989631341d1861b156d0e8e1d1833b25ce0d2c62486a30e22217481c912b18890fd68d387110c362ae21d1cb0f1a8e2ada088c6eb0436056415583a30221044e0ac83cf02250e163518522867742d400cc01926d611dc00cca3707ea0cec00c83850f8e12f43d94385803245f41c2833b0e650fd619d838522fa00642f090ed070a00648be833b0ee2178445287c50c86188435c870906ce165c1fa84bd02c22b440d781b1019a113c126c24d05f5229689394c88bc31ccc3e285e11e051dc61c2917d00320fca399c28d01764c7c84180991d8a37840d781b302c237e42ad848d2b5d103e3628c3a87eb3b146f089170cc90cee1c2833b26de0cec8be828d23ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc55f834d16d111de1a9835114f9113e2278b55186630d45558c2f0aa630b44109499239630aa227c57f089e31ac6088c6916d62b0423b860d0c623a442558865105a1f1c4df92e71631113e31785bd23be21cc437919f104e1d0c2df8abf18ce2da430895970956113c03bc2c500ee079482a8c548b7f18bc30688f128a62d9a2dec62f181e3034a988aa48a47472c60342c7858e12ec29191df18d60d4c560452390e621bc41687430a462afc58b8bdd1922318a291c353157a493454d44bb981e0d4c55242c78afe234416384bb19161b3429185bd23be487ca2988730ce61e6c5ed45bd99162f1455287150f4e56022d6cb5b069a2aca2c1cc0306a62a8a156cc3315560d4c156457f98c22aec6318c6518161b24351861b12a90b1e58c8c1117be0b1c56042ad98662fdc5558bcd055a30ba207cc8d081e1b3c255453b978a02ac552440f991a12ac29d8c6b181e103c5ee453b8a7611dc608453b870a211c2078bda89772afc58b8c0f058e2f72255cc5b18be2d8c9bb8c5c890302c406484810031126e1498abc8903153c2a09127217e17ac39196350a9e073c2c0840daa1a4e1478140b181620324206801884c71844149823d04c510369a68ba90d5e58d4893916f217e18245ca863117162eac5d28b2f151611a435681ed0b9a166a058c0c9003244c400c80c901624d342068c64882f492c5ec440da69a1abc630912722de302cb22863910e62f6455d8c510b1255aa058c019019202c40e786af2c6a45bc6348c5716d6044456040b180320324058934d0a82073c3579635224e42fc2068481082e1b1461844818a824d340e79127217e1034b1a86cd082f45bc7ae90bf224e18bc2a0872710e620b42408f031c52105c3ee4481835652c4030950d05224e1432f84650afd10362c085830a5e57e424d8060865330bcae68b54858f11a4659410f84820d7c33b40b1a69a15040e786af2c6a4f94893916f067e043c63082c7184a2c9c5f8863d01610b1e3628b1307d62d92087c10f18d223445ef82c701631c1c6088b6b158202c462b410f821e30c47fa835f15be2c1c0888a6e821f1b340878ff506be0b1e5708a71162204462e6881e80732f148ef886f0f922bac01c8b3a821f2d9c1f58b14819303245d68111251e043a136cf411c4e060478f410f80320444064810e84cf31e463e424383364dc208bc343068e2a0a087c1170a9e073ca59953b296a5774129810f07f2090c488411784ce153c0e7811684cf26a458b826718ce044c6358c6318ba1cb45ee835f0c1e171c7bd8293157d099e58b840d18d630cc5b486cd19a90326088928f0222032400c81138912153c0e785850a660b1a064c113022200644d48baf01922ea210dc6e10651032631780c9174e16b410d8ae517421a8c2e389490a76437a10dc9b106a6086c54886a32655086e365885d2072445a064c60d039e153c206848117422cb435186c506a23a444328863105a207410d86e1065219242c8854f039e52d42e693f50b6e2e74105826707661af45bd8089090a032413681b28903103430681cf0a9e1b345d584ab0d464ce44328863233e20b440e84810437569c10d86ea8903103459786e106522b9c2e68ba515164414ac18b8a84371444ada411789023b92089c111022e20a40894117803204440e786e10c9216fc2a793f50b6e082c1dc83b316f6121404485830b0a032425d81170365044e00c85ad0226086a29dc26f11d9086e6328b19069631a4351962910ca20b462f85c70f89044e590853b185e0d2c3068729161a236c46f8b0926621a8c2e3886510c639244769369104e20b440e821b022620da29dc34b0a762c4c6a38aba8a771834394853a8b5b153c0e794b5296654ec129810f041914ee3668385162914c63628cd4881b1b842a781cf296a0abcaa3945d2bca08441058485027a0fe44ba41cd8dae19242df8531209e2fb40e683228653192c121411182224dac0888019081a0ca2271c61328a51036acc882329290ca62068bad081a31ac00c8c33181e2c5c36688191cbe0ca419f81cf24ed0ca663386cd2a5221bc3e4887110060d7c12083290cfa1b3418891ab052216f40ff82fb2a8e04b437087ed09c5103600c81110a7610345d78b95175616b40e78832881b19d48e08c69186a304458c863d04820d2c94e886510ba467c83a884918ae10343d2861907da5504a708db1294e317a206c1cf1632090442b831106ee2b04148840d221e14fc5ef4857963209045b582ab065a05c40d881b30a0603a47264849904e467c4c985892c1e1e6c62f8bdf0c7e1b8401095c50522272c56082af238a2daa33ac8490cea2c0c6a38aaa8ceb0d2c33a85ad162919d6366834b06be54a443787c9065219d41a587430b5a23e455e484995ee351c552453b803204441c6c1cf216a0c648bf853b0a720e32419c33f06a60d4493b8a74881b073ca5a840c90470c441ae45adac8a431494e440d8b02160c2978533092a24a444491aa86570d7c19543c592523c1a166d0950789044600c95e7022230d40888c330222103400c82cd173630b4617834b0aa7154c6184113ab4e044ca7345538d46599a166cb9b185e0d2c306872910462c0a088c2cd18d60b34206801918ca2ebc1a589a90222317c23bc60d0aa631a2088c60d191a1c0c610895912ae309c36786a30b8e) (ReplayFast.packedGroup 6 0x378465885390c86165c25e8de304ee3934aee81f51c1a0b2470e836707e509de1b5940304ed14e62ae828d017632b471a8bdf08e63192298cc690a2a065c71c94b12552083479395511e9d12ee02181cd0aba0ecc2a28c690a2a12ec1ae8fd7051a02ec0cb8e22897707342ae95150a8a065c71f44abab92330a248c1a927de0bea242c6212aa911765d089c31619113e35385150d9a488c2b084650cd1100e5038403170e2e1494e86c90a2a1a8c9b34403940e31a436485150d4e1bac42887430e2631aa16bcb9b160614c4618425d85ae2ea2022c6cd04ba27c4022842c84bb1b34ab3886f0e86100c597825d069616fa201d56710de1d0c36688f104b90b161628ba916ca1b3416bccd516250b161628b670a2a57c459d42c58d9a090c28a95f117160a2666a8aea84871b345d58cd5162901161448b648087090caca82d7185e1abc16b80430486093c5aa8c33008a4c9c42e9039043644ac616404595562d546198b03264e52644328c2b233e189c02282c485af090c02186af0806491422786cd18c62aec16b885888071abcab3886f0e86070cab3886f0e86113c47880cf0d5e1b9455f89851312100c5d690b318aa23245009054889f1abc366844f248a2c4c6318abb08b718ec42c444faace21bc3a186af089e070e0e18b68889f559c437874310e6467c35788f100ef2afc1a68abf00ee2c5a121c6af039a15742a2824306ba116c22792a9041a2c9222dc55d0a8a0e347ef444f9c7e103e59d80ab14f90fde5ee80ab157d0ee658b8cd51759093e12785ac822f0e3408b8b34871b0d341a1835115250b5e31a821b18b10a26366925110ba40e458995291751097640c8bac848715742a282b7220631c418c82d7048602e428181a91fd1077e5588b0b187e351c5cf40438d5e077caca83b316d609745d78c6b15822f7c11f828900861f3212ecc6b051221948cf8ac117be065c021904b04ba08f414890cd1631010e0f281ed0086315a0efc38d07ee1abc0ef8baf18d62b045b5899120a609943b841df8d5e32f46358ac116d63194829886522ea472c1dc8c571632331c885876b23f2317c0bd86911d26077a201d0cd0ed6016422e90b487ef1abc1ae8c6b15822dac4c98c6507722c64866836708ba1bfa1dcd4990ee10e3635781cd071a0ecc2ae8bbe832f065c560438d8d5e0e341ae43b3895622c41a88a84871b07342ae86af0a8a0e34866829f29920dac1b3840d134e59521c6c33f039a2c641c2cac118ca1fd45ef42c797c23e82161c60b0b35047e08f83570901083605c95d30175073600c811f2226120208fc113251e0472089c0190902047c089419781562f7a089c11d090200641068019023a120408982c7238231ac0cb838d164630cc6318c6716d22c5c62e8abf0d4e171c1a689bf039a210433e84d8841b230410641cd852618cc30886a70d924d4432d8841107e534c3d082c30589065e2a781cf296a065c85a917f039a20ac29c822f100e08544a0845b006a0f0a163c0190902047408982c713520e14922838d041a100c5b243858032120408e89a902260b1c1c2824f16aa0e341068402870b0064240811d02260b1c4d486cd076611dc1068403070a2d9a106c54f039e52d410642c79052120400c811d0a9e073ca5a82b7058e120400c854f039e52d41dc820d8fae033c8668651041a0a7483983f7090a117a201cb210e5a433c2de43b998ca31a462f8b6b163218b42e383511c920a4c56043b380320474240838d8a9e073ca5a82b7058f1b84af286e1220653c49fa82c70766082c0bc813d19f50b1e37094f127ea0ee4201411d8032579c08e42ada396099a144d0532c3a2a82127c35106a629ea11dc7f90e865872118caf51546160ca9b8c00823b120400c811d023e08ec4c58c33032e08c4ac6844e846344a48818b69157e0d341228c6b181e18e48e08bdd017202ac30e82ad18c61914150823105124c640d593ef18ba384c704824f09210ab620796371c8108ee619823b13160ab211dcb69181e2f741f68b1718d618e44c591c1056e440c4d480b9157e0d34a4f823d0156187462a838d058e12ec62e858b29c21d443cf88250476443a25dc6e114964804af28946858f2c5c55f823d058d0e3631c9591195255fa08ec0190902047408fc1cf24f504762408019039e047c5b5899318220474156c4bb1352113a08ecac120a6219c3c388650c36440c1a8870317be02e41f680ab196a412408e8b18823f120400c811f071a18e40e7853b16aa2aac5819053048a1f5c43282ad2b1a0a84322959904622f3414491fb263e02ac9f78b81196a3834127879a855b0e3429d8b0312ba0ab40cb844e8b7b414c7488aba8977123c0e7853f19b214cc9b6866e871b12ec31c84770a762aac30d85bd071a514c61845bd96aa2aac2278c2f2932524c615453ba3be21bc3a181c2897718e40e1886510ba40e48ef8aab179a08f4055879b220602e465a41c388ee49449568a7c823f00645a38bf7154a16f457b905310ba40e408f958d2ace302a0cbc3191a5a42d208fc4bb00321204552861b2426219c3c3853b15ee073c08ec325220644a405c81711c0638b40cb8361023e04743a987d30f1637940e181a71b9516f631d8aa50c362fdc3668b470d5612ec90f457fa55a4a7455e4553a55a4ce455d44ab970e0d3456d444f889e)) (q (ReplayFast.packedGroup 6 0x319c353881d2186145436681e92562472c1568bb725ce335458f41e9a49210b497382ac83cf477c438881d10e6209c3f986390d9a079c353851513a61bbc5c9830519aa2bcc9738bef074e18dca908d7e83cf2fcc8918ad6839b010c08e81730d9a03ac8be855d181e477c439887122ea20740f381cd18ce1a9c28a90c30dde0c142ad91cb18aa2afc2e1904118ba0e24370938b22f64fbca278df9179507360e68c6683cf319c28a899f18c5073628a89d317b905d6233912f224505ce63580eba2fa010c08e87030d560d4407586cd1956488c928886310ba1ed440e903920ea477c89587270e56179431d81e70402145486186ef0ac615841838309037a0f6c11d82ab134a0cb4252817302ea05fc3dc81cd00d61d24406873f03d2176211dcba725ce2b8a100cc1f25ce2bf20f3c6ab24a2218c40e886522ea0c94606851521861bbc2b18561060e0c241b081bd07b61f443f385d90b3a1d340e6c94f11b103ae021811d22fa03ac0e68c110caa1aac381855d24a22194431885d10ce1ea43da8803103a41d43a2855b18d22ebc4c6899108061b2428a86ef0556158c2b08307061212940de83db0f7a07543e88b1904020d941508fa683ab26943a0877305560d44355863d0482548c0b9817502fe1cf448987b903ce13840ea829b074e0eac13c41cd808604748be83250d561574928886310ce20743a2855b18d226344c886c90a2a430c37785630ac20c240de87bd0fa20d8c7fb40eb808604748be925110c62074433874501d63194236959b18d103ae2ae8c27184a566c16980eb2396307208cc293023101de43287f322450086369863f00424cd415b89ca808b08ec4264043a51e010c022807716aa07348768c352b260b5a0e6cb55186a07343148aab217230c461782d72ad2033c4399175119218945008c2b0d6e16820e6cc35039a093c6188c2f05ae2f3410d8c2d0b8e323a127caab23020d5ca8a938903f6093a13bc8ad2ad1093e5e68be9185501de03b8045008630d41278aab18621b14144956504ed0a260e6824f186a2aac61886c50aba0a241ae8bbe851324fc13bcc3308b62c0a03bc045008630d403b8b5916b6259c5ab4077808a010c61a8c310d8a1a9c6178987186501160218385008a01dc19f936f039a0a2413b833f26dd09de1a1834d157a2a2c55d851523022dd203bc077039a010c1c280450d9a0b14321855d16de449c310840f2a3a38e47138e3f04ee12f41ab8d67165e0d641f982a115c10b1603b81cd00860e14144cb6716de2d9495895f104bb2d848e58b3a84871ae42cb4077839a010c1c280450d9a157403b8515048609743219593224e1884a8e82c507ee101c242871b01560a22203d20d0d6e188425c906487ef0b142038cd515d62c4405583f6880f1c6c5d283f79c7207b46f081fd1c190b165458cd514e109760e68043070a01141218077058a073436683f704ba2aec10d8c59225621cc8ba91cb2a5631421fbc6a70a2a1b34ab392b110e2207437585c723962e946278cd504362c42162c1cd00860e14022824300ee0b1406786a707ee2aec10d88c918b22804895887322ea54ac8698c5087ef145436695672be221c440e86eb0b8e086c5eb4243a1da46041ab938903f601dc9aa85152a2a090c5ec8abb17d23142121d2b12be22f5203bc077048631843668bab19aa564c58a4243aace090c4c1897f157a2eac85991cb18a5090eab388731756260c4bf8abd17b642cc11f86b908e6101c6294077a3020d5c9c481fb26aa545455e8c5317d22f6a022c04500ee11dc5b44077808a010c1c281cd08622d9c121835d00ee19545b485150d9a157421886a3253a243c485922310c62efc2b18561103a0ff444e407786ba2d9c2ae8fdf00ee1512121c1cd00860e140228431048624fc5b486cd14fa116c570424396ce14542ae845900ef0ff45b486a3095501160228351069a2afa022c07706ba010c1c28243039a1b3421880450c860fdc1fe8623089e120c1dc80cf0542389410d9513073e16c462e444f8caa1a9c28a86cd24a2488c227886310ba158c2b082a1103a40e40de81bb0dd61bbc39384790c761ffc47188e70f790fde28a855d0a8a3f5c14680bb1c460fdc32186550a2a1b3425d80cf05420184227404586ba073412185150aba3f7c7f18fd90a8a3784762828d097a0fc40228a01233a05b444485d508fe34ba03bc043070a090c0e68077127e565428a86cd2a2a15742a2865509760fdc71f44bb8d4e4944911886510c621742b18561233e207481c81bd03761bac377872707b60c1c2f2863b14e22bac47188e70f62443a03bc043070a090c0e685150aba11641f883fd0d4e145421884ab18c6559c958887318aa467c31388fd00ed12ae28a86cd0aa626c4911886312f225f42b18561103a227222cc5452a2a3f7c81590251fea32b42068369033e0dac0d28f2b1f6e3a2c750845913c9090e0e6855d157a0d34255835d04862efc25d956518c112ee4d88c6689572af41a684ab18c224fc3668abd18ce116c58a44abaace21bc3a18e9118cd0e161c2912716d60e14aca81cd00860ecc1c28c690d9214543538c6518d615fc3e39366870b010c0e684bb16d632c463484ab0a2a1c240fc855d032e14c435c871d18ca2f7c1c28473163232bc32894f51afa32b470f45318aba14c435c828d0176) (ReplayFast.packedGroup 6 0x129c37187ad1ca20834268424f8dc60c544bd88990bea0bba122c1811c4108ee010823182820d72107c143035d076e27781da841b42bc22183de8403157c67841e9a67e22620eac56910fd065e9c495dc81d703ac59e411f87c2127a07acd8720c103ae2ae8dd1168102d67618f19030a387203bcf1f05e23b22022c55b1fc5010e88e80398ef2244a010c021008a00e49a6833a807301149b5804500720084021855d0ab6449c87686af0caa1c241948bf7179a30d403b84671c8236e481082d701ea02d2058d127092d01160108043008a0cec88980b0808b00848938043007201142ae8497204203ac08ec11d1d124aa4b23411d833e52c477740eb8aba010c24b8039008a083471a8077955602ac5e64045808a2f0c2398bfe808b11b45e8403980421abc0758b670042047431080eb0d5e011403b80430d7243b4893935f0b2e4dac19f855d0ab64524146811f2b8e119c88a8b4500722ca208fc28d097a02ecae38bf925ea0dac22b411d8042047489b80450a2a157403b8043023d047602280eb00ee04748938020823b04745b540eb804201dc075819726d644dc3578c6122321abc8938bab0e0e316c5ed89c51579065e01080eb226e011403b804326d614542ae811fa24e125c08f81d50a2a406c760819683ab119c5ec4197a01e0e9c62c411f88da012480d40eb81d60084357804500ee1574021855b224e125c57c8515023a2b040ba8bde823b14544e9899f17b103ae01090ed0042011403b80430d5e1574893811f01d60474634863917b62eac1f68abd18a617a4891411da24e047c2c886210e1218fca7a855d0ab61abc28a811d13a6119c0cb8e372b5a38ca08fc6210d5e047c63486cd03aa33545d541d5a2f22c5208fc515023a274c56091230fde1fdc4268c5e823b449c5ef862126be0cfc893959300722e2a075c63f0c42480435b960b07ca419203bc02100ee449c35780450086303428a804326d62f142ae8c0b092e01242ef407780862d1c0109127004201dc022804301d61b2428a811d18222e5466a959315ed04760218c11178a57c460540eb8d5e303203bc021008646041ab938926aa07eca8a8cf6808b008408f93e5003100860228b55008a2da402280210086047403b80eb03aa2d9c5b18b6f0d4623fc86c825c83ab468c0e18b6481d7191c36c938323062d9c5b78d5d16c901de0218b47008b01146198021008601145fb811d00ee03ac9b58c2e81d70d4431888f108da21946408c310b9a171c6158c2d0c8e1b6416891cb179901de1a88043023a00840228bf723464e0c89b862b0da230bc616804908da32042e086f70d6230aa022c021008601dc02280ea82e71b2442a92090de103ae075811d02e6584c08e8c6718ba1a9c28a920a82e7191c36c918318c6319c236959b07fe315440a82d123962f72075d1a30386318a022c043023a008403b817301d60734022925110ca217483a8863039a219c3a2881d10061ed43d486ab0e061b648c18ba912fa318415586c90a2a12942b085630dde11ac23781bb060e07549738b12839b1b4418c8fc481d7494442e88670e8a41d4432882d0ff60d4435586310c1a11b429095e90cbe566c42f85130a2e0a4411481b9037a45fc5d5898312fe03ac3a6874b18b61ebc3ed92170bb60e7c132843b052e09cc93e40eb8522209c3fd83a70c6e03ac21d805103fe1d7c05e82710e9a0a1c4794173823a494443188670e8a2074401886506a21aac0b984a9039a01169b5925110ca209c6308c59008a583c20b41cd8d561b648c18c610d9214543778305242e493c83f4173905a1fec08e86310c1a11b429095e90cbe566c42f83dd0a2e08a40de84a9130625fc3a0875b01d6316c90b839f087610d41f7849b017d03ae41387fb074e18dc21a843b07de4faa03bc043181e00840218077023a4944431881d02e603ac0e1c049216905ce2ae85450aba195424b8961178903ae60682d30a4501de9b58c0a804303ac5aa80eb16d203ac021811d00ee00840b991df10de1d0c0e1417381d62daa010c3fd16a6240448286cd02e62d3c0108b510d46145491185610ac6227442885dd109d00860108b2b039a217481c912b2a522d348c98adc839b48c49a08b4a8043241c0108a79246e2d320b9c9b106a629e203bc043023a03ac03b81cd03d2477c439886f10ea1fcc3a1874502e62d0c351963114ed07a65a28b8503cf1a8cae841cd96a624044828b3916a21b3492686a30a2a218c91185610ac6207423a84710376430c377822b27c101de08e8b4700ee477c439886f10ea1fcc3a18745246205cca498b3e82e718640b94077968a2d1c08e8a85076601dc9564173a0da2e640c7906881d703ac619804322fa03ac928885d207241d40b98c3517ee59148958c3d25ce11720b9d25110ba40e461a8173039a44ac4a28c0117fa1cbc36295690e4e2ffc31d862315ea442412287d70542083c4924173986a494442e903902e60736b228c3082e7047461a925110ba40e48958865233e1fcc1a88c01178605cc5fe86c50c321c9c55182310bca178c05582a12096102c0f684652b422fea0b9cbc30aba2ffc24b854512c103ae021811d02e61b34075917d039a303c8ef887110ea20743a281e718ce1a9c28a86ef060a07a4311820105424454232856703720d741b742018d9a0ee20f4d1df10e2))) (q (q (ReplayFast.packedGroup 6 0x54c010854b0002072c1b4836d034a05a405f91fb094e391c0198031004e00ac44487ad04f222641da83e12972018416b935f0a8a025c7ef4153817e393401081410042000425391fb0066009c01581530d721c242aa854b041202c44bd8dbd14c6133a104c97b190a22620a9c0bf06ba110a05fc0bf0002082c1b48127a6aa4aa205fc0210a9615542ab80bf18fe082c078800106d23d4c1048097076203c41b4941d004a4aa40b4931f2cea108c29281271246091c962866f0ca6360c6c28122817f082c95491270002082ca0e802d178203c41b48f5306da4aa40458209012e0ec41fe931f2cea108473b8fcf1d923e947ec8f6f1faa3f4413980db017e054c1ec822128f61d7a105c02102864c7c0d74209a63e000428191fb005650740d741d5822a53720c8c22304563e2201ec03d00823b420c3c1872b163c3a0c3c183031e37d20bacf391e32060470e411d81ca50fa059c11d28f202cc79c413f9226418c6e6411da3763ce2075c2fb100e06ba04ece97030e3c3a03cc26b154e380c0c88eae800f33bc7014001800e00040108079038e072c0a186e305f60a6c2928e6e810b3f5471a81891e4901e61c58007813a001c1ab800106d61abc38480210aaa152c09f950b094e449c35c94c9092e050c17d8807035e094c042811d2a1a26d40ea8b8901d61c643628cd500f2020414f828915d21ccc2888b1b15de05d4539408585f61b8c14b8e510f5a021469982130781051e0c18ea2813b00840a0835d000d01e61b5814305f608bc863869d0d120aec67f855500f20ecc1b040798286377c4e486e30aaa04ac756808504ca0a240d74007800200840a182fb045e431c3448cff0aaa0dcc0e381cb041a2702000c021028604fc1fb8007224e0ddc0e7802106e2089c00786af18c2072c74e85250a2211ec35c83570e120ca40e3809d033a336caee8253042e01e40008719097241940fd82c7042e01c426b86e3218e0bec105894d0fca1a6c62c808b28e60e7c0a3967f0c5626f47258e711cba0b245b9409d88f60d5c384937b036e156438c82090dc6431c17d87e50d360272113c02105e2001e1b8837703960fdc23d832907e6067c01081cf001e069409f9127075612e46ec86af18c21554a858c7f092e068c1ab84d70bde173c05a811d044e344c0ea8b8901d60d7c1848299000e595c3d742d19002271a0a3cef71d9e3fe47f7814702020b42104c6e30536082473343b19dba3cac0c38fde86c30224106c52504190d362078fb2865300841b08376864b2af41498b14858b157caa88f26852f1c2426184bd2ce60eda11dce5710b63cd20e4c3ef1a7504fe0108143047600840e4829705460a9409f81c706d61c741948981211504fe11d813f058a008214bc1c9004246ac1bb81cb027e575c25391270851072609f8021052e4e14192805b07c607241d98928839304fc1bb823b052e0c9401084f109ce0dc48d5805b07c627040e4955f042e067432a854500f33edc7458e3f00f23fd20e4c05b07c606743118fed1e0e0f048e481c9005e164c198870d065e40c4a0e8dae864b008411d887a852f08ec1788020847704fc01081a9033e0ddc1b982a3054a08ec1ab8297270a0ecc2928cda852f04fc0cf837700420dcc11d8357054a0a8415181a9064a04fc010823b0c421c2484784a70d720a5a192cd1f0876336a11dc13f033e08ec1b940079df63be472780071df907268d99080827f008420382a305420a942168055263e04fc1b581c7034a06844e0834d03924dbc21741c98256149401585070762034209fc407085a01541518021027e152c0e48951036104fe203842d0542008409f87090c42100c64281432c724f2431f91d8827f0084203842d06e64c7c1ae82bf00aa1cbc386931f0542188caca91d9276218fc33092f7067a04fc348869d0649110e04b826c885b101c15282a10546008421681c70806050c737843bab0a0d92217c09700ed10b61078020880f101c010837707ee073c0e584a706c210a6310866d0cce190cae3849907ca271a207cfb11cda3ebc6cd8f14880f449c1fb440392e200821d5c3ab1c310fde010814122590fce01083770396071c2aa81a3218e1a2410642c78cfe0b1c75e43ef9a32060465c43cf879e0f547fd43db9aea05f2162c14105890e2e01081410dc6050c0d8825307150ee625384d2876f13b475943b38a52347a1a6c3370d220ce4125910b26f606dc1a680d0875716e47088dc9044e2794b3f808d1be10e36374941886a3164431f8350870b210c2a243658dc61e521b0d449270d0cc6386833086a31b8c0a08de6800300f401d80011bae3704b3f8dd2869b4e2465e8037126e0eda1a1c50700b624e2194c6810d0e1422192d6790a090c5e278918c85a30f6c6d440ef81de0b42162c25302861b8c1c54117a96a050c3718116856f0b1415b901907ae3ff2162c3d9058904fe85781e1085202048e44117ac3204fa04bc117071a025a122cf3b048a3c6a183c08100fe58941e042f18dc60a6a16bc42f10f90786a8281e108510b46222811e813b1fac04e844c858b0f4c1ed9004856f0f541ee8ffe827f577449c813f02f90a6e0a192b3218d0a5e042828983521554371814105f627243d68de704a616cc1e04279862a0c5c1ef87ac84e3329c6914265a7620bec3ac87ac84bb0d341a18a8a841b) (ReplayFast.packedGroup 6 0x42079c09901b6001c1b5800106b603ae0a3855a81b7001c0d1836906d6028e00082c11a5502867938eff1f86268c7da4099833e001a03dc6dd214d00c67f7855f1fe5001e04c807b000e00041708db5098a12f416e8031035a0724b3a8dad1a7635ec6a88d8b1b4601740ac8e5904464f1c2af917080631a2ca2e8000800f028c03d800101320b8416c82dd014200c425b870500021b0425b869f097a0ff4160825d000e4c7cb3a8421262a06bc02e850106760be42ad8d0d01b633342188451056e03ac0ac830b27c21eec0de87e31e8a3d1c7ac93e71e6903ae7a7900720221c7c64d400782ea55bc25b837700020b04af98d49067603ac08381ad05f213146f6805d03c6333466f855b0bee522c003824f056e4f82018c00101320b741bb807b00624dac78180f324ea2db47034031814601ec000809905b23c0c98f81af02a6089c19d855b006259520a9c0010d82130411090a1178e3d8c2ad40db808200fc4358b010abe3de2051c07b00020d6c05194c9057d028e0008209013101ee00081a911ae0264000835503560b8416c82dd01420d6c03d81a91bbe028a064c2a30919028e78681a90212000406484bd0146131406d95f31b86017466f800105820cec6868153030b0adc0c893e081b7000420d8607088e08ea064cf0d0002036c21384c12caa57cc06440db80021b04160822100ba3d546e580da80f706a404c800103560b8416e835b058252c42a28e3f1f8e3c047aa8e8b1f0a061c054814927b21eec3b9930300f610c426b855a81b738fc7e39025041640b204cc0a100020d541ad826501b61c2c2ab81d503d20614122836723c200b404c8e29262a193c157826a83d3151405d948f03d107562ab870b00021b04a5891dd296e0754398931503d1036e132931f0142000436082c1041a59d4122836728f253240d7842104f20cec136805d01663a2401e8289058a3d3c72b80db052f263c7ac42899bc237e44d68e250ab509b600086c1263e108413c8413263e06bcb3a80010d8209b46fc95af0ab509e6848870084db156ca7c937483d307a419d420d84ca0834714426580020c44000950d06b639342a281a904c909ae1748bb5279a1eac1534265855e0bec17491cb2135097600094690475091e37094e905d1028605085fb0c0617cc78b8244841b00041888f0c8143180c000835506b60cfc360820d048a0d9c1238e4d05b20b8425b84bd0d3e097400084b703ba180c2f986c1058257cc17d8d49067606b40ba84c50b4e028413392690e2a219c3a28cdf199a0174003824f131e4f8480383d30ac1097600084b703ba55bc1608077276206bc0ad8501098a24a419d83c902ea017466f8ccd000e4f84127c15502b23d3a003c1bd000d09362fd85f3125219941f29532848f17ec30185f328e606a41264245abee000211dd5f30ab5089e2809286841b08347814221a14259f2106c0012a1a0d5430185f30bf62d72105c03b131d082616e837683df5174347937483bb180c117827b03ba352410a415382aa054a0f4c28d2ca9061e7e38f851e023d540a481ee830b190431188611e2e19aa0bec6911f3905b665b8d390302345a0b4c4c723ed054e0a581591dcd051e8d98544822f03e484340fd85f64e2c10a40c7948a3c9a04ecd29013a051c75740bf883a1dba058c81b18c21ba47218f2f030a3b8a041c07f01064b5a050ce431eb20604797409b848a365c0c781831bdd01de03b8544812b061c13640798db6458c48f4077aa0e1314a844031888e2182013c4c7214a0bbc18140018062072c000402185c605ec01b4001800205a4013802102861b8c18a8033894e1f944c08508806300cc018840d004e02540104033806212f40108001004e00cc03b816d012a01e41ab8717062a40244ce81432c3206c4a5a8709094e149466d825302fa031c0f440798042009c03c8095a63e4022019c0210002009c018803300ef05b411b81430dc605040d881b52c3203b44c084af0a1d00ce01081430066008403b8231091501de01381b08067009c0da40318042009c03b8031013600ca03bc0771c9a009c28181b080ef009c0108077012a00ce0a186e3028200ca03bc02721fa0082018c021004e00c2019d5dd068500c60a08117041d009e01081410042152c2aa8033000205b401381ab033e42242928031062a336c03b80a106ce01e2050c37501fa02c41ae4077804200cc292800102da009c18a8cdb01a601b484495dd1782067c01881a90356152c2aa855718fe13941298655054a0dd41ae87090d7218841a8824f0116028426a94b900ed002610f800880ef31dc5c0883909e60a649ce823b0f5e3a0c747891525d900ce01080010a9615540139089033e06ac01880bf06ba0d9c0198077224e3422019c001017e0d740108555004e577431087092112129c03b86b900661eb41a88306817f0004013819f0062422403c4033894e271c89388010f5900c6a3c94b106ea449c1ae4027804249b40108141004d00ae2618d56804f000401580bf00620db41b48027006602fc0158031004e00041b4842e804f008400081cb23f6009c2928888806300ac05f8e4d017e008414b84bd06ba1eca015c021028200ac0a9800106d20db405f8031006741ec9bc803280ef129c13c89c6806701dc41d825d14f900c6000815300560da405f842e8057)) (q (ReplayFast.packedGroup 6 0x1b4012807318f6001c02f800b003a14f42a19083007a1554ae38014803b0014003805f00da0094841803d0039002e00280070016017a038c0052d02016c02c80570b2236ac6808d5b1bd2365202fcc7b00b6015c34686990b1e1644b1f8ec50e9e25b44b189650b8636da005c05f000a009400593b70079017e0028c7b0b1e164445788ab1142228c00e86a324621b1c2e1851126cd00f6003800500de01b4038807318f617fc34d800301d60cd466d401dad0231ec02d80570b1e164444788ab1142228c2e18b78802b015402d8d4118f6163c2c888ab1142228c00a888a8017001c63d800502da000c00584bd003a0dd2005cc7b00b6015c2c785912d02298c4af803d16f1001e2a0800500b6016402b868d0d321644003963f001615dc3a78d24802b170c52e400b8bea001402a85fd00b6001c23186990d1a58fc2ae873b199e5a1c089888a800f15b4002856b2d1e001cb4a805b00b252f400a4007ad0231ec02d80570b1e16444b489ab137659845bc40059b72002c00281a307390016003800b00be12f40418004800f002c003869b0002020ca5e82e48107017c9da8083000e59d40a9408382da001c2f68685208e017c00380a502fd017e02f800b000e59d4a5e8152804f03ec013405f8016001c0b6801d8d36163c2ca8001279a0baa003c00b06d6002c00e8c7b0006001c1b384bd000b52f463d80050712163c73e915d14a9009e1f48942800f009c0f584330016041ca5e801d18f6000c002804101260d9c15182a1190a369c23e8917028a058402f911f000d009e00e8c7b00060592005c0830016009c000868d03465172052c01d0b6a02fa04ccba713b20d2452f400b814a002c00e84bd004e0de49da81252cea0262092c5ed0bea199c2c7969514c631bc6398ac306a605d205fcce70a89020e05293ae801711f40a3801d18f617d42f6808309664bd43348555033e02fc0054083814a049434d858f0b2a020c0fd4147814a0dd2092cc7b0d360bac000892d1ad236046a692af04aa2732052c01d18f6000c013cc7b0bea17b433393a6803b00742b68db8803b007425e801d004e15e42fa85ed0cca024e63d8093274d009e05285f5003a15e42f6930b2ca2009a052c01d0ad615e498f81b30a7e52c2041c125213100762a0801c804f31ec9d3401d804e0614041847d0336140c00e868d0bfa17fc34d80a50622061cb3682fc81070614013868d0d36020c1b682fe8107051c0414185804e14fc9544027830a009c23e8503030e52f40504185830a009c23e89c9276a054a0c3c5030622020a0c2c02708fa16d463d85f50bda19949d3817f9a72360c0c18d1682db31ec0b2c5f50bda0812013c58508fa05941b3802703522722013c02708fa05941b38585139217f42ff801d035a02920b2c5ff0d36020c16e93f31a29009e23e853f004d020e63d85f50bda19acb4b402798f61a342fa86990d2617b4a6492a50cd65a546308e7d05ba05946508083004d002e3468693034a068c4994007886605b4003800b1a3505d60028d430b3236020b6c16d0456087c6a9416d9aee08746ac4015800a0e242c7859122ba00520a9c0050b1e360c6de8cb704b6353a0a3c125013104c60248a10813300141c4858f0131041e083966d1aa9049600283890bda165411a9260820f014c0268cc482071d243e7888481e74cb400040eb994e09c464e81891a09036e2ae854b090102d6000800324ed02c66888d3081530a84051cc750622187c3608c750b76517417d86e103e5028618885ba807b31244cc85c31335000e00181a3007902668ae8c831571024e69c8ce902fe062c68b9479196d002e68e805f000a0104980874b0f3a480c10c4007800e34840a58cec800f05240aa8cf28007000c002804107121a342fa869b0b1e164419f800105820d6c003809906ce52f439a82e903f234e46de8d791a9e4574049826707ae06440aa800b24d21c540f88db310ba1e5c25e9039101a39f489585da8133000c34685f50e6a00f4003800106b6000c19f80991b6659d40d4816c8133163c2c881f92d2a36f46308c5904ce2b1c3628ca4807b0004001868d28b9001e56c800380020b04003800306d60da40cf8d191ada35ec4d181a31a05004615790a7048e0bea001c00700020da400186e3159213e48534003800e000c00081a311ad000e00381a50ab60cfc003800106b60dac00882e106d2026416c803d0d8212dc34f80eb097a068c2a283fd0236072c0dc84c520aa000c0539675084648b411c8199212611443c488691d36332c133400388620ff400082c1000e0dac1b481a306b6028402e833b06aa0cfc66f80a300060b5cb298f0907b202a40588ec71d62338c0a6810502621dd43bc87cf223a0e4414a8e9e8163077c62040a98142017428b851518c2338c76381850cf639c2001c431034606e4232811708fe159440887430f0633fc37092ad0332270415680a9042e405c0018f048147028c4378d2681470cfc3a18553157d00f60d180a28023001c0e381a301320da41b5800106b60cfc36080db01e6151400881ef0346000416080a10a8a02d405881a30d821054268868f28b900462ad83f100ba0cec0d181b900020b0428892f5280637842ea84b90ac60f246978ceb1a0e541401e8811014e50743c18195033200b40818e87024a08543b68d911d6a) (q (ReplayFast.packedGroup 6 0xec06e831b1f660f3488f431b810e01fc10b82e31f6203840568f15062e385c8de8fb7063639b402a946d1f710c6e06e803b02aa0cc418d8fb286630f3402f431b80a6015424c8431257a1d7c3a6890906350ca626d8eec862f038403f80ba815b3edc18b80e11f6201fc96980ad060e3cda18dc3cb1f6a12e47d740ad9c2e3bb406e831b09ba3ed425e8ebd015a461a18dc2e31dda052c10b90a30f261dec00087c328550c5e250830d85c60c14a9f8f368613130475e43019cda06b47dc40e181c23eda17fc0071f6503867d8805305c6085c17f8e1700760c0479b84a11dda052c1848fb301c20f3488e83070ef23c54082891286130b8c1808f3709423bb41fe8fb1082a3ebc1e5837d060e3c54082891323ea1dd2183c19f1f710c0617f8e1707fa3ec4171821702aa03741808fb3082a22e47d743019f62014c1e680b726263c543ad8301282603fe07f8e6c860303fc6b742ff87fa3ec4171841d08423ecc7d782ff06023cda17fcfb105c61284776814b05fe0b9c784430385ce35ba180c15501ca0bfe10b88b885df385c79b80ad1a16063c9f98fa485c70c547d042c79e2a03fe0d58fb8800f001c70b9457000e385c07f84a11dda3c54082814b042e04bc3bd87c306160b042be40ff89423bb475e82e3230d001e07f8fbb00760c1410b84a11dda0bbc78a819d1cda03540038ebd0cfe0b1c8c3400789423bb402784c12bae001c7da42ef814e1284776810502e20e344898fb50eea13043b48ebd0b9e4b8207fc305042e12847768faf1f760f5c07f800105820bbc78a82e3061a3edc25e91d685df00ec2508eed0296013c0ce8e6d01aa4f8207fc3d700761284776814b042e013c7db82ff1e2a067473682ef01aa461c9f080ff1d7a0b049c342ff89423bb408282ef9dda0e348c38fb5097a3af2173c1a51f710b8e2e782c9acea3eda163c2c1000101567db805505ce3ed2162c4810226491c0004057858a0dda02ac0551dda015c28882c7015d01567db80551f6615b47dc405585c63ed41ec80551cda0b247db855d015e016c7d884dd263a459a171c2e3097a3eda02ac05505de0b8a178c4c51f5d0bbe1648fb7097a02ba171c2c91e6e03940a4855d1d7a0b8c05688f503810b8e1718fb51f6e0b9e2b58fb885c73af41648f3701ca3edc28883d9263e02bc736805b1f6235bc50242d785be4fba166d3cb243639b4784843125790b267db82c78ade3ee2162c2f3034e3ea47c78e6d050e09d44f142b7856e3bb215fc3d9079a0f4c7da8fb11f5e114c275921a85770dfc96a42b783523ee2156c87310e220b440e86592bfa1baa0bbc6230c8646cc09191e082430c9c0bb405f811a013406e803b00be4562014c2730051025e04b8120853f14cc2978928853702bc2c04299a28e4814494425f8c3609b43d3825e852b23540004289a2563162111d13714764dac51e827d04462754308829529fe11542a48a1b146e278c2e3858b051256ea14ac27d0b8e18b44ea82230e0e0a5446a928d24ea19344f18a1913d21a9c15589bf09b2210214ac43104fa171c4ea86110c5a162c111928d24ea17ac4f18293224e42fc5d8865d051320f4ab6827884fb1abc51f4279a24e282a111d11913f505962c485cd106103ae34e84b7213101f603e80b186220002054c16501d501f603e81a3000202a41b8407d84e2000405a8279296202ec03e827d0162088a13ec271016a22f42a2427984e202d445e80010a8a21e43d942718002154406d9373020d09b630d871084d74b9c5284267812628d43648a6a84cb18bc45d4121824227d212ec52b0a5a24a212dc91b2b7d093e2b580ae82d3190c22f4137a79a0b9208cc6330231043e9738a3a815f1504057810f0ada4ba2087c10f148215740b68112821f02bc0878489092612542b68889181246aca8881371251043e29f838502d226a40878a3c82d315740894005800a05a2123c005066109160028316805700140154239800a08e211dc0051aad089e002858c844700141734221800a2b2210cc0051d590436002810c841b001469a420b800a558a104c00513650816002889280cb001403241fb800a50320fcc00528e507ce00291d88247001409141f1800a09f20f7c00527f90456002811483d7001437a41e9800a4df20f1c00509f5077e002928683b7001482e41d5800a4bfa0e4c0050e0906f600292aa833300141804195800a13da0c3c0050d3d061630695a682ff0c6c18e8946815f14fc057417586fa0eb20b6d5f3000105961a583531521054e1ca81f6820f15742a58112815f041c9b580ae820f16140838a41020e42d42a78a43147e1a8c50d964510de1d0c8e68a0a828f186c30c89d0824b17cc2fd86648243220c4e783451399041e2ae81130a961612010d389004103ae5de834715ad02be0758107015e28f2083c0eb020e02bc520410781d6041c85a810f947e259c5214107815e03ae2a88584817f4b8c1aa817b07b502be2ae8385022502967bb912a81271b145184083800a4d8a039c63b021d00be81a82cc803b00bc00e40718d12076a037c18125a101b60538cee80bf0134057403d86d6373a014c0d71b1d00960a68c98803b00a44db401599fe3ca2005c2230241001e160898e800b36cc63d868d0d3200140398055004a016400380710af24bd4b1f819f283a24f2003c00500de) (ReplayFast.packedGroup 6 0x3479b8fb700aa01647da84bd1d7a06347d28fb90002397c0014059807e3c540068f371f6e01647d082ef28ea3ecc02a805a80b3003479b814900020b047db803f1e2a035c026805500b212f47da805b1f6651d470b818f1f4a0b846b187c1278e0bc202dc1490abe0f6419d84d719fa04ca02cc001058203d475e404389ae437201fc059008605c405e800d1e6e35b47d481af04ea3e3c17c82f31f42055402d8fb7000200fc26384b70b760b640c3405b801a3cdc06b809102e202f40d981af00863ea413a8f8f00b61e2c3ad80c108621d4c02a8fa100be050c2ad872506c5017e0068f3701ae01640b880bd035e010c7d482751f1e016c3c787bf064e3e9445a8d632cee0c2a02dc00d1e6e0bcc7d08155037d01660b8800d1e6e035c75e8f4900b21da43c68e4480b33af4006930d1e6d010e0068f3711ba1d7c3bb804300363bb2021c0590086003479b88dd0eb61e2c0b880d7017a01540d982f905e63e840aa9321037e3e947db8003097a131c37d4059801a3cdc46e875b0f1605c406b8ebd1e923912021c0bd050e3e3c0068f3711ba1d7c3cc88e51ece278c01fc171001a3cdc0008e0103060b847d2401b82924afa006c4a11dda3ee40cf81a51e2a39b47d4810500363e3c1438275001a1d7c3bb879912264ef44728fa11d7a3d9c16f80258002278a006c4a11dda3ee40d2819f1e2a3ea4006801b1f1e00947da816b1cda09d414384d70122001c02a8dcd119e03140698f091c2e10c44c08fb31f620fa424f967b074e112c8d288ee804b39b413a84d7029a137495f8fb10ef61de43ce87611b9a019c78482071f6616a4a45401b804a09a402c800d09ae12847768fb9033e3c5408281a51cda001c02a803f00363ed40b5853d0896385c467875f0eee244c7d086f3008500fe0128269001a12847768fb9033e3c5408281a51cda00fc7da814d09ba3ec41f08fb31e12509201fcfb9034a009493a800d09ae01541f483e3051500967dc81a51cda067c78a800700363ed401f82150b521b8402183e907ce0f8c012404382d6003426b84a11dda01546b6853d265a016a01fc01b1f6a05ac00684d709423bb47dc819f1e2a04140d28e6d009e01546b6803503a6075c7b3803f042257b47d880430a7a4cb436b805b83de0004799404381220fa41f38fb31f5e502c1be91f0804b3ec47d98faf06fa195a00dcfb9033e3c542508eed020a0534a17800d09ae128477684dd1f623eec7dc819f1e2a069400380550ec2009400d83e11f663c249ed8f6703ae010a00dc01b008724642ad40259cda10c422092bd1e123eca00dc03504220f0a006c0071f72067c78a84a11dda04140128fb500ea1de43b081a51cda00347d9940b1f62016c7848fa901224fc47c78dcd04d2006c4e083b51f762fac9ed8f6680373ee40cf8f1509423bb408280251f6a01d40068fb319e2069473687790ec2024478480c108da502c7d8814d059a3ebc2a38fbb0cda08ac51780b11f4100367dc8fa9034a39b4021801b00b2003200dc01b000e270200dc04309423bb47dc819f1e2a04140128fb500ea1de43f481a51cda0244027800700aa0f241f283e11f5e3ec4020837d085605d400d84310b52386c0e985710ab5010e012804307c2129c3d640439f7203e47d481a51cda001c0e389c11caa3e3c143827511d100962508eed1f72067c78a81051f52069473681b9000e01546b6851102d60094021846501f2022472a8f8f050e09d447588e1075e04d42b384ed09ca1d9c67f850d028208843bd8813060a0aa4493800111a61e743da832725c2239416740439f72067c0d28025000e010c02d89c080873ee40d28fb31e121284776819f1cda3ec41a68303079a22fc184402587d20f9c1f1834c801b3e3c143827511c1001e0038f15060e0c32003c0071e6e1284776810500863ee425082e3004a0c1410b84eb0019010e0038f3709423bb408282e3060a085c021800da3ae0032021c0071e6e1284776810500aa0b8c10b808725ea1b94006ceed0296505a003c0070086003401cc41d1f6d003602f8e6d01ae01741718155000e010c0b88025042e01547d980391f660ff410b855f1f6e3ed42108faf07a612f40068ebc8073006426b806f1f6e38042108039097a20247da8fad0a3901be26b80d722c20afa02fd31f000d00e620e84211f6604747d7400780860ff40b882e31c2e001c79b8d0b02aa1d52003c2e71c2e009417182171cda017c79b84a11dda052c08280070dfa00e2003c4a11dda052c06a80071f660f4c1ec8faf1f6a19ec218921b09d63ee202fce6d00ba385c02183fd004a0b8c10b807f00aa0554037808f016e10c42358fb3023e188c78390af1f5e0f5c7dd4043804a0b8c03f808700aa02b4736804300be12642208fb880bf3cdc0aa8171042e01fc7d980e101763cdc70b8d0b00bd0afe77684ff1f71010e0568e6d00ba1284776810500864aa470b404385c60bfc06a803b05c61284776814b042e010c070c3d307b23ebc7da84b91f6d02b605682e71e6d02b6012805519123ecc9528e17042e3ee40d68eed057e50c2012c07f01c2009405d8e16804b3ee401d82e31f620c5c79b80ad1e2a1284776810506361de43b080e1042e069473680d5257a502c01284311f664bac7da431b8942244c7764317815a3ec402982e3042e055418b8e17237a))))) (q (q (q (ReplayFast.packedGroup 6 0x8fe0278fe51fa213740a680df1f4a14441e8803b047e1f8c402851f2a3e174c3a080dd06da3d0211fc0df1f4a0f4401d8203085616a42d585c30b8a10c47c9929502974f2406a8e7681bf0f4401d80df04521d243a092950f9e1f8c44285c3040505160a2814b01120c547de423784563f920f6c2f31f25070658c8b0316260aa458b4185882a02bc9824153806a054a0b2d3e308c21374101415f8a3a070426b833a804708dc1f280fb0045044617c806482071b6410040bd923a472c507407385de286c039815f017a290432a86310c1e040c53586a3239a2194416865905ce278c64889e082070bbc50d8073017a290451f810313c604440c285c7021d04460888a3e8207286c05e8a3f0206044641e90392c89040e64889d4817b26a40af8a1b0c620bbc08880bd0a22149c081801920e219c486c41038e060fb4318860f149e28d415a810321b21584530839f0ce620543699037105e1fec41682f0817b057c05e8a4282070fb4318860f086a1fe43fb87f10e8620f420587150cbe09644f040bd8222286c17780bd09ae006430786cd015a477c439882d030a08a41f686310ff610e406c84350742014c3f9840910de1d0c83885d1116e145c08140bd9452044435984a7143601cc1f6860f112a224451b80bd059e1fcc81c886512d5057e0af803f2169057e51f8a1b05de04441f686310c1e493443287fb105a10d432c839f0b8e485c51d4111948201ce11186af147e01cc9f28a1b07da0bbc0af8d4b0221057e1778a1b146e057c50d8a3707fe535c41e90392c8a28d4253860f07da0bbc3fb86310b9a1b9c21a8511073e1eb20afc3ed0c62183c52c889b113e1b14b2289d3132a21cc05685190a36038c3f987fb105a22dc21a9347110a175c90740738d7209f417783fd0caa01cc24b8da11b3a088c51b8a1b05de0944088c8732c8a290a039c2ef00e61c6402a865507fa408454b93a5015d01ce19f86af14360fb431882ef04460d5c1ad82ff241a057c03989cf13ce07b44ff407387da18c4307816500e604444f141658e0e27844fb8a59047e1624a6886248223073c0b289e113ee044452c416587da18c430786c502ca08fc55c86a50b9a0ab4a9741658e0e18c40b289ef05560ba4a71826a85d31f2c439832d29be0ba20afca0313ba2d9c52a8707047e0aac3a3815f0f6e0a443d1830523550bfe1fe8655092e0bbc80e425187da18c430787f30ff620b4417840b237e094403342f18bce278a177c46914350ba68ef8a2885cf4b9c25f42e389ea1b5cb3d42d98c32184c50b91cb14b10b0e1a4945283db1a9c2e681ed0585008665e8020859f259c239860f0c5e203c41e85610aca197c32c83dd02ae038c1149294859b15ec05742c9828658e2163c5cd1c910afe3f0886307e90ade0a0809281a71734069934683b74144370811f03b50a5614a8222856b119c426849d0ac10aa63fe9566853f12c4949424d8a96093214dc22d18250a6630585cd0d8a0abc4639568822b1b74aa3405b822a016a05ec3fd08e610142a295ea80ab02f402a428b817a0a6212ec0bd053d093e05e824e849b02f414d4227817a0eea0bfc0bd02fd084605e825c815f02f40574021817a0082013c0bd004d02fe05e80be841302f412640c9817a0322103c0bd1381080605e822683df02f41e241df817a55e2009c0bd0025075e05e848c837f02f4444418f817a0ad20c6c0bd0eb9061e05e8d60830702f41044175817a254a099c0bd128d047e05e893a823b02f449a4107817a20d2080c0bd125103fe05e83f881eb02f44924037817a00da044c0bd0111038605e832281b73bfc774855f1df9034e65d884081830004060924701b5031638682048183154408340bd817a0c4467f40bd8002225a05bd5cd000102b63178f5e811f559c1444085a05258ec80a407f8d56536a037c007050e20e44f140698c361ca44f140678c6256aa02fc69d0d2a0284188821905d1016e68781b080b30abc0ef40578ec2373202ac56f049d01367928fd5010a060c9548f4c806300c47a1403f8a4e012201cd1fb046a26e200dc6810995003602891fc800f00fc73682c7007e39b402b8fb3001a3cdc01c8e1701ba006c8a580071f6a0134776814900aa04140c0843707fa32247d8806927c5015e01c801b2296001c7da804d1dda00fc736800d1e6e015c78a88b30402135c26e8fb927963ec201cc0071f6a003479b82c91f66157c02a805b007e39b495280071f6a003479b804d1dda015c78a820100723eca02bc03f01fd006e3ba800d1e6e0134776803f1cda006c16340079f6e12f401f8e6d001a3ee40d58f49001a3cdc01f8e6d000e3ecc7dc81ab1e2a03940268328800f003479b804d1dda00fc7368007133a059c75e93bd0ee61e2c1de931f1c2d0136180803f80b200fc78a800d009a015c776404d9f6e013425e8ebd00b2461a026c04d09ae00fc78a8fb903523bb40068f3700b2035c3c9404d807e3c540068f371f6e017c7d994751c2e02347da815700b2265c033803f1e2a003479b8fb700be3ecca3a8e17011a00ec7dc8fa903523bb47da815700b2013400380550862156c93a89e3226e09d4a458f8f1f62085426e81d3192e28b409993f3074a1dd475e81010e7d019e006837480bf003479b8fb500b2035c02a855f07b234f402dc4d70031016601f8f15056e) (ReplayFast.packedGroup 6 0x15dc166404386e2005c1b9403d8d66060a014c5350a6e0222011c3190dae0a2a00bc01706da008c01480008047005c1b6802300534ba40d1807a8047005c111836b008a010200bc02906d600241b68291038e00f400086c100860beca2e9359265a02840ff868f0dc207745f582a104fe0a0403180a9002e008c0258ba70b8e16bc412884110e224bcab386110c1a2aca025c34b068e2acc567956721d216ba021c6c106d60db49c4925324520ac464a82e50bc208249e6403d80520dac004836d050a2ddc17d804b007a41ec35791570e3a010c63a82ed2992201c5408269159a24747c48e8f19c2390a025d389208a03f201ec029050a081c0e78a3706d6002401e828506d603dc04b80a3054d00f6014836d05f607fc1b5800905220a8456689db012e592c03e8099166e4d6499686cb1452559c056887308e6209c2d786bf142500a61b58009039e03dc1b6829102ba00f4025806b0346066c51b8075053a0a8408e89db012e592c59b81431cbe4b9c04980ad1e5a3fdc817802908e60c9c48e926313f101f604b836b014101d601e819b03460dac1b680750142140c00540758466081c01e81a103460dac004804b00d603dc1b68097054e49fc04b86c105b601d49e6909b006a00b403e83e11b76246c0f18169002a0f1a03ed58909d2026203ac3992a6501ae1b5819b2079012e01e819b03460db41b5806b009641ec868800b9e5a3b847e5800b1f0d01ae1b581a10a061b0493885eb0be60284031c36b20f608cc84d828f0085012e6e3804a807b0dac00480f702ba00040cd86c103460284157806304662df495483970079018e6728f2c809f129c29283b511f5012e83d82b2808b43040cf929a80870dac38e85e08083025c0044029966e0a441ef83991f1a026448e80a480472b5454a834b15b5007e5998a80802f005c1a5834715a5005e54783531775001698f8f2b0ab23c0c71f8189000a000416082dd03420dac695400da14a4d5a004c009001a49fc000400d80123b2400691871de5002600b8005003e3c7a002c00d1de6041400b80231faa03e4004800507d205140974005802e008c7ea80f9000a058c0068ef31fb24f8c7f18fd30aea0f84a458441022e126431181ee80131dec3e180091fb2005c0118fd501f2058c1f48089042e00347798145000a500c37280e1061e3ef2004c0091cee005c0d28fe2801300347798105002e008c7ea80910012018c06a80d91c4e3e940148fd108324aa2014c0231faa005c7f2877b0f861dd40068ef300523e4c0208fd307c2041ca228fbc808316ac0b24029802e008c7ea80f902c60034779804f1b0a39bc11783e11fa60df40b2873f0b52074c10a828104f60664a47400981220034779814d0ef21d843ba8105002e008c7ea80f902c6013c6e6826900523e947f293db1ede08cc04483e507c23f447e9804106fa0594004873f0b523e4c0e9821480530034779814d00463f540278fe507ba08a49e386fd1fa234fc713402393ae3f641ec800d1de6013c011814d0086389c989877300524afc78f404380463f7c7ec800d1de605340148f1f020a13147e8931f1cee151ca174029803e005a002c017000a007e0cf8fe2800b3f8c78f80291fa63f7c27e800d1de6041400f8fd113ae3f641ea814d09ae005c0b18d85000a1b0403a81950efa0b54405951f0a3d00a678f801f1fa20df40068ef3020a275c7ec83d5029a135c03a81650eea1df43e7880b071e147c2e18fe4802f005c4eb8fd8802f005c7e8801f898a3f7a00bcf411fc6007c00b8023846e3ef47f28225043e3dbc16b8f92803f039406b8fd51cee112401140178a22005c04e801f23a259d47ef401f801a3bcc7a08149009e4f1c404879107aa057a00bcf411c4e3f7c25e84c51fb23f441ea80291e3e005c003801f04523f9200fc00d003e3bca00bc0431fbe12f400b91d11fb213147e883d51e82389c06e809d1fc600347798149009e03ec02284dd1fa611041f083bf03be12647f2837b1f7a0ff41158dea808b010c01480951451010e71380291e3e3d040068ef3012a03740a4804280533f7c25e801723a213147e88fd9098e389c04e8fe3001a3bcc7a081491b0a04240d58e77011a012c022807d1f9e00a47d280fb00d63f4c1f08195210e212c24c86230cc207a4199820a808b00347798045226e522c0358fd280970034779844128b6012a03ecfe31fbe12f4263809d1b0a01f47e9819519ae46e405a407d801a0e7cb2f86d50169012e2188441282636647e940179fbe13147e88e27013a3f8c00b83fd08023f5451b807d00960cea00bcfdf097a3f642628fd107aa02740068ef31e82052451b833b09ae005ca11409d9fc6093c7ef4017802e459a011cd8501c6037406b8fa51c4e39dc95280e90822107c0f8400d9fc6068c7a0809d0296053c0fd8fd923a2037c1b981a91e3e3f3c0d681571cee02440148fa500463f447f28041047e37343af800d03d907ee0d48f1f1e82052c7ef8a99097a3b220a7cf41013a36141b981a91e3e3f3c10181ad1cee09440a781fb1d910946446823f84ea07b2101c09d1fbe02bc51b414b81ae06b473b409d86e636140d4809d0a063f7c17a84b70441037e1ee8fe480d7053426e8fd11fca0f4401d804f01be3e9411f8885272e1f643ea87e3040610ac2d485ab0b9610c47c9814b00d5)) (q (ReplayFast.packedGroup 6 0x119424c8623266a3c1c31591272396035c0648a25144e138c50f40d794da0b6442f40c9819228fc2718a38819329a452b8a5f2c8a43a4a9640bf810e02a42aa81cf015a0da40058017038e425c51e84d71d8e37f40068eb88153071c0058369017e0d6c0548971001a4fbc7d140bfabe608c2056c36900b1002e0a181a1002e002c0d180c9015a02fc0cd80071f363a347968f8701b237343b18886817f068400b800b050e03240d180ad13c6000418880bf05c2010a05fc00b0342005c14381a3019202b44f1800103360c4c08a81cf24fe0d6c05f81c081ab3db47c086e91f11002e06b8503000203541b4819b03464fbc00540d7834636ec06a83690336068c06481a1002e0b040038e8d04e60bdc7e58e8d1e5a03646e6875f0f7e42340ac81512052044477040d585e6010a064c1a31fed02fe00b80030b9240acb3a866c8113552475240778a2a57c200ec6c10e3a0224062801d0562010c64a831d02fe01dc00b8a6720b101de0eb807681130ac48c18853008632549c0868f0c0a0c740448387004102d655c85c3155d02b62128e6104de39a2052c15324c101de2a2801280cb181412582490319007615886c10e1a416492b80210c0a092c0528167097a0194260801d048a02b42cf8a670de601da056c3e90a7a122443b40a5a0b217ec9c482b121320bac0138235282207da00fc0a506d24dbc0528017062227ac353836920f6001c1828315003e18bc056812712422ae42e686ec815b0da483d81fc803f029418883690012410c00f40a5814a005c0038315067e0c444f58097015a414481e8099208a35140ce89e323fe09cc1658e5c815b002418a831120a202646a28ecf05963dd2054c00113d502961b48008814740ec7cf8c60813b24745298c60813342248fd810b066d0156011801700aa09c405a4083abe6120202ac055205501de0b3908f032e3d8409b4055810601dc00b802300aa1b7a04ac5290a4a0402041c01700460154a3c8c1500ef0004041801725c601dc2ae80af0422120203bd5cd012a020c00b802300aa0a8404c96750cc619840d9807703e5026604180170046015415082a5013206cc26285450c46078204cc017263e06ca04ac017004601546dd4083802e51e425e80af01061c242a28001098a04a4064843e8107005c25e80af28f2008c02a82a10106069cae580012b9a01da041c017097a02bc041816d0675020e44080170046015425e89fd28f205c4a8b8373000206d493c815b020203242438e4120760cfc1508023010602ac1028af117922fd45e6832b1721015602a80b48107008c55e407980fa2dc400086c1077201e42ae8737022501e600086c109a61a541dc8b7116fe133403c816b12b659ea03cc00100f2109ca639457283a048c1d883690c4e332203cd2a90ab201c60cf902a80d302bc2c3405982864d64000404b8a8201f201fca03069229a2017c02f1482012c1118a42805f012c521870b007e28fc0178a3d13aa01a451484a70db601e4432917500b227ac3128071147101e6829805913d501a603c80690106278a034c9d5005e28f401f8a3f0096290c04a8349069e01a44fd4095852608f4351825f058e0262041c04b24ea290a03cc02f147a00fc51f86a30096290c4ea86330c5a18c44f18a3b1436478c2a68a37010621443a1905304da27ac1a4810313f5012e0178a3d13aa00fc51f912714821a8c31786c50c221c9c90f8873121a01e201fc02f147a275401f8a430096472c04a926d2ace28a201fc6b3005e28f4368803f0ded012e50d804b135228da025d12714821acc30891cb147256f404e8a3b06920d3c36989fb13d61ad4025905e813b1abc52086a90c621accb0f8a290a4e42da04aca3913aa1abc52086a90c5e21cc437874320a6469c4f5833f118a0abc56585c121360e8c51d402f807a00bca84809d1486025451f868302ed0276947802e812b00bc01e88a90726275404a833f2a9629041a4834f13f627ac65e80be812b00bc241803d07e2479c51c86a513aa185c31180952b9a2904a29863b222a278a04ac02f090600f41f891e7147222a41c489d513d6449c82082bf148100be01e802f04862902017c9d50c36286c9b58a430c7200bc4f5834f20a6217481c91df145249b4049d453147d00be9b58a1b0c4600f40498a3f004626a418f8f07237228ec0178a290ab64442049ca1b26d6290c31c89d50c36188c01e809328a60cfc1a489fb27121c34360903d03b644840bc81f9005e061a049c61b1486031416189fa807b00f4521936b13aa150c520853f146e45f451f86a324b6218c40e8865105a00f45218a3d010628a404984551435024ea6b807881070b4c03cd1cb147101c635e839b20aa01c403c4069aa4a27aa01ec0950d66024c03489fb13aa48940418a29023e1b3401e8859136218e451e94f9143500f619f803c812b024c4ea809d13c628fc351925b10ba40e49738094813b18ec51f86a31abe578a04cc1e520aa28e2049c543148101a62a18a410126275450d834900d24ab442e9039043602568958a3a812718e44ea834900d2216436586cd1476089c5144091ac8a436ca6b408d942a01cc532407d8d76000203dc3cf200e0f2c808404186ba010203ac3190085014e02980511f2d01ae34486f880730b7c01c406382c20b8a015c4b50055012e25a823a808b) (ReplayFast.packedGroup 6 0x5b402b4009a5d201fc51b4005801a00240178005001631c2002c005001200bc00f801702d60a3497a967b07ce115c014803d084e2dfca2b8f648053005c0548ea11479002603c801f00524bd41f18009000a00041f383c902d659ec6f083fd0396002c00b8083000e01341f88d2f000a0024008404d8ab63b8474390212016405446584ad01ce0132041c04300061ce475b92f680f3001400f802925ea0f9c05480788053002c079401f8ae615e48154009839e002407c83e901c200241f4800d25e90026006816b00523784146898125ea020c00b836908ae0024058801f012e40f465e938902f6061a04bc36902d6260400f903d033a067c0ba80fc8053072c190802881071b7497481a3033e4a2ca2e8001005d02062a581b080df10f41c083fa80bf000c017c02f1451013e074800880970154153403f805e57cc514402f81ba013c01f84d7009645f413389fb14861a8c01781470e52487c4f18635021d013e8be8a3e80974dac0258a3d09ae070a025d36b147a28fc06e860d26d6579c51b913700960ff435186c90a2a00fc3888863103a1bac2e380bc80974a3c26b80830096579c51b8497009e14540f38131203500ae355802a807f00fc1608096807f27ac19f807c801f00fc02f800f00cf157403f400f80be00fc03380bb06a62c5414986551892002400380030232005c5c78d3308ca27f4007853c80cf017c58a861100ce01bc0408729017d02060338baa80ff05b4162406780be01c4000405f962a18cc01f805f01be351c501814104ce019c5b3807186220d54021406781be184403f405f94d600fe58a86dd00be019c100806f007d019e5b3834f00e1017e89b805f0c660a4caf38c490c222d9c0388e9110ca467c4168263137e019c32f95a9014e1194af38081000224745098057216102060008a2480e3000406f405f8dba579c624870b06225174110954717d63a9402f84b7001602fc08c84652ca90196120835f0c7619e201ccb8f1a6614f4264965480574734829809a800b001404081630056074429e402b897a001407880f90982109c26180f70dae00ac6b88db504320434004883b13a22a1c1a580ac800b073c0388017000a058c0328049251e026429e94032432130c2608511008619b41828039019228bc6308a2314b61694351809d02e50266385810280cb002c03281070d2e5152032c00500e213040b1853d07c60024021801f197a019482c8098803f290c00f831101c5041e03881630207010c18f81eb025501c600b800502fa0da40058c17033e069425e81072806040c038868b1f8901c62ad807114ce0cf472f80b680e310c41f48e9d07fa01c43ab4107834a067c00b80071d163fd48168f2b1f8e3a8411589e480e348b40ea84471d6d001600280b1008500160e784bd00e20012081c70b0da20862002c103001605f400281b726e2000a002c19d097a0012081c2dd000103f6b24804a808308cc0fa82bd016d006600c8040807f006401f408d8032023204bc019012d03ae00c8b3681d300641a040e58032063a071c01913e5037e00c8a6881bb006452040d98032277a06bc0191465034e00c8a268193006453240bf8032319a05dc019192502e600c8c62816f00641ae40ad80322a7a055c01914ad02a600c8544809728240398a228033012c00c40a18dae0a7c110409b805e2742043cfc523620382041c08718c101361be8dea8097410c2ae804b01060132043c073142501f6188804280ef193c865407587c24b6202dc001146d015e06b8019a0860064025c0010099006638482050032016cadc804b06220d6c05087090dc235240758cc08097015c28a804b2b9a023c43a874506b602849aa8075017202ec0168f8280eb0d6c93f83110142013435d84bd0ac606e404d95dd279a0dba02dc05700961c24102835b2b9a41ec61782991855013613c86b920860134ae689eb0caa02a2026c0570096013451e83fd00661c2403b800d0dc6050c2aa805b00e901de51b8077145101368b7807d010e0d6c51b804b00ae02ac51c860f0d8a0132055d5cd1479021e821808713d602a602b804b0d8a28f44fd936f067e0facac989e2810f015c025807d146e185451c407d8096015cb1a934d13d628f451c827713a9013615780d280970a54521804b009a0a54626404d816e013414a8ac0809b021c03e82951962015c05580a900020d6cadc8009009a0d1cb3a8bb90b9a390a054c29518c901361fe8473009a52c471a4087852a449c5ef4075801a0b2202bc6af147e410c00086af00ae01be5d583471579015e1ad8008809f168c51b4033941601cc51e400d801a010c0b68033009e00340048017000e542c26b800b039601bc03a82550152067c056941d0116021c7ba8eeb1cba3c44090827301b2015c3c040ad84b2476c6f293ef05ae0b048e38de28153001c0378eb723b6021eaf993ee8067071c0548087034a002c0e586e3006502a60e581be80eb278400f89dc809f01d4006c369237202a40d2819f039e02b41b4800b002e02fc103800d000e013c13480c901af00f42a240c99e563f1c7808e8b020a036409f400d817e081c05481a5015a0da40058017038e0d6c03793ef0019013e0278364801b434c2538525224e003416887ac817f02a40d28555015a542c05f81cb002e021c0e78a37067e06e403781ff0cda))) (q (q (ReplayFast.packedGroup 5 0x561508055002e004c004825d00d219841518133008a16041b3816f099a4be440b82bb0b6e005401782bd1705005609d816e80270054009807d002e007c0108101027258e49d883390031008600a82a100260a9400f8095094e135c03e8055002e561401080812c724ec4068833901161eb43b2804f018e474401880db024204143bf8777026900860a18012803f00540098017041d005600a801706e6007c02a801300fa025484480190042015c1bf84cc803f004c04a8017049900560098095094e005c1b9801f0a96005200fc50705ea141200ac01500fa04248fd8042802b004c04a84a70a16004c04a805500ae4be2009c2a5002e4dac00a801f002601a40218493037d007e02a8017015e015a00ac055005e005c1b98027024a4142008c04300120dda006c01105363a92004c01f001a0054150802300aa00241b3801705220cfc93d89eb13c618ec15b872710e621bc8cf87430056036411e91c50156512c2488040801b005402a800c803f005402a803f016d00560048015003e000c006c00d1485007e00a801f0012000c51e401f80120054001800d067e18bc51b801f005e099c1aa89eb0e4e21bc3a18e9101b9007e3178555003e1834049401f81be034c0468091239602aa00ac367126100369b5836725f60024a85928f002e000c00686dd003e41f402b8038801b542c02f8009802e00240da83672056015c02a8dda801300340048367002e0054014902b00ae069ca3c8e4100ba01b401d8001058240ac01681bb031640bc7e5822b131e4f8476c83d7098a401a016cf39052e3d3a014c1a728f200a46dd902b00ae12f400082af176a02841468df91ca60714059804b2c92380c7578e571eb209a40a8822b018500a60b080fb2cf6018c04340158012005c0d9801502c227f401482a10cc2198c0168dbb03e500b68159595015100a60148a7e802b005c0d9804d001200341b38037006a00b415c8807002a4b1c17e868b00a214f41e1902b13fa014c8f0818500f600f2028c0170366003440380ed06ce0f245c7902b019e0a0c11c83c700a600f67968fcb1eae3e6c7208155043a016a01bc13d002e06cc026800906ce00f42f886010bf203d404f80ff041a07cc24b8037053a04744fe8383254a0f240ec8fcb1eae3904052819100a6055401d95a4807b005c0d980ed001200341b380511cde00f429e902b13fa061426480ef019a0632028c01703660d9c1e48b8f04fe032c7968fcb1eae3e6c0aa8051043a4784720805b80760604ad2404d8012005c080804d276243940068055005d0136321848704b627f201ec06b235900a60678d32803f0d5402d400da056) (ReplayFast.packedGroup 4 0xa44f5402d818a006601f8018801f003c4ee402981d6290c06e8a3f04ca275200fc01f0e1d006eaf9801880230c4400840158036005200ec6550039009e32a80a2804b1f7c00a401380260052011d36b002900863368014803f1a8c3558b66803748a4009801b0e410076af38015003e40cc92994ff0002012400e8077019606ac885929900ae1a24072826100410076af3801c803f007c36e82010049008694780010065007e36e90672a4a579c00a800100e60074003829301350076004949c80370d5400e4015802a129c05c801f18ca006c5d49225238603140de8c6118a22d943508abb0d8a0d3c136886510ba45d481c952b2a5e561a00dd5f318ca02e45b283450036217481c80651626089c144401f947a005425381c90001005605c8c2f003e28f40388ba9069600540e681c92bce235c63084a3188e04b436485150036218c40184de802b319400f8a3d017201c45d4834b185e006c42e903900ca005404782131625007e0008a3c803702e48d38b99082d005618882c505f61574005801080270a8c00b801306ce002412e80690cc61984099801500d201142c0801b035205ba00dc069008a16042478129016e0cbc123806f0036579200ac01300120a8c00b825d00d204cc24486610cc60a8400a812902b602dc38681f3035d)) (q (ReplayFast.packedGroup 3 0x7fca2e86e103963adc0e38059002e001c0dc92e9067e002408d82e1002a23dc009401587ca0f84a4680851862064c1d480d50f0a095c4138ab5155e02d4422400980160bec36080171d4a0034044822d00c241941f282068007002400280c1216a000a004c0c1001245fc0014013a0760c92007c0dd003628a400d802f001e004c00c801521c644ac8ef862b0c76278c86680470426288200ac01b005e003c4378743005600544f5401b8282006a00cc00f0046290a007c01d003245f400780d712ce30c2007c0dd003a559c4378743003200bc0758967003e494c007401d803200bc00e8a42803345f400c801d005a) (q (ReplayFast.packedGroup 2 0x40ec618400786d2000c0008355000a42d400582fb03fe517437086c303963adc02c8017000e06e4974833f02e206740048025001a2fac08d8013002a006404282530785006661883a901aa095c5448ab506b229ba009c017004200260018369000a42d400b802700060da40008005216a06740b8800b05f6) (ReplayFast.packedGroup 1 0x7800100fa001400180110001000e00192e900cd00160008005216a0da400b800300b2002ca2e86e1000e002401380208013002c0db8075010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30463 : (runProg 6 (evenMask 217) (s30463,get4 s30463 0) p30463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h116 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z7807 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R Z938 u27 27),(R Z4822 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z5722,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R Z6791 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3967,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,(R Z5084 u86 86),Z1162,Z1162⟩,⟨Z2058,Z5860,Z2058,Z2058⟩,⟨(R u121 Z2930 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4269,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5267,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2234,(R (R Z6230 u64 64) u128 128),Z2234,Z2234⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4638 u45 45) u109 109),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5413,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),(R Z6562 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3446,(R (R Z7560 u64 64) u128 128),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3784,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z4854 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,Z5746,Z1968,Z1968⟩,⟨(R u117 Z2781 117),Z6843,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4028 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1217 96),(R Z5137 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2082,Z5978,Z2082,Z2082⟩,⟨Z2946,(R Z7066 u116 116),Z2946,Z2946⟩⟩,⟨⟨Z461,Z4310,Z461,Z461⟩,⟨(R u96 Z1438 96),Z5303,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2268 u42 42),Z6306,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3208 u128 128),(R (R Z7366 u46 46) u95 95),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4668,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1770,Z5556,Z1770,Z1770⟩,⟨(R Z2608 u116 116),(R (R Z6671 u64 64) u128 128),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3528,(R (R Z7642 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3828,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2008,Z5813,Z2008,Z2008⟩,⟨(R u117 Z2834 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4162 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1288,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1288,Z1288⟩,⟨(R u106 Z2177 106),Z6046,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7126 u116 116),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4510,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1505,Z5359,Z1505,Z1505⟩,⟨(R u106 Z2386 106),Z6358,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3323,(R (R Z7452 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R Z780 u15 15),Z4699,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1814,Z5586,Z1814,Z1814⟩,⟨Z2667,Z6713,Z2667,Z2667⟩,⟨Z3585,(R (R Z7722 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3875,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1099,(R Z4897 u78 78),Z1099,Z1099⟩,⟨Z2028,(R (R Z5832 u45 45) u109 109),Z2028,Z2028⟩,⟨Z2895,(R Z6968 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z347 4),Z4220,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,(R (R Z5200 u45 45) u109 109),Z1331,Z1331⟩,⟨(R Z2214 u47 47),Z6146,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4598,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R Z5391 u45 45) u109 109),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6470,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3386,Z7502,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4767 u78 78) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1851 68),Z5687,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R Z6746 u116 116),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3641,(R (R Z7766 u47 47) u116 116),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),(R Z4838 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1947,(R (R Z5727 u45 45) u109 109),Z1947,Z1947⟩,⟨Z2753,(R Z6803 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),(R Z3994 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1177 u95 95),(R Z5106 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2064,Z5865,Z2064,Z2064⟩,⟨(R u121 Z2934 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4278,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,Z5280,Z1410,Z1410⟩,⟨Z2238,Z6254,Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7301,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z660,(R (R Z4643 u45 45) u109 109),Z660,Z660⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6626 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3458,(R (R (R Z7566 u64 64) u116 116) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3791,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R (R (R Z4868 u45 45) u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1973,(R (R Z5789 u45 45) u109 109),Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z6850 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z242,(R Z4039 u78 78),Z242,Z242⟩,⟨Z1235,(R Z5146 u86 86),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5993 u95 95),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z7076,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4398,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1469,Z5328,Z1469,Z1469⟩,⟨(R u106 Z2272 106),Z6322,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3233 u64 64),(R (R Z7392 u46 46) u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,(R (R Z5562 u45 45) u109 109),Z1787,Z1787⟩,⟨Z2613,(R Z6682 u116 116),Z2613,Z2613⟩,⟨Z3540,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4885 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,(R (R Z5820 u45 45) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2844 117),(R Z6899 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4174 u86 86),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1302,(R Z5182 u86 86),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z6078,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3002 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4529,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,Z5366,Z1509,Z1509⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,⟨Z3351,(R Z7475 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z791 79),Z4727,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨Z2672,(R Z6727 u46 46),Z2672,Z2672⟩,⟨Z3591,(R (R Z7730 u47 47) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,(R Z4901 u78 78),Z1129,Z1129⟩,⟨Z2033,(R (R Z5836 u45 45) u109 109),Z2033,Z2033⟩,⟨(R Z2908 u116 116),(R Z6979 u47 47),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4224 u45 45) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,Z5247,Z1338,Z1338⟩,⟨Z2219,(R (R Z6166 u64 64) u128 128),Z2219,Z2219⟩,⟨Z3072,(R (R Z7201 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z589 68),Z4608,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1644 96),(R (R Z5395 u45 45) u109 109),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6486 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3413,(R Z7518 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z873,(R Z4788 u78 78),Z873,Z873⟩,⟨(R u68 Z1862 68),Z5693,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6767,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3647,(R (R Z7779 u47 47) u95 95),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R (R Z7826 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R Z4845 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,(R (R Z5731 u45 45) u109 109),Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R Z6825 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4017 u45 45) u78 78) u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5112 u86 86),Z1182,Z1182⟩,⟨Z2072,Z5869,Z2072,Z2072⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4286,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z5286 u45 45) u109 109),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2242,(R Z6280 u46 46),Z2242,Z2242⟩,⟨(R Z3180 u64 64),(R (R Z7319 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z669,(R (R Z4647 u45 45) u109 109),Z669,Z669⟩,⟨(R Z1738 u42 42),Z5529,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6642 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R (R Z7587 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4873 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R (R Z5793 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2809 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R Z4046 u78 78),Z251,Z251⟩,⟨(R u121 Z1268 121),(R Z5161 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2163 106),(R Z6018 u47 47),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2974 121),Z7084,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4478,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨(R u106 Z2280 106),(R Z6336 u46 46),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3254,Z7403,Z3254,Z3254⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4683,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1796,Z5568,Z1796,Z1796⟩,⟨Z2639,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3550,(R (R Z7672 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3859,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R Z4889 u78 78),Z1079,Z1079⟩,⟨Z2020,(R (R Z5824 u45 45) u109 109),Z2020,Z2020⟩,⟨(R u117 Z2848 117),(R Z6928 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,Z4190,Z330,Z330⟩,⟨Z1310,(R Z5186 u86 86),Z1310,Z1310⟩,⟨(R u106 Z2186 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3026 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4538,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1519,Z5370,Z1519,Z1519⟩,⟨(R u79 Z2437 79),(R (R Z6400 u64 64) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3357,(R (R Z7483 u46 46) u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4756 u78 78) u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),Z5676,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z6734,Z2680,Z2680⟩,⟨Z3609,(R (R Z7747 u64 64) u128 128),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1135,Z1135⟩,⟨Z2041,Z5843,Z2041,Z2041⟩,⟨(R u57 Z2914 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4238,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1370 91),Z5255,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2223,Z6182,Z2223,Z2223⟩,⟨Z3076,(R Z7253 u46 46),Z3076,Z3076⟩⟩,⟨⟨Z599,(R (R Z4622 u45 45) u109 109),Z599,Z599⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5403,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2485,Z6506,Z2485,Z2485⟩,⟨Z3420,(R Z7533 u95 95),Z3420,Z3420⟩⟩,⟨⟨Z888,(R Z4795 u78 78),Z888,Z888⟩,⟨(R u117 Z1900 117),Z5704,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z6775 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3672,(R (R Z7787 u46 46) u95 95),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7835 u116 116),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R Z4850 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z5737,Z1963,Z1963⟩,⟨(R u53 Z2761 53),(R Z6835 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4023 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z5129 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2078,Z5962,Z2078,Z2078⟩,⟨(R u121 Z2942 121),Z7056,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,Z4298,Z436,Z436⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5291 u45 45) u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2259,(R (R Z6292 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3204,(R (R Z7352 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z678 u46 46),Z4652,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u106 Z1752 106),Z5538,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2576,(R Z6662 u47 47),Z2576,Z2576⟩,⟨Z3501,(R (R Z7622 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z35,Z35⟩,⟨(R Z1018 u116 116),(R (R (R Z4877 u45 45) u78 78) u109 109),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z2001 u47 47),Z5800,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2820 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4142 u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5166 u45 45) u86 86) u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2173 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7112,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4494,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1497 u95 95),Z5352,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2285,(R (R Z6346 u64 64) u128 128),Z2285,Z2285⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z758,Z4694,Z758,Z758⟩,⟨Z1803,Z5576,Z1803,Z1803⟩,⟨(R Z2661 u116 116),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3570,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z4893 u78 78),Z1090,Z1090⟩,⟨Z2024,(R (R Z5828 u45 45) u109 109),Z2024,Z2024⟩,⟨(R Z2880 u64 64),Z6953,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4211,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,(R Z5191 u86 86),Z1320,Z1320⟩,⟨Z2191,Z6114,Z2191,Z2191⟩,⟨(R u121 Z3036 121),(R (R Z7166 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4551,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1533,Z5387,Z1533,Z1533⟩,⟨(R u79 Z2447 79),(R Z6442 u116 116),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3376,(R (R (R Z7488 u64 64) u116 116) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4763 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R (R Z5683 u45 45) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6740,Z2689,Z2689⟩,⟨Z3632,(R (R Z7762 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3943 u45 45) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1152,(R Z5077 u86 86),Z1152,Z1152⟩,⟨Z2053,Z5855,Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R (R Z7006 u47 47) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4246,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1387 91),Z5261,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2228,Z6214,Z2228,Z2228⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4633 u45 45) u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5408,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2493,(R (R Z6530 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3427,Z7541,Z3427,Z3427⟩⟩,⟨⟨Z914,(R Z4814 u78 78),Z914,Z914⟩,⟨(R u117 Z1913 117),Z5718,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),Z6783,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3682,(R (R (R (R Z7796 u64 64) u95 95) u116 116) u128 128),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R Z7809 u47 47),(R u1 Z5 1)⟩,⟨Z940,(R Z4823 u78 78),Z940,Z940⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨(R u117 Z2750 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3978 u78 78) u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z5086 u86 86),Z1165,Z1165⟩,⟨Z2059,Z5861,Z2059,Z2059⟩,⟨(R u121 Z2931 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4270,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5277 u45 45) u109 109),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2235,(R (R Z6232 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z655,(R (R Z4639 u45 45) u109 109),Z655,Z655⟩,⟨(R u65 Z1698 65),Z5414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),(R (R Z6566 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3452,(R (R Z7562 u46 46) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R (R (R Z7842 u64 64) u116 116) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z4855 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1970,Z5748,Z1970,Z1970⟩,⟨(R u117 Z2782 117),(R Z6844 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4032 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1226 96),(R Z5139 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4374,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1439 96),Z5305,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2269 106),Z6310,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3209,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z738 79),Z4670,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1773,(R (R Z5559 u45 45) u109 109),Z1773,Z1773⟩,⟨(R Z2609 u116 116),(R (R Z6672 u64 64) u128 128),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3530,(R Z7650 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3829,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4882 u45 45) u78 78) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,(R (R Z5817 u45 45) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2835 117),(R (R (R Z6883 u64 64) u116 116) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z304,(R Z4164 u86 86),Z304,Z304⟩,⟨Z1290,(R Z5174 u86 86),Z1290,Z1290⟩,⟨(R u106 Z2178 106),Z6054,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2999,(R (R Z7127 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4518,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1506,Z5360,Z1506,Z1506⟩,⟨(R u106 Z2391 106),Z6362,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3331,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4702,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1815,Z5654,Z1815,Z1815⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,⟨Z3586,(R (R Z7726 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3876,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1100,(R Z4898 u78 78),Z1100,Z1100⟩,⟨Z2029,(R (R Z5833 u45 45) u109 109),Z2029,Z2029⟩,⟨Z2901,(R Z6969 u116 116),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4221 u45 45) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,Z5224,Z1335,Z1335⟩,⟨(R Z2215 u47 47),Z6150,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4600,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R Z5392 u45 45) u109 109),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6471,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3388,Z7506,Z3388,Z3388⟩⟩,⟨⟨Z859,(R (R (R Z4776 u45 45) u78 78) u109 109),Z859,Z859⟩,⟨(R u68 Z1853 68),Z5689,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3642,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3732,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u91 Z952 91),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1948 u46 46),(R (R Z5728 u45 45) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6804 u116 116),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,(R Z4008 u78 78),Z175,Z175⟩,⟨(R Z1179 u95 95),(R (R (R Z5107 u45 45) u86 86) u109 109),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2065,Z5866,Z2065,Z2065⟩,⟨(R u121 Z2935 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4281 u45 45) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5281,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2239,Z6266,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7302,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z663,(R (R Z4644 u45 45) u109 109),Z663,Z663⟩,⟨(R Z1734 u42 42),(R (R Z5524 u45 45) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6628 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,(R Z7575 u47 47),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z4869 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1974,(R (R Z5790 u45 45) u109 109),Z1974,Z1974⟩,⟨Z2806,(R (R Z6852 u46 46) u95 95),Z2806,Z2806⟩⟩,⟨⟨Z248,(R Z4040 u78 78),Z248,Z248⟩,⟨(R u57 Z1242 57),(R (R (R Z5157 u45 45) u86 86) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6002,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7078 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4406,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1471,Z5329,Z1471,Z1471⟩,⟨Z2273,Z6326,Z2273,Z2273⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4680,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R (R Z5563 u45 45) u109 109),Z1788,Z1788⟩,⟨Z2623,(R (R Z6686 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3545,Z7661,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,⟨(R u117 Z1069 117),(R Z4886 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,(R (R Z5821 u45 45) u109 109),Z2013,Z2013⟩,⟨(R u117 Z2845 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4178 u86 86),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1305,(R Z5183 u86 86),Z1305,Z1305⟩,⟨(R u106 Z2183 106),Z6082,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3010 57),(R (R Z7141 u46 46) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4530,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,Z5367,Z1510,Z1510⟩,⟨(R u79 Z2434 79),(R Z6390 u47 47),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3352,(R Z7476 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4730,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1822 4),Z5662,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2675,(R (R Z6730 u64 64) u128 128),Z2675,Z2675⟩,⟨Z3594,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3880,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1130,(R Z4902 u78 78),Z1130,Z1130⟩,⟨Z2035,(R (R Z5837 u45 45) u109 109),Z2035,Z2035⟩,⟨(R Z2909 u128 128),(R Z6980 u116 116),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z4228,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1339,(R (R Z5250 u45 45) u109 109),Z1339,Z1339⟩,⟨Z2220,Z6170,Z2220,Z2220⟩,⟨(R Z3073 u64 64),(R (R Z7214 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4610,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1646 96),(R (R Z5396 u45 45) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2481,(R (R Z6490 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3415,(R Z7520 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z877,(R (R (R Z4791 u45 45) u78 78) u109 109),Z877,Z877⟩,⟨Z1871,Z5698,Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z6769,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3649,(R (R Z7783 u46 46) u95 95),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u91 Z961 91),(R Z4846 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1959,Z5732,Z1959,Z1959⟩,⟨(R u53 Z2758 53),(R Z6826 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4018 u45 45) u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R Z5113 u86 86),Z1186,Z1186⟩,⟨Z2073,Z5872,Z2073,Z2073⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1424 91),(R (R Z5288 u45 45) u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2247,(R Z6282 u47 47),Z2247,Z2247⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7339 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4648 u45 45) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u106 Z1743 106),Z5530,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,(R (R Z7596 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4874 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,(R (R Z5794 u45 45) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2810 53),(R Z6871 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z254,(R Z4122 u86 86),Z254,Z254⟩,⟨(R u121 Z1270 121),(R Z5163 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),(R Z6022 u116 116),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7093 u116 116),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4482 u45 45) u109 109),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1490,Z5336,Z1490,Z1490⟩,⟨(R u106 Z2281 106),(R Z6338 u47 47),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3258 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4686,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1797,Z5570,Z1797,Z1797⟩,⟨Z2658,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2658,Z2658⟩,⟨Z3563,(R (R Z7677 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3860,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R Z4890 u78 78),Z1082,Z1082⟩,⟨Z2021,(R (R Z5825 u45 45) u109 109),Z2021,Z2021⟩,⟨Z2857,Z6934,Z2857,Z2857⟩⟩,⟨⟨Z334,Z4192,Z334,Z334⟩,⟨Z1313,(R Z5188 u86 86),Z1313,Z1313⟩,⟨(R u106 Z2187 106),Z6102,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3027 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4542,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1520,Z5372,Z1520,Z1520⟩,⟨Z2444,Z6406,Z2444,Z2444⟩,⟨Z3359,(R (R Z7484 u46 46) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z811,(R (R Z4757 u78 78) u86 86),Z811,Z811⟩,⟨(R u4 Z1831 4),(R (R Z5680 u45 45) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6736,Z2681,Z2681⟩,⟨Z3611,(R (R Z7753 u64 64) u128 128),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1137,(R Z5069 u86 86),Z1137,Z1137⟩,⟨Z2044,Z5848,Z2044,Z2044⟩,⟨(R u57 Z2916 57),(R Z6997 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4241,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1375 91),Z5256,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,⟨Z3088,(R (R Z7256 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z605,(R (R Z4624 u45 45) u109 109),Z605,Z605⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5404,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2487,Z6510,Z2487,Z2487⟩,⟨Z3422,(R (R Z7536 u47 47) u95 95),Z3422,Z3422⟩⟩,⟨⟨Z899,(R Z4796 u78 78),Z899,Z899⟩,⟨(R u117 Z1903 117),Z5705,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z6777 u116 116),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3675,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R (R Z7836 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,Z5740,Z1964,Z1964⟩,⟨(R u53 Z2762 53),(R Z6836 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4025 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R (R (R Z5130 u45 45) u86 86) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2079,Z5966,Z2079,Z2079⟩,⟨(R u121 Z2943 121),Z7058,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4302,Z440,Z440⟩,⟨(R u96 Z1431 96),Z5294,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2261,Z6294,Z2261,Z2261⟩,⟨(R Z3205 u128 128),Z7357,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),Z4656,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u106 Z1755 106),(R (R Z5551 u45 45) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2582,(R Z6666 u116 116),Z2582,Z2582⟩,⟨Z3503,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1023,Z1023⟩,⟨(R Z2002 u47 47),Z5801,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2821 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4146 u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5168 u45 45) u86 86) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2174 106),Z6030,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2979 121),(R Z7114 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4498,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1498,(R (R Z5355 u45 45) u109 109),Z1498,Z1498⟩,⟨Z2287,(R (R Z6348 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3263 u95 95),Z7448,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z771,Z4696,Z771,Z771⟩,⟨Z1805,Z5582,Z1805,Z1805⟩,⟨(R Z2662 u116 116),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3581,(R (R (R Z7687 u64 64) u116 116) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4894 u78 78),Z1093,Z1093⟩,⟨Z2025,(R (R Z5829 u45 45) u109 109),Z2025,Z2025⟩,⟨(R Z2881 u64 64),(R Z6957 u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z4217,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,(R Z5192 u86 86),Z1322,Z1322⟩,⟨Z2197,Z6126,Z2197,Z2197⟩,⟨(R u121 Z3037 121),(R (R Z7167 u46 46) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4590 u45 45) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1539 96),Z5388,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2448 u109 109),(R (R Z6446 u64 64) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3382,(R Z7499 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4764 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z5684 u45 45) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,Z6742,Z2690,Z2690⟩,⟨Z3633,(R (R Z7763 u46 46) u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3950,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1156,(R Z5079 u86 86),Z1156,Z1156⟩,⟨Z2055,Z5856,Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R (R Z7007 u95 95) u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4250,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5264,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2230,(R Z6218 u46 46),Z2230,Z2230⟩,⟨(R Z3101 u128 128),(R (R Z7277 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4634 u45 45) u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1659,Z5409,Z1659,Z1659⟩,⟨Z2495,(R (R Z6532 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3428,(R (R Z7545 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4818 u45 45) u78 78) u109 109),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1919 u109 109),Z5719,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),Z6787,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,(R (R Z7802 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R Z7810 u116 116),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R Z4824 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1945 u46 46),(R (R Z5725 u45 45) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),Z6796,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3986 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1167,(R Z5087 u86 86),Z1167,Z1167⟩,⟨Z2061,Z5862,Z2061,Z2061⟩,⟨(R u121 Z2932 121),Z7022,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4271,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2236,Z6234,Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7292 u64 64) u116 116) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,(R (R Z4641 u45 45) u109 109),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5416,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),(R (R Z6568 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3455,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3787,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R Z4856 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1971,Z5749,Z1971,Z1971⟩,⟨(R u117 Z2784 117),(R Z6846 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z4034 u78 78),Z225,Z225⟩,⟨(R u96 Z1228 96),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2097 57),Z5986,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4390 u45 45) u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R u106 Z2270 106),(R Z6314 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3211,(R (R Z7387 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z740 79),Z4674,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1777,(R (R Z5560 u45 45) u109 109),Z1777,Z1777⟩,⟨(R Z2610 u116 116),(R Z6674 u46 46),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3531,(R (R Z7651 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4883 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R (R Z5818 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z6895,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4166 u86 86),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1299,(R Z5176 u86 86),Z1299,Z1299⟩,⟨(R u106 Z2180 106),Z6074,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3000 57),(R Z7133 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z546,Z4520,Z546,Z546⟩,⟨Z1507,Z5362,Z1507,Z1507⟩,⟨(R (R Z2398 u78 78) u109 109),Z6374,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3337,(R (R Z7467 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z784 u32 32),Z4714,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1816,(R (R Z5655 u45 45) u109 109),Z1816,Z1816⟩,⟨Z2670,Z6719,Z2670,Z2670⟩,⟨Z3587,(R (R Z7728 u46 46) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1101,(R Z4899 u78 78),Z1101,Z1101⟩,⟨Z2030,(R (R Z5834 u45 45) u109 109),Z2030,Z2030⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6970 u64 64) u128 128),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4222 u45 45) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,Z5226,Z1336,Z1336⟩,⟨Z2216,(R Z6158 u47 47),Z2216,Z2216⟩,⟨Z3052,Z7191,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z586 68),Z4604,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R Z5393 u45 45) u109 109),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6478 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R Z7510 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z864,(R Z4777 u78 78),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5691,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3644,(R (R (R Z7768 u64 64) u116 116) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R (R (R Z7817 u64 64) u116 116) u128 128),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),(R Z4842 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1950 u46 46),(R (R Z5729 u45 45) u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2755 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4014 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1180 u95 95),(R Z5108 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2068,Z5867,Z2068,Z2068⟩,⟨(R u121 Z2936 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4282 u45 45) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1418 u27 27),Z5282,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2240,Z6270,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7303 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z664,(R (R Z4645 u45 45) u109 109),Z664,Z664⟩,⟨Z1735,Z5525,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6630,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,(R Z7576 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R (R (R (R Z7851 u46 46) u64 64) u116 116) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z4871 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1975,(R (R Z5791 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2807 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R Z4042 u78 78),Z249,Z249⟩,⟨(R u57 Z1244 57),(R Z5158 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2955 57),(R Z7080 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4411,Z493,Z493⟩,⟨Z1472,Z5331,Z1472,Z1472⟩,⟨Z2275,Z6330,Z2275,Z2275⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4681,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1789,(R (R Z5564 u45 45) u109 109),Z1789,Z1789⟩,⟨Z2634,(R (R Z6688 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3546,Z7662,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1070 u86 86),(R Z4887 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R (R Z5822 u45 45) u109 109),Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z6910,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4182 u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1308,(R Z5184 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2184 106),(R Z6094 u116 116),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3011 57),(R (R Z7142 u47 47) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4534,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1517,Z5368,Z1517,Z1517⟩,⟨Z2435,(R Z6394 u116 116),Z2435,Z2435⟩,⟨Z3353,(R (R Z7478 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4752 u78 78) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1825 4),(R (R Z5672 u45 45) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z6732,Z2677,Z2677⟩,⟨Z3596,(R (R (R Z7732 u64 64) u116 116) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1132,(R Z4903 u78 78),Z1132,Z1132⟩,⟨Z2038,Z5838,Z2038,Z2038⟩,⟨(R (R Z2910 u116 116) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4234,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,Z5251,Z1340,Z1340⟩,⟨Z2221,Z6174,Z2221,Z2221⟩,⟨(R Z3074 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4612,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1649 96),Z5399,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2482,(R (R Z6492 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3417,(R (R Z7521 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z882,(R Z4792 u78 78),Z882,Z882⟩,⟨(R u53 Z1874 53),Z5699,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z6773,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3651,(R (R Z7784 u47 47) u95 95),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z966,(R Z4847 u78 78),Z966,Z966⟩,⟨Z1961,Z5734,Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z6827 u116 116),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4019 u45 45) u78 78) u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1195,(R Z5114 u86 86),Z1195,Z1195⟩,⟨Z2076,Z5954,Z2076,Z2076⟩,⟨(R u121 Z2940 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4291,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5289 u45 45) u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2248,(R Z6286 u116 116),Z2248,Z2248⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7342 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),Z4649,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u106 Z1746 106),(R (R Z5534 u45 45) u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6650 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4875 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1998 u47 47),(R (R Z5795 u45 45) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4126 u86 86),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R Z5164 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2166 106),(R (R Z6025 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2976 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4489,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1495 u95 95),Z5338,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2282 106),(R Z6342 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4690,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨Z2659,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3566,(R (R Z7681 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3861,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R Z4891 u78 78),Z1087,Z1087⟩,⟨Z2022,(R (R Z5826 u45 45) u109 109),Z2022,Z2022⟩,⟨Z2859,Z6940,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z335 4),Z4206,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z5189 u86 86),Z1317,Z1317⟩,⟨(R u106 Z2188 106),Z6106,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3028 121),(R Z7160 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4546,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1527 96),(R (R Z5382 u45 45) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u79 Z2445 79),Z6422,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3373,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R (R Z5681 u45 45) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6738,Z2683,Z2683⟩,⟨Z3613,(R (R Z7758 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5074 u86 86),Z1146,Z1146⟩,⟨Z2045,Z5849,Z2045,Z2045⟩,⟨(R u57 Z2918 57),(R Z6999 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4242,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1377 91),Z5259,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2225,Z6206,Z2225,Z2225⟩,⟨Z3094,(R (R Z7261 u46 46) u95 95),Z3094,Z3094⟩⟩,⟨⟨Z607,(R (R Z4626 u45 45) u109 109),Z607,Z607⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5405,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2489,Z6514,Z2489,Z2489⟩,⟨Z3424,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R Z911 u86 86),(R Z4797 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1907 117),Z5706,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3677,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4852 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,Z5742,Z1965,Z1965⟩,⟨(R u53 Z2763 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4026 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R Z5131 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2080,Z5970,Z2080,Z2080⟩,⟨(R u121 Z2944 121),Z7062,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z446,Z4303,Z446,Z446⟩,⟨(R u96 Z1432 96),Z5296,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2264 u42 42),Z6298,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3206 u128 128),(R Z7358 u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),Z4658,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1761,Z5553,Z1761,Z1761⟩,⟨Z2585,(R (R Z6669 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3505,(R (R (R Z7632 u64 64) u116 116) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4879 u45 45) u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2005,Z5808,Z2005,Z2005⟩,⟨(R u53 Z2822 53),(R (R Z6879 u46 46) u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z281,(R Z4154 u86 86),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R (R Z5169 u45 45) u86 86) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2175 106),Z6038,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4502,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R Z1499 u95 95),Z5356,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2293,Z6350,Z2293,Z2293⟩,⟨Z3317,(R Z7449 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z773,Z4697,Z773,Z773⟩,⟨Z1808,Z5584,Z1808,Z1808⟩,⟨(R Z2663 u116 116),(R (R (R Z6710 u64 64) u116 116) u128 128),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3582,(R (R Z7696 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3873,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1097,(R Z4895 u78 78),Z1097,Z1097⟩,⟨Z2026,(R (R Z5830 u45 45) u109 109),Z2026,Z2026⟩,⟨Z2882,(R (R Z6958 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z345 4),Z4218,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,Z5197,Z1326,Z1326⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4592 u45 45) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5389,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2454,Z6450,Z2454,Z2454⟩,⟨Z3384,(R (R Z7500 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4765 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R (R Z5685 u45 45) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z6744 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3635,(R (R Z7764 u46 46) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3954,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R (R (R Z5080 u45 45) u86 86) u109 109),Z1158,Z1158⟩,⟨Z2056,Z5858,Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,Z4258,Z384,Z384⟩,⟨(R (R u91 Z1389 91) u95 95),Z5265,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2232,(R Z6222 u47 47),Z2232,Z2232⟩,⟨(R Z3102 u116 116),(R (R Z7282 u64 64) u128 128),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4635 u45 45) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z6550,Z2498,Z2498⟩,⟨Z3430,(R (R Z7556 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R Z916 u86 86),(R Z4819 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z6788,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3686,Z7803,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R (R Z7811 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R Z4825 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1946 u46 46),(R (R Z5726 u45 45) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2752 117),Z6798,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3988 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1176 u95 95),(R Z5103 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2062,Z5864,Z2062,Z2062⟩,⟨(R u121 Z2933 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4272,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1409,Z5279,Z1409,Z1409⟩,⟨Z2237,Z6250,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7297,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z658,(R (R Z4642 u45 45) u109 109),Z658,Z658⟩,⟨Z1706,Z5417,Z1706,Z1706⟩,⟨(R Z2506 u128 128),(R Z6577 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3456,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3789,(R (R Z7846 u47 47) u116 116),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z4857 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1972,Z5751,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4038 u78 78),Z228,Z228⟩,⟨(R Z1231 u86 86),(R Z5141 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5990,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2950 57),Z7072,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4392 u45 45) u109 109),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1450,Z5309,Z1450,Z1450⟩,⟨(R u106 Z2271 106),Z6318,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7391 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,(R (R Z5561 u45 45) u109 109),Z1782,Z1782⟩,⟨Z2611,(R Z6678 u47 47),Z2611,Z2611⟩,⟨Z3534,(R (R Z7657 u47 47) u95 95),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3832,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R Z4884 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2011,(R (R Z5819 u45 45) u109 109),Z2011,Z2011⟩,⟨(R u117 Z2843 117),(R Z6897 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4170 u86 86),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1300,(R Z5179 u86 86),Z1300,Z1300⟩,⟨(R u106 Z2181 106),Z6077,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3001 57),(R Z7135 u116 116),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4522 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,(R (R Z5365 u45 45) u109 109),Z1508,Z1508⟩,⟨Z2432,Z6378,Z2432,Z2432⟩,⟨Z3341,(R (R Z7473 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4718,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1817,Z5657,Z1817,Z1817⟩,⟨Z2671,Z6725,Z2671,Z2671⟩,⟨Z3589,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1102,(R Z4900 u78 78),Z1102,Z1102⟩,⟨Z2032,(R (R Z5835 u45 45) u109 109),Z2032,Z2032⟩,⟨(R (R Z2907 u116 116) u128 128),Z6976,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4223 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,(R (R Z5227 u45 45) u109 109),Z1337,Z1337⟩,⟨Z2217,(R Z6162 u116 116),Z2217,Z2217⟩,⟨Z3066,Z7197,Z3066,Z3066⟩⟩,⟨⟨(R u68 Z587 68),Z4606,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1643 96),(R (R Z5394 u45 45) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6482 u47 47),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3412,(R (R Z7511 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z869,(R Z4785 u78 78),Z869,Z869⟩,⟨(R u68 Z1859 68),Z5692,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6764,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3645,(R (R Z7778 u46 46) u95 95),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R (R Z7822 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z956,(R Z4844 u78 78),Z956,Z956⟩,⟨Z1952,(R (R Z5730 u45 45) u109 109),Z1952,Z1952⟩,⟨(R u53 Z2756 53),Z6823,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4016 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1181 u95 95),(R Z5111 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2070,Z5868,Z2070,Z2070⟩,⟨(R u121 Z2937 121),(R (R (R Z7036 u64 64) u116 116) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4283 u45 45) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5285 u45 45) u109 109),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z666,(R (R Z4646 u45 45) u109 109),Z666,Z666⟩,⟨(R Z1736 u42 42),Z5528,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6634,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R (R Z7577 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4872 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1976,(R (R Z5792 u45 45) u109 109),Z1976,Z1976⟩,⟨(R u53 Z2808 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R Z4044 u78 78),Z250,Z250⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5160 u86 86),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4414,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1479,(R (R Z5332 u45 45) u109 109),Z1479,Z1479⟩,⟨(R u106 Z2279 106),(R Z6334 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3237 u47 47),(R (R (R Z7397 u64 64) u116 116) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4682,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1790,(R (R Z5565 u45 45) u109 109),Z1790,Z1790⟩,⟨Z2635,(R (R Z6694 u46 46) u116 116),Z2635,Z2635⟩,⟨Z3547,(R (R Z7666 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3858,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,(R Z4888 u78 78),Z1077,Z1077⟩,⟨Z2018,(R (R Z5823 u45 45) u109 109),Z2018,Z2018⟩,⟨(R u117 Z2847 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4186 u86 86),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1309,(R Z5185 u86 86),Z1309,Z1309⟩,⟨(R u106 Z2185 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3013 57),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4535,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,Z5369,Z1518,Z1518⟩,⟨(R u79 Z2436 79),(R (R Z6398 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3355,(R (R Z7482 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z4754 u78 78) u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1827 4),Z5673,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6733,Z2678,Z2678⟩,⟨Z3606,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R Z5064 u86 86),Z1134,Z1134⟩,⟨Z2039,Z5839,Z2039,Z2039⟩,⟨(R (R Z2911 u116 116) u128 128),(R Z6990 u116 116),(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z4236,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1369 91),Z5254,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2222,Z6178,Z2222,Z2222⟩,⟨(R Z3075 u64 64),(R (R Z7247 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z595,Z4614,Z595,Z595⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5401,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2484,Z6494,Z2484,Z2484⟩,⟨Z3418,(R (R Z7530 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z4793 u78 78),Z885,Z885⟩,⟨(R u53 Z1887 53),Z5700,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2739 117),Z6774,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3671,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R (R (R Z7832 u64 64) u116 116) u128 128),(R u1 Z16 1)⟩,⟨Z970,(R Z4848 u78 78),Z970,Z970⟩,⟨Z1962,Z5736,Z1962,Z1962⟩,⟨(R u53 Z2760 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4020 u45 45) u78 78) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R Z5127 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2077,Z5958,Z2077,Z2077⟩,⟨(R u121 Z2941 121),Z7053,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z5290 u45 45) u109 109),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2249,(R (R Z6290 u64 64) u128 128),Z2249,Z2249⟩,⟨Z3203,(R Z7349 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R Z677 u46 46),Z4650,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1750,Z5535,Z1750,Z1750⟩,⟨Z2560,Z6654,Z2560,Z2560⟩,⟨Z3496,(R (R Z7617 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4876 u45 45) u78 78) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2000,Z5798,Z2000,Z2000⟩,⟨(R u53 Z2818 53),(R Z6875 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4134 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5165 u45 45) u86 86) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2169 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2977 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4490,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1496 u95 95),Z5339,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2284 106),(R (R Z6345 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7433 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4692,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1802,Z5575,Z1802,Z1802⟩,⟨(R Z2660 u116 116),(R (R Z6702 u47 47) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3568,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3862,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4892 u78 78),Z1088,Z1088⟩,⟨Z2023,(R (R Z5827 u45 45) u109 109),Z2023,Z2023⟩,⟨Z2878,(R (R Z6945 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),Z4210,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,(R Z5190 u86 86),Z1319,Z1319⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4549,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1530 96),Z5386,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u79 Z2446 79),Z6426,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3375,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4761 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R (R Z5682 u45 45) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,(R Z6739 u95 95),Z2684,Z2684⟩,⟨Z3620,(R Z7759 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R Z5076 u86 86),Z1151,Z1151⟩,⟨Z2052,Z5854,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4243,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1381 91),(R (R Z5260 u45 45) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2226,Z6210,Z2226,Z2226⟩,⟨(R (R Z3099 u116 116) u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4630 u45 45) u109 109),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5407,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2491,(R Z6526 u116 116),Z2491,Z2491⟩,⟨Z3425,Z7540,Z3425,Z3425⟩⟩,⟨⟨(R Z913 u86 86),(R Z4798 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1909 117),(R (R Z5717 u45 45) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6781,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3680,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R (R Z7840 u47 47) u116 116),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4853 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z5744,Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z6842,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4027 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1216 96),(R Z5136 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2081,Z5974,Z2081,Z2081⟩,⟨(R u121 Z2945 121),(R Z7064 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z452,Z4306,Z452,Z452⟩,⟨(R u96 Z1433 96),Z5301,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2266 u42 42),Z6302,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3207 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u79 Z735 79),Z4666,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1765,Z5555,Z1765,Z1765⟩,⟨(R Z2607 u116 116),(R (R Z6670 u64 64) u128 128),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3527,(R Z7641 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3827,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,Z5812,Z2007,Z2007⟩,⟨(R u117 Z2833 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),(R (R (R Z5170 u45 45) u86 86) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2176 106),Z6042,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2981 121),(R Z7124 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4506,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z6354,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3319,(R Z7451 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4698,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1813,Z5585,Z1813,Z1813⟩,⟨Z2665,(R (R (R Z6712 u64 64) u116 116) u128 128),Z2665,Z2665⟩,⟨Z3583,(R (R Z7702 u47 47) u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3874,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1098,(R Z4896 u78 78),Z1098,Z1098⟩,⟨Z2027,(R (R Z5831 u45 45) u109 109),Z2027,Z2027⟩,⟨(R Z2883 u64 64),Z6965,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4219,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5199,Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6142,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7170 u47 47) u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4596,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1568,(R (R Z5390 u45 45) u109 109),Z1568,Z1568⟩,⟨Z2472,Z6469,Z2472,Z2472⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4766 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R (R Z5686 u45 45) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R Z6745 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3637,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3963,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5081 u86 86),Z1161,Z1161⟩,⟨Z2057,Z5859,Z2057,Z2057⟩,⟨(R u57 Z2929 57),Z7010,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨(R (R u91 Z1390 91) u95 95),Z5266,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2233,(R Z6226 u116 116),Z2233,Z2233⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4637 u45 45) u109 109),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5412,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),(R Z6556 u46 46),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3445,(R Z7558 u47 47),Z3445,Z3445⟩⟩,⟨⟨Z917,(R Z4820 u78 78),Z917,Z917⟩,⟨Z1931,Z5721,Z1931,Z1931⟩,⟨(R u117 Z2748 117),(R Z6789 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3691,(R Z7806 u116 116),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30463 ok30463)
