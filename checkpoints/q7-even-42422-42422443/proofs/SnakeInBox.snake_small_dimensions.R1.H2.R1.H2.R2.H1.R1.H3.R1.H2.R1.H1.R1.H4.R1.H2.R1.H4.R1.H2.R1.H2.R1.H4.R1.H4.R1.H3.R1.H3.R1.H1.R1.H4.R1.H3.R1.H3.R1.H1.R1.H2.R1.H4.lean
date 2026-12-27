import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s29331 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 963883575726948380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127007486189767) (lf 1035951066443415642) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915945) (lf 999889287564787738) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 9060614172) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 9150548925446248644652) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 122058407960636) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 122057602351152) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 102263507779642) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 837768494254080052) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 990895281510252556) (lf 14430134467) (lf 14430134467)) (lf 1148555360443678942)) (node (node (lf 12550627475) (lf 1144037459715145824) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 9150593969139103825978) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162959) (lf 6789122476433113088020) (lf 123710025162959) (lf 123710025162959)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 136347495645212) (lf 3288670245) (lf 3288670245)) (node (lf 5436416069) (lf 1117019159479058534) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 122060555894810) (lf 1941707) (lf 1941707))) (node (node (lf 24740957888523) (lf 1035922479140667399) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349415) (lf 7600869301964008489006) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609573945547) (lf 5682236762817187397644) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523817079) (lf 936852081955291196) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1144026464464650316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 963869282344288308) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960776175764) (lf 7305586271203111387150) (lf 120960776175764) (lf 120960776175764)) (lf 3293449)) (node (node (lf 10805797007) (lf 837764092583575580) (lf 10805797007) (lf 10805797007)) (node (lf 4094009373) (lf 963882477960216652) (lf 4094009373) (lf 4094009373)) (node (lf 123710025212113) (lf 999895884231999508) (lf 123710025212113) (lf 123710025212113)) (lf 3350935))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 6862999537914772619308) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1130494776001740822) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 122056528609312) (lf 1941709) (lf 1941709))) (node (node (lf 918828891648401540) (lf 963865983540641799) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1071953480082866342) (lf 9371783754641110941742) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53331750412365) (lf 7969660049559096819724) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 120960775290942) (lf 2039929) (lf 2039929))) (node (node (lf 1237139) (lf 1008923973201428566) (lf 1237139) (lf 1237139)) (node (lf 1107986675349635222) (lf 9371981916323250487348) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 7674638246268285353998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543)) (node (node (lf 53328528777233) (lf 1008901980485435420) (lf 53328528777233) (lf 53328528777233)) (node (lf 1515681) (lf 8486466157483194499150) (lf 1515681) (lf 1515681)) (node (lf 15906414757) (lf 999917874464882708) (lf 15906414757) (lf 15906414757)) (lf 3359055))) (node (node (node (lf 79791760605869320014184452) (lf 98965106622492) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 9150422824656682041388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 936845486160740400) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911023) (lf 999902482375606308) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473615) (lf 1035926877187244037) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 1116988373153300526) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 6936696424625011425292) (lf 123709085556937) (lf 123709085556937)) (lf 7852630077)) (node (node (lf 10805780631) (lf 123154362794074) (lf 10805780631) (lf 10805780631)) (node (lf 2039993) (lf 927843785336537146) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 1044956069359321102) (lf 16711885015) (lf 16711885015)) (lf 3211559)) (node (node (lf 29140078338083) (lf 927843783054671900) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758931139) (lf 9372062995410194464846) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 999907978994302998) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 11745435815) (lf 113257214492700) (lf 11745435815) (lf 11745435815)) (node (lf 127008023044291) (lf 126451354222682) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 999895884634652698) (lf 909421) (lf 909421))) (node (node (lf 2885804043) (lf 139646903238684) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 1116987273641672748) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 16846143550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103079349665842) (lf 8560226095687728234544) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675923) (lf 1144016568860000314) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7896125296833490157620) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564352149) (lf 999906878811570188) (lf 14564352149) (lf 14564352149)) (lf 17047683296)) (node (node (lf 18143888236557) (lf 1117019159478976517) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 9371981919621785370682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321423) (lf 7305631310497920057364) (lf 15101321423) (lf 15101321423)) (lf 3277113))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1117015860944044060) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 138001326563388) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 990883188224344096) (lf 1958059) (lf 1958059))) (node (node (lf 80999653353768227677749252) (lf 1144008872278605868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 8486313017503677579310) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439695047) (lf 990869992742436876) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 999907981544439868) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 963883579015348302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 9150548929844295155764) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 999883789201260558) (lf 48934106488855) (lf 48934106488855)) (lf 3260685)) (node (node (lf 14966595727) (lf 94564040146972) (lf 14966595727) (lf 14966595727)) (node (lf 103916399665325) (lf 112157702963276) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890961617) (lf 999900282278576148) (lf 123709890961617) (lf 123709890961617)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 810742496966901804) (lf 3959808043) (lf 3959808043)) (node (lf 5302214667) (lf 1130506870898262042) (lf 5302214667) (lf 5302214667)) (node (lf 7584211047) (lf 999913477223612448) (lf 7584211047) (lf 7584211047))) (node (node (lf 81605370723237347941498886) (lf 95665028186119) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 8265069182209072152622) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412305) (lf 999881590043754508) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872496543863466033208) (lf 999907982081310788) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 1035945568885194759) (lf 1253401) (lf 1253401)) (node (lf 66524279119913) (lf 7600977394952135344186) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 999900281875922958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326231)) (node (node (lf 1297089471455658000) (lf 1144009971319816220) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 4765294659) (lf 1008919572671840334) (lf 4765294659) (lf 4765294659)) (node (lf 15570862244) (lf 990879889018322966) (lf 15570862244) (lf 15570862244)) (lf 3490127))) (node (node (node (lf 1646727) (lf 117656670355484) (lf 1646727) (lf 1646727)) (node (lf 33538393350181) (lf 918828889500385324) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124496039062568972) (lf 846777891659677752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712428351662) (lf 999895885439959078) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5435957261) (lf 1116991672560844852) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 9371954891426951331886) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 7674566187574735667212) (lf 941365585509941392) (lf 941365585509941392)) (lf 25502253116)) (node (node (lf 12416393365) (lf 136347495645189) (lf 12416393365) (lf 12416393365)) (node (lf 16711622825) (lf 8265105217603160948794) (lf 16711622825) (lf 16711622825)) (node (lf 136903762043033) (lf 5903651739295679725588) (lf 136903762043033) (lf 136903762043033)) (lf 3326247)) (node (node (lf 10773132748219717271556) (lf 1035930175722176540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646789) (lf 1117010363385856086) (lf 1646789) (lf 1646789)) (node (lf 1108016365720617126) (lf 122060555862038) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1008923970718318620) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 139646433362010) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 990895282449776666) (lf 909387) (lf 909387))) (node (node (lf 13624254603) (lf 810742499852582956) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884109) (lf 9371954890327439704108) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 138003474939984) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 7674692312553558081592) (lf 2056403) (lf 2056403))) (node (node (lf 10403094675) (lf 963882479503720524) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593222676) (lf 9371864822732938641460) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836805) (lf 122060555780108) (lf 14832836805) (lf 14832836805)) (lf 3260675)) (node (node (lf 33537051025421) (lf 139646433361925) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 7896134317226884448332) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114587351) (lf 999887088138846228) (lf 17114587351) (lf 17114587351)) (lf 3440955))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1144040757645852700) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 138003608600588) (lf 14564270279) (lf 14564270279)) (node (lf 1126030764565676202) (lf 999895885037305888) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 95117487743115) (lf 837765192095219717) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 7527109347266800336942) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405532684431) (lf 6051198665889813790732) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 999917877149237308) (lf 16712130775) (lf 16712130775))) (node (node (lf 810731505810817156) (lf 113258624057422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416508055) (lf 98963563429940) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419007622332438) (lf 7674584203072756809742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293455)) (node (node (lf 14966513807) (lf 1116987273641295900) (lf 14966513807) (lf 14966513807)) (node (lf 174826577149998) (lf 9371954907919625748556) (lf 174826577149998) (lf 174826577149998)) (node (lf 15101272273) (lf 882786895388983316) (lf 15101272273) (lf 15101272273)) (lf 3162439))) (node (node (node (lf 204807) (lf 8926396423) (lf 204807) (lf 204807)) (node (lf 11611234467) (lf 9371756731943835041836) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 1130506871300915232) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 1044956070567280672) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 1144009971319816199) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695672337) (lf 8265105211006091182126) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418129) (lf 6936669403027247153164) (lf 62127843418129) (lf 62127843418129)) (node (lf 136905775456441) (lf 990910679236673616) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5972893719) (lf 1117010363385823237) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058262892568) (lf 8486421110491804434490) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 53332287348761) (lf 120955809021966) (lf 53332287348761) (lf 53332287348761)) (lf 3211553)) (node (node (lf 1843361) (lf 963869282075574300) (lf 1843361) (lf 1843361)) (node (lf 13624729795) (lf 8486511193479468286030) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 999895884366217238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599))) (node (node (node (lf 1646725) (lf 6040027143) (lf 1646725) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 927836087278747692) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 882808887701962812) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 999907980068044838) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 1144013270459334708) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 1144009971320356910) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 7231862344203410636812) (lf 1728595) (lf 1728595)) (lf 210015244697710)) (node (node (lf 14564139161) (lf 139646903238746) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399019) (lf 9371909862027747311674) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 693635710636474388) (lf 16711884953) (lf 16711884953)) (lf 3457327)) (node (node (lf 99517413531813) (lf 927853678659469340) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630151028807) (lf 9150593984532266614870) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642281) (lf 6936696432321592819738) (lf 66528037642281) (lf 66528037642281)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1144031961552699420) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9371981940512506298464) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7674737332057157451802) (lf 614443) (lf 614443))) (node (node (lf 11476885643) (lf 927836090164428844) (lf 11476885643) (lf 11476885643)) (node (lf 8707709976289488486540) (lf 1144008871808729132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364581849158054887438) (lf 16846143708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 991349) (lf 999913478834225208) (lf 991349) (lf 991349))) (node (node (lf 12013723795) (lf 112159112429644) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 8486430114392524308532) (lf 99517816152213) (lf 99517816152213)) (node (lf 120960776290500) (lf 7674512145478718750734) (lf 120960776290500) (lf 120960776290500)) (lf 3178761)) (node (node (lf 33537050976269) (lf 1144050653720461432) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094124061) (lf 9371873843126332932172) (lf 4094124061) (lf 4094124061)) (node (lf 53332287299617) (lf 6789194534027151147028) (lf 53332287299617) (lf 53332287299617)) (lf 3309885))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 6641611587432091074604) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 846758100450377748) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 7674692299359418548256) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 918829990421299246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403519221927) (lf 8264979110216524578862) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 666609714825691148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2089207) (lf 122058944577598) (lf 2089207) (lf 2089207))) (node (node (lf 1252047977019793414) (lf 1144027563506122757) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16577257623) (lf 9150593965840568942644) (lf 16577257623) (lf 16577257623)) (node (lf 122610110881943) (lf 7674593210272011567118) (lf 122610110881943) (lf 122610110881943)) (lf 3277077)) (node (node (lf 122056529330318) (lf 918829986595848220) (lf 122056529330318) (lf 122056529330318)) (node (lf 1548473) (lf 1144026463994773580) (lf 1548473) (lf 1548473)) (node (lf 811043) (lf 999906879348441108) (lf 811043) (lf 811043)) (lf 3391821))) (node (node (node (lf 335889) (lf 94567060045852) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 837764094731173932) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 936838889090973732) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 7674638258362913259556) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842263877932630150) (lf 963869285229969460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879702701) (lf 9371909855430677545006) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 7969687071156861091852) (lf 123709085573325) (lf 123709085573325)) (node (lf 136904835801273) (lf 122060556402776) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825475609) (lf 1144031962022789206) (lf 3825475609) (lf 3825475609)) (node (lf 1515701) (lf 7896134307331279798330) (lf 1515701) (lf 1515701)) (node (lf 12691792317210438467608) (lf 999907978457432078) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3195173)) (node (node (lf 12013838499) (lf 98963563118620) (lf 12013838499) (lf 12013838499)) (node (lf 11953832472922519257092) (lf 1035941171509903438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 999902481436082198) (lf 131407277777063) (lf 131407277777063)) (lf 3277145))) (node (node (node (lf 1384601) (lf 126450682527749) (lf 1384601) (lf 1384601)) (node (lf 103915728511147) (lf 963864884297777196) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 972880880249536572) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 7231970450385677025328) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 1035930175722176517) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 7896044232040197341236) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 990888684440387596) (lf 6107586579) (lf 6107586579)) (lf 1720444884563640382)) (node (node (lf 50029725442067) (lf 123154362925152) (lf 50029725442067) (lf 50029725442067)) (node (lf 11584834534455803985946) (lf 1116994970223067194) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 190221619118106) (lf 7969687075554907602964) (lf 190221619118106) (lf 190221619118106)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 1035940071326973980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 9371981935014948159574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016103) (lf 7674566195271317061658) (lf 16712016103) (lf 16712016103)) (lf 3408231))))) (node (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 10847144907794593103878) (lf 113255738097692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 123152819290202) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 999890387076431898) (lf 16712016073) (lf 16712016073))) (node (node (lf 1006739467) (lf 136347495137285) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 9371909854331165917228) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 138003608993852) (lf 130306960629901) (lf 130306960629901)) (node (lf 811091) (lf 7674728336952530599984) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 102262098051079) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 9150422829054728552500) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 999902480764993548) (lf 14430134419) (lf 14430134419)) (lf 2089209)) (node (node (lf 12550627467) (lf 126451354222597) (lf 12550627467) (lf 12550627467)) (node (lf 1126003273486450858) (lf 9371954898024021098554) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862871) (lf 6936696429023057936404) (lf 140202833862871) (lf 140202833862871)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3506547) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 139646433181724) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 1144040757645934694) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1044956070164627482) (lf 1941675) (lf 1941675))) (node (node (lf 42334217674763) (lf 94566926385196) (lf 42334217674763) (lf 42334217674763)) (node (lf 26941189349391) (lf 7896017207143898185774) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945543) (lf 5903597691702104670220) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147495) (lf 120958896029756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 963883575726948357) (lf 1220629) (lf 1220629)) (node (lf 846777897163571364) (lf 8265105214304626065460) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 999881590177972238) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 14966595739) (lf 918828887084204060) (lf 14966595739) (lf 14966595739)) (node (lf 11658617006051033448476) (lf 9150548943038434689100) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 15101321437) (lf 7674674278363839266836) (lf 15101321437) (lf 15101321437)) (lf 3547567))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 3020251171) (lf 7527082324569524437036) (lf 3020251171) (lf 3020251171)) (node (lf 5302231115) (lf 846759199962005526) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 990899680899006496) (lf 1941677) (lf 1941677))) (node (node (lf 1171471) (lf 95666437832750) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 9371864819434403758126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 990873291277369356) (lf 62127843434573) (lf 62127843434573)) (node (lf 66527500640313) (lf 122060286918718) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 1008923973335646294) (lf 14429642899) (lf 14429642899)) (node (lf 135252279607446) (lf 1116991671688364084) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798002144061571222) (lf 990888684574605326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 1297054836503805968) (lf 1035923578652311580) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1450145) (lf 963883577471844430) (lf 1450145) (lf 1450145)) (node (lf 15839592644) (lf 122060555845652) (lf 15839592644) (lf 15839592644)) (lf 3408207))) (node (node (node (lf 1187975) (lf 102263641554972) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 9371783753541599313964) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 120958091026480) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718415) (lf 936838887815757860) (lf 17114718415) (lf 17114718415))) (node (node (lf 5435957263) (lf 1035926879268028468) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 1144009971320176686) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556881) (lf 720652910354235404) (lf 123709085556881) (lf 123709085556881)) (lf 25502318700)) (node (node (lf 12416393367) (lf 126450683035653) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 9150512904345811009594) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 7969669061156398088212) (lf 14564384921) (lf 14564384921)) (lf 3227943)) (node (node (lf 29140078370853) (lf 963872580610506780) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1008923970718351446) (lf 1614019) (lf 1614019)) (node (lf 1108016365787996358) (lf 990906277297782806) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3473755)))) (node (node (node (node (lf 155659) (lf 3539307) (lf 155659) (lf 155659)) (node (lf 15503532199) (lf 1117005965339246620) (lf 15503532199) (lf 15503532199)) (node (lf 127008023109831) (lf 1117019159478976602) (lf 127008023109831) (lf 127008023109831)) (node (lf 893027) (lf 990893083426488346) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 139646432673799) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 1144008871808548908) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 138003609059396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 990910677089189936) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 1144016568389681159) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 918833286070501428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832787653) (lf 990906276626694156) (lf 14832787653) (lf 14832787653)) (lf 3162371)) (node (node (lf 33537319477275) (lf 1144040757645852677) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126002723126591642) (lf 1116994970223247418) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114603743) (lf 7674566191972782178324) (lf 17114603743) (lf 17114603743)) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1144037459110920220) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 846753702403866636) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 7674638256163890004000) (lf 2056395) (lf 2056395))) (node (node (lf 81000833945388945089052676) (lf 1144008871808172039) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 810743597954924590) (lf 34637770743823) (lf 34637770743823)) (node (lf 113813078204559) (lf 999877191997177868) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 990906279847919676) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268876947) (lf 113258758094926) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163456660) (lf 9371909858729212428340) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104419557713788998) (lf 6493974567954688507918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162383)) (node (node (lf 10403111055) (lf 1008900880973791260) (lf 10403111055) (lf 10403111055)) (node (lf 12685058221) (lf 1117004865827717196) (lf 12685058221) (lf 12685058221)) (node (lf 15101305049) (lf 7674692292762348781588) (lf 15101305049) (lf 15101305049)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 8264952087519248678956) (lf 3959775267) (lf 3959775267)) (node (lf 6107521091) (lf 138003474497562) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 990910676015448096) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863934074886) (lf 1116988373152940037) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1450033) (lf 927837188266770478) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 5903651734897633214476) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130793) (lf 999913479639531588) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910037) (lf 117656670568534) (lf 1677910037) (lf 1677910037)) (node (lf 66524279119897) (lf 7896125300132025040954) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 7674692289463813898254) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 1297089471455625232) (lf 837768490630152220) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13356277955) (lf 113257214591054) (lf 13356277955) (lf 13356277955)) (node (lf 15839297700) (lf 999887088273063958) (lf 15839297700) (lf 15839297700)) (lf 3244369))) (node (node (node (lf 1187973) (lf 117653515763719) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 1130506872911527992) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129722695761) (lf 999902482509824038) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3288604689) (lf 1144013269854748677) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1035923579323858990) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 7969714092754625363980) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 208914994790460)) (node (node (lf 14563877013) (lf 136348368306266) (lf 14563877013) (lf 14563877013)) (node (lf 16711622809) (lf 8486466146488078221370) (lf 16711622809) (lf 16711622809)) (node (lf 16711950553) (lf 6493947549655459119124) (lf 16711950553) (lf 16711950553)) (lf 3375405)) (node (node (lf 99517413499043) (lf 102262098051100) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679557) (lf 1144031961552732246) (lf 1679557) (lf 1679557)) (node (lf 1908841) (lf 1044957169407819798) (lf 1908841) (lf 1908841)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1035945568885194780) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093574) (lf 1144050653250650202) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 999902481704517658) (lf 909355) (lf 909355))) (node (node (lf 10403045515) (lf 837764097616855084) (lf 10403045515) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 1035922479812231212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139655) (lf 138003609157712) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056371) (lf 990895284463042616) (lf 2056371) (lf 2056371))) (node (node (lf 12013707411) (lf 112159112249420) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 7896134304032744914996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 1044956069225103372) (lf 14832836757) (lf 14832836757)) (lf 3416479)) (node (node (lf 18143888187405) (lf 139646903238768) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 927853679464792140) (lf 4094124085) (lf 4094124085)) (node (lf 17114587343) (lf 6493992585651732906004) (lf 17114587343) (lf 17114587343)) (lf 3473723))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 136347495825436) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 846754801915494414) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 7969822190140798730272) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 837765197128482862) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943849737030778894) (lf 7600896323561772761134) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 6493920523659648335884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040055) (lf 122060556173372) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 113257214492679) (lf 1237015) (lf 1237015)) (node (lf 16577405095) (lf 1116991671688183860) (lf 16577405095) (lf 16577405095)) (node (lf 122610110882003) (lf 999889286759481358) (lf 122610110882003) (lf 122610110882003)) (lf 3326223)) (node (node (lf 87971266216078) (lf 1144008871808172060) (lf 87971266216078) (lf 87971266216078)) (node (lf 174830805049402) (lf 1035940071998275660) (lf 174830805049402) (lf 174830805049402)) (node (lf 8302034753247350751392) (lf 936830091722735636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211591))) (node (node (node (lf 335879) (lf 139646903238663) (lf 335879) (lf 335879)) (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 13893198019) (lf 138003474546720) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 1044957170078908448) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 837768495797583924) (lf 11745222795) (lf 11745222795)) (node (lf 11215841098488869093392) (lf 8486466139891008454702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 693631312589963276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712016089) (lf 999917878491414608) (lf 16712016089) (lf 16712016089))) (node (node (lf 2214797333) (lf 1117010364258517078) (lf 2214797333) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 918836586081779770) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 122055320649742) (lf 66526426882121) (lf 66526426882121)) (lf 3244321)) (node (node (lf 2617548835) (lf 98962086723612) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1008919573745631310) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 990893083158052886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490135))) (node (node (node (lf 1253521) (lf 9060433948) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 927836088755142700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 1130511271226540092) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 8560226090190170095654) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 918836587491065914) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 9372062977818008420398) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 990882087370522636) (lf 6107619411) (lf 6107619411)) (lf 1720444884563640382)) (node (node (lf 7969822190145161576596) (lf 139647037456474) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399003) (lf 1008908577555562554) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150593986187843141784) (lf 7231817312605183361044) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3178801)) (node (node (lf 11611218085) (lf 963882476215304220) (lf 11611218085) (lf 11611218085)) (node (lf 56630687899719) (lf 9371954913417183887446) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960348811304) (lf 720660606935629850) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 123151745499164) (lf 3288670247) (lf 3288670247)) (node (lf 5436416071) (lf 1117015860944175200) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 990906277566218266) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 13624369291) (lf 963864887183458348) (lf 13624369291) (lf 13624369291)) (node (lf 8707709974640019669132) (lf 9372062976718496792620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551566) (lf 138004280344680) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131061) (lf 990910677626060856) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 112157702848519) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 927840486801653812) (lf 103916265447589) (lf 103916265447589)) (node (lf 120960776290452) (lf 990873291411587086) (lf 120960776290452) (lf 120960776290452)) (lf 3211529)) (node (node (lf 10478020867438799962124) (lf 1144050653250650119) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33538661785629) (lf 963882476483821644) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 6936768486617095995412) (lf 193520556769360) (lf 193520556769360)) (lf 3162431))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 6862972516317008347180) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 936830092997951508) (lf 14564335817) (lf 14564335817)) (node (lf 893005) (lf 990895282852429856) (lf 893005) (lf 893005))) (node (node (lf 918813498284261508) (lf 927837189676056622) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 96218744414351) (lf 8486340039101441851438) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 7231790286609372577804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 120959567183934) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253527) (lf 1144027563976278094) (lf 1253527) (lf 1253527)) (node (lf 101167016493206) (lf 9371954894725486215220) (lf 101167016493206) (lf 101167016493206)) (node (lf 119311441649815) (lf 990883187016384526) (lf 119311441649815) (lf 119311441649815)) (lf 3293461)) (node (node (lf 122056126677134) (lf 927837185984806940) (lf 122056126677134) (lf 122056126677134)) (node (lf 1548465) (lf 9372062994310682837068) (lf 1548465) (lf 1548465)) (node (lf 15906709701) (lf 990906277163565076) (lf 15906709701) (lf 15906709701)) (lf 3440973))) (node (node (node (lf 598033) (lf 95666437472284) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 8264979109117012951084) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 846767996055027750) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 7674674287159932289060) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 963869285364187188) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 1008901980485795886) (lf 11879702697) (lf 11879702697)) (node (lf 114912858316945) (lf 990876589812301836) (lf 114912858316945) (lf 114912858316945)) (node (lf 1121531562716496056) (lf 1044956074325377112) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5972959257) (lf 1144031961552699399) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 927843783860142138) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 990906276760911886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227941)) (node (node (lf 11476983971) (lf 1116991671687872540) (lf 11476983971) (lf 11476983971)) (node (lf 1459205866317692932) (lf 9371981930616901648462) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805324288199) (lf 120956345892886) (lf 135805324288199) (lf 135805324288199)) (lf 3342681))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 97318390292621) (lf 8265105209906579554348) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 1130522266342981692) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 990895283926171696) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1035930177802911802) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 837768492777685044) (lf 12550824099) (lf 12550824099)) (node (lf 1761491) (lf 999895883695128588) (lf 1761491) (lf 1761491)) (lf 17114783983)) (node (node (lf 32437539397643) (lf 1117015861816655968) (lf 32437539397643) (lf 32437539397643)) (node (lf 11584825526706189451290) (lf 1144016568389943354) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558295504352788506) (lf 990876590349172756) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 1368103) (lf 112157702848540) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1117010363386036310) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257865) (lf 7969714100451206758426) (lf 15638257865) (lf 15638257865)) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3359083) (lf 155655) (lf 155655)) (node (lf 96218610196643) (lf 1008919572671741980) (lf 96218610196643) (lf 96218610196643)) (node (lf 118211393151171) (lf 1117015860944044122) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016041) (lf 7674638252865355120666) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812045835) (lf 136348502523932) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511117) (lf 1008900880974168108) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 1044938474623098940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 990906279042613296) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252850316) (lf 1116994970222804997) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832836819) (lf 936825693676224524) (lf 14832836819) (lf 14832836819)) (lf 2089185)) (node (node (lf 102264984453258) (lf 126452763590758) (lf 102264984453258) (lf 102264984453258)) (node (lf 1126003273486450842) (lf 1035930176393625658) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321431) (lf 720657308400746516) (lf 15101321431) (lf 15101321431)) (lf 3211577))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1035951066443415580) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 9372063008604333998182) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 990882088712699936) (lf 2056431) (lf 2056431))) (node (node (lf 24740957921293) (lf 94565516541959) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994343) (lf 810743596478529582) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 6493893502061884063756) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147479) (lf 122058407657532) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 963883578881130574) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846777897163571348) (lf 8486466143189543338036) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48934106587207) (lf 5903651735997144842254) (lf 48934106587207) (lf 48934106587207)) (lf 3195149)) (node (node (lf 10805764239) (lf 927836086473162780) (lf 10805764239) (lf 10805764239)) (node (lf 12685107381) (lf 9371909871923351961676) (lf 12685107381) (lf 12685107381)) (node (lf 15101321433) (lf 7969822183543728963604) (lf 15101321433) (lf 15101321433)) (lf 3178821))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 7600869300864496861228) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 138003608682518) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 999906880153747488) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 1035923578652311557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1071953480082866318) (lf 7896134300734210031662) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412361) (lf 999880490532110348) (lf 53331750412361) (lf 53331750412361)) (node (lf 13872496543863466164312) (lf 14899970110) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14429642899) (lf 1035945568885194757) (lf 14429642899) (lf 14429642899)) (node (lf 135251876954262) (lf 1144013269855240244) (lf 135251876954262) (lf 135251876954262)) (node (lf 9076770979996205891734) (lf 999895883829346318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 10625756950164750401552) (lf 95665028186140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 9150548944137946316878) (lf 103366442483872) (lf 103366442483872)) (node (lf 15839592612) (lf 1044956069761974292) (lf 15839592612) (lf 15839592612)) (lf 3440975))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 1253511) (lf 1253511)) (node (lf 26941055131661) (lf 7896125292435443646508) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827885064449117683724) (lf 138003474677808) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718383) (lf 6936768496512700645414) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 98964972896308) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1008901981559586862) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 7231844329804901122060) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 208914994790460)) (node (node (lf 14563877015) (lf 8926396506) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 9371873833230728282170) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 990874391325884436) (lf 123709622509721) (lf 123709622509721)) (lf 3260711)) (node (node (lf 88253503491431971867082756) (lf 102260621656092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758963909) (lf 1035945568885227606) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365787996326) (lf 999913476552523798) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 11745419427) (lf 1144027563506122780) (lf 11745419427) (lf 11745419427)) (node (lf 7896134315035445444742) (lf 1144040757645852762) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 999900282681229338) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 139647037456412) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884133) (lf 1008900882047959084) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 138003609075782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 122060556075056) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 927853682350473292) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 918833287546896436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832787605) (lf 990910674673270796) (lf 14832787605) (lf 14832787605)) (lf 3195139)) (node (node (lf 15944730714125) (lf 136348368306288) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1144016568390123578) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 7969714097152671875092) (lf 140202699579599) (lf 140202699579599)) (lf 3359035))) (node (node (node (lf 106501) (lf 3473785) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 126451354222620) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1130506869958737932) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 7969786161343779700768) (lf 2056363) (lf 2056363))) (node (node (lf 81000834017446539126980612) (lf 810743599364210734) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 9150395804158429397038) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491847) (lf 5682263784414951669772) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114800375) (lf 999913479102660668) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147925139) (lf 1008919575154917454) (lf 12147925139) (lf 12147925139)) (node (lf 12416606375) (lf 1008905279020679220) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713788950) (lf 7674566188674247294990) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3211535)) (node (node (lf 14966546583) (lf 1035922479140667420) (lf 14966546583) (lf 14966546583)) (node (lf 103916332548268) (lf 1144026463994593356) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305041) (lf 990895282047123476) (lf 15101305041) (lf 15101305041)) (lf 3293509))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 810742498443296812) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 138003608715290) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 999917875270189088) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 1144009971319816197) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 9371873826633658515502) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 6493947545257412608012) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130777) (lf 122060556238916) (lf 16712130777) (lf 16712130777))) (node (node (lf 2214797335) (lf 117655261069319) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 918836584605384762) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348809) (lf 990895281644470286) (lf 53332287348809) (lf 53332287348809)) (lf 3490077)) (node (node (lf 1319065) (lf 918833285130780700) (lf 1319065) (lf 1319065)) (node (lf 13624713411) (lf 1117005965339344974) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 999889287296352278) (lf 1892455) (lf 1892455)) (lf 3260753))) (node (node (node (lf 1253509) (lf 6040027141) (lf 1253509) (lf 1253509)) (node (lf 33538393350157) (lf 9371864818334892130348) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 138003608961080) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454063665) (lf 120957419634726) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 1144013270325116980) (lf 5436088337) (lf 5436088337)) (node (lf 1482931) (lf 9371981913024715604014) (lf 1482931) (lf 1482931)) (node (lf 1008921229322158224) (lf 990879888347234316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089087)) (node (node (lf 12416458905) (lf 136347495645191) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 963872582355566650) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 6789095454835348815892) (lf 15101272217) (lf 15101272217)) (lf 3457325)) (node (node (lf 11611185315) (lf 1116994970222805020) (lf 11611185315) (lf 11611185315)) (node (lf 1630279) (lf 8486511197877514797142) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6493974574551758274586) (lf 66528037642343) (lf 66528037642343)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 117655261069340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 1035951067114553440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 120956614328346) (lf 811083) (lf 811083))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 9371981911925203976236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523106831) (lf 138003475005528) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 999902483717783608) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1008918475643289676) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 927840485325258804) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564237461) (lf 5903624714399380570126) (lf 14564237461) (lf 14564237461)) (lf 3514795)) (node (node (lf 33537319477269) (lf 139646433361927) (lf 33537319477269) (lf 33537319477269)) (node (lf 33539064438813) (lf 927853680941187148) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144037465621446862) (lf 7674584206371291693076) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 139646433361948) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 936826794463068174) (lf 14027399365) (lf 14027399365)) (node (lf 925805) (lf 990893083829141536) (lf 925805) (lf 925805))) (node (node (lf 112711552835723) (lf 837765192095219719) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 7896044228741662457902) (lf 97318524510351) (lf 97318524510351)) (node (lf 8191291231262545068174) (lf 6789068428839538032652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114783975) (lf 1044956072446328892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1252013892092182534) (lf 1117005965339246597) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16577405079) (lf 1144013269855060020) (lf 16577405079) (lf 16577405079)) (node (lf 122610110881991) (lf 6936723447322287325198) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 122056529363094) (lf 810743593928343580) (lf 122056529363094) (lf 122056529363094)) (node (lf 174830805049390) (lf 9371981929517390020684) (lf 174830805049390) (lf 174830805049390)) (node (lf 843875) (lf 120956211675156) (lf 843875) (lf 843875)) (lf 3342663))) (node (node (node (lf 598023) (lf 94560953008133) (lf 598023) (lf 598023)) (node (lf 11611234443) (lf 7600896322462261133356) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 138003608764448) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 6789194542823244169252) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 918833288956182580) (lf 13892706443) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 963865985285799982) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901283135817486237712) (lf 7231817308207136849932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712016057) (lf 122060556337232) (lf 16712016057) (lf 16712016057))) (node (node (lf 3825410069) (lf 1117010363385823239) (lf 3825410069) (lf 3825410069)) (node (lf 1405189058262794264) (lf 9150503897146556252218) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526426882073) (lf 999906878945787918) (lf 66526426882073) (lf 66526426882073)) (lf 3277089)) (node (node (lf 11208532131) (lf 1008905279020367900) (lf 11208532131) (lf 11208532131)) (node (lf 945866985711370435) (lf 9150593980134220103758) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 135805726957799) (lf 999900282412793878) (lf 135805726957799) (lf 135805726957799)) (lf 3178841))) (node (node (node (lf 1384593) (lf 123151744991237) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 9150512896649229615148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793849485) (lf 891816086956720188) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 6936804530807277813808) (lf 974965) (lf 974965))) (node (node (lf 11879456911) (lf 963872583764852794) (lf 11879456911) (lf 11879456911)) (node (lf 1532083) (lf 7527109350565335220276) (lf 1532083) (lf 1532083)) (node (lf 5839151171) (lf 6936768482219049484300) (lf 5839151171) (lf 5839151171)) (lf 210015244697662)) (node (node (lf 1269787) (lf 1035951066443415557) (lf 1269787) (lf 1269787)) (node (lf 11584834534455804051498) (lf 1035930175722438714) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 190221619183690) (lf 7305604288900155785236) (lf 190221619183690) (lf 190221619183690)) (lf 3211569)) (node (node (lf 12148088997) (lf 112156226453532) (lf 12148088997) (lf 12148088997)) (node (lf 56630687948871) (lf 1035945569556414550) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757367775272) (lf 7231844337501482516506) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 126450683035676) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 1144037459111051360) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 999913476820959258) (lf 1958125) (lf 1958125))) (node (node (lf 7453250302387237781643) (lf 94566926204972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488437388) (lf 6862999539014284247086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758518798) (lf 138004280361064) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 958517) (lf 122060556140600) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 1117004865827602437) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 9150512901047276126260) (lf 103916265447573) (lf 103916265447573)) (node (lf 118761350267028) (lf 999880490666328078) (lf 118761350267028) (lf 118761350267028)) (lf 3227913)) (node (node (lf 10478020865789331144716) (lf 783720896249823260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 193520556769312) (lf 7674638249566820237332) (lf 193520556769312) (lf 193520556769312)) (lf 3277119))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 783720899202629676) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 138003474448404) (lf 15638077641) (lf 15638077641)) (node (lf 892973) (lf 999902482107170848) (lf 892973) (lf 892973))) (node (node (lf 7527046280383705464964) (lf 963865983540641797) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 837765195719196718) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 7305577262904345001996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023655) (lf 120960238354494) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 1144027563506122759) (lf 14429659287) (lf 14429659287)) (node (lf 135252279705766) (lf 1035926877858742324) (lf 135252279705766) (lf 135252279705766)) (node (lf 118211661586583) (lf 999890386271125518) (lf 118211661586583) (lf 118211661586583)) (lf 3326229)) (node (node (lf 1318945) (lf 963865983540641820) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 963883575995449422) (lf 1548449) (lf 1548449)) (node (lf 15906709669) (lf 999913476418306068) (lf 15906709669) (lf 15906709669)) (lf 3457357))) (node (node (node (lf 335897) (lf 95666571690012) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 8486340038001930223660) (lf 12550758563) (lf 12550758563)) (node (lf 42336231399437) (lf 1130506871703568422) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 7674692301558441803812) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 98964972716084) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 1035923578652672046) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 6493974566855176880140) (lf 123709085573321) (lf 123709085573321)) (lf 2089211)) (node (node (lf 5973155865) (lf 1144031962157006934) (lf 5973155865) (lf 5973155865)) (node (lf 1515689) (lf 8265069188806141919290) (lf 1515689) (lf 1515689)) (node (lf 15101272279) (lf 990910674807488526) (lf 15101272279) (lf 15101272279)) (lf 3309861)) (node (node (lf 12013854883) (lf 1144013269854748700) (lf 12013854883) (lf 12013854883)) (node (lf 1459208065542299652) (lf 1117005965339525198) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 128108608413863) (lf 122055857520662) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 1646761) (lf 8926396444) (lf 1646761) (lf 1646761)) (node (lf 103915460059301) (lf 8486466138791496826924) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323533) (lf 120958896332860) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 999902483180912688) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 1035930175722176519) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 8264979113515059462196) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 990893082486964236) (lf 1728707) (lf 1728707)) (lf 17114783967)) (node (node (lf 50031738724379) (lf 1117015861950873696) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834533905444192282) (lf 8486511182484352008250) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305037) (lf 999883789603913748) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 10846892702916925472774) (lf 1117004865827602460) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 118210990497987) (lf 1144031961552912470) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257833) (lf 990879889286758426) (lf 15638257833) (lf 15638257833)) (lf 3457383))))) (node (node (node (node (node (lf 286727) (lf 3391851) (lf 286727) (lf 286727)) (node (lf 11342766243) (lf 1035941170838618140) (lf 11342766243) (lf 11342766243)) (node (lf 127007486173379) (lf 1144037459110920282) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117020816129196200) (lf 990888685379911706) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1812062219) (lf 139646432673797) (lf 1812062219) (lf 1812062219)) (node (lf 130304812916909) (lf 94565516918828) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 114355853721662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 999913478297354288) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 1144016568389681157) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 7600977391653600460852) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564352197) (lf 122055186432012) (lf 14564352197) (lf 14564352197)) (lf 2040033)) (node (node (lf 18143888236565) (lf 126451354222599) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126003273486385306) (lf 9150620990736868098106) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202833862863) (lf 7231844334202947633172) (lf 140202833862863) (lf 140202833862863)) (lf 3227961))) (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 123152819290140) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1144050653250650224) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 7674593220167616217120) (lf 1958091) (lf 1958091))) (node (node (lf 42334217805837) (lf 1116987273641295877) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 8264952088618760306734) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945487) (lf 7674485122781442850828) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800679) (lf 990900782289698876) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 963883575726948359) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828761849185206420) (lf 963869283820683316) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106587159) (lf 990876589946519566) (lf 48934106587159) (lf 48934106587159)) (lf 3244301)) (node (node (lf 14966595735) (lf 963864884028997660) (lf 14966595735) (lf 14966595735)) (node (lf 12685107373) (lf 1008918473160212556) (lf 12685107373) (lf 12685107373)) (node (lf 15101321425) (lf 990893083023835156) (lf 15101321425) (lf 15101321425)) (lf 3195205))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 3020251147) (lf 7896017206044386557996) (lf 3020251147) (lf 3020251147)) (node (lf 6107553867) (lf 846761398985261082) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 990906277968871456) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 95666438012974) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071953480082833550) (lf 927837186790375470) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62128917192783) (lf 990874390789013516) (lf 62128917192783) (lf 62128917192783)) (node (lf 13872496543863466164280) (lf 990900782826569796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1761431) (lf 1035945570965700694) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 7674674275065304383502) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293463)) (node (node (lf 1297089471455658008) (lf 1116988373152940060) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1597507) (lf 9371909873022863589454) (lf 1597507) (lf 1597507)) (node (lf 129757942939812) (lf 999883789738131478) (lf 129757942939812) (lf 129757942939812)) (lf 3457359))) (node (node (node (lf 1384583) (lf 117653515763717) (lf 1384583) (lf 1384583)) (node (lf 33538124898317) (lf 918828888023990316) (lf 33538124898317) (lf 33538124898317)) (node (lf 12249124497688531386380) (lf 138003608895536) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 990888686185218086) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473613) (lf 1116991671687872517) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 9150593962542034059310) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 7305631306099873546252) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 25502318652)) (node (node (lf 10805780629) (lf 7516930055) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 963872580879171642) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043081) (lf 999881590580625428) (lf 136903762043081) (lf 136903762043081)) (lf 3309863)) (node (node (lf 10773096719422698307588) (lf 1008908577555300380) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758963909) (lf 117655261102166) (lf 13758963909) (lf 13758963909)) (node (lf 1108013067185733798) (lf 999917874599100438) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3539291)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 117653784674332) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 136347495825498) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 7674692296060883664922) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 783720902088310828) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 120960238510160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 1044957171152650288) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 963882479369502796) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025196665124454420) (lf 9150503893848021368884) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14161584277) (lf 999917873928011788) (lf 14161584277) (lf 14161584277)) (lf 3227907)) (node (node (lf 33537051025429) (lf 136348502524016) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064504365) (lf 9372062984415078187066) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967038159) (lf 990879888884105236) (lf 14967038159) (lf 14967038159)) (lf 3391803))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 1117019159478976540) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 138003474382860) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 990888685782564896) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017453136398098436) (lf 810743599498428462) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169894) (lf 9371756733043346669614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439662223) (lf 5903624713299868942348) (lf 122609439662223) (lf 122609439662223)) (node (lf 16712130791) (lf 990910677894496316) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 1035941170838618117) (lf 12147957909) (lf 12147957909)) (node (lf 12416606359) (lf 1035926877187555380) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419557713690646) (lf 990879888481452046) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3244303)) (node (node (lf 14966546575) (lf 94565516541980) (lf 14966546575) (lf 14966546575)) (node (lf 69823216705583) (lf 1008918474234003532) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101304993) (lf 999902481301864468) (lf 15101304993) (lf 15101304993)) (lf 3342661))) (node (node (node (lf 139271) (lf 98964972404743) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 9150395803058917769260) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 846764697520144416) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 122060555943968) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 1144009971790233646) (lf 13892722831) (lf 13892722831)) (node (lf 62125695672361) (lf 963865983809404974) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 6789095450437302304780) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905775456473) (lf 999913479773749318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3825410071) (lf 117656804786262) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262892584) (lf 8265060181606887161914) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 66526963769431) (lf 999902480899211278) (lf 66526963769431) (lf 66526963769431)) (lf 3178785)) (node (node (lf 1319057) (lf 927840484519739420) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 1144027563506221134) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 999890386807996438) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342673))) (node (node (node (lf 1384581) (lf 8926216220) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 7896134299634698403884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 103360737296444) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488510992464) (lf 122056931262502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 1144013269854748679) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 1116988373153480750) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229187940496) (lf 999887087601975308) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 69826975227967)) (node (node (lf 14563942553) (lf 136348502523994) (lf 14563942553) (lf 14563942553)) (node (lf 34638710399027) (lf 9150548933142830039098) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 6936669407425293664276) (lf 16711885001) (lf 16711885001)) (lf 3522861)) (node (node (lf 12148056227) (lf 1144016568389681180) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1008923971792142422) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 6789122479731647971354) (lf 66528037642313) (lf 66528037642313)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 1117010363385823260) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9150621011627589025888) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 7674728324857902694426) (lf 811051) (lf 811051))) (node (node (lf 13624270987) (lf 918828887084204039) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 1116987273641852972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920481182758551622) (lf 138003609223256) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 137455463973042) (lf 122058139222072) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 10403111059) (lf 1035940071326973957) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 8265069185507607035956) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832672917) (lf 7231790287708884205582) (lf 14832672917) (lf 14832672917)) (lf 3383707)) (node (node (lf 33537319477261) (lf 1144050653250650117) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124077) (lf 9150512914241415659596) (lf 4094124077) (lf 4094124077)) (node (lf 1843297) (lf 7674593213570546450452) (lf 1843297) (lf 1843297)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 1144050653250650140) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 138003608616974) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 999900283083882528) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 837765197262700590) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524477583) (lf 837765194242801710) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 6936642381429482881036) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114783959) (lf 1044957171957956668) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256777027746147745798) (lf 1117005966212005966) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 1008905280094470196) (lf 12013854871) (lf 12013854871)) (node (lf 135804653084887) (lf 7305658328797149446158) (lf 135804653084887) (lf 135804653084887)) (lf 3227925)) (node (node (lf 122056529363086) (lf 837765192095219740) (lf 122056529363086) (lf 122056529363086)) (node (lf 12685090977) (lf 1117004865827897420) (lf 12685090977) (lf 12685090977)) (node (lf 811075) (lf 122055723302932) (lf 811075) (lf 811075)) (lf 3375437))) (node (node (node (lf 204817) (lf 94560953008135) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 7896044227642150830124) (lf 11745452195) (lf 11745452195)) (node (lf 927853687049044106) (lf 846766896543399972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 6936768495413189017636) (lf 8523735119) (lf 8523735119))) (node (node (lf 13892968591) (lf 927840488210939956) (lf 13892968591) (lf 13892968591)) (node (lf 11216124826914660876304) (lf 9150548926545760272430) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912858317001) (lf 7674539165976971395084) (lf 114912858317001) (lf 114912858317001)) (node (lf 16711884985) (lf 1044956073788506192) (lf 16711884985) (lf 16711884985))) (node (node (lf 5972893717) (lf 1144031961552699397) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 9371864826031473524794) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 990900779202691086) (lf 66526963769417) (lf 66526963769417)) (lf 3178789)) (node (node (lf 11476967587) (lf 1035926877187244060) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 9371954909019137376334) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 990895282181341206) (lf 131407277777095) (lf 131407277777095)) (lf 3211609))) (node (node (node (lf 1646737) (lf 123151744991239) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 9371873825534146887724) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 936852083230507068) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 999900284157624368) (lf 958563) (lf 958563))) (node (node (lf 14026940559) (lf 102263507599418) (lf 14026940559) (lf 14026940559)) (node (lf 1466531) (lf 7600896326860307644468) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 7674638245168773726220) (lf 6107586627) (lf 6107586627)) (lf 210015244632126)) (node (node (lf 32437539397651) (lf 123154228707424) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051482) (lf 102262098313274) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 190221619183642) (lf 7674539170375017906196) (lf 190221619183642) (lf 190221619183642)) (lf 3244337)) (node (node (lf 12148121765) (lf 1008918473160097820) (lf 12148121765) (lf 12148121765)) (node (lf 98531217785703672605851654) (lf 9150621006130030886998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605859799080) (lf 7305631313796454940698) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3359079)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 7516930076) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 9372063005305799114848) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 990910675612794906) (lf 2056429) (lf 2056429))) (node (node (lf 1155085) (lf 1035922479140667397) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7527082325669036064814) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 5460875833932270125068) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2023543) (lf 1044957171689521208) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1117004866700378188) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 9371873829932193398836) (lf 101716973625493) (lf 101716973625493)) (node (lf 120960373522580) (lf 5903633721598635327502) (lf 120960373522580) (lf 120960373522580)) (lf 3260681)) (node (node (lf 10805797015) (lf 810742494416699420) (lf 10805797015) (lf 10805797015)) (node (lf 4094074909) (lf 8486466156383682871372) (lf 4094074909) (lf 4094074909)) (node (lf 193520556703776) (lf 990888684977258516) (lf 193520556703776) (lf 193520556703776)) (lf 3309887))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 9150368781461153497132) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 138003608666132) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 120957016981536) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 963865986695086126) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 792729753094504590) (lf 9150422825756193669166) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1712209) (lf 7674512144379207122956) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 1044949469739221054) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 117656804606038) (lf 14429659287) (lf 14429659287)) (node (lf 135252279705750) (lf 9150620987438333214772) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798002144061571270) (lf 6936768483318561112078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391)) (node (node (lf 53328528777241) (lf 95663551791132) (lf 53328528777241) (lf 53328528777241)) (node (lf 1515697) (lf 8265105228598277226574) (lf 1515697) (lf 1515697)) (node (lf 15637979301) (lf 990910675210141716) (lf 15637979301) (lf 15637979301)) (lf 3539277))) (node (node (node (lf 598057) (lf 98964972404764) (lf 598057) (lf 598057)) (node (lf 12550758539) (lf 837764096207568940) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 846773493613166640) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 990895283120865316) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 1008905281503756340) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 95665028546606) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 6789122472035066576908) (lf 123709085573265) (lf 123709085573265)) (lf 2056379)) (node (node (lf 10268893333) (lf 123154228576346) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 8486430117691059191866) (lf 1515673) (lf 1515673)) (node (lf 14564384969) (lf 122060555796494) (lf 14564384969) (lf 14564384969)) (lf 3162407)) (node (node (lf 1351717) (lf 918836583665713180) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 1144027563506401358) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 999906879482658838) (lf 131407143297191) (lf 131407143297191)) (lf 3391835))) (node (node (node (lf 7379454317793767374980) (lf 7516422151) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 963864885774172204) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 138003474776124) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 120958090723376) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1035930177937129530) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 8486340042399976734772) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 999900281741705228) (lf 1728659) (lf 1728659)) (lf 17114718431)) (node (node (lf 50031738707987) (lf 1144037459580928096) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 1008908578629353530) (lf 103916399648923) (lf 103916399648923)) (node (lf 15034196172) (lf 6493974571253223391252) (lf 15034196172) (lf 15034196172)) (lf 3473717)) (node (node (lf 88859811084653856798556166) (lf 1144026463994478620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 9372062999808240975958) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 990882088310046746) (lf 136904835915977) (lf 136904835915977)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p29331 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa81bc04900960d02448c3970726224281ac10100fd1dfe3fe877e8e3f018438f87d88eb720943ad503381ee01fa818c5610a851be632c86a90df140be1e983cb0a3140b617e82fb1f491f4641587d0900f1934261861b100e125a3e4c7f50f913cae0be8f2aa0571e8c3cb502985b20b02813c2d905891ff640b87fc908321043c690258de61a063408374a0473c8441950218ce2407e16582c0a03b13cc2bb501b8c3e187476f501989e615d280bc8370fd9405641987c190861f02787c5b51e1d404e35386510de1404612c8f9aa01f0fd42e74f9d8fe63e72806c2fb1de61462805c63f014e3b92804c3eb0919401e2268484a00b10e403f50038eaa400638f80609fff1d4c3c3c8250f0d3ff611b8606900f201c41b87c28f171fa43c54ffb89e614b27fcc64b1f713fde38b86f09feb192c37848099012186a389c71310691f7e26186728e2f210442287170e2620cc3ef8f719ee23fce30686e89f13111431d8f889fe31c5c41986e49fdf1b7c12c83869fdb3e943184feb8fe620f43f28f9c9fd3035c25c4fe787d612127dcc7f31f723e727e3cfc70fa13f9627d85429f731f7437887170cea3ee27f1c8430fb93e762bc85770c223e727f0c40b1dc53f7e32b86f69e333c643e047f39082211438b871310661f7c7ef47158e2a1fca77bc6df1ded3f7e2bc85770c1a19e43714fdd84be060c7cd4fdb8dda1c227ecc4eb0aed3f5e1a382cb07893f563148fcc9ddb1b7c7764f858c7a3e127e9c4fd09fe00aa7e8c63d0dd13f3e0a381b49f9b1b7c76f4fcb8dbe1c027e4c6bf028e0d12102c2050591151e0a385418a8e1a342a04fc79056211a7e2c45508a600aa7e1c6e31ef23f0635386510de5174e2da85d29f7f197c20586bb0bd13ef62268f8c9f7708c411585c49dd73bac37848058e2e201430d46eb8dd6186c419884310091f9638a87e49f7320cc3714fb785ea05d41c5c6df07153ed631d8fb09f6718f47d8cfad0dc63ebe41987170fba21047864fad888e195c33a86790de23eae27585749f5320dc3ef4fa784a63bfa7d2c451089e00aa275c4eb0fbd3e8e33a86e29f4305d478b4f9f9eea211a7cec67f0de13e6e36f82f507153e6635486f09f2f3e5441d87bd902e1ef27cac6390986110c05384669f2719c47c8c835106e20427c7cee7101d3e363228f469f1711147c4c8450e261f7c420871710661b8c33c85749f0f192c3794f858dd23df641987171ef93e0e06b8f8184b20b127bfc6431e8d3df642086f09ef71afc0a3833e9ef33d8c4204f778d2a15227bac82b0ff50abe12482ae9ee7090416682ae9dd33ba430d4f0f87ea174a37cc249075e05f478786f89ee315d433c86e69edf183c30c86730546126a77ac5c51dea172a7b6c4fb0d2d3dae263859a9ed315d423387dd10861eda7b3c6e91ecb1f747b1c84310651dc640b8770856709241d782b30df21dc440b88489ec31acc7afc3610db53d761aa80610f121c7e406871e9eb70be434b811b067d17661e5840e8573012c2ec82b9042902e601a828501713d6639a88310ea1045608a81130d2d3d5e17783829eab0bb419f4f53806e0bb417c81309dc71af477145378a6614dc34b4f51806e05a403f4f4f8bbe18c27a6c04d07a211342064f4b8096093c12882149e9308b41158294895312a41e8840c9e8f1b7c12986309e8b197c7a1c44d0c613d0608881309e7f08941a64f2f822205a4098400184420034000826903ca3cbc1694f3d885e128c2764f3b809a10cc03f4f39806a3cd279bc6dd0d6a1a5a79ac111063e04c2799cf310176191414a4f31806a02e2797c7750eb320c43ac47b1905e1ec2270c4e100fd3cb63c687950e2e1c5441987e50aee15e433c860d0dd53cae1bd8f298d0e15ea793c36906d601fa792c43d00fd1e463c886eb10661c5c3c6881d06ea185c34447918c16183c3448375104220ac3c84f238cce12f2790c8430f192ece5d98c089e3f0bdc1ae820706793c760e6813b03713c6e782859a9e33210c3f544eb8e262112272c4e500ee13aa777c14703753b96260844308cd2ece5168c231dde1c5c4198bb302ea05f45c28ee51e2f1b7c12983a7070d2ece6118a2d17662e141cc8a2d1dde1c5c3a588331e2e3b967728a929e2f3c5c57582d9049e3c6404f819b037a3c5c57582d90dce1a7434c8b3d18420d841d583c49e331b9c374869d0c662cf40fb82969e2f0ebc32c82490dee3c3e77d83789767308c5168eef0e2e20cc5d94eef90821f747878f170de21844777857902fa2e1278bc69f0d421aa46108bf50ac213ec78ac1470a853c4e17783289e231afc34b4f0f9e1a2f642c78bf50d5213cc7844f0d8cae111c785c6f10cfe15d2784c6f10c2215d2783c36706493c1677387ea9de70f840154bb39dca2a4c77986e70dd21a74319863b167a2ecc0fb8f0387d6172a779cee51de62a4a780c69d0c7a0e743724eff8dbe0bd41c14efd8dea1bdc33a86090dc93bee422878f906e1e3a77cc2e706e93bde17a825907053bd621c86069de7094c36f838d07060bbc516839f16793bc63ee87df0e2e1c4c41988450dc618243784eef8dbe1bc417a86110cb215e4575817504b20e2a776c2f507093bae30d88451dd320dc4034ee790862102772c63d0dd20e845164ee38cc2084c2f44ee187a2105276fc6b90e013b7622183f5092d) (q (ReplayFast.packedGroup 6 0x13ec891c2ed0d2d44863518820a23f0bdc10a511d8c1e0dea88dc35905da422a88cc3990726276288bc24f058944561278630a2270f0419f51118d721b747b64a698c7629a2887c37f0d2d3f1e7e38ffaa21b1a7483d50c38cbe430a885c6150ae944263328700a20f18f43714aeb8cb22baa851c69d2145441631e83a104dd422631d9088a2071a74778cef11f3944060fb85c494d318f453450ff85de0e12668c65b19a143f612f8386a1f717ac2f250f983ee172a87bc259218143d61cf90f38d3a1b9a878c721106543be3418802a007400c0e150ed87da14ba875c69920f543a61cf83991601439e1cf83a11499439627d851aa1c70f7c28c50e1880e00aa86fc07309dd437635b8700a137426c38050db851a18c286cc1f721af190c2e550d58c1a1b8a869c24505ce0dea868c6670c61433e1298382a19b0bbc34b50cb848a0dea864c6a10d3242f2863c2532181431612e825f1fa51d360478f30833720f43a6819aa187102c25950c1874a3d5a85fc5f920f142f677885750c1a18447be86e29e133b9c78450bb87da14aa85cc5eb07da178a85bc7e50aed42d62a586c4a1673de437250b18cc2178a857c1d903f142b61e5840ca08f41ec2609047107942ae32e86b5086210fc2f150a989f61462853c79b07b1429608a83130261428e1cf86e4a1430f643d0806087cf19041f385c2903f207c422509f84b20b22344c7e50d1142763898826a13718a41c350998a561f443f0477b8ef61c6a84bc1690261425612c8382a12742242bc50918c3a170a847c3eb0a3a423608a8130a11707dc19150899eca1b92843c3eb0a314216386872ca10715f41f584fb0aba14627f3c4d9089a19042be8fe6a10319047f3507f89b21134259507d85ba0b6c03f507b8c761b8a83cc64107d6170a83bcf650dcd128626084a0a0eb1a64839c63b208241c67b286e2a0b3408c1bc50558f8e1f8a826c5350ae5411e38a859aa08313cc81cc4450ae9403e2238574a01b0b8416f807e9f1711142bc4f738e361dec16b4f6f8a9e1b1279ac24906f93cce11d86069e571f1476ec7d10a5533461208802896b189c25a48438796104241bcee90ff120c617e900c905f00b482348078886201a415c65b1edd20a62228f2a904b00d479948238d56403a40ec6351f150ace32c82b28943194c76e446f88de12821b2c6bf06c90d063588340902f0654668481580824102406c5b5209908e611c903890170bd482a48098d6241623fbc64f1ee5081612b82048feb05a479a4125805e04922e7c5b50b9d079e01881e683d300c40f441e5806207921ecc03307b10f6e01983da815b00b405640a9805a02a2055c02d015502be01680ae826f010409b4139808204e209ac041026904a60178128818b00fc06240c9807e0322063c03f018d032e01f80ca83ff010c0ff4201808608020fec04303f9080e021820287bb00cc1ee4127805e049a1fbc04507ed0fe602283f887f701141fd45d18b6a17423dcc8370f711c8642187208f9b210c3fb4011901a00423d5c80d0f551d9640687648e5320343944779901a1de23d4c80d0f991c3e412870e8f4720943d44763904a1d8a3a1c8250e851cde41287368f031e8c3c0476f8f461dba3e9c7f50fa51d363fa874c9007205c4044801902e20523d7c82b10511df6415877c8f431e843d747e98f42200a3edc7a10fb51f3e3d087ce8f6b1e843da47a78fd220023cfc7e90f3d1e663f487988ef71fa43bd47678fd21d9a3aec7e90eb91c36418870c8f3720c43d3470b905e1c2a3afc82f0f351c8e417875e8d13208c3444721903a1a2230dc80b0c35018639180608e371c8403047198e360182388c71900c1004638880108e1f1c3c008470d8e1a00423cbc7970f4621343795063809a418a15cc22d057102e607d80b88bb301342ec4f838cce3e0a837c6571f313d5e36f8f56895301342544f2f806e3cba7a0c0371e813ce60b48f38842b012c10a4411809a104220ac04d0829103e026840e881b01342064413809a104a770c04d1dc11c0636e87009dbf1b7476f40bf806a02fa05dc035017504c601b813081b3011c06c40bd806a02f2060c035018107e601c81f887071b7c1c143858dbe0e121c3c6df070d0e2636f83888e171c2c008506d81de3d72835c0970c6141a6208906787a61a5a832c25f04ba1a5c2d0c5010a0600aa250c4a10b42139a831c3d1081d418617a8fc886cb161478a434186ca04fc1a0505f89f6147282ec431086e0f5282dc1870326336a82cc5690a8934966e181931a2134566928ca3031a345280bc6b306ca04ec19f4ff18d66415241ad01710693d8e01b803b1ec51db640b876c9ec715ac2904ef99bda35fc0c68cdc9be3092477c48418dca3d8c42047c7902e1f1a670ccd119c206346f84cd1830e064c668478d9fe21e3282bc037007241461769050a08f018482380aea0ab0d8419e47dd8fba210c3f5859a8ff71fec41587c4a0a70bd419e505186c20c9a827c56b0a39413632885ce8e3b209438e8060a097058c03f47d58faa1cfe417873ea0931b74824503982da40e240fc837103e1a2281dd03b0e851cd64188734a093165464650478e4a1c6a822c1591eb9410e3bd87e90e6141060848136a07f01240258344904320ac4108688a07b1d3c395c82f0e5540ee41287528e4b20c4392503981fe) (ReplayFast.packedGroup 6 0x172c11b85c2a45f191414d522d82d63d02915c0fb02061222782cf050b3948a602480470375489e0ba84f30af53c4627d8f10a44b147423f851aa43f1acc19f521d8d5242f627990bca1134224820520ba1661bc28a0c4f31f95208e2da8822a1db04cc8764587938a161c4df4f659eca15ea2c3d2250b0d3f2e371885b9eca403a2c3c587243a271a2c3c9c10b0e1a3434a84f1241627248ed885b10ba1b7c31a86e310663f8c8078577137605d43318fcb228226f27e5d1db0c6a1b8c41c87d124463f2c8b74587a3b626fc78889bd09e618d42c3921ea44b482c5544587a416272435c8586a4471a942a792218dc6427684e86c48b0f482c4e489bf088e26ec331921d138e3c444de86a50c6a13cc8ed85871382153c37188390fa21ebc8b786c51f970fb42f585ed0bc6270a2c3c4471376198c2c38fcaa43f1b8c7b28574a43b482c38189c8a437173c36283ed0a9614fa90cc6631dbd1f363e68832a42f20ec400866e953b0fac3208a9ca42b102c35d853ea4271c4c37252118c860a62907c7130dc5482e905867f0d3e1aa44de832b10663f8c17a885b10ba1b7c832838b137e48360ba8576a417192c3789209908a1c4c1955207811a0e1a902c83324073b9c809520184a60e9c77f51ff83ee47f61d583228a8f163c2a351fb85da1afc19f51f981ce0b4c05487250ee947de77390f8a3eb20143b551f38bf21b6a8f8c3f520de21248f7c7c7092d47b627d8364a3b7476c4e486990e06271a8f5c3d708c147a67b3900ea3cf20f437451e59eca15da8f1c6dd0d72448a8f0c64b0c6e133c33751dba3b619d44df881d1389476e4dc91db108a1a644e390bf23bf404c4e151dd8bd60b2c33851db8e260cac4e251cb8bd641e28dbc6bd0d2d452e35c833ca1f3192c7bfc6a10de12aa638289c8953b13648034a3d87be0f5251cc68f064522de31a86e891670fac32085cb0642147a456c1f70c860a52195c635065622b455086e90dc60e341d08699116628fc55f82ef219d22ce34c869d155922b619586350dc61a644e3432b915a41ec33a881d0c6a1ba41c6869d137e2a841d08a39116622dc54e8a3b06ce07dc321832b0b960c8c097812d07c60fa4178802b201a095414a4a3987420e3451e8fa7147128f61c682ef06ce0c8c1d081f714792076325881d0de12a9628b832a90371dbc40d48af8c82121424685c301fa1814301807e915b22b431a88af137e2adc550c3990dd122be45686350c963ee437486e30d3a22bc558817d137122be45783eb23960e641d08a3a915f22bc54fc3eb21f122be54e817d136922b631a864b23b61ba41c686e30cea1a7454f88af115a42fc1f590790c82181455485cb154a17ac7d88fb90de22a840ba8849089a46dc3fe880103f2173c33782531efe0fb425f8389091e1a5417e80b52295476e31a86e90c6a192c1c691db07420bbc1c2912702ea3ee451e51db871a0bbc31a864b137e0e140ba8fb8a3b314648ebc68d0db54756359835b1ea9474e31a86e2a3a31a741c986e49e0b3c1437851cf9f1e1bc28e6c6350d3a1b8a8e5c9b5239643e632090f8a39726dc1cb899ca3930fac28f51018c8644028e3cf8f0cdd046e27284ef01ee12f208cc119023647163678696a3870c140f251c18d7a0bdc108833ca37f046c08c86968f6b1ed439951bd841e46ee33082c0891f18743138488890f123c3108486a373120c23a8630a36f0bec12e8388a36b04941a6878b0e7546ce32185c4a363188c317848aa35f042c0c38126a32f10fc8cb4f43886617743208f43081d12ee3da8748896b12d425d4de1808a01046f051ad8cba1c028d5c607235301e42b951a7820613ba8d2c0730ae5468e07e84eca34304d400781fca33f10cc209519d8c3a189c24551158c8a44528cdc16f0ae5466603e807509d9465e36c86069f2718d47c95195883e1c728c9c2ed22e53dde35f81471eee3f2223ec6bd0cc2084c2f244718c4218bc14a434388e211f4318433b86861a3c19d51918a0e1a5a8c7c5b109dd0dfe08e808d06fe061239bc7370e5d463608e8696a31704240935189863204c28c3c335065e1a5a8c2c3370d2d460e27d86bf0a854606085818d024d45fe04680baa2fb1d7439d517b8106031c055872d8e4a1cb28bcc2f90055032604180c8a04b3b9c7909024a2ef1bcc8bacefb06e93e4e7c986e2a29b3f148a651738d660cf2802c03b200931060218041188145c60458f30a2df1a942a7852aa2db3f4c28e516b81c2037c7155169810e031a8b3c0ed01c634aa68bc02f0066345a8b2c6bd0bd1458e0e982008bef1c6c3d385f6a2c338bc742ce8b0b323a128afc5a10a85457634a8542908710b4421515b8f5e211a8acc3a11fa1433636f90cc9e231b7c17a8f10a2af094c1c351559ef21ba20f0c2e903c20c3a8a9c0f90181454632f82110bd1453e39a8740a29b197c318514b87aa00aa8a4c0f10181451e32c86f2861b1df4186514589822e828a1c2f5067d4506832838aa27f1a64373472981521ca439c513d84b20e2a89dc44508d1156e800855aa2731964572474b9fc61d2a2adc7d90ab544de8328382a26b084c1a251338c761ba27d1c84b107a1bdc37a86091f4544c632f86bb0816178a897c359225937c61c98df0a25b0bb4192512b8d6644a617a86df0d2d4466874911913d5449e1d390cea24b))) (q (q (ReplayFast.packedGroup 6 0x1aac41050fb83f643ea9bec1fb068e0cf29bdc65d0d6a17929bcc23f10053f562268fd4a6ef00e401a8292a6eb199476f445b88b619ca9b9c4d926e31134245536f814e18fc139536d888611a29b5cdad1a02064c71d53698c7e200a9b3c1991c750f361e68456a6cb094c17783a907111f7e32687dea6c717b43384fd589b212e2240cfd5071511ce23984810c614d867058e35031233f29afc4450af54d762268fe8a6b703ec06053598c3a189c24253578c9e19c2779c6410b863bcc2e251eba3d6170a9aac0610f9e134a9a9ce2f1b3e061c7035351809a1024015534f845e08527e6c6651f994d3607e92e6a377084c8dd51358d7a44d29a5c049008e06e29a4d2310c0e170a7ddcfbb04294d1e77f86291dbd4d162c480d7036d3bce0f78ef2a687172c91881f89fd3199c7f4461b888a186c401902b0fc620a27d5cf9909e63eaa9a0c7e50af14cfe04680bea67b084c35e847d067a17ac1a386c6a3bb198416091dd0bc94cee12c8f56a673033c25a53378c8a1232270c4e309c14086330847d042617ac81050939dc611f4794c43308191e4e222909286fb196412483af10061e4c3f18f2906f947d6166824123ea09ca903c0bf011e481a99ac76f107d42ce85986f2a66747448118df0a26f1b7c89b48318d2a20c2998c5ad0e111f6621187d8a507054c94152b188324ac21a9c14f06a546d60aa91b4a0cb1b7c8325069809a41a2403c637100d3da62228f68a54f038c95352e18d424b828f8c65723e1465e11e9196a35710fc8d55035809240d28fec35923f94a560aa9294a52f054494b527f81ea49fa8bdc0dd22f5470e11191c2a6531ad4994531788664c5a96fc45125bd00560968014a3270d6c8c948238ca6208a8a8c6bd22a1032606e80c8a2d7038c8b5516781de459a534c63514d120560a58814901b1a9c406480b8d66202a3fac0370fe90b5607082d524cf499c3b949b78b0e26da951c08b25450ad607a82b4a4d703c493551ad8d6a46b2856c42d2159176621685d8a65f199c06b82c885e30bcc178532da05620fc373532b8d1a0cf28ffc2ed06b247fa994c59123594c9e11981f8a64b109c0778710a64703f406053218a1e1a5a98fc04102a21c7298ec1d303cd4c6e07a80d9056a41aa98cc58f0a814c5e2ee840ea62b188425c47a380661e8c38e931380120f62988c0fb25cd4c3e314862f09794c3639292d0a61703f423d917ea61318743148294a60f1de43aa530581ee036296bc0fd25ad3c9611d8f24a607026c04c8630a603040c11d82e2a5ff040427742f185e200aa97ec0f709cd40d60b090348fb31f641ec52fb8886118297ccf910ce547f617691fca34b1cac39f80c7001604d2163c07723490afe1638629057d4bde2da864910094bd62fc847ca5e7162c2c88bbea5e3093c16c924705314b9635992e4909b213437b4f0785de0e9478352dba5b61212977c39713cd4bb61e5869705f600aa975c2f525c94ba61ac8f54a5cf023479852e586c20cfa971c63523a14b8634c920aa5bf02d496ec25501394b6e3228f31090d49d60849274a5b3052c8c552d788f202f21a9c3530e8e04d2430c8610be94b5617c8120a5a710349578410a31b047c8c652d181064b42781c6411e054b4606e80aaa59f09fc31852cd886201fa965c6bf22bd49b607e926ca5170c14945516d8e761e2c1a9429d887e4b2a149c2930c460a7200ac01f003a0054012916ca59705bc94f51b7804a085417c91b68fb31f642ac52c9a48a07e2963c0f908fe02ea962c47909cd4b0e04280aaa5831adc2c6929aa57f08f403f5285829e08a409a83550e8f1e2c3a3527582964a1493a52bd8106037406352bb8862103295cc08b01e202ea95bc2371e754ad62849186a32b01148ca401b8026006c03f52b38d621abc20852b1808a0f2485052af8cbe17928d7c153235d4ab608f8184a557023c0488630a5530ab4062523d845648f2953c495018d4a9615380c4a4e300bc93852a381e23cc2950c4fb0a914a7e01a80f900fd463e21d918ea53b0f643d9c79b0f654a6e3318700a5331a6437244b1895612c431852978a5204da94ac10b060a0492949c029080e0852948c07900f61774303528f88661774831528d8e361e2c1a6528b84460d32944c02301b14a1e27d85610a394a168a78126a47f03ac91f42b5812a0ad406c5283838a3d640935281885a12bc8564f2582063c9293fc2b7042a008406c527d8066108c8004cad810e031240bc817195a062c65b527b82b20d4293cc30302aa049293bc14b24eb042409a527390021f8a938d0010e72049a932d265038549be1c18184a4db11ec05d526b811603623e5c7cb09a50b5e33682d6a4d3200c3c9837a8fab04dc3ea8558a487057c92152678e560312932c74f0e7e04d2931c01f0261498606784b8a4bf05f480e48618f4e1c6a42fc85f10c201fa92ec43b234a13b292dc43501fa11e4277525980ca3d0292bc1a5067d48fe38e923e8ef71dec1695255845a0852929c4470af1494621e924f820613b2926c6630b263b7a925c64b0d421bca38fc71f0ab1492638d878b1e7d491e30e86230589491632185c2a487043c0985241874a3bb23ecc7ab0fb148fe3a981caa47b07540fc523b81f63cc2732c2ad1cc945be279916ea4730bd435e833ea46f0bec91ac25d070548ce0b38130a463) (ReplayFast.packedGroup 6 0x166c41a86e287ff0ffc3828b888a8f04ec1af833e87ff081c5b586a907fe15f45ba8b5120821f94425854687ff081c5b586a907fe2d7c5ba8a9d16a23e242a3cff51709101622386571f55081e1038aa517120ffe1ff88331fc63b9c7868b7487ff0ffc7d68b7487ff1b8c31a8b84840f2d7c9268b89028e1afc2c78abb11f623fc1038f771f92101434a82f905ee00ac2a180d5037206f41ff81d116f90ffe2a58546840f49345c481470d7e163c55d88fb11fe0ffc11782071ef61a5417c85430a92152c202802b01aa06e40de81d116fa151e2a38561170d151e3508f0487ff23fc47d8239028e1afc2c782150042009417b92a10d7e051c19f88ff11f6163c1ff85470372033c1af807e8a8f1afc0a3833f0b1e05b403f80f3030a06ea11cc1470d7e163c33380d71dde06e4a0c9481041a0824a41915f0a8e150c04c83ff0d2a0b1411c833ea90705bc03f8431087612d2a40c58f1eee3f24997840504b645e2a0cc0d70cce040407f9418954b1c1455251ed8aba47b2552cb8516fa520c5a885910d6e4a6c5af84430c6e131c380861d157627a4a4088110e062e1c875883b0f7a2a92a40c7b90e264bec80590f507ae5202a41c63516fa164435b929b16be131c3818b8715761a64371883b1002472c337503189f640c2a40ca5d21b22bfa55dcb850c96193c5c493cf1575468601080250309456e8ad8f988e871d0c3b191a0a8ff020c062547d82ce3d028a9c0bf01824cfc9ad9153003e01cc0989352a8f701cc09854798a9e411a868c25921a151de279900e9f1705f47c5547582fa494aa39c1230a3d510e2228802a6cf064c9b343e18c820f82953c087254d16062c09442915b0eac45645d38d4e174a976c04d25d90a5616c8294a8e31114233546fa7c603d40dc4d259a4a393a1e6c09707994f4e35a93d2a8db1f843f388212056185c1bd546b8bd65182a32c07b28c94e7e075939ea8d33ea480c546781ae3c8aa32c07309d1518e3f6859aa8c31934263866ea87f09241ba47df8c6e1f7a35dc6bb287d04160678104a8bf131c339545d899e18dc339545b8c9619ba983d3070385516683c83eb0bd642d428c545782e20f123eac1510fa94ebe31d93aea8ab189c24651eb8b1e4852552c4cf23d619ba0fbc1f7154a4362a29c2450c72200aa28c0eb2005513e21b851e871f0e3c5268391135d0e3e1c7839513b10a561278294a22f035c16c8667222d51362a7859aa89707449a254498c2215eaa23c5d90a3951162f68822a88713ec2ae9214a8831a0c2bd538182fa4e02a1fc40b0a9150f632b8b1aa87709dc1418630a7771b14337854b27754d462d08fa526a200aaa1cc62d0589484612992109faf19247eb530f80e64c3a1cdc39b286f0904166936ea86b09041668270a8671e341ba50278cca409aa18c07305c550be20283d4a85b192c32b8bd2a857012402381b2861b0c3441c48ad85b222b2987c13d039a4f8a885c58f01ae4c3a85cc4430cde42e424b41c9907220cc4108fe32215071e0e3805703914c3e333913108163c8c98784b5089a0b14a14c43d234d509e1249412915b093c456536988864da2a12c65909d740742758f98a847192c7cc5421a60606129dec6bd2779507e173830ea83b0ebc9255177875e196412491768f530b3433844d38f52134aa0dc0d70cce50667f4862f0589505e17683590679505612d82c8a6fb4e8c9be9398a827196c2218804a75b111c9d6541181ae06e281dd03b02713b7676e8846802300443aa540f8c520a62a06c39d2817196497054098cae501e31e92e0a6a34d4451e54058cae1bc22e9c6510ba5500e1d79146a8033bdc91b8214a68f1ae41d292e91dda06b49a353ff907a43d282cd0590dcd4ff63919324a7f70b9c9fcc24906f507d60fa8326a7ef089492453f5847e40827ebc5ed27323f5c33850f185ce43c48e853f3849e0b648dd527f845a49fa9f8c22d05c545e617b9178a7df1adc34b4329807200dc19453ed817e4cfc12f8f9a83eb07d40f78214a7d7035c15f53e98e56032a9f3cee724954f961158214a167192c31a90b2a7c706e40da809301b14f862238cd0a5e7164c97953df889a12229eec5911dbd4f6e2c9929a8e974c0c3a553d98332332a9ebcd0d22f635729eac1f905ee0d129e9c65d0bc54f3e35b8665279d4f4640087f0a79f164438053cd807600e42e553cb8d6e14fa8f5c5eb23d54f260a3859103714f1e2da8653088e200a9e2c6bd067944862da91208f031e0441f50658d7e41929e1d2ab017d4f062a5835aa77f2b8c1098c0ca6bb16249ae53bd8cbe178a9ddc4bf0b650d6e359835b0db54ee63208488a76f0634676535d89b24d729dac68f0db54ece2f593b18c8217129d7c44310054eb632d8802a757012c02685e88ecb18bc14b474583fa1d943a253638c924d8a9d4c07d04294e9e0ba9010a74b075410a53a38c9217b435185d087530bbc1d4908aa743190c2e3539f89a20394339861108cd4e7681e81c4a73719042e14125821604929ccc5ed0d461b1a9cbc6410b8d120617a8480a6ff16d49bf539589864bea416c82d27271ff441153918d46173a9c7c1fb0ba14e362c28fce87c300a41f09342a70b19349c2538b812e115a9c4c08d03094e1e40d86728e9746340c2419d8e9606729c2c4c30cdd4e0e0c38e0aa70315ec30a8820a6ff)) (q (ReplayFast.packedGroup 6 0x3fae30e93149fd3190c2fc85c4861b0c343724f8b89421fec4114ee989e64322613c63b0d3217b490b907a96fb1a645be4c218982518c7d48713207219e483d4c0fa406081a602c44323e12fee32b8f7e97bb197435a93aa951f3fa4547946697ab0e7ca4b4b8b873e43d45c2c781061d2e0631e8ee8968700e495b400f8252003c0f44aefa4022a6254bc049009a1522519d085018d263e35f82f70d2d2636225857a8fcf163c0da46f7809a4b32240c44d07be50ba1bbcc0f09022e2c1bb87e5107a28cc60290f507422d0c8638a9689030ddc3f2883d14660e64602437786ee1bdc5c587e702ea3e2c24047e797020dda37bc377146605f4a3a8bdd258240745fd43779466309c1bb8b8b257e28cc1bb8b8b02fa309c3f387e52056212c80986f718420ebc35e8aef04264fcca0b8a9716860e3c8694377984e28cc4c7898d06ee2bbc32c9201152e18f41d08fb91f623fdc0ba8bdd0d3e1a9c3548bd51f364f846108bfb04be102c2d0858f0a910dde61383771dee3fac5c24377a1ee2d0c1bb859702ea3fbc78b838d152e18f47d887170d3a404c5ee921d1842442c5fd526985ea40440d69134a23b47a47d9c68327593e2e2c8859317f651dc5ee4bb78c7a3ee25c2c38d074a0e9c5a18a970c7a1a74372437788d60ddc519467d872e09141d7837d8cb219ea1bbc3770e0a309a1bbcc0f170a2e2c0be8f8b152e0ddc5db8445073218ec1be8aef222e3ed45ee437d875e19f41be43779f162a5c6078b85171605f41cc8377075e2bbc9ae93f317ba308432b86a71fed306e88e90a286ef2e145c58c1b0fce1f94815883d06f20ddc30794909837303c5c28b8b24a62f7488b8aef0492306c1bc4f8b981e2e145c5817d292a1f949298bdd1f163f9c5db4f8ba92a1f947c54b85981e1c146138b8517ba48047d98a96a17b3f8c341900e970b16243828c2705ea303c93481d1170a4e340da8b4317f62f5434e90bca4d305d43828c2724d22bbc32c8c0f23da13ac5fd5269981e263c4c6901102ea43dc9008b43152e3c044198fe3203a494c5fd823917b945d60ba84eaa1c318f41d086e49fbf0e749054c1ba04630163748c050dcd127e223947720aa127a602c69d168618f431d8a97153e2eda5eacc270d52051c5fd46f78dee1bd47e08fdf0cb21aa46108bdd15de3f845fd4b818aee15e4279844717f64b045ee4b398c6e193c166938726dd2a3e217841094530b9c34e943288d711ac602497d8d5625f24bdc45501aa12f23c8c2cd0fbd11ae4bd8b810f2247fc59c83930d3a0b9c514817d265a25ec5c0837b0c3211aa420c8330dd11e46547879114511e363c6837a8f23306c384863d12f62e041cb824521c21f940be924d17aa111c326857b0d061a1c934467d8d0619dc33e86850f2111ae9a090e088c711ac30684628cf72104a4d867b22e9526e3798675108143864bd8b8121c2306c8f3c63523cd526633a8ff4a92f18d43725495872e18f41228795107a05f4a49c6e50cf60dea865c17d2195524633d86e4a91f17a42f283d11e5151261f181f926861724310860708660f5279ac24f1e694f8617d825d071502e695580b89e1f0bd41ac83a50645066e0cd8f00983f190460bc3eb26852fc61f1851e95cf3b9c7f184f328923e624bec6531e1d25ee60b8b3905de301487b8ae7170a05d4860897d12f64d1c8328c1f284a2fc29bcc64b2415305e60b8c04a0c31aa49054c17a4022a3c31e8f01107620cc7f18c17183e49349f0900f17a9305e9008a8f1e0220cc7f1883b0c7a305c5ea8657088e494c2ba81750d064de47cd4c17a4022a3c780883b0ffa1a7460b921d17e1305e0a386bf20c213ec2c7854903f61aec1f685d3182d4f862798bf10d064f3c9608ae727c22f52814c63b21453cd633290288f2f1a1c33f83af0f2e3cd2a46c5d30ff6127aa45c1b5012606e2930c039006e0c9a87dc4db24c12d7e1768b5e8fef193c31a86e310761dc416687f721f63e4a295c52b1ff60fdc25d8134a91316445c354878d0e15da7b7c6a51edd09860eb8260a4371a8c90d5485874a0e22a40c62f0909506611f8f9aa72703bc07482729e133f8c784524981de492295fc17d1f394a863548a16a38f0ebc37b50e1873228a2774c2411dd1430e20586bb218645440a28fc48d031bdc37a86130d0141c612493ac9ed3192c37b4f0d82ea15ea782d3930fc53bbe32f8211097212cc06a90e09713011402185d2970f43043148700970b0e941c24b7d8d4618d42f6922096eb18d49d187cd0dc52dae214928c96bf0d647bd42af875e0aba5a8c64d0c9e2b3257fc43108212aee35886da954b192c8e38ff4953b0f5c28c4a5d8c7619fc33a9071207127a67c48fa30dea1f9433f903891ff0fac243923109c123f621e92be91f318fc0538f688c23472c36243ff8d661b6a103c3ff16fa23fc5c4820716d61aa447e88f914ba153c2a685510c222e147fa88491096200438a859f0c9618d4339866f044e03ac430461187fe2df43088833170a18d426786e30dd22d4434e83eb15fe43644f44a5d87fe2df447f8b89040e2dac3548b850c6a3fd4422884b0e261c5437186e90b361a742678aff16a22a7c4f4ca5d074227a2308c8ff1712081c5b586a91fc63b9c378861120322dd247fc703170e1a641ff8b7d040e2dac2a7924d16be2e1447dc4c70c6a) (ReplayFast.packedGroup 6 0x2eca3adcfe1040d1cb67ed80528bc3195c9054483873a4b82036d20f104d014e036848300a617844904633806e00d401d85d28bc300dc01a803b0e12174e2be85210b8316c4243405380da120c4cc86990aca25c4222907b107220cc3d78fe300a5159601c803b09cf17ac2e4405380da120c4cc8699006e00ec2ba84f10cfe014a241c06d007600dc943895912e2415c4768055124241043f2883d221901b6382870300da00dc01c803b00e2139c27d857309061482273c70300da00dc01d80710a3a4f3c2b944b18c664f32255c4f323d1120e781857e88db3634675818d1bf5100e31d879287a31a5428f43b78d1a147a15dc6950a390ace6c793b71bf90a3613183ac850f32dc6c181891add07960ac8da481a31e7c1da40bd8d32488a054c08301ba1cb4a3f40558c824f32029d0b50a39014616c9376809f00dc01d855d0a4100f631a8fc2800f0bb41ac9260800703443208002800b03d49f84003807e348c6f080031bca03dc0f24003800637ac054803c8007001c0028cc90006034401f8d230086373c11885bb0b7a377c6e6845f112e09ac6e880f505c500f600380051992229448d80a710fd001e32180d0800b0344321803f2546348a001c03f1a46000c66480f1000d000e0018263050e00fc69180431b9e0adc6e880d100120014028805500a609ac6e6923d05fe0c6c19085c11baa359c6ef8f3f236a1e1405390a6800f000c131803f22e2348a001c28701a200fc6918003199203c40458291056602f2001c287007e348c0218dcf056e374414f80d1000e000c027805100a60b4c8fc87770eea1e1c3ad8725015a00f46b381931b960edc6ea8f3f23860bfc6e6828d247900f66f082bb08b2010c6e782090426083401f8d23007a00dc1e88de501ee129403f84e7081e104c2b2802325950f4622f8de90a2e377a15dc42f085a379422f8dde850f010c6e7803f1a460adc6e8829f0006014c6ec82bb050e372c1e88cc923f206440d08dc687a3010c6e7803f1a460adc6e882bb25720ace0218dcf04264dd406880450c8a22ac2e988a0850f010c6e7803f1a460adc6e882bb050e0aca15dc0d1007e348c131826d199219048a442b3807e348c0218dcf056e374414f804f00a2014c983428781a200fc6918197199237a424192b881a300fc69180431b9e3784622828700ee0acc15d82bd01a211b431842b3850e01d40218dcf1bc20f440ed82b30bc208521e8cddd007e348c14380f71bca01d403b80431b9e378462284b1210a08542ee8f4f235a37ac1e880a9119210344ca83af1e22240a159c03f1a460a1c07a8dd11bba03dc6f280f1199201d40218dcf1bc218a431781db1dbe08542ee8deb015223244ca83af25d2240c7a388a5247a09ac6e64287807e348c0218dcf1bc200f462282870806129425584b11bca076c42789330bba102c6f589870152214c4648851129a3bbc03f86a90566240c91c818102da06d2429cde1007e348c62280431b9e0a1c20189330962076c4c3924d080e17844278095007a214c03f91790a8d02a6054866d1ba1261e0218dcf041624ce6f080431b9e0a1c622803f1a46100c25881db094a37940228215045a08c49268dd11bd619b44c385d31329213e03e84010429100e06c80230042025404b8f4f2752103a143c03f1a46010c6e78de1188a0aec15b82bd09623744318928f1bd60a1c6f083d1088224cc236840321263b823ecc18105fa44f2201c03f0086011420193cf130e2654329948c88db4a3c23e9062850f00fc69180431b9e37840048051188a19b46f2842f094a13a427684590b2e16c46f3828705760af43188f4d08da148c3ec8dde850f129494480d90bbe114413cc0950c6102a601f8d230086373c6f08c4501ea08b415b82e3015249fc7a580431b9e08b401f8d2301ea0adc1718c451bc202a493f82791bb2025494a8dcd007a177c2f0931b25d24a4c1df8dd5067e0c0442791788153010c6e7803f1a460adc11680f505c602a41df8dd483cb10bc25284e881530a2466482871bb200fc69182630006013c02981e50eb61c9c05481970786372a94ac277050649fa944c0f7085e1294944840e83cb010c6e78de1000e3114131929524fe09e413b81e4a52b098c143828303cb37646e6830103c949fe15b84b124fe177c98d517da38645f494a54c5854e0b4a931c07500f2498c7985265829a4992a61c5090d2d3b2e38289ee9d933b2c24a8ec8a98305f457c47458e8a04d2961c7190e4a06249615271830e042c93854bf801a07f2a5ec23d200932b69ce8caca97708948da47d5821a1f52a5cc23d1ea152de3b38730a96b0e5c37254b38ca2482aa58c7030b2952be2d1857e8e5b1cb4054530da61a1d42a56c2a905a952ae21d8572a95311ec99154a786b2490a945c155251552963c1834ca94703ac983d30705a552862b086daa93f19c47c89496861b061c186549d8e9e070aa4dd491160a0e644ee5491873e0e4c4f75467a86626caa31d43313660e645315433872e0e844f7538d80363cc29c3c23104294dbe18291b4a6bb19243268bdaa683490c28e532da3da2ff292ad255067941b6112906ca62b0e7c97052cd887613b295bca31146e17b451a520381ca054c0c981c2a3e315141f685d2a21713ec2a25033887640ca869c6351f61174e8098f9f0ba542160148211081d)))) (q (q (q (ReplayFast.packedGroup 6 0x130c326863b1142443441d88010cde00e401d80178bd64e82009c053009e004c26184c10e0a25da009c06b00a201bc00b82e300e2136422c84e90026036401a8037054609ac00c8ca6806f18fc120806b00a201bc00b82e30cb601c426c845909d2228401b80391b3a39646308309060e4da441d86e480a7005c02988a2803300d467b82a91a09005e02788a100a61a7415584c112ee126400b80190b06252c8398964803301ac03884d908b213a4027801300a2036401a8019007646b4207889b08be32aa00bc04f09b2014400b801900de01c424a82ad0b1646b410a840f1ce1126602982ab098225dc02780350076162c683845f1d710aae450806b00e2136422c84e90026014406c803705460aac68c8307060a352c1dc8d468557014c151863b11421a74035807109b21164274849905520aac3199413106641ea319c8a1006e30ec6308307077631da24cc63b00d601c426c845909d22284999890110fa0e7c1d38ea08547228434e865b00d601c426c845909d2004c02880d900723164698907b10764ebc1558e6280a718dc450869d0dc6130c31b865b088601ac03884d908b213a4027801300a2036400b806f107620cc3e388010ce619bc2f58053093230d41f6941327a60a8410a8d3880a7130c31b82a90546321ca09404f89b22284027805100d601c446789931276193c34e86350c6625fc27684c70eca248483d883b100219cc166805311511d96027863500a2233c3278035007200ec8e9883b100219cc16582cd115219143b2472d8c5e1222319c04f09b224ec31988331fc6013c4b8947723da2562319c04f1326228434e8bd5111113660278051249a233c26c8909049222841c982e7132618d444488a523a11366027924d132618d4450869d00a2233c327863309b225fc39688a910de248483d84cf25f11cb6027863500a2233c3278f01107620043398671099e17ac43f89208c67013c02888cf05960b3431988a889b3013c926803500761cb449084d9089a4ee2396c04f249a264c45088692402013c4c9863500a2233c32788a100d600d401d806f05c622a41ce82411e02317c73c8cf50e5a20ea434c04f00a2233c1d388a910d22222319c035007218ca45cc5eb10fd228602788ed249a013c4768051002e0064037807111ae228446c8591265208542078f769143013c476870511be1c0c45088e90072153c8238f0311a922ae35c9052914b20cc790837b02fa25c244ec193030e333244dcec91aa92256173917690ff00e401d93968ecb1d94244486f806a00e412983a7245d21a6780933507350df61d7837c8c670e9c149404f8c66014401b803b009e21a44198ee700aa22e4a11890f250e247c92583af1e2223ca434c04f0c6618d4325803923a61a74434884910023c0c0288039007622e446a85c921b217ac3d4889490d318cc432d49923a5013e02786ed0e122194319864b10d2508c267863500a200dc01d9287117e415c46c869d23a620ec41988011e4219cc44982cd11ea480444d4869899e18d401c803b10922004273866e90cb013c319864b0dda00dc01d8709250e25042e9895e8f271a642e0d1d3065347dc419404f806e00d401d87930a42170401d879306523d8c319864b0072247c34c84e7009d1e4e3c983290c6618d4325857d10ca244c4878fb90d523fdc0be839f11e621fc46a432990d218cc31a864b0652174c029886f113a0e8437443298f2600dc01d907b0dd21a6434e838d12a62364455832890d320ec40086330c6a192c01c803b10d217249e685eb0f26190c33888a5059a226c319864b0ba6001c46e48a58c66192c02888bf0ba6230a1b2c55d06c921a64198f2110761db4319864b00a21e4c45285d3117e224c47a920110d20e6c44d48a590663c8441d876d0c660144461889311ee4804437839b113918ce46488e50d3a014446386590c6641ec4198ee71e42224c45289009193415c1bb86990d42014446386590c663df483d48ab8d2a413a1bec24906f919ee1cb867a914b3c447cc894a91431a6434e88e8912f23cc900889491270ebc6f8489184920ebc1c98a2890ff00dc01c83a51e25214e7fa88519ef2474a427c62309111cb622e88028c67015448c4565828e0cea258c64b0ce1014e01c803b21ad014631985650c6a00ec2588037250e18cc02990570dd20e3477b80511122224a029c053107620cc4008ee720261cb4427864b2846226c1279020909f4fcc451472d909e014a319c4b1007600dc94380530c661cb4809884f928e508c4c2472d807612c401b92870c6618f482b80530072212442287fd10021c4c78088d911c61aa432885c90b9617ac472861d0c46174433881fb203d18ce97a84b08acb00e401d85cb0c86228a258c5650e5a18cc258884f10a23c0489f88dd072e43dc47b485180a618cc4198ee721f22592427c0530d321a8401b803b20f620e43d786c50a96147427890c88f2700dc01d87928e5b12c43968053007200ec03780710b92172c30386431146192c44e8fb50ba622642c0889a8c6712c43968053006e00ec4b5863312a61e4e27d855d0a3918ce2e9864b06ed174e2228faa89631cb401b8035007612c42e9891e89631cb40298039007601bc03886330b92181c25889131dd23ec448785811219013e350803700761484027854b121e456c3624775a026) (ReplayFast.packedGroup 6 0x5140b2892d000e12f2473c14712f616842a448e1828e3b8c1098661226a10244b880d3282923162cd93d10cdd22b60e781cd00fd229e42184b6913f0b349ab4883820649441f384ec90f304c401281f88ff724841ea47bfa256252c77f47bb8d3a2e2a3dbc63522aa508a3b5c69d0ed511960f688990a310ea60168033088618dc261846486e3208c7cf906e802f1c1c00b42718d3a422200bc01704e21c144cb89510b6a1944841891d0c761fec3db87bd1dce20ec7e089691fc618ec222907b100a1ba433c869d06e215ec473890504eb05d49204271802e09c449a8fe7123a25a431d844509e609d43df42718d56194c1fa8271123a41e42f585cf1eea211c3829013132d09c632985b50c76110c13887bb0f6e1ef47ba88051076208c2f588832052239c88083a9114d09c631d82708ff725a43dfc02d006644ea3b5c031005e0e4ca0f457591d20dda1d4c2450482241487b88ca84eb1edc7f18574802f00b40188017125e0ea444f863d10f20e843b586e510761db413a8241118a258c8a08fb1128a4f3c4c5476b8752227c43c83a10c7a00b401887bf040e091413a876b0eda3c8441d87fb02fa258a3dfc69d11c21a644c483a9113e21e41d0863d002e24bc36f82ef114225142558962875321e49008207075200c401788ad11c211a634e82e717150ea600b892f005a23143df89170c7611a44ba8ee50f6e1ef441d907b21d619dc34e8989284e23841b383a9040d11a6234870513151efe3df898908d21c0c4c547bf8f7e262c234c98312c618d423447bf93061c144ba86990c6a005c49791d3107620043d4d1cb28c11dbe3d78f6e88d3005c7d8892e84e300b4019936c802f260c00b891704e2258a00bc469002e081a234c7a90f7e20ec2348999292d11a622686350d3a23843208a9f11ea227c462846910361dba3dfc76d089a18d432088f5118a1dbc3d4d201113d1dbe0168031286911a632786350d3a238483c8a9f0bd61ea444f4271802e081c31a802d006200cc22284690f6e1efc3de8fe30ede20ec374907b071a19e434e857b11c205d417793650712227c11f825904e20b344624017802e0e6443c4017930618d401680311452231488b889f048a005c13a4a298c6a49341be898a93330e8443c4747829e24243a38f3e93271aac1fa8653088e13cc7958496931b05440ab8d64800f001c81946f7800e1bda4c3c007218523fe00388fe930b001c777497f800e520a4bbc00726a125c6003917892d7001c8324965800e3bca270c00709c1257e003903485e3001c1784959800e4bb24a9c0071e49252e00390c4915f001c4574947800e45324a0c00722bd24ee00391368b43001c2d04937800e41f2499c007201924c6003902c9063001c418492d800e3f12492c0071f4924860038fd2923f001c79d402b800e00aa03fc00700fd246e0038f26923329541cc89a488af026c22b49158dba4fba11cc0070471244e83b8576921f0b1c8c7490d8cca197410a4909829e04d20cdc39f0335240e35b9488920318dc9cf48c98c9e23223fdc63d0ff523f607094c491ef0434932406f898601ba47ac6df21a123ce31e94b491db189ca4748e98d3a2f523cbc6590f2d239622690fa91c71a645ba479582161e52002c2b70009237e27b898c91bb1ae497448d98a0250ba240c5010901235e3258b5091ab0374a3f486989f621a2001c0410005233e16d8209057d232631c91f4918f00cc95848c38c6e4e5245fc24f204d22ee112923e9173177483448a985024c42452c3a1073a2772451c39920b10dd6389878f05ce4744307837491431ac47b6489b8c860fac78181df03da0c3ca398899800e0fac27f8fd31f4a02d424648978d72051c2b085911fc9223e7a994c291131134840487f89f6158428d487d8c3a188425b486f99da391c22fc45f1c8521a602680490ac21ac42a2483f82b605643644819a082415425047fb848a0e5ca4947c983a645f23cac18f24f11d9600391791f911bae3e488188c7f001c7ad8fec8b070bb42c14633800e23f22c1c6bf1ed913a601692c289cf037c65644d9879210641ed4499805a0374388436386c645ca22ec6bf028e1512184c3f522dd0aae03b80750c0d0a8e352864d07ea17b42e787fb092d0a6e19d911f067d099606b8667213d04de35086a7181501c632688010f8e130c85c406f8886193424b406b81de1c7a02ac2a9054e39b2029cd431a760a946a840518c720904166826e809f008c0138184807705440a78e9a8073191412a80b5052d00de0a88136806b1e5481587e5107e3fcc2bd4013800e01248254007800e004a00cc61d0c520a6a00bc76d10761ba2009c0130072005c7818918802f00e401d863509ce005c02787050026228402a891528c220443898f0125c6225a00bc06b00e21364027870509da1c0c00988a1006a00ec498890d125a24dc34e8635091e1b8c41c87af11723dbc9ee89248027013c26c88a100a200e401d8013117624c434e863b0c9e1c1449684cf20f6006441d88991002005c337401989b2014400988bb1262193c31d88a10d3a01ac038845909d200d401d806f04c609041ce82cd05c633dc7418c6108ba1baa009c01300a2231c32688a109860064447863b088601ac03884d908b213a401c8f0110761ef440084670ce609941358c59100500660288013118e)) (q (ReplayFast.packedGroup 6 0x3b406f8ca69cc7011c078807e9a8345ac8b38d40803710d400d4ca581ca037c6524e61887e15ca72cc6350d32527a00dc0fd0035390e21c83cb0bf2103a394c0850e51389e30f862b091526264c48f370c0d198633093aa9c1b2f740f789209c031a3c9d583e305e137ee34c8916812b011c04a81d783ae24826f9c0e11a5937ae026842d00fd379e0a981c29bcb3b5c2cc8eda9a4300fc6904d6381c2039c6514c8da7d21d3a206d0ad081a31361e9851e988b442406c4c3f86ce1c22063c0c70e56527254bc14d02b6358a00dc01b25ad0d5e01983570f0a1e243cd931320011eae154879889df03f42774747821a1d1a0b0c6b905da0cf2004c161001231521ecc3b9067d002661f862b0c3e1b7c2cb8c930b32325c64c857f0a22116464584890842002464683c907b21e943d0873f0e7a46bc626808d030a045c93b8c448013324c210845901da1b7c54b882f0da61b5c64e8c6d045200246268739822e4e22004c153235e49c439c80090f560f6254bcc4502121b743848a97188930fe6498c3f0b32325c2898c9898b315cc2918815229e4b62417c4310a7605942b941618b2e324c0b08c59105e1a44315862507860f046f28433087212cc82485190afe325c6338c6d19161164077822502ba231a6f2c6dd0d161b6c384482f98b2324c2cb83c307820ef464b8c6718da320c21380ef044a057464c857f105e3794646482f88b201144638c8b0a2e11fc61f8c31033209b44174de58b2e324c62c8c97193205841e183c10afe1164636815d18ce089407784270c5618946f284b9186e1034856803f078e322c01990a09bcb1a4c345925698b3165c62c86dd0ade1c2262cc1610d261a2c2cb919b0dae379481b816f18b1379636b8c6d0da632741148c930d261a2c6f2819f034a313461b8c89010e0cf41168c670cda52b26f2c6d70a7d2a5e36b8c6d0da6327436092848a7f1a4c345833e82c305841de8c8282c337940cf86dd0b2e05841e183c10e121b046338c6d189a30fc18182250f2a05548b641619bca165c1c6853f02c21a443458a9707821b74349868b039e490c03f8323046e5284384453f8dba1a2c29f87090782159c36d453f8d221a2c21f84330a7d3796345869322250586348868b02c205bc2a1472787823dea055c0e90e221c743958727257a13040554de186321a5a6efce29043a38d23ccc1c3207a031239dd35b1e62190495544bb835a14fa1fdc529252e12ec1fd43a395f22cac1d78aa2824b063c09283730e761e641d14ddda1fa00aa4b5c2f512d5375673b8e990cda3a7a6e8c5ed113d205e1438197102d373e1bb84cf098e2e5a670cee3212642b40149342995f063c0c88cae850f3384143400d854e00326e6c0750535372e490851c8fbb153c3ee947688c70f5c2314dc787be00aa678c63d0482111c32d8cf110061f8c41d900f0cf2441a678c6830cee3f2a09ec13d19e136d67bc91069b4b131c3268447092e40548e94d9d8d3223ea6c8c925091120664df89c1137226ec4de8819138536161f185c89b070e5c431431386263cba6bec4f3213251da6b8c5ed243535be35e91229acf24947c6463382da04043194d658bda14926aac6430c6119ee122867a8cfb18f433e4d51886a469a6a5c1d703f11f5621387d49a8f1a5428c47b582ae056c0ae8d8087ef125495387b507ed003e0aa8305001d350e07e8435258934ee21e84ec9a7301e4a184cd39ae237cc0c98cd29a6338fc6da81871c29348e6968e27054e38aa683ce0d1afa0c147004b398482133c59c4d05836606d406b859491f3133c47c4cf5831a06246c24cf1839a05ca675c0f500fd3336a4581849993192ca1e4cb78d624232656c44d0cbe12da655c04900960cea079d229037606d4079807e990f012c118807e98c30d847bd4c59839e01fa45dc1591175137e0cc81971b21137626f84dd00fd30ee311861d059121f62ca81a910f930d626784c114112f5651389f7098628125dbcd031b5e064c71e4b8b80ee01f41714b758d6240c25a8c033006200b46784aeba61a480a547c17d09d50e461c88894925f111431b84cf125e15e252ac249075e0de23a2d2bf0fca20f43a248358b3e20d437445258d4a3dd43d791210b9e14943624a2985fa06041c249999b5e0c14730499784822ce24c5c07b21bd262611b823d064d261e31d8f672081260e21183da841b2a3c317892d041a4cba4bdc851284524d6109893492eb513c28d426989461652110c6510c962baa000c26901c2088415482d30002499a4b1c10b26dd116e31b880108b6200a497c59f031251c2403c5b507ea201a1bac39306e9231632684c711891bbe78886ef0d521a9c33f892f02ea25d45f2492f8d521a9c3508963125d25d685b8fa2922719d433f89128ddf1a8435486a7125e258c0ba92010dde1aa43538f1117ca2edc53e4963a402202c17a901127c20e2c92082150c4648f411885c48e8b1ba437386090cea3fda3a1c2ed0645003610d87430e5e0314005800d0e89251606e939d11a924d632f9165080e035c164825b04ae25c40158141226924be7888bf6923b057494648a382fa228a48bc4451eca41ea482c0cf039e06e2473c22b27491aee2a38f1d01aa25c225ed48b12e1102e35e865f27563efc205821111cd001e8988fbf0462084420586bd0cbe4eac4c3853f0d76) (ReplayFast.packedGroup 6 0x6ca196c6ff0dfa1c0c0b88ebf0ae610dc19685c899af0f14002833a88af1bf4381919b0782069c21b8ef2850f15fc143438b830e064c66b42878772025c1d6828703621bf48a142878772025c1d686fd050e0e2a1e8ccf90326367a1c5c3bd012e0eb437f87030dba339c1e8838b0c46115a673c4370ae605940d9445787a2147c27e845727c20e2ca15825f1241115e1c084570c6133968ce8ede99bb24946e387fa99ab48dc5148ddc909f0e14498884f070d32f610a91929977391c75581971a1532be3a38e7a921b0ab473348c7a47a42bc19e4817831e37f23bbc2f106491cd657a84cf15f90c1e6cd830706063952394c0411a4112a6332866327c511d60ea890c88df342c0548d5a87bb39dc72340afa0b635ec0c48cc2812f025c2d58511015e19747df9244815f3b7c04b80af1f8611d405a85ab0e0601f416385110a0a1b7437e86ff0d2e46e488a825107ba05c417c85730dee01a43fd43dd8e06025c2d5807d015e09ec37e83dd078a466c0d390ab05350f7604b80af0a220a2c86b4287835a450a057c703012e3e8c0578fc10b5642ac2b981710a0a3cdc32e85110dba0a1ca1d90d6850f191432e8bdd0d6a1b74317863e815f02bc04b85ab1f4642ac3818f46820f205c1438caf27b235a2057c0970b563e8c85587030ae605c40a4919b00fa0b1c32e8bdd0d6a1444282851304c61b741dd83a7235a190c2e581ed081a3d2c23784a90afe039c2f48459124a041c8db829f0e521ddc0e187510e4a1cd43cd80af024e32ec65f842107b91dde65e87a3199e08943bb8e19118e385a667c89d1ad51e8e66781931ad91dde3bb8d75118e35ca3bbc89d03260b4c66a877708421e8a65ec187031232ec65e8cb51f8a32ca394ccdd19ca339c0c687292301339e6f68df51bde3f146fb4ce59afe36246c08fc51b0d33766728ce719be33747e2c225118d3f0e04b8fc18b5615fa7dfc6d3235501f603e91a89f4b14148f14fa3812e16ac381851123564912741c1651d053e7ea6183171e553dde1e883269ecf065c66d4ef599da06446fe40979dea486404b4f6593aa0e4c4f34f4f93da0e4c4ed4f3f889a19148044ef58b26025a02ac05500a53a262269336812f1c0c04b4e0f816a02dc96d40978dba025c77a85a50dfa190c7a78e891c1e3cfa7a7c5151ec6172a744cef5012e16941df83c30dfe1bf47a791011d113d3e32186dd05b24c6c1e18e6100ca05940d98f4f231a4c0c91b85069d13190c37f85a50dba41e492285c507c650ec73984570799379e14b88191bce3a227b1c16b022a4624a614f59a3c6490a77ad1ad1dea1c1404b91ab248a10dc7a3d19b28ae15ca77ac7050c860efc16f82d9235a46ac77a91011ce63a0a707c17102de0f126d5cdab030e383a79dce511d6a06546e24e758c3a503a283c9211ce90a4628382911b1d141e9b58197032a330a148d36719d9025e36e85070dfa025c0b583ab2119025e28385a5058e1bfc36e809705220a2c9558f0301752f569a98bd50cda329e7238f3b1c352f567288e23030e37121e6c3cd0365103636e874a852f2f5461a84c713e1025e2838f6321562f7437e86ff077a0eec7a38f590dba06cc321840d27a60a5c13e85bf0c62025c65342978c86172c14b919107c609544b84f638a0e16948d586fd0dfe0ef47a38f590dba06cc83c92450c8617141f1827d271618c2209c43108253d661d38f4f8dba190c3a54f4b84fa436a7a3c5070b4a059479fcebf0ae610dc9224ce9831a33a2795c16b211925d69ba93e28a0f1c142838291051646b48d585c48a0f1c148d691ab0a0e145492245078e0a46b48d583bb07720eac4ba868d0a0e3caa4bac705077225d42b9807902ca1ae48d6910905353cee0c38dba9e571c0430e8629052e39c4739833a9e4f141c8f1448b8c8a122a792c2ed064d18fe17b863e9e47192c9ae4f13857e0b14025862f04ae096c3fd4e7597e200aa72bc33f12e20f7c1e84d9b9cae39d41828d9a9de70f4419f4eef85fa00aa147c28f259d3b969ba8e829dc3373c23547fb8ff600aa75fc6d31cc139ce0b28e610ae601f421b8e71259207648a54e5d8da63b6a6f3cebf054a39ca6d1cde71eb246ba6cacd951b4636ac1828e5c9b2b368c18183011b293a4631a92171cb71a74a4b4da39cb6368c1838e909a6f0114021803f1a6d3b6e21f8ffc9daf46b41db851f0e0213ec30e91ab0b853b260178033005a32ea653d34903da147c5ee8920921f16c448740e7994e039a690c0451a4133de8558cf6996324b42594ca781d6329a073cca701de039c6744031805e00c40168cb08a6b46b42e485cb2356187486e432d82e208d47648e610a6a13ec19689149d93491473893d49d4310c4826453582e2465c73085350bd13a6631194809d071ae414d4e79810e031a622cb8b1a7215ca078c6b9249a022e078808b188939de717866d1ca139c6922923c83bb07740154d4181d635026f9cdf31a8138ae96086b7235a38aa736c14d2076070a715c5d90a9137ce0778df28933043494240c989321cac0644d1f8082347a696c04b045a01fa25dc4bb0a89347e01f8d1e83cb1ed40f24d2b88420f6a675c04719d533de20693d2994f329c07280ed19ed329e66e80e91c5532964968f2281bb329469580dd19b9328e6538d2d01d2038c6514d2d99d203746964ca781ca))) (q (q (ReplayFast.packedGroup 6 0x3a7e0d691d49d0f1664685425184a200aa73fced50b323b6273cd18707fd39de0ad85991c3639e46ad4e739a1a4cfc70f4e6799764cfc70d4ae795ce20ca691cd2525ce348a6d0c27d091e1d2a617cc4b18a606246174cfb9b42064c67d4e5d8b224f740a3865d1dc9395605a8cdc986b30d44fd4e539762029c5484e49977213045ef4e298c824d0a3e4cdfd1c6a363c71287c91c51387631e82450f1938666c792751b91106e20d84211d8d1eae3d58e4e9c2f089c1128e9e8f5703743d58e8c909b40ac4264e0d808e013425a4e05842200aa25ec4bd067d207e353881f202538067d68faf0dcd183e30790a29bef051ca374df5889a122a6abc62b0e9517f62fe8d57098e2e626f6c63506f9358631a8ff89a2735848bd8d128e5b18d497c88b681cf0eec07345fd899e355a13ec61f0c561222073c56101ce1c246f686b70dba0ee427d89150afe07d43208f030bfa2f7432e872d04fa18fa6f9c3c908320fe26f6c0e71bcf41e42bf41bba5464b9c0dd4dd38c824dc24b8c971067d36f634c8f929877060461d41e582a6079244fc639113d36ee31a946091fb086c47e42198432458a5f8c4fd17e1367e35c9142952f054c54b460584324c720f9c60503e511d6115847491b3114c46c452b8d0e14aa186c69d0619358e27e944889d303942744c278c92309a4acc6df12b1355e5eb84c31761039e1dc80e698b306e49a58117005514e6022803f1aad039e0738d9f0ac20ef46f987090cca198c9358dd281cf039c2b08df30e12189437d8f9e81cf0ef4073858f1b3e3f3a073c3bd1bda367c6f380af052e039c05785610abe158c29c8d631b7914e605785391b7631646f14df3a7ba1c226f6c4fb2391379e6f3858f077a3f3a6f3cde71b8e374a6f3c43b1bbb04042764dd3836614e40db4dc585520b4e07080cb20860b4a6cfcd9f035e06ac0498dc51b9b15843844dc781ee4b326e2c6b727b644248d68dcd01b1367e1de8d9f0ac216443844db386fe3dea6d1c6df221d367e0a381b88f573a746888ec51abe056404187aa9b3734bc8bd8cec9b332a441668ae89b2f10a42fa4d93809a00ac49083cb0a3d12c67c38f8f0961362692181b49b0f35bc9214d7f8c3a188c1604d759ca638c43368e489adb25c49e24d6b9ad603b40758e869ad738c40778e48824f054c0934d698c6a335a6b1ce491b46387240bcd63102e363c0c58d7a902f358c0ca88169ac736b471d81871c21350673e8eb70cda3ab269bc159029a374a691ce211b86061c7274d219a2238840c48e4e98ff31fc0c58c4a9a33044491682ef030933de6558932914f32b44534ce9a6220a42673c1531b4d227644e83c488bf117c6764ccba48606ca44ad169257a332a29ad12907bb252c7cd43d18d5222521e6c3cd07a219b429a83dc987b30bc629819318790bc617883ad27c23bba0f9c1f32365077602692af080e0772672d1cf0ce5335e51589c113ce22444ea4ccf9ea60cfa65fca29248204c265acf170e9a0e1a453c44d233a229c2434cb3822206124bac43f1e65172e0f685ca87a30f4472840dd92ea03723d1c7a30312061c65a438b996635dc1c58df8996732cc1c58189197d32ce6748d8a860f0c1c6cd4c459a9618c261dc18305f600aa22bc4571df10c1e1838d990602364a4bac0eb1ac5122e322848b0a221222487c18d031e340214cc6450531243630e945491db35046f9400d81c20032143c2871dea38ea2b9c06900ca15ca159c237215d02be05782b280ab180403f405380aa014c4868e7e913b50ac4994819856e0cea396c315215d16f68668f2a8b77192410345359b76064c6854097a49a025a006c14f00191146311872c813b114404e432d9e0614d484041f59cba3c0a04bc705065a46b4381809703ea0b1c0608fbf20f10cb604b81f50e061b742d286ff058e0304798808f2372169438181f5012e0b1c060832d1e621144840440d9d7e41e2196c5b124b90a1e1438d0103123842143c18b1ecd07d60fa832d03ea0a1c38182c7259a10347d28486881b3c9c14343d19b8a064c68941f5850e07d428491e283eb1c140fa43cd87a238ba13cc183124107d6143912f03ea0a1c1dc870300fa1ae4380941705da11d419341f5850e44bc37f86fd0e060a1c2e494af07720eec1d281f5079a103413c43cd8b7616f47bb41f599ee1b742098f5502ca06c48df8573086e505c1768f1303e909e68d58ebf02ca1bfc36e81b304f2147c2e5809520d6383213cc1b30dfe1bf436e83cd232209e470045c9877a44ba143c705050e05ac75f85150e06025c03e88790b910a1e3818097050e1c1483c82c7259a46ac1f586b50c823c0c2448535a47a23b222bcccf113a0624659432d8b5616c42d28ce4850f1c141438703235a3efc19681710ae63b7c21b9090865b0a1c22b832d0e06025c1e293751889115e143870323360f0421b84571ce614d222bd19b215601f4772432d8afe1c0c1de8287058e25d40b28573086e3b5a143c57f050e1bf4381890f012e115c1488819035a0cb40d6829700fa3bcc36e9191215e36544ed89cd13a641d44e848198e06335c0b28573086e3b2420b882f1d7e4f4c143845705220a5c48780970362328c2e185c91ce648f41df8c3b1a6e20646f38d2319ce365c68c82ad1b65339e0a98da32006089c7024cd7850e115c196809719ae) (ReplayFast.packedGroup 6 0xd643a1889d078a1c2406382690d2210e428c44e7a486172c40b8dad1c223abc71d8d4d1d4628ac4f38157075e139a399c1b30e5306bc3998001035a1e042ca849103861ca423587950eaa0d643a19239078a0cec11994008f2b28ac5088ee914351e0616781ad0e521de624885948eab0e7c1d08a4a859f0b3c39bc3a10732296a399c1af000206b41418595240212442e587299d5e38ec0ad8e3b1bae353406f8ef50395172e7b28399073e2bf226ac4a7095e3af470a8ec11bb63aec266c5290fa9117e2fc835a87970b647b34351875e27021a1c3991bd90b8e1ae83c485af190c2e541eb86b207ac3a142d39a720f12167d2ef13550a4e18782898f021b92141d1d50e1109de4ea839d1355070e35992ea824b35a451340cb85020f1205dc69d05ce1e32055c0fd01964c8a018c9b10a9e269a000c1c3006239fc00082930e1100060008031038639fc0db83c501ee529c290843506b900c62ca82cf1112070c0d882cf00023d9c116803f00620efc71f8595092202ec921815f021e3d4c19180c726b60a1c1698dfd1c8e366c7258e3519da021c22f84cd02ba00b405593210672377a063c23305b209dc14181eb0e12251c65e40bb845a0efc7628491102e02ec9ad8ca305a637f471a8d8f112a1cdc3ca40bb877e124413182e105be0b6405d82d31bfa392c71a8d8f0f6a0c0c09240bb84c608b4018849101760a04144827b0042007c0408947042a031c3e442d3994608b40638e7701063432167c1c30b2a3d9c16784d7077e04ec67b82e2859f3d9c38483bf13163542149c13b12a63d82063c0df018e39dc0ac8e9a84d33e8c73c422d9ab63572018cc53006232420e1cf67000234141df870906761acc116833f053617e49da40cb8e9a0d0a01dc0ed11ed00c62cc8c94800300040d68e7f006206ac01d84590196529c0af83c512a605ce1ff870881970a446888e4f1b862bac6af403b835606b473f8d1100760a44a53815f0ef20f1201dce7f1c9e3b646af815b01ca020c063849109c900c608b808d269a48040c24001800200c401d81112916061491b8fa51f7d00ee0188001059e39fa000c0310b2a06bc0e180cb000246748d884871c4e229c38483cb085a4acc0b99320800300c40e181af0196328c7628595092205d400083bf007609a465d87090d820a4c73985991ab6109c6768d1f1c6a4af4016872f1eba1e1c1118ddf06a238940ea82ff264d0a4e08881af222e0b7c149923703063efc893892d276a351c81785bf003212da149c111234224b4742833b1ec2197c2ee84b684d300ec3aa8e4719da366c7258d2f1a3e38d4213802d010621bc05582291bc5000671f8ec502ea45841e28e2d0fea3cbc14982ff06ce09a47338e730b32356c0008e2484d3269c4d489b120ea268a065c0310386165413482cf078a1c24065802109ae136c79f82d3025e3b5a169d3271e05032e08880ca859f09a41e2898b0ef109a661f8f2e8387044404681850196044499f917f218e51ea0b9c313276a3d0c19d40cb830a48dc7df883119ba0f7c1c182691d3100c60188eb31e963eb2018c595035e124470c845901960a446cd93d70b321c240188d5b22f6342a018c29108b216542488d9b19522a5c0e1875327ae09a426d84d71bca3ddc394817312a601fc6898217046610ac018871c8197165470c844d035e3cec065931101f60efc88b8e0f05be05cc6f58709195a3a12065c5951c323cec71f8ec508b212440d7916111da0b4c1678eef072a356c15480cb0e621e7c1d842cf991a26346ad82a901961cbc399872b0f9e1d3c0e18e471b1e372421384d5005e0b3c98f42d3878a458471f8ec505a60b5a79dd34d09ae37941df8fae9c33165424881af1e760a447e08ec51c320efc71682d69c331d5470c4fc19ece0efc0b987789ecf3d9c1e24f3b8b2a12440d7933f1c9245fc1318ec51c7e01dc1708faf22c23f04169ceef1ab60aa416982271e761b543844d5b9ab616646974eef9dde392a7e0d33f22fe3924170859504c612440d782d785ae1c227dfd237145200aa7d7c3c502e624ca7d6cdc324ea37a273cd1d71cf10b8e26d84d71bca1c241ae893705c53e9649090e29daf254c03f82331dad352e91e8d4b265d37961e28f770e11378e1118de50b7e3892646ce4b1aba2a5c0e182a91919371633382c48ef3354438447558076328c0e1874f0e561d542cc8de3234a356a3aacd0d257a357216bce3f22c20f1447686d51bca089c16b8dc51a5d0b5e1138a970386528c3aa82a90ef20b5c6ad4ca981ca037c6544fa38d161b6a238c47103aa24b27c7c68d0a3135466a8895323b13e1e4f58397135d30d614b8c349eef136c26b891a9ecf0d843844f4b9c9e06546e14f478cfa269a1b1c8a513650b8e081930105c64ed411683629107220c2724f33a9220e645824f278d961a5a724c0fd22fd17f62fe8e489df3297c1ce8b009d0f0bdc35986969d0b1acc14d4e5184260cea161cd4b058538b68b08e2d04da3a1c6764e2d9a1a09b47428e2c9bcb37947284ef5a34a1d3a779cb8b234d39ce73981971c953bbe0ca8dbe87ab0d641e2435f886a10bc1ea42618c624aac130435d86be0d7403f4a4187422902772c397073a272a71fcec11d7a166471f4d378c9613aa01dcd370076372276bd3b506453b167578e3b0b323aaa73fce7f1c9d)) (q (ReplayFast.packedGroup 6 0x24848c245e7859e24cc2f344b5896a28445138a1b1456192c8ba46f98df206823aace53267e340225ac175096a2fbc601901d0fca1d541cc839f07422dfc59b90c715191d56425883d183a2fbc35486f109bf182437444b582ea12d426f8bf31706301c31a84f30aee1f9441e90a31676431c54883a1116d137e0ba84df0c9615c42b787790eaa1aa40ba87810de11eae1f68cdc8f030e843f9896112662a123bcc0030eaa0e3436b83c48eab05d437cc7b709bd19ae1f588ae896b12d45f98c07073213cc310c5770fca479a26fc64b09bd179e1c685cb06ce0f1225ac64b096a137e5f186351f7112d61cc87b6800b1c0c002449582663f1a1e5c9991d290b76759851300590ad66698cf519c6061c65c42799b02337c0c68dee824b33ec718402d805a2eda064d1471df62952016c4df19de065466240058da6000c06483610d660ad4016934b000a10ec08191a7126624dc696880b1fe2464c1dd82cf1ea604945db847b1a450016016800304f206dc16e8f17000a202a16ec0c9000609e40db80d7005a0d8435982b5269603d42b789331a5a0eec9518ff123263d4c083812484f3000c016934b04f20eec3df42b5a69601e437c42798d660d84064800326961f3a064c02d04f20d8406442798876493a06cc5710ade24da064c0c9005a000c0db82b51f3606d40b286b326960eec2b78933126e4a8c13c40c9805a032404980d8819300b41dd8003269606e478e811705ba032477b920127e2202a064c3bb009e061495d808d099a12d414f83cb126e0b3c20b8e3d1d5a353c74a8eb71d52340c0ac8229092a032225ac3bb0d6609e42b7893285bb00b41dd86b300064d2c07d82dd05c21efc13cc2cf19063ab43bc8eb7111e19ac8968bb719ad036607a81ab10320362016c6d306c21b3413c802d019e12d407e84db0afe000c1e285e719323e7a2f3cd250f5512d613c8003005a033c0db80770d9a0f1408293391fd612d41bf86df074e0e048348f45267d00b600183c5071a1b0401681b71b8e1d52016c27900061b341e2934b0a961f2425f80f701fa139401686df2256060c7cf8505124234948e08a1b14221884502402d8372045c06d80750d9a0f149a586c1009e468495d8925099a00b42f392470fea0afa016d049193a319c6188c5518da107c113802d2089179e8d085e70cd208543a591930f01179e2f185e70c3a1fd619b840c8f93000c1e2838d0d821d563bc87c91baa08a470b8e8e84f309e483c918e897b4d2c25e46f982ca504437c4279800609e436083c5071a15c49a5856f00fe085c3e4941b07ba1d540d0ca2717de068460e47558ae215bc03f86c1042e1d5213cc57100064d2c2b7807f042e1b341e2838d0d821f2478f87cf04f244aa3e7c04f096a06ac04989708f931de43aacd6b1baa35d40ac83551ffe072a37cc1650d760a6c20393bc80070f04001462193262892206c69723221414246438585520ab47344003800610ec0b7840d25fd07c610592ae83bb0754490407d924244aa001c16f00fa3afc00141a196fe300c37c8ae480fb49340ee8097235a152c3aa4003839e07740018e0d03e20e148cd807d086210dc4bf81a101aa4f841c383bd1451177e1cf8b36870b0ef40f887cf1dd907c638483bd03ba000c36685df078638340e7816f0ade01fc0f88e131a820e122efc1a1096b12d4218804f25a62bfc2ef8573897218846ab4003877a1f240018a29246e060c3fa919b0ae610c421b87fb0c42170a3fac7c900061f3e0cf81c280071c2436087c9033e0ef40ee816f07861b3400191d5199e172c6d78eb71d2a3ab473e802f02aa10a483647c9877a3bb438483c303ba48a41de81cf02de15bc03f81f11a821de660e8bef285a1aa424ccff7180507c62e582cf03e247f21c2cc03144e05f45bf41dd82de3afc0ee843b20f24bfa0eec16f1d7e07748cd8ea1086e0e1443e85c2870f24b43fd43858a96025c2c990ab0ea907760b78ebf039e0ef40d181a90e061b342ca84991e2e28a49208387070a097c65a8cbf03d618a431786950f9212dc4ac81dd109e15fc3bc449982de3afc1de81a3034e1f3c6f386c109311f5624a8bd28f9f47542e544999d6a384474984991bad1f264b0894312f226043cfc71728451e56603817d17051e0632283ac8ef32bfc4218c4c8eab2fbc6018bd3182a1aac1fa8d7c87bb0f74895473388664a446434729a47a0d1491e90af046a0cea368cb330a9e2c82273c07b00e613b226ac0872959031e08580c6858748f416144cd808a00fc6ac44af8d66448a0e3c33b0d66321c36d40c7860652ea04cc6d10d2d00060e38eed038e031c00084af1dfe02644a590e31f7d12be7278eb324024cfc68887bf032e1e5423542779242438c01541eb8eaa09da0e3c0c71d6600040e385cb059e44bc097870906ce07ac8fe83cb06b6464c44e81f10bfe08520e3c0c71d6612bc063800105fe393c2668795038e11ac3a983670f0e49ec74e44cd9c9e3d2c0cb811127123442257c0c70002172c7594439811a32ca1a8c17d1c2109a684b833e818f000439480c71dda09a495182871456279c2ca81b101ae0d4426a4269859e38ec757815b1c22353406f81cb0e9e1cac3bc9168818f1ca40008f17018e16540d884af094e0a0c2e58e111d5e375c75384cd1d55031e39480010e66139c2ca81410276) (ReplayFast.packedGroup 6 0x525c4198f21107620043fe864f0c6a1ae436e82e727f205f44b0887d179219740388ba707a20d1c8e5866f113e12fc54283eb1e060a3c16b8f5b12490a3e322828f09110f4634c949710721df444e830a859f1c0c0ce41eb8c6a23a434e883b10661f1c3fe8fe303d6096e5b4884316b907ae0f592f328ea2f8a0f5c63503d6450460083f5104601bc2f59079174d07ae92f8bc883432b4456d84ab159106760ce8a1b034207ac5158a1121ee49044e08175284907ae0ce81eb135618f416781a1145628443548003144e192c970942308d621247b087fd0bf2174451241eb833a07ac0d0425387ca12120f5ca1b14562844513864b0ba62a7c4fb40c9875e03220d0c19d1456284435489d50d3a096c12981a11e2e26ac31e81ea84b706744ea8a2b142205d450d825b13562b9c780425b833a28441e88a1b0c4205d43228a2b04b613aa1e8c175033a275434e89e70b960b9c1e88e1d13550f460ce8a2b142227544f382e70b9605d434e86a907a2270488b8a05143613cc223946d0af50f4651583d11421094e0ce8a270c6a094a310c19d13aa1a7450889f720e6286a129c19d145628444ea85cb0d3a1aa40f5d379144d06760ce8253248207ac5f988c902ea301c2798a910742188460e425383d62324548863d04a62fcc0ce8b3b180e428c4198fe328ee2f5c4bf94190f2a30724bfcc07152218f485188331fc613cc9064795952218f4851883b0eda1e5444e91048eab1f949ff425383d6094c54883a117622fcc0ce8c070afe25fc59d83a50eaa49024bfc3a104e1094e0ce90c703d62fcc0ce8bb1180e13cc1298b3b205220cc7f18fb726bd25e67ca87bd107622da201c69d080523de27e90e291eb19647fb425ba85a096c22688f490830bd41ee86b3207d07ae0ce88c903d621045f78a7b074222dc41d876d11ee43dc56848f794f60e845f7805103be3c3a420c6a9119223dc546863d0742300c2798f09108123de0ce81eb11ee0e341ac8cab0f7e1c2247bc6a9074a0d6465587bf096a11aa24cc69d243907ae46481eb033a12645f78be3164629ec7808e0110762efc3b688f715a2251e4a18ef691ef0e6c028889d17391266464819d0d521264808817511ee300c8818b3692870eec7c144998d5223240f5825b0932232447bc1eb0f6d2326900819c80e318dc03848af89863012453c935041922760ef8f02912b0b9c34d946c90fb2f8c6009445179121be42390f8909f1acc23e8ee30426198436a9173126a394434a90ad2681210e8a08b7290331af410994168f4711f42f586c70a3a0d1c9218e508bcf17b472c43f38d8a086c0ae82e707e6492225ac6350d324de2035c15d083a01aa12bc2e71ac90676384800304ae2fcc5c1819d18321aac25a8b3b183a19241cc85d10ff21c4c45b44b598321aac2da8c1d0c6a1a7425a425780061e8c2f3825716fe2da4103864b2846212442287fd0e2623a42e88afc84af1e8c2f3825717660e64328849884af1e8c12b45d19ec2464c2f5938e84af179c32586f1108a1c4c42487fd00060e647fb82570c960d6c8c985eb03f6174460042578c96095a3d1c0030f462dfc5b49423108a1c4c474845f15f91e8e001881917de0e6422f92f50f452066001845f0b96192c31a837d25ea2a9c568869d20c11fd634e90f08f9f18d490547c986c21de23d1cc1d16fe2b941e88b368ef31abc8f9419d86c21abc8f980038006067404b8a2684f31ae429a40058f4609e2001c005033a025c001846b17de300c54686990cd743844198fe328ee1be2002c66b000a3c5a335c19d000611ac04b85df96fe300c0be866a800b05d40ce80030ef2025c2358bef18061a6400290e1151a431c2ef87c8800b025c0028bee8f9311ac34c84f30d4a0e9c86782e5039244fa3bcc19d02ea025c001846b0cd72fbc5bf8c030d4a1a641cc84f30cd62cdc2018577175e1f94a4a8a9f15191be69268bd28cd713cc1cc82e71e5a072460d44a78366129c0da45158d32427489f44b5a1e213cc60341a19e2e49040f5419d80061c22002c4f323c9000e38180031422001425a8a27135628aca1188450e263c0445b89d524820b3a002c003096a152c78b8a2b1422289ca1188450e26211c3e886a913ce4b8c4ea8a1b1ff604cc8ea40038df215c40d08bf3096a00140018c1d033a2a441d08595180e145433580af0a121b342de466b93021de4226866a8f2b0b2c7c18d988ef3027c5488bb126b642242228f830cee23245744515980e13cc3e4419d896a3c5c37c81a117e612d40028003033a02bc28a87791d1216523bcc4b50df2000c0d08bf3033a02bc5c1839917620a1c60387952112312c34e8f9f16761b3c88042859c8e386c0c48d0a833b15bc2b88779013e2e0c1cc8c1d0ade2ec427782850246301c3ca819d20810a1640b8ca7050a4d4c33687950da6388a37cc1a10df22a442828bf3180e13cc89587c9980e2e0c3ca8781a16e525237cc1a1000a1e042bf856f0ae226042ca8df509b61be23c0c1a10ade15c42bf8779930202dc37cc1f300fd16f636f85bc8bcf1aa43538bec858b0a0424441a1896a000c0d0942b07b9096e325913884af396c7fb8b2c834300142ca856f0ae212d4001942b0bce095c0d0825b16e61e7c5b4425b83421be40be8ded15b5095ea158d050cce03649f580d7058a1b34316825704b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b428d44b38cbe4ef425985eb097e3a422d6c0cf01aa1af420384010d7635b4105807e8a37173c32f81d10b123c740db84b91e8216c42d6851a8b9f1af42c481d126960bb4a0b92e90a8e084410585ce8cc31aa435e83790cc20ddc34c921d0e6e2b7a330c6bd06f20e6431a864b06fa2a3c9708ae08b9f13740a0892d13090de63308934806b0e64279817d006a0de2265c69904920ebc451449f9e0651640f6861e86e32fec7bc913e84f30674382819d04f20dc424f8bfd16e2255c4ad8bc717f23c8c1cc83f117fe2fac0be856b0c6a111c2da88b7107620cc3de880128a63f8c541857b09e2132c5d2857d210d132e2618493918619bc1eb889887e316d431a86990bda1a8ca4b8e59107620e43fe88010f5e4e8c2e7866f27321b1410d83f10996124c0ae871b10061d9c124824b03f9127e1b88279033a1c1c24f839907e624f45f389819c022f0a49ec399117e24e670085f717d122fe31a86a70ca22f1449389230d3217b4a4b8e5916fa238c41d883904361ff440087af0b9e01aea2d806b273117de34c9205292d127e5b68b5921a62d9a1f9cbe51c022f021b8c37104f206741f98bdf171a0e6424f88be8a631f9441e913e893f2f7c61183f50ca61aac4c889950d823044279844728ee127c6be87e30fc21f1c3fe87d1092e208c4be85310852038c10f81510bed0fce1f98b6510fb081c5bd83f528ee1f8c3e387fd00de208c8e58b5687e70e6438383f310fa177e31a84ab0bbe304a43ec635095630321f9c6351e462f6c49e893917c21aac34c85ed1cb21b9441d88390ffa20043d785252746173c33783f327310dc613c884f10fa0ddc34c921d16ee2f2c60483990cae0dc497085eb0c7625ce83c8ba890fb3c8c4c0820710fa25ca4c0c63507322a3c4bf906f25c2212460587c707ea0dc403785eb20f22eaa4bfc6a9096a2f3243ec3710bda21f24b9cf99108a1c4c4748b5b15ee174c38b8b4907422a7c48c484f8e0e067213cc19d04f2213c5fe8b71178e2fac31a864d073205f4223870717fe44fc41d883310023f8c2bd868320e2200c9fa8ad8909f213c5f38b6d17860e64700484f8c6a213c5b38fb116b1213e427863507320df44b0864b0d7a11f410985eb12fe38044b98be892ff18d41cc837d12c211f42f582130d7a192c5e289739cb20b2ca0b93f31afe3382427c63507320df442789618c6a2b147d88ace909f084c8c9884e84f309e40ce484f8ad6213a464cb471cb60dda44cc5eb24890e2e4198fe3071620e243ecb6320de21147d4947716f115d62ba8b028c3f191444c438b89e64e0213cc70704f2187c43e8b65171a2e3c31a8699071521f630f839910fa2f7c45fc3770d32304483b947690fb0e642e6863510fa12ac60986bd282e1a649df86e510761ef440088be912b227c44a48bfa3fe2a2c7ca889f1137472c5d6489587562a2a43ec63507322f845e787958d3213d230fc61f0f2a41bc4228fa928ee2de45bb88438d3221423d1c71323a51e565b18699243a2d6a30fc6a90732187c1bb8699243a2f2c32b920b0c7a1d568ff8a868c3f0e6431a864b06fa2a3c30f906f108a1c4c40c832a8c3f206456342798e0e187c13c8b0516ca2e3434e8635071745045bd42798e0e187c38381d10d7a09e41cc838b09e605f401a875528ee12ac31a8913168a22541bb438b87322cd46088ae30d3a0b9c31a88e9049220e4419878d0efa05d459a82e70d3a2b8c5e78c1112e60e641c585a70b461e545d6889b06591e5631a84c3191e509a1c5cbcf182206d40db924324d602bc2be9331175a130c1c54755963e4fec566461f8c3e18841678b770cd62de2310c4f3243a432434e8b028c3f074431083990d521cdc37c8279a1263b8c9f98023004e013c1e983e1075a338405f861f04f2041a39bc39907220df431a8b308df32b7c570866b8c6a192c97046218d5205f45479103199118661cf839915ed0b3e1cf839915f506760ce924d059d177ea2287cd25310b3e0018a05033a286c5138635142213cc381846b0d323f2a13ccd87212e39420d0c17d09ea18342bc4003833a000c167846b03422fbc601869904f22cdc863866b151909e637c84f30eaa403a0d0c1a1059e11ac0ce8279000517462f683a10aef0b3472c42798d32493435c82f523a61a6441d88390ffa1ebc9be85d08343067400186b517ba0bd47ee8f3704f2068449043d1a182252c8664345a396227a0d0d1ad042206b41a2400380060674167846b03420f442ef44f58dca20cc7f1817d0af215dc30c86870f190f962db84f510410f4631a846b0d32493435c937511ba505c0d881fb042622fc39b86e510761ff49d185d083430b3c2358699000606740d0839916d22dfc5b9863522820f420d0c1a107c907ae0f588e2834311ac34c924d0bbe18d40d086e5107620cc7f187fd0d720bb481f924d0dba2374a0b81fb2746174432e8d6f235a084427881ad03622484310817d0aed18864008bc900e22e9c8e592df113e2a122e8c6350d3221f45f6914117a10f965b48b7f16e618d425583d1a49a2d7212dd3a303d70a949b14003833a0b3c23585cb04b6177c0ce9375249a172c00186990c6a525c1f2883903d61ebc8498ee309fa42b43d1867f0d4a4bcc7e58be284b711ac92685df0d3218d40d083e507a2096a1f2cb23165a450458b43d18d32) (ReplayFast.packedGroup 6 0xe341218247178e2ff45958ba515063e5c72d424787021cdc808861a84870e34383824704860dc45ef8a6909550dc631a84ab0e0e2f8483a8b9884871e7c77483768023067401a92010e0e05d40c08183048648dc1b8838108e200ac1e3801121ce18d427b83a11f622a0a27bc3a114dd0e0653c83a10ae50dc6900933f02ea1c1c0e883710702439c69b84f70aea168c2d38cbb098622945364575805a3bdc2ba44f7914a29da1b8d23724024cfc0c181810e0e07441b890e70c6a16b4354864b09ee1bc42d18849052220047a08f2f00f201941e281f900560b2c33885eb1b0916b64528a8a89ef060491b8183269600ac354864b005a1bc49218f411e5e15d442481b900f20f1412c909510020adc34791dd1ac50dc69008707048f13e41238bcf175a25e45454243806a05d40ce92010e0e0e341dc8243035a0dc42b98011099613dc46f86bb0fca1cdc42590f886e30dc41c0c5ad0c410dc61b88377150e3044a048bca86e318d491c8616848700d41c083bb071a067490081750e0e090c1b885730022132c27b86bb0cc21cde5e18a691f61198631a861b237a198235dcdfb174919867d888bf07e50dc61b886210b5a0dc61b884f986ee2a1c6088bcb0d4a1a6431e85e086e318d430b91bd048e09e65718bcf175a09e454542478c6a1aa432592e124161a745994243806a06740e8934b071a48040c1818102ea1c1c01583c706e200462b984cb0022066e4c08bfc802318d4374883b0f7a00445e38ba51f2a2a0a008c6e910721ebc41d88010f7a1a643258e010d422c4c5c88927124629bc48b80a70d0613e40cd9443120220fc0e58243048e004230dc6350dd220ec3b6861b15b22e94a1b8a828c3738044b08b91286e29ba2b9cbbd14f22e6c4bc8be686e30eec1c6817524021c1c2b983710c3618862f883768c370e340ba85ad8c6a12ac2d685f10d3a2c721b8c38d0c360ddc60883711795186e1c0838d0c6a46ec30bcf230c2e1aac22a46179e46115430b85df179d185e25a897f115e2eaa2f8ca690d3216b627984ab243a245c5cc457383a215d40c1934b03022484015857307c614722bad2431e8201cc9f145738b5648b428344719252236c238895c8a37489492c827689972ffc5e28fb5174512f634e8b4688e30e7c70044559816303498a8b2e87230b34544438b888e11145a442738c720b34120827286f316d440f430b8bd625ca13cc4c3132d096e0dc8739036d01ae7ea907f11ca01aa12bc19f243d093620085ff277907c6357860103e1092e346851c80d710041ae85ac806b09e49268034807b1a643624035806a09e40ce8707007a2e345c786990c6a06745bd86e310721ebc41d880116e213cc48589070b120744035820707222df4471936327322b042a982a511763902035c1d10d3218d45bd86e310663f8c2c486bd06f2173c5608b050c9e0e7c7f38b5726be05d40db81b52572490c08383b9049900f601e806a820b1af41bc406b86ee2db47748b76807b192c03582070722041455a8b6f0d3217b401e82571f2504163db83a1020a092c34c91d2849715d48ff8a60820b1a9c4198ee71fe901ae2e7806b16de2be4350839f1cb620ec41c88010f5e041435e83790cbe16240e8934b0bd64abc2f1820b2526100435d807f09ba033c2b981b680d7173c354862116f20b3c57d88b7107620e43b688010f5e04142e78afb0d7a0de455b806b14b23f9c1cd8b4c820b1a6432f86bd0c9618d40e8858928b61b1c25f834708aa093434881b71fd61d2a035c6bd06f2197c2c481d1269617ac95785e304164a4c20091b30d7601fc49984dd019e241408284b902820a2c2384035909e067413c824b033a07441cc8589072201ac01a8bff17fa2fe456c8beb0d3219242f682491cb2228c12bc2a511c500d601a837718221a64279817d122e3f9c5dc4035873218d401a8af30f2a2b8a01ac6350732092412b830b0d32525c41d883910661ff440087af1fc63c841c580351052096c259cfe717690e2e60685ed112a3f5a185c64f049218d41cc8c13184a16d430d8fe71775095e32782490c6a0e6418586990d4a525c41d8839106620043d78fe31e42095c1c5882905ce2c445a0857d0bda4eea12bcc0d04ae2cd2185c39911922d1c609883305ce05f479093f880d70884185806b15aa2f9c265837680d70e6431a837d15ae22f44608ad306561a642f6883b107239644718b7d0ffa20043d7821b00d62032185c22107321aa4547830b15be19f43aa8736861718d41be830a872316240e8934b28965044027811704190c2e35484b515c1092e12585cf0d7a0de41cc839117fa2b641858b2a8723173c1c8837718222d1434c86a505ce0e2c87a43918b9e1af41bc839907222bcc5578ae30d321a94173838b1cb50e462e7839906162d1c59a869909e605f448b8fe716210c2e32782490c6a197c2c481d126961a74173878d02ea06dc0da80cf049a0d74198840122c9093606a858903a24d2c22a85ad22a22482125c5cf0d7a0de4330824b15aa0ddc59386a10721092e2e786bd06f20e6431a864b06fa2b5c45e832b11822a8c56786990d4220e4173817d0efa1ebc3c68617048a093412587f509e213dc27c870b0eae11541a386c7061617c40f344558d7a16240e8934b0966114c22a84bd1ada0504108892c896716240e8934b0966)) (q (ReplayFast.packedGroup 6 0x439c34c86a1227e20e43d7818101e6028490e81eb164d028609b8b3080d7067401a80110e0e480400b806b05a613dca4b883b107220043d781fd014a03cc0f58b29148e2a8c0508b24814b480427b82d3292e20e43d7883b100216240e8934b020a099405241fda40213dc1698be916421a840c080f3026d01ae0ce80350022005c325870724021aa403581fd04f203cc09b84b5166503ce2c481d12696083200bc84f006a0674008858903a24d2c17a9201002e041435e854701e617ac1078ad917fa2ffc27b8a830c9e15da107c03524020674008806b06ee439c34c86a5067a44fa00bc035033a16240e8934b002e08363ec80d71f06199c10682db1e3a114c26e84b880d7004401a819d041e01aa0fecee9097907ae110836d073e1a7487a921d107620e441988010f5e3b9c90086ef0de607ac1d88ad5117a2b4c4608ad70ebe18d44718b7d0bda4e649b1821b1d220d2c99241eba1ea20ec0f58bf514fe16d431e824128863f9c5d041eba1ea20ec400863503fa07ac87a883b0eda29f41cd8fe7173d07f687a883b0eda2a041cd8fe7174504de11081371efa09da00bc19d006a0cfc9008017155e2d1c5a08b4514a219542e84017a1ea20ec400801717fa2b645ff8bf91506028631a8dd0802f43d441d88010ffa20e434e839f09e6005c5798af1119a2bb446891210c6a4e8c9b186490bda2df4174821b03fa3a442aa93fc802f13cc87a883910761db434e849107664dfc17582e9002e3f9c32a85b514d202845dc8a990482510a050c6550b6a20043fe93a326c60a84166944314d9005e32a90f5107620043b68833073e0ddc00b899b153618d412082cd286e09cc44f92f70ce6028407484290896134a1d9c39f18462a54a1b84b2867f2fac6088c13181a2cd457186990c9217b41cf88e91cb220e4166852515160b9489342d38d321a745944265841e16240e8934b05ea1af40c085470d4203cc56c82d31505029627b849117fe2b5c594895112aa2a04325869d11d20b347c9872d107617ac214876d073602940a480f2841f16240e8934b0fb2035c1329345041e060c62c8407194901ae0ce8635002200d4900806b0d321a94371833d90721ebc0c0c58903a24d2c32f82f50d7a151c07985eb0d8e0d1c19e833f041608442ee814109ba32c2079c6bd1fba4ef495783b30802082c0c0814101e50ece35e93bd255e101c702406b8b1207449a5865f092201ac1d9849889a71c3c3e544bda43a174c34e8fe7161d1266579849915590ece35e836d0c9e0ecc27581750a690ece32786bd0c6a2d1c25e8a9b073e23a43fb8241059a1cb441d83b31f261db43ce842907364e4c269406b8b1207449a5865f15c22ccc474883b0eda4804544839b00d62eaa008c19d0e0a0042238ca5108e22d1a27ccf01205229b227bc39f0742291a265c7c30e2640a2238c69921c1119641e8f01214618d457744558c7a33421b8c1df27650b7690e869d160e33242e942779e02396c543424784f243d47e88a4884873f4489f913314d508fe2b5857d1e060fac232419ba1ea22dc5984011806a06740e88707240200440cd83a5248228a40ba8243047e0e8412382770c6a1b8454c921d14fd09de7d883711505091e1d084f714ea3ba453b423fa18208fc1238377227e20cc7f182771c0251dc5fe4277a03a2f0a123d0f711ae18d445b88331fc6091c22394411009091e45b883b0eda18d487b88d71f7218d453b8acd059a227413742438e0e090c12383a115122a2c5438a790d3221448374243a182097412f90f7074a1c1c121827685a717ac44f427789f22f9a121c8d705a60b7413b8a79127e2fa41218ace85bb304c5458ae3059a472c72c42778c6a41bc37c884925c21db4544896f04e615f413b809f0b4a0b72169cbcd125629c45638243859a39642f589648337067401a801124021c1c121819b21ce0e841cf863514a23ec4522419b833a00d438392010022090c169819b033a00d438384551c0222dc41d8b2b1506193431a857d08e22b6412c90791e060fac60f85eb247a48dc74883bb097e4d64160447184820b349d68c63077631f222ac8b710663b9c5e390f91789029645b883b0eda0b3413980510e5a02940f19354878f05d41c0d3e1183d0b4e38382d306ee44fc774883317be3f8ca3b42d38e0e18d445b84ab107220cc3d78ee728462c7c5f0869d0d4a15f43208f03182e516491e923705f61a341dc833c8487090c13cc3a1073e2922121c24316422ef45f58a7917ce396c49c86350c9a20ec5f2880104f20b4c4b042799cb620ec4008344848713e41218bcf166a2a2c2ef86350c9a396c22a883b1002472c44f82d315c5090e121906f108a1c4c13c42d384b2408213cc64b0c6a23a49708b328487192c5e6940714e100460ce803524021c1c00890c121ee490411f817504860e0426582790c3613dc16983a115050b4e3f98bfa84f31cdc5fe4243848613cc13c82d3088e15ec3f2884b20de29a41d08371a2821a6454d42d3874229cc69b8a7684f3188431a8d37095617c45f042438486091c13c906f07422a2a13cc8450e260e8454490eb14cd091e1d08a70848713e446b82790c6a1aa437c824320de482c97088490cee4ebc5d542438c6a2e4c53886e9266a50da008c19d006a48040e8801127da090c7f78107197e05a41694243a402) (ReplayFast.packedGroup 6 0x1a7401c801121ea20ec41988011fc609dca3b86af182218d4a3088fb0bd609e62a58f5e84ef43d44198fe301aa2f3a138c4cb094109962a78b7c8073493401c42578f5e1842102c3a1149d07c61cc8a4080a713cc173817d00a5072634d85c083871a6431a84f4832f472c3b740398072033e05280a78b2e1c2201cc0a70072070c0cb84f7019e29fc5938be71fa21a7431e883309ea3f8c5b68f9d02ea253c1ee40cf838600e4053819709ee192c06781c90c6a3ee4a6091cd0c6a1a7438b883b09ea404c3b68801040e04140f841c98c962c840e491cd10663b9c082901317c9033e4a38039014e070c0cb84f70c96072431a80cf1f71072653c8b21159e473434e82cd10763e4c3b681c8832f445c0cb8b2715aa2f9c1cf90f50cb220cc7fb8f2112263e840584197a22e48040cb9201222e08141cf86350e2e1a7480984f5217e081a102cb21159e18d4448920116cd070e053803904ae081435481c321ce0994064c4f31e1220cc064426595be2a1c32c8f848387099413b81c284cb508c4228713048e033c69b42578072029c88b86a92402095c88c8279166223d45554257814a480422682772846212c38a864b0c8a1edc1cc82cf09d60e340c588d30b3e07cc03c83eb1e0612fc4568489016e0a0417141f194ae07c455a41c986e201420e1c6350391032626f8ff6814f00e405285970afe070c06482bb04ae445c1d684f7116e20ec419883d0f7a3f8c38a827114f22e6c26780a704c90aee88c8be717422db4593817d0805095e12b8b2116120e8c4f44257a39a20ec419883d0f7a3f8c790871504ae09c695f892f1695095e567889316cd03260e180a50072032412b911904e229a413c869d20c219440828bb284af095c13bd423108a1c4c87a40c9a22e09dc13c80c9160205f459842798d5243d434e8833243a3b9c56f940316ed09dea1188451f521c4c4bd87b7239a19e4167839920722bd20e1d20103860292138cb31130e2c3212bd423108a1c4c32582470f6e174c1d08a428387165c2bf82f51fba070c1b0884104ae02fc92181ad1a490726a1188450e261edc5508a40832f2be41a18aa28193165c06490e90732508c57a87351092212c3de88010e2a47842cf86430bd6065c23185c281931aa43db8b0101922aaa058cad511262db2050c59b0bd6152c7b040398072083c05080b103922cac5f58a8317fa3c0441d88330eda200479081f115b23bdc5b882e721950726138827703922c1413c8a50839309dc0e48b8d153209e6a4a817d0fca40720e4c277041e1a7431a90a309ea20ec53188010d660d841a281c901ae233c4638f0284ef2a2c59a8c111e0220ec400834515c6081606b8667183e3c0c1028d4a84e348dc60f40b1841e0eb40588b2b15062ff4780883b0eda20040f8894315b107c60288371113d02c61d680b103e2083c7e888331fc6094e1e3901c83e3294423287e501ab4074067c175108102c61d68a8b166a3044780883b10020d144a18ae2814300e410780a50b2e15fc12980cf01aa0284058827116222ee45ab863503e109c627990410fca23e4a4a8b8c816302c452840a198222eb405084cf04cb34049918eaa81ab083c2cb857f1452481c68080a11dee0352050c0a11515033e052803904a6033c1d6425396562fac5418bfd174a18d427c80a7099e20ec3de9470841f22941cf8a5081ab481c4c38a6d15862ee41668e7b1a720f0c0988290819f250c0528039071a033c2cb857f07760ef4107898714da2c445dc82cd08ca454c7178cf90fca062480e40cf95c62a2c6088b39175902c61388a6c80f3180c1f34039a4023ccc88b803916e22cac5f58ad917fa092431a82e70d3a05f43c64053a8da407201cd20101620354067844d0c8a00e426b82528073029488b81c906c232ac3598f330b2e014c751813b00ea0b7c1718e7b00720aa40d28d4c80a7445c0e483610d660eec1de8052807301e4655833b199e08ac01c8e5683933ccc5608ae3155e2bc445b817d09e6244c173869d0391033e05880a5222e0d84359859704ca033c0f9813b99560a6c456813b12663d9a132c6b3049b180c92284370db5033e90083bd0776445c799820f01aa02c41b086b300a707cc655829b248604ec03f80cf00a608548d08d3126a60aa468d8d2f030e349a06ac0a50b2e48042bf86450162445c1b086b301aa46840f9907907d63eec14d86d31fe2490c15d40d5814a165c2bf836119561acc88b80d503e641e478183eb05361b4c0f692431b9507c634e84f4816302941b08cab0d66165c32f824d03e222b40588f671266151c34982f905ee24b4a1d8fe8816342fc0584221809e32ac0c2814112e102c6052859724023ccc88b83bb044207c41b08cab049a22b432f86b3041e02c432187791fd21d2c916828b187902c605281f106c232ac12688ad0b2e02c403f85710f9102c632f80cf0366014c9218141042202bc49684ef0162364c25b4221a17e15fa107cae3130e2b0a06ac0d525bd083679687e506f620f430741fd873e2caa0f5d01115a906060108c1e826f38bc703818919f103ce71a93831b4d029600b924d0021005e0ce8011006a005c177858903a243041d290f7224e4d2c311825f04ba1c1c514802b06b2173c1e28b8b07c64d22050c0a7175901ae0148410802f067401a8011002e4804383806b06ee))) (q (q (ReplayFast.packedGroup 6 0x17b48e98f911b7505de38182d3164e05dc6d291d307da20ec9e9880105b502860448053007200440508179032e51dc3f187e10f8e1f4438181eb06ee0c2459e41eb888e193426387dd092e0fd459f419782f21c0c5998b2f0da21a648238b0b20f217ac4168f6e82f3197435a8bdd0e0605dca3b87e10f5e05e41bb869920ea3dbc8e58b0c82f351dc3f2883d0fc618d426388b700e22a843ee838d040a2c3c58192371452359a0bbcb330da2367459840c39d5a166471e40a18072022402980a1163502f67b780bd104e1834a3440a18022028458c870304ca2c72050c703163a2c6c58a86a50d32153c31a84f323a602f441c85eb0fa242ec9e9408980a600e405080c3002205e40cb808921ea20cc7f1925302ea51d40bb81eb16d90226223839f0d3a193431a88e9098e369447d91e9106a20ec4198e910e5a1a0c34381c1037e1f1c4008fe3044e200c24d925310560224062830d0e5e1b0c4a89194832f2f9c1cf864d11d2131c41d8e910bd62fa42f68be50cba1ad40389079173505e6381805282ef43d4678883314fe3f8c929947502ea3c5c5b640c380221c0c5de8bc3178a0e7c89f88390f5e1a7431a80c31782238c9cc81fb068e22ac27a8b58818718d45e2839f227e20f438a88331fc620ec400876d0f7a1a748d684f5125e2d645c8920124d229bc5628051113e077c2f586410b8e42b49e940a7832e204a050c0390022014c0508179014e1c0c10690f5107620cc79088391fc651dc381883d0e2a1ebc3e8877d0ee21a745bb896706ee0b9c352854f007a0f942cd859d0d9217ac26284c9037e0d240bb847d15bd029e87a88331fc651dc41e8715107620041cf869d0c9a18d42638dbb11f619cca2688350a9a154411381c10e0625b44b4886105961ff43e383f512fa029c24e804303f61cbc06182a70e3a0afc4654179802243d44198fe328ee20e441e87150f5e1f4441d839f0d3a05e438181fd041b43d44198fe328ee20e43d7837718121a942a7803d04e20c2a0fec69d06ee1a942a7803d0d9217ac1a393d321da367a0bcc8010f8e00443268635098e36ec47d8673289a20d42f5842b0aa2089c0e0870312da25a4388872b014e302c32e86b500e24f4c5d583ed093a125c22084491f1a0e4406240a78ffa1f1c1fa897d092e127422492a48143014c01c839f0d3a43d44198fe3014e02845e581a116c1028600890f5107220cc7f187af0fa20e7c34e809701421c0c0bc81a116c61a942a7803d22de2df40f0c5eb07da4f4c10340a18b2e15fc38180a103420e2c80c40a78022029c87a883910663f8c3d7870302f20b8c80e4179979a1a942a791cb0079029e1cf80110b2e15fc0538b95130e2f2a053d0f510663f8c41c87af0fa21a7404b8703014213cc8399019203a2e5c30a844b02f21a942a7803d0d921c845be85ef069614aa050c59709ca2e4c5e684cf0a9e3b42029c05301422c9c029803901422c4c59586351f622c82050c0530072078405380a08337472c7b740a7a0de21143898405014e0b3c0cd40a7a0de211438984052402091a050c0390022014c05381e111de23ac0508b470d4a1a642a7820d1e6607f489f420d968e1a64352820d08e21b8c893860b166a0b94279868928ed083634c854f0d4a23ac47781fd907220f43d787151ede1b242cd859d085208a426481bf2519028600881e1168a193431a84c703fa3ccc45b883b107a200438a80a11b7507f64788b3528ee111c25587e3071a083c3e39157145248dc24b81830f55078658f8b1b28461edc422838d074218647d48a4522ae05d47ce8b14814f00e402980a683a71a64a3c40a78022029c0f084050b2e2cc426381d283c32c4405380110982165c0e9c5950575029e58f82dd1629014e01c801100a6029a0bbc76b0e221cfc173839f0d3a196c12493f902ee05ec0c3870b12121eec0f0852f03a63dcc1fa83f7056102c61d7884d287d014e01c801100a643d441c877d03fa0834175876b10663c844498ee704ee0e7c41e871510762004058828c85b717ac6dd428da026195c2cb8bf5129218d42638dbb1ed620d4396842b037a07040df82cb044e3d9c146877a816300e4008805303fa083413b92f521ea20cc41e87151e420b6c05842eb8072004413b836116da43d44198ee70cae1bc434f883d0e2a20ec4008dbb1ed617ac2a586da84ef2d6487a88331fc64afc5de420d80a600e434e897b21ea1aa44198ee70de21964809906f17664bd4565405383fa00e4799805316e22f1c1738beb02fa0834a3a4053807200442cb859503fa0bac799869d067a09dc19f83451822014c5d943458c9a131c1a1d1cb1d210cfe43e8b8c867b2d945e78bdb00a71aac02942eb8b2e165485f82778b2e17f415d41fd807207f413b839f21ea20cc773901307e60bac700893f10163f74108807c85d743d44198fe3177a3e740ba892907b90ba6166872c85c705d478b8380857713942bf8ed484ef1a744bd921d21ea20cc773906f179507f601c801103fa2f1c5f5844721ea20ec41987bd1fc615e40ba8f1727c22a0c8058c1f174907f60fe8039002243d44198fe31076200413b9477182230346dd8271113507f601c8011057607f45e38bfd21ea20ec400869d12ae256c360864d0c6a131c74888fb0ce620d42158227038206fc2ad42db898e166c2a587c88577) (ReplayFast.packedGroup 6 0x1bb415a942b0c5e18b4311801105fe0c9c206869706d6062c0f280950a16020406e8ec9069a1e0c3c2875f0e4a0ed41548d1507220b340568ca1030e327a1c8c3770a9e155c4a693f6870300441c0870887171c242c880030b2618bc316862300220e0405783170dfa3e7c990848d09ca0a141a580530a9e3b821c0c1ad11b90dc628686970dfa1c221b5c6fd03af18b419381d70d2d098631786290c5a188c176912306720c9c15f826086d30eac008411d8d260474a104345a486367a19fc0e7012d0cf603d8878861b2484169430b8c8a136c9b8851727bd0bae8cb82d283fb33540c1802a83d707f40f542dd828e1afc78891a100990b6e8c6938885a70fac28e42cf89ce04c20c5c18b08d90a6e54482cd15c10a460c98d0e848f13ec123428d8bba4e1a13dc3c908324a741fc427184e2056467342719c6a05546c742659d26382c0c88cfc847747b42bf420584e236a20fec2a505b5050e35f829a822300bc0198d171b6213546b940c381863ac200ecd09032636e2008c01d0222059c09881130e4e004200ec011003a21fc0a1418d88661512026c541009a25020a1c23b05b904f6680818d1c21044600e80110222050c09e81fd248608140d984a71b8d08169218ccb01ee081498c84e709da04c421a85030a3107f609e81fd00223734088801d028604f4057925b0a4104f60a1801d0022161409e8d89102d050e08881fd0022050c9218f410476139c2c78b750e1108ee8f68010828708ec088801d03fa0044148934d01fa09ec14681430b1e3cf48d192cd097601a42808503059e4e220a1c01103fa007411d8111052209ec1468e4908f203f413292cd11b203f49a6934b059e4e2416981430a060cf2167cc3b224d0a36358870884f716142d88265a6960b3a11dc111002208ec383826524863d045ba858f09cd099611d8011003a21fa11dc1fd0e1204f60088111077216c42c2828c8223007400882eb061604441438817248606cc3f3823a82230c2c175801d00220efc088922d19d20cfc2b4856719ed044617583bf06160c3400e81fd0022044414892431e8213ec38486b116ea202436d858f1c861462088c2eb077e0c2c00e801101f64c44046917f04f60b7c19f8265027a044421c92370a3504f63588265097604f448f8aba84cb1a54281826485d70074175830b05220d14143430b861a07f40088dcd07720cfc00e801109f6146418592430d6215145ba858f0ef217621a5ce1f1a1a0624725430b861a07f40088dcd003a439400842eb861a07f400887090ac2004418681fd003a0bac1858817248613ec38486b10a8a146421683c506d20dac73181b285d70c2c186801d03fa0044384887f248606cc17592b8869316646df81871c3d0c2e1858011067e007443f83459e5e0f1219fc2dd061b00442c2801d0aba16ca185c011077236ca169c1b9036e050c9c4401d86160072162c7330bba0aaa0c5c18b198206246bc418b8326061c66c413b831604ea0f2c1e50f6a0b4a00ec011028e00720f8c39f03e1007618681fd0e1216ac00e80110a82013419f948b036a1afc162433f83fa0c342d78708851b1afc146433d8a9208162528204861b00741718010859f1afc167430b9e220042171c14716e90b4e719815502b23632167c08d1e220b168d089410286061215dc5f90b8501562ff8054851b051c8ae8f7a827736ac71c401d802216142bf80110b1e16140fe801d035a04ec1dc87090d62158427d84bb1b461b6c027828c827700442c281fd0e1200740d180110b1e16143588869027648dc514893b12620b3c9438f2f1e820f1427386411e060b1460f413b80221584358801d09f612ec0d6858f0276013c15d401d8022163c2c281fd003a0ef41dc87090d62158436d82d32486145c0d982eb05c603dc69d42eba5460a2c78142e3877200440fe87090ac21ac436d84fb077a50ac13e8451091e3c9c17186450c7d0b8e0088f1107590b4e008858503fa1c2409dc3eb250d0076008858f0b0a07f416992430a2604ec27391990262007428193310d6215142178f3d115a03dc0d9413b802216140fe870905a600440fe858505c6144c175813a84774a8c16c926a8277490c1e280110d6213ec2a286db086607f4781823b0e5242fc16c813a85d71b5483c42e38a26490c9198167039e0f041e184fb0a2e007c38486b10db6151465b8b430c5a209413e42d380220b4c23f92870022161416ec1fd0e110b6e1548d3485a700442c7858503fa041c0d381cd039e0f0416941d983b238a2169c7090d6213ec2b092870a8a1b6c6f586010bb10656027840f085e17646d0418b85a6062c0ca8d7685a737e40c78d8a859f158427d86b10976060c4ac42bb9e5e1b6c146d317067509de27d9447279509c671b819319fd0996046926e848f490c28985428443109c38f420da46e4682102c42f09d907f600881fd0377164492693cf261e1c149ee86292036051c35b81cf07820ef472e8f7b0676333c8cc86951e9238ac0dd851f091e15fa0fec5912696051ca4581b526523c449e786b72342013c110934f0ec907ae7328d3e831b06346d641978c8231120bbc1672119028623985208113165c2728e471c96153c6e7405380a62e442678bc280a7131c8a240398cba1ad4038401180720044029808901422c4c0bb8b250e062ca41698b2702f3)) (q (ReplayFast.packedGroup 6 0x11c1ae4507808e1dda178c04705e1140e023863e89f3011c3fd44f7808e141a27ac04719b913be0238d6689d7011c3df44e1808e52f226fc047114d1376023876489af011c30f44d5808e52e20ebc04703ad08e6023823889a7011c4bb44d1808e25aa265c04709c11326023929e853b011c14e44c5808e254a25ec047129512ee02390048973011c2d044b5808e24da259c047126512a60238830894f011c496449d808e249224cc047124112160238f508057011c015407f808e01fa241c04712350c9e0238517025a364212dc6a50075019e36e8011249a46b43828b5f0d724dd48f18edf05da0d6404b8003282e2e1c473809d064e0ef4990850d1cfe1394486808b04b5011e023806700210e6e36f858286f7485c94c42c98b160e6a148c17d06f507aea61832480d339341488dc080cf0d6465540658c963392031c6ed28461dd2024cf1b0de1011e023888d1102192c31a804902ea3ee4439404b8d3a3f7a024ccab078250aa023c8810e0622145ee887b0c92012c023804910ba3cd433282bf0592216416582591b06179a024c06700d2120c431863500ca018c025804700922374655885f077e0ee41c981eb2665120e17a86b9207d11fe31e837d085101be6dd86eb00dd11e6326945e88e71a54348809d06b23e7c1934471999a06d2236c6412691119600889da88c713ec8f144578d7a181a229c011085101ae219828d0bba01aa225c0111469112621e8c868883128c856437f8e561c8ca5f80c483e307c41bf426f8c7a0fec99a826e887316440ce4039807220ea21bc533012d10b632485e686a31a6435090b28387070c2cb8705002e27ca106c23b0b65070e4f98011173615fc216820d16960e641bd8a6507563acc1a88ba303862e821bdc3991e5a0914a4a837b0fca521a106c57f13e6004492083a521ee08348638a6507423acc0d680a0885b27cc008817502fa49045a5435193e600441b3857f12220d445a586df24820e9417787031e0e068c19180010d9a3d8a1a8c9f300223a7c4f98b9b02fa15fc008835118960eac2578a6509e21e0201dc7e50e2a1f4c80e859d0b3600ec7fd4429937e106c4e489b723b648744de8429072610b2214c9bf083627248ed921d137a380437389bb1066163c773840b23bd106e2148591137a49344dd89bf23b6106c4e244298852270435c8703138e27148d6929b138602544dd4429885247b44de442d96be26d2214caa9137e1c1c4e3907513723f9c4dd8bfb108a1c4c4e289b723b6525c971838d072e26d488d899c883718d48a044118d2a143419240a186b20282206c74303aa0282201c69d07264b8c1738b84880352dc46a43fb8c7a1b921fcc6a91f3213cc76e43f78c9a20121f9c2b514321a9451b43e78c96120a1a8c39906a1094612a825087cb1a6491042e98c9e0ba21eec47d14390f3e0499304879313ec9e543c7a7ce203a00ec01d1c890ed631a945a847715f411d43b393663c044ee4145871a3bb2026c14500990ec61e483f887472d7c008423b8e0a08ea1b5c6f120261aa450943178c6a18ec4fd423b84761c1c18b83a3056a0e041b588451fe90e0650f83771dd228521b5c7131f520e04875836a874728644ff8a2320ea28da1cfc399074229821cdc5970b0a005a1c8cf0528ed0e2e9d3858686d70dac4fa438193fa28848208a1686ff3b944d08393133d0dc64f1839313a107f691b81fc86d727fc77489f2862f1c1418b42218d32474c41c87af1076200431a8b7d11c6309c9b193990086086c26882208693111431a91d3122e0cfe877883a865b35c410342478d1e091c82f422182ba088218bc5970476005a04cc169214a0262185c1fb11c50b1e4f683af138d0ad635092a0850b192c32b8a0881770e4c05d423f8c8a08fa058c6590161075e2be81d684e302dc18542619f1229747fa41e591120cb20eec04b1309037e06f879883b710cc45c41d78c8223fa0c5c6ff095105e620e83fa82c318f433d400f8446003a09ac22312c504461038397135903ce35594b281a3043409a40b98e321e6c26c40ad98fe314a050cf550e860cec35e93e4813b0d643a14005877a0012029c6b91ea900160298011000a0c8478140958d3205e2029c05301131b7438440538afe0eec1c0800506d21c2437686fd1f3e16442c9800309ca458471f8053254602fc476822d01020aa406280d10e61014e1a5828500a61664044400587761c2436e809506d200442c88593074a001405680b9013a1c2436e809506d200442c88593074a001405680b9254606cc17f935307721bfc23980ab11da329c05080f3044a0cfc41781110a72106c13893f68173000c2bf80c12646329c16383490112014a056c6dd0dfa0b6a04ec6ff237102561dc8011015a1c242bf80050702237404a81b1013902b61c080ae812b0bb48f18161195607741934005802218b4002831706e20252002c369000a1d34314862d0c464f0c008809508fe02b4314862d0c464a8c05c83a5077206cc17686290c5a188c3a6806325464aac0eb868d04c102b600883a527120dfc00a8537058d02561b480050e9a018c314862d0c464f0c05592a3255618bc008848507021c240d986fd2246505c8df83cf03b600aa002c3bb071618b40088005062e0dc2002c3b900220e2c384838105da115c00282250dfa15fc22c85910006) (ReplayFast.packedGroup 6 0x490a0e0d013144904563e683fa81733c440ce40718a6e1e5c7ec406f80a2206c44f40658c9a00e403289ff00de0d8c1a189dc80df01944d9803913fe111c32686990c6a472c33788111f521c4ca4b943321ee10a45c092410d063c32032c64d0d3218d4032866f0f462042032c699007217ac03293d307da3694382907913ed01962f685eb20f227e201cc297065200e4032864d0c6e01c451b869920f620ec400866f0b5e10a43c8806f136501c614b832900ca3ed45108071085202e41da85eb0bda0f7205cc0b9144101c6194829700ca3ed451080710173203c7738bfa80e33ed431b83b50f2217ac4d491012402274c44889e480df1a64326863723a620ec3de88010925019638380390652193414b80650a961584037819d009219d4823406f8886193431b8a2b1432070403790470b36231451883ed0cee1fc42f586af2162200c3e388010985019601c8329052e0194515844300de01c450c80b90fc620ec83d86792072288a05cc4fb0c6e1ef4230406f8886193431b849700de1f0c3e085eb0f721c4c40788c308ce1ba433983d704da49144d9407187ea28c4038883b239a117c4ee40718d5e193431b84590f7a200403888c30cde18941eb85eb04421b6c08a8c3f212d019619482970422148c0ce86370d520194837884910020ed411384430c9a1f1c24d80e1092e0fbc02287bd07520124461855101710846133886b10ce28441088ee70ab5099e27d83291f6a110c31b887110da286c230855b0f7a3b9c41d8864844315fc29040398e06088401c8329052e0a8420d8591142e0a8c3e18fa904cd0a8e221864d092e0fb41fa8ee3145d0a861508591142d0a86221864d0c6e0a8c517880707ea125c3e287c11eea203c4be82a10ce50a8e35a865d00e21f8c133d0411441088601c83290886193414b86370d3208840e990eb208e025441d85570f7a1f1c97d849707621ecc26c42218e0a10e201cd1ad007213ec35b8f1500721c1414b8329044211ac2a58c2114410886291826710ea088451242678c6e099c2a582a30bda1a8c9c288130f5e00f2151cc211439099e221864d07920fb487591ef107500e622c870509ca0ca42218297012e099c8d682a300722842151c2a31da6153c512426788b21c14272846b235a0ca450b8443052e18dc5178f8b09420fd440385eb0f863b3c3dc8713215a491423386e904ce26c2261c82b08510ca61948a0b052e16cc50290eb107a1c542618a0d0b7651342c88a008b770ca45058297184e281c26191ad141916ce3828a0d098709845014329940609843818a0c852f130c1948a0d08b21c1414b4329898616cc505869920f6130c2d98329141516ce22c8707052d159e11c8a0487a735bc23e8ee30ace04141e98f288b5f17ac23e92b68b5b1a642d78f6f0bd616b4352854f14461b8c01dc03b107916be34c88271f521c4c51190d5203116b631d85aba0f227fa1f3ca1507ce28441b5870514310f9e1f38a170d3218d41b58a19249a28045078da5012a474c1f68a1310764f4c400946a8b4718d48e98fcb10761a0c83843e786d61c0c50c43718cb210a21b5ca1507ce0dac21489e30c6a0dc41be43e786d610a44f191ff1e8d0dae1f3836b142d0f9e1f385a30c9618d41b892e08b470f9c4f1864b23fe269c31a839725c10f9e1f39201134d0f9e87b89d10c6a0f9a2d0c105085107f651481fc86d70ad43838a10856b08444228713056a10a41b589d11cb60e3477b837086d708444228713056a10a487b89e323fe269c1cb88b6856b084415a89e3109220043259201134e0b3444f945d0bd641e40e142b58c6a19f444889a723fe2742108cf690b4210a41d789e31fba192c1b58ff5056a084440545a18c960dac0828a010c6a3ec4507455b8f26133c31b864b0fd6203c2cd859f0ce619bc215815b01d6089c2ad4039942a1c0c50b809521d600e450945938e0e11921fbc44707ed162e0a387e685fb13fc17e86968b0f004450f44c19dfe1af425e9128865b131c3538aa4838313042508f190b3506fe21485930b422ae42c3869908a60bfc1968ab50a9e1a9445a88b10b3a166c0df81c10b1620e43d786c91ede08a45b5458b8b0e1a6422990eb21c2162c55845938b422ae42c3869908a60cb455a87ef0fda1ebc3898f6f21c217ac2c945a1957a0cb455a85770b4116362c6840a865b168c55c8abd0c6a161c34c84fb156e1b8c41d883910661ff440087af1dce43e456085a71566163419680070b75169e34c8da5012a07846dd432d8d6e1634003832c8b472adc2d085970b0e2af429188b121062ac47da8ab30442160410345a18e0a2b022c9d1011475162e54f8a3a8b0f2af455b8abf0e062b042c38ab50c6a3ec4559858f09f6158490a832b240a081a2c3cabf0e062b0455e8577a412508a1bcc4f306f104fe09f84b28aeb239c4054573872e091413745038d660cec0d9921f0a7e0af428145698d72505a2b3c1472269151608b802a8a833c9c21985dd0a7a41a2108c21100f914de32c91c68a6b127488a446188b2133c230857f153902f634c80bc893f056c2ad4047808e127a299c04711c10946023825083fb011c0fe452f808e18ca186c0470619015602380548a57011c456423f808e08fa03ec04700f9036602380d887a3011c1e84387808e0e1a28dc0471ca90006023800086bb)))) (q (q (q (ReplayFast.packedGroup 6 0x315a009c00d1872006c63b8013001e49d4621401b801616dc695400d801616dc0068c85084a0f6a006c00b0b6e0f6c21f816b0b72017c02d8421083231dc63a84c518be0034627805d02021d8403f8b430eb2315c0f481e705fe098c13592631855003621f8057001a30cc07b84a500b21c8c3a781cb0b2e34ea006c16b098a317c21f800f1886006c26a8c8718d2003462d401b8b7216d407e8c2b0036316c153840103fd006e2ee86d30555002e3d687a50ece1cac005841700be108c2108425083231e463b8c8518ea006c62f80431872016407b80fd186630ac46a92bd053e0a9c2488c5b262e00a414640598b7216d40b58c8704cd006e0058425190a108463b842318f2006c62787a10e7a003c6218057098a05ac61c80132315002e0058c7900b230e42898c7c80b31e94021c73f001e49dc621400b8036313c3d0873d001e310c02b800b187204240948043024d002e2da800f18861e943d8810318ea00cc3d0801b189e0344623873f0e561eb43d3875d0082015c07f807302d231a40858c8500b20184111821d044a315c62d8c5f03aa0a3414f82b71866242400580c4820714a46f940598b72016407580e518be30ac97388a904c6079c62b40ff8f4a006c62780d1188e1e6c3eb875107ae040c615808d021e49b407f80ed18ed043e046854b1a8e146424c9235255903fe0468c4f00ae49b411d8c770b3203fa081c7a501a2311c7a082ff18fa320400d823b00ae313c07287a501a2311c3cd87d70ea21cac0d78c33257a124407f801b189e003c62187a501a2311c11d850d0e7e1eb43c58057027230a4291854f0b2a49ec37e8c6906261a5a07fc559038a148c00140d18e7e003c621805701a101762da84230842109420c8c7918ee321463a816f020211245a18c5b0432315a021c2ff0021006e01987a51902003c62180410b7216dc0d181a9188e30cc08680870e15004e0c981871856311c9858c7c801f015c02e8c79001e316c087816318de052c63881531872004c10b821f0436321462f84bb098a03fc07a80fb18ee313c6198c2b0b32064c15689448027054c61c802f029631c4087800f18b6010c02e8c7900ae16e42da82010ece006c11a815518be004c63b84270e3603b40718c4f034a30ca009c4350206004a0aac10f003608d42dc85b5001e316c10087230e9e054c61c802f029631c4021805d18f2015c9928c77086a257c0098c4f01fa480c615401b8b7216d40078c5b04021d843ac814b18e2043c0b1805d18f2315c302826302aa109c2158c77190a131411e8c5f003609ac61541558b7216d40078c5b04021d843ac8c570c0a043c0a987690fd21d9c61c802f029631c40b1804300ae1c6c06d84e1190a17cc168815682a7052c638810f066a0cbc6149320829731bc0078c5b00ba31e42dc85b70b6a108c1ed87ad0ece080c1568c3303623202087c00f18b6017463c85b90b6a31a410e82010ec21e6c087814b18e1043e634800f18b608742dc85b504021d8402e8c790ed21fa40858c85021e30e43ac81510b7e315a0a8c5b9060a07a2087c05d18f231a42dc85b5001e316c10e82010ed21fa40858c85021e057c0a88c71026216fc3a141518b7216d40078c5b04021d843cd805d18f2052e2db8982801f30a419b8339001e1a5c2868c7c801f0cc46348339066e017463c8c3902961e143ff800f18e2042c64285bf2516315a085c5b50d8608a421585f4801f01741988337067244b461c802f18d231e461485b90b6e0f5c21183db0f5a1e943d0875d0e7a003c62b81d51ce21a5c82f849903b6020463a80450e16042c64081ad188d052e63c8c290b6e1e6c34b814b130631c20a5c50b18f901760a58c2902aa461c6348c7102aa054402e8c290b7216d428f815302ca015c2db87610e461e6c3c184d91a560f6c1aa8c7518ee1094360853b0b5239846424151985208740a84157877e317a0aac50518f9054e100815198b60cdc19c8696829b31c40a5c51118f901760a5805d18d20594614821d0299052e0a59242829f0ce4a61414b82ca30a42dc85b502961c8c100814d98b60ce4447414b80ba0bfc63480572949017661492b480af30a402b8c4f02a6056c0ac814d187231e463492b51885015e02e85b90b6a015c63c815702a2057461c8c4318d20cc462d82010ec21d6492182ff063e09b202bc1551886053c634814b18720524614805718b60ccc447405780ba16e42da82010ec21d8c3978057186606a464040578eb2053c634814b187201742dc8057010e020c6238c2b28fa3ce417f826d83d2315a02bc057255231ba0aac05700ba16e42da819f034a311c6378c33010e055462d8201296e4aa20aac14918520cc419c8c6902aa223c61c42678402316a110c0b90383118c00840b981722d7c0ce40b98172279c51386350b960704214822106fa28aa0e0c9d5144e02e42e581c11cb620ec40087fd04da184c13389ab049e18d43818f3508d607ec9d190211449070613389ab13aa02e42e58a271456396c41993f31dce0702136c2671356275405c85cb144e18d472d883b27e606745128567278e286a133c0b913ce275434e85cb11e620cc7738221145611fc0ce85330381088605c85cb0d7202e44f38a2710ea21dc11084290c9e06749269329112e281451283f108d5088621c910884231ac427d887f219a) (ReplayFast.packedGroup 6 0x4344d7410fa39602f2084c703021104362d193cf08510426080800701fe518c4d98a0d0c7a09142238a350c9a3f4419f91e88203001c07f89a113de278408081058e0627b2080c57d01721a64883883b1002169c4f540078afa03fc08180b9249a28dc2d68a1909f6163c003800c81ff040407f810513ca3c44507810902171edc50f4109871a13aa082c1050212040485f85751e0504260828429020203fc4d08cf10211041608080ff020a268431e8fb10213040c4f04105820215f405c8f111dee0e3408280c91429040607f8109021a10a4080810b13da40440ba8d6106ed042e31e8fb10d421a64774810b1de219440ba901113c21d6c1f34101821a10a44f28a2105ea1a8434c9107107220cc3d78ee7267a0402086c659021a042c510410d8cb218f47dc8175021627b40868675028a3e12086c659021648747888a1682171a646da8f7e821326a44d889a11dd23c444d341058c963c444209175056903fe07f810501fe0db4084838d03e20e5c48c912f16be144c1b58ee913620d6c2fc800c82130db406483e7021220cc7738537202610a411c8533140d04267e888b7135d032635480c8820b26a4501839708fe3f444198ee7020a04068098a1c81ff195c07f89a9072e11fc7c286a70d5228742998a0e81ff0db42028e0107ce2d7c0f8407180e2273c4e980ff13ba434c4ec40fb93a601c44e780ff13ba111c32b8fab1e222742038c0ff13ba274c080807113a213cc3548f091066203c07d89cd1dd2119403c83eb20f219044ec92310bd6192c31a8671116e14ac165838d1ecd03ee4e980ff13ba01c44e884451f56196432880fa80e3163c0384103a17e0032038c101017203fc4ee8147081601c44eb81bd2026212c38a859d0a96460a038c0711e22272a038c0ff13ba274c11c842900e205d40da410193b20404422871323a61a642c9410181fe27747fa80ff13ba1a842c940ff8e0a02e407f89d10e0611942a786a50d32276431a91d307ca20f42f58715289a41e426789cc81ff1c14381846513b202e496089cf012a4ca44eb40fb8b42275a07cc5e91e521792076ce5f1b5a3a4c09a8e1081cb39bc74082a71aa500be1d5802e81c7083c1b1404180823e1a02bc22b00ad034617683d2819714242de40c7831e031a062c44f14790216110819c81071b7c17e408187320682030c483038d017e07d873a80bb08e426f405b8ade15c403f4059849a48f202bc8e703aa0fa42fd92c880830e641d08a5e806f15f41f590810c8248c4265401b80364a8c1b4801b254600dc0de802f002100de01b8dfd0352388201bc01b254600dc00882ff013a0d6414083c503523a7474687471bd100de00d92a300220694017c09d06b2032a00dc01b006e37f40178011050e0c747058159064237fc1118cdb01ca0bfc1a687870ea6072c2cb8e210362475400240378352388400dc01b077a010200dc287034a004417f8057006e006c15b840c80af0f04143403780820f0402081a50675006e1328037003606446574041805e0044143832100ae0c749b0822300b201040d88d2080b30bfc099810d06a606d436082c90009015e712818919e5010666381891b9100de66381911bad00be057802f077a04f44878191198500be6bd8cdb033204f41de80ae8037331c67c8cdb0e8e33f2009c49d2771003683c801b07d6003434881f50a3900361f5800d20f201ec32092310c0e15c400d82d30d2a1b2c2a3400d8036003432083eb246241e4781802927be004c60f82b300423cc415586d5005e14148e2402f9e0648f483c82b326560b4a009c3eb0c8241e49188013005310f426d807e80270fac32093df25463f9c83c844d005210cc009402987d619049ef8f0303de48c403f80b3093212bc236401b801a144c32083eb246241e47818459003610f426d847b0c0e121403f8149025e057c0b38c1f247a00a436f8c41075a46840f88c7b18a231ac62e8c73189230b410e842309d100a67819079087a19041f5923109b601fc09782b30a1a3c9a00dc3eb1e06190491893df001e21e483c8fe706420c7c00d80fb01f20f1200dd2a3089a4e345a180138c0612dc3318708801f01cc09781811e61003632083eb246241e4226848d200e03f4798843d271a00843038571268604bc290400b8e4a1ffa001c003047631f2001c00f1886004c61c8109003631e401480370e82000c2da800b092205e463a84a31901002e2db85b9001e310c0098c3902120034020870d001631c400184351a8630ac0418c7d186611dc97e40298a46000c0058c71001e00a4621400d801631c4017800c805314a4640844118e9000e0018c790037002c0a640038006313c63b800b18e2006c006c00d1871006e0058c71001e310c020802f0212320401485230a52006c63a8c33215a038c2488043010e068c62340438b7216dc51940299902003c6218109005e002c63880410b7216dc40a87410e1a020463e92c71856020c0428c33035e311a001cc77084e03b42cc8013187200a4291800f188604249418c7d0476000a014c00f188620543a480570fb6156200dc00b18e2003c62185230a524a0463a4013801631c4006c51718f9002e2db800b001a260c63c400d801616dc1ed801b18ee10ec0098c4f02de040403f8217001a30e4212841900ba321463a87610a5e2d0c3ac8c6902a2)) (q (ReplayFast.packedGroup 6 0x2a7c03883eb05ae3c0c0ef9079046e016c1868123080601f44f7417ba0f217ac33c86990d3a28dc03890bf153e00345118a0d201e49cc6dd417996a6277c0bd817916ae00445a690d3169205f40e1817916ae03241d091ff14a505f62c782e282f705e45ab879316a905e60bc8b4c817b13cc80787e10fa202f48b7830903c105e63818b550d322d4c9268635169205e48a081c282f31a649e781bf02b61c145a741738e0e3ed4130837716c21a64774907b16da20cc2c08c0e82e316b451b416fa3c60a0a0b4c59723da005a087c68f0d9a043a0b3d2250afd05964ba91970789058e11d857e82bf111c780883b106642f422a415ba3a620ec40087c70c6a131c7e5882b1f6505664f880391411055e3338f1282ab003c4d140a982aa02a4116415599da34342cc846e818f031c40b41539092212c400871528b6166c2f593c08297052c1bb415184821db422d827280cb3c0c1f08064829b192c1e3866e829700e44fe41498c6a1b8c41e871510762004263847928c223ec2cf822708561544a28413d8c6a0dea09dc6651f0104e60b886d91cc1049e003857e81ff1b5c0f540e1a78e212480940c7820e11ec09d403f807e162a030c03f0d620f0401981cd039e158436d86b118c2018434a818c80b330d405c405793ea00e450f403f837607443844033834a0f0c01982bf034e00fc09c84290022015c1de809c80af06941e18033057e00fc0cf81a7027210a40089241282e464c0df86bd00ae0c8402c8d4f06e634a202cc0c702f60162063ce031c12384c10d80e080b315a41b9817d1cd639f45718ae115ba086c2fb82d480af00cc0d283c3057e069c01f8139085217240084033877a06940cf81a703a20f0c19c83371dda0cc407f8057041214ac20b80c700b20bfc19284cd01ca07ac99091230a1a357c7468ecd1d3a00cc76c40e58c4a50e202cd2470202490c07280590e11039614a80e4818f084c0a3819d066e0ce4217941b0012419c20a40578786069c0cf81d101fe0cc419b8339007e0694063820b0a56015c19285fb024e10c40b941278bc61894026870880af004408092430852015c18383cb055235241808d32818f0cc44738743002204049218429060e0aa41e58d071a92031c68e40ff86623bb49ba91ad1dbe239c98487430202490c072c1f1079500fe09e801106b2067c09e801124820ef40d281a7078600fc07282bf037e354c7408e971d4a39bc07f80e181c20dfc1ca877311f900fe09e801105fe0ef40d281a707860bb409383250a56105c19c803e828b037c0149080806703841128032827b051c1de819f027a3bb41f3413d827a0f041de81a71d2e3a940a483390289052617f8303248636da0a2c1a7191204f41e081d101720ef40d283c302020bb40f583251d86153401fcc891aa63a0474b814f264200fc07082251d863ae4019c033123904f60d281a707860afc072842882730e1469e82a51a8904d61f185c2825318bc12f825d09f1049e117822b0645043e34588a10d5a000204cc50d013104362f580bc821318d4223864d1b76131c23c94770936125c2cd859f044e038420f849e8203004403840ff844a087473440f984761c22026c6970a121b6a012c01f004a1afc02640d5828e47ec008400f935e003c4d280d5017200c400383eb20f217ac31a8dbb118a20442a58fa9215251dc4d340dfa0f20fac3209081091a10f48d1400f801e26cc36e8007089a198c32083eb014e222206ac00f0e0a26ca007c9af0062001c31a800f1362040c7d889a4801f41e42f58f0307d6192c35090f90d32212442388010f5e19bc3629459097e152c27f9081090e148424e800f03de04c2055c39713d9029e055848c80cb48f407c403180ca288c36e8031141e13ec35b9125020100c650f803114421a640328a23135218e49268705140602e405387a8810f1c1405c40658062288450f89a90d32192c3508639241601941cb89e480cb1a6432586a10c721bc49058849073a2004038907921ee17ac44f8428806326a450f86390206280c3818a230e0e02e485f9079143a17ac1964007800e26a42be80b90062288434c910710721ebc41d88010c7a03fc5118a1f0336283c3d492c1140500c607f80070e06288a003c0ff000e00c403280872256143478340878afa02e451b86df0b0616b450c4065800e4d1c018c00701fe15f405c8031076620cc7f18065146e021c06a8a18810f03fc018857d0172001c1d98065146e1b7c45082fb183d019601d8f11143100c6038869d000e03fc2be80b90e0600c4780883b106620f43e38fe30e2a019404380df0076493450084fb02030fac78181d91229037e0808a0b2582285a043c447098e33c447d864d0af2126c2cf808702b6037a080c0711e0220cc7f18253000d01961bb8f0110663f8c2be80b9007628549608a09088e33c41c5857880631a744d789b123a620f403292c1134e00c412d4065934a131c032400781fe001c0808109021a518c4d98a37141a18f4122913f23d220cc34183f7146904360848101000e15f405c810d0c7a0e5c08783e7024e44fc01dc6a50a9e00ea093c3e70956282a087c245072e18f427d93cf0852043c6788a0a821f4f3c21485910d6e1a6489f883b10721ff488e87af27ba191c32e8a071ae22822086c1090202001c2be80b91362269434c810f134e) (ReplayFast.packedGroup 6 0x10a2021c00323fe1aa4024804308520ebc32c86f3108a1e3c6f880708087010c0368708810f487450f4043800601240219117050a07449f9808700e20b9c1c9869d014628b41bc8a1e81471aa43e74087849e0b641d5802f0531010e0018049222e0a140e882d902960c5c9f992e101460e341ea91188007021c001803d009219f43548043050a0e5c7c2404383a210a406b8589289606e4027811700b900f64d781550c96174c4d4400380da28d4043870700da26cca338a370d320fec41c87af008610a429183f31116221c0248003256e28c401e86c70c9210b447185550aa6087429282d105ce4a32001c06d1366519c34c83fb10721ebc02482450c7a021c40c847d267a01c41d685eb05660b9405d823b000600f436381751042149c1a380ed2486375a03eca23130e01f44ff40878092021c1cb80ab0192042a055c049010e0e5c0368fd100fa20cc4ff8fe32082288a043c0b900da26bc4d986352846055426787930f6e26c40a981f080db1c1405c924d010e056450487030c6a282c34c86a50a9e01b437282571071021e38187050172021c1bb81d313f641e40868a1e810f493438280b9007219342638087144227d403691cb0279021e38280b9098e18d492684ab0fba02ac7a789b1153e052a024c04901721c1c4f589ed0d32012405c808701d2525c4198ee713c22fec765408793d6021c4f7864b13da1a8431a8699009202e49058fe70221021e0438049820a012492689ee82a309446aa4105809227bc08289e113ca01244f780bd07ce01244f789eb26520254103404993d618d43c989ed009227847d889e48093012410386a713ca054440e81788093192c85f86af0bf2277c89884cf07ce1aa413c804882a327ac3c989ed0c820fac15d8103040e436435380710d3a214a0a6c0b700fd01b60a6811100da01c454f8030829b01b403880e9017205341cb8111153e003a0a6c2ed13c202f488883e681d31c1407494670d4205344f08843280905360888397001d03a603680e8822301b40388111007205e41cb91ff13450446926869900da01c40a691d310663b9c0a8806d00e204444ef817313c905468ff9462829b02e403680710d321b048e988331dce0544a11814c82a305c40a6cb5f07cd0446051941d103210a2036c39300da081c08881c929210446088932913c21a6c1f3863522822792088c7050b1a02e41f391cd00762792077c3eb05ae135c28c406d8d3618d4077806d273103be1c6834701de0b2c1e2830b00660cea077c5ed0c9236f2012c02508e1028e1b686a10c6a1a6405180ef0dca20cc773837d08521784503823928460f9a077c36d07260444074d1ff00e1028e43785ed0c6a192c35086991eea1ebc9d19391171200f49cc821d083a0d1c05180e906a205840a6838d072603bc038891d05da422c42a40e98d321ebc9cc83471eea4e8c0fd85ed06da192c19d814707ce14941b785f681471a643d79399068e3dd49d181fb0bda18d41b686a10c9612c472c836f067614940a3836a80870b3431c824104c6193c4439467111627bc34c842d1cb215cc1fd8a310bd6077c41d876d0ee22004139867301d21af478185c513fe18743ef81510146179434281fb1c3a0ac4511817f0085063e1ba884507261a048118efc831b1a0c33f8eea8303032c6c9417ba402012a052c35911ba00cc1e2404b801628fc31a89b1014a2a6c025806f0021029600589b1014a038635c83d10021029600589b10c6a0e7c53086e910663f8c9268a7528ea0a6a025c39f06fa2982005c00b009605a405240d18746005a052c00b0e1101be1cd80ce809701bc120864f001618e4068867d13da3c4405283f3009611948609241074a1304314825d144228bc38480a10ba603840d681ab13fa3f54505404b8c72012a068c00b146d01be00580d1037e01bc4198ee715e6192c7888f99014903460058af30c960db40b082c7074615dc052406f80160cac579400b8016114c35c83d1037e10a41488ae080171ae4131800b00de0f441cf80aa80df0e74232400b8e0a0344037846502f6078c008846b0016227c40887131e01002e23285cd0482193c16686390bd64dec0fd8e5b10761db43b8880104e60ac4339945d25a2002c6cb417b8e0a0344037846500a21db441d8f0080df46b435c86dd04c64ba46b781a7086e05ec0ef806f00a217ac3b690791076090a0bdc359059a11ac04e8f25077614347458e2f0b320ba2068c0d10482193c166870508d6098c31c84650d3a396c137883b03be1db44008273113e11e4339945d013e12fc2f5870502f600444fe81271ba505ee9d88b9681a30b3435c870508d61b741ac92e92246505c473809d1e4a11cc286803305d212fc1dd9160814b285c05280110302165c0bd933b000a3f34068417b95ae03440c0817b249a2a045e28cf117d1062612483af0cb240920c0c0d1249a2f145b7801123c613c45f4885b0301061e35c8b8681a32ffc00880d116de061c4198fe3257e2fa2068c01101a221143899159218e2a02068c6df17fe404c5fb818901a22b5a0c4c6590de21a7c1e84187942e06061cc915922662a0454f81c282fb3ea43898f7082f7431c008407d817228d431a817b0dc620ec400807d217e1c2203eca3520f217ac05c8dbb141a19041f586351462192433784bf27be1c2400680b5016e))) (q (q (ReplayFast.packedGroup 6 0x7c03983eb1e061904081800d0cbe023428e919b0272029c18a8098814f0c9408e80c6811b2a7c006865f0206009c83c84bf0afa049c00a801f0c821a443a58037082214bc0634037800a1c0438440279e0607bc83c823707d6190401391c90a421a4427f8499087e1274840848d01fa023c02d807f1db615b47a284e6804f3c0c0f79079046e04b4097849d006e051200aca9f07d6190434580150c5218bc01380a72101009e00a868d0d1e007c54f83eb20f2010404680271e0615f40f78a9f07d641e432087091e6e11b4155843d0e9a0c9a046c69f0bd6092c2a586cf0a2a0dda00ac68d0d1e3c0c0f783eb20f2023424e812d002a0edc21f86cf0afa02664c48708811b1a34345807307d641e478186410c62175404683211166092c2be86cf2355023683c85d501322a7c006868f064a0234097803701bd026634690791e060c7c175408d8afa009c37d8708804f1b2c83c401f803e1acc1d2801f217e01cc83c8a9f0206467c04183eb02523d5a00fc6df00e641e4320808d0bf6007c2ed8f4d0bae433425e8630803f01cc83c83eb074a0264013801f010604b400a8507076e15f409c40999e060fac0f783a505de04a427a8183071102361778f0303de41e411b83eb0c0e3b6c21e8433002a004c09484f5011a5212039cf1116be01cc36e869321063c0c83c823707d6026491e8709250e0d0443c409980e61b748418dcd1e0601cc34986bf09f641e411b83eb0a3a490c88584330132009c095807f04e24c5c7e44099a4861afc13440738d7e420c27d8f0320f208dc1f586410d2e160c4c782f9215e127406580cf0ac24a1c85f908f048e05dc921809900e6202479e828f091218a425686ff05b6140c33440cf9e06160c83c82370d7e13ec34b90af05f2263c24e83eb019e1474847924300f6442c30384090bae0542067c6bf0b063c0c83c823709f61a5c85782f9131e127406583eb0c82157c2b18edb00fe134c05b8255002618c432e9330819713ec1f591c91e5642a2045d3cf0b224b040a393c9036a4f8c1e7807501160ee472e40198b220062061c2ed1fe2033a045c703027a030c06591ad02ca4f240d586b70e02187427d8e2b0b85008e05d83c48033006435b92c101164f2200cc6b70e024b048d68e7500320364011802105be1adc36e84fb01e24f2c2ec840f08664b247b6831904ed03c62b1855f096503668d680cb0d6e1c043328e75077e0b7c00c862703da036474184b905be0b8425986f720ba15142a440d989721adc06585432796045c01583fd027d032e0da8147036e032c06c80f1020d03660da91ad26ea1ae4921941711ce0272065c6b9213502ee1e180070e0a493405d923703fa28a401180cb01b215fc093849d09ea13f41ef82e109de044432e848f0826062c7ac816681b302ec51481fd000e1ae41e88bf1212e0d12065c0bb145207f491b80070e0a021492683c30b224f3c9ee89030a024c3c1df862700e204c408880d91cfe417425993270196041206cc57f024e054c25940bb800e49341e180470b224f3c6fb4007828602ec02384fb01b2001c0aa87090ac2421a06cc0bb008e13ec1b280bb0092011c0a183bf07861c2405c85611576058ca148e7f1c7e3b142c783730082519c6b080568177050c1e181fd145202ec065816301b21c240878561042240bc88540d981760f0c0a181fd1452032c0b1855d0b0a08341f184fd11b251940b040cb804648ec91b8007090212741ef8153090e123492786230aba12a41c140bb828607f4011923b09fa28a491b815b0176001c06283df090e16c438486cd030102ee0ad81fd004628a491b80bb08523fbc84a80d91a3203e427b40bb828648dc0fe8a2902b6008c05d8709024e1b3406584f68177050c14f8d3903fa1c1c11d81351432288c4ff80bb09e61a640b88916826b1c1c11d8143053e34e491b81fd1452056c01183bf007a1964120838102d2015c5f883e3019604c41c38f571472101c3118edb026905a60a1803d0e0e0fcc0ad85a5047634e491b81fd1452152c1e1800b02e6070c0b48f99092a51ba0b9c699069205c65f88175197d05a601181c307f20fb41f1838682b707f427e8a2902860f0c0ad823b1dee34e41f181619f1e1484866813082b7049c000414385be0b840ad805b077e0b647d38f61008e13ec0a3856508ba14fc0a1415b8e123e9c0aad1ed008d054e27d83fd0189050e118828d00d6177416281430a7a3a1a0a5c69d02b504f6382822082230d7c927410d80c2011a083c107008d042e0818594820b01646ca40ed840e2d845bb839116d903a62688efe81af165c04340bb82d228da055c64126e500f601e89a68147005c06489a6810f3c4400b407d8dbe3bfc25e84ae80db00d4023c3e7000701b403e800301f247fc021806d146a01b4021804900e24b8c41c87af00fa28dc34c852307e6000c5119073008e27fa03ec707000601b4291807d07560d9c88086d303e6180c29581f7000101f603680430e0e526c03e40438d52000c024804305ca0bb4038839322ee10a488b828507261a7490e90610c6a287a021c04306c21aa4001804901460ebc972842900660b6488b83c5050a0e341d586f100e2211434e8713292e021a051c0430d660d84354800300921bd40c7884900e21dc41d5919303f64ba401983c505b20dc416582d9055e) (ReplayFast.packedGroup 6 0xdc00a8059168a00fc7c4801280b300dc015804108960054788803f108a3e240be8393001900fe00a83770d321a8477881751efe2fec8098659176614cc01f8aca80832d7c01b402b806e2d7c01b8011146a004403885610056004427d804080570054304860d0c76003c009802b00b20e347d3911880b343cc0be8833108a3f8c78540418d3a00547d886e310663b9c8098bb323d62822006c00d02f100de01b819d00b2011c926870306ee016c34c8015008214c4040405b802a016c5b640418e060ddc92680150732010402dc0bd16c1016601b86b907a2067401b870306ee493400a8011142a28243ee800d00b100de01b8a3517fa004400a802b130e0e641d08b8d218e2a6201bc015006e285400880410e2e1d148098b6d17660f443578708808300441cc83a116da431c53f4037802a032400a921d0d3a04041c6803723fe010201bc015243a1a740808ee900fa0dda015c00d177100660308018802b00dc031805b16be30445988393002a20cc773818915be14cc0154063943e070401b405b9e222dda01bcbe70b0e287c0168b77073200dc38191e30e0a23741bb84f1180604cc352854f002a20e43e8852c806f30442c38a1f005a2ddc1cc8be7002a20cc77381890186018c1098ade805b4d1c1d284eb00dd00ae8098c08802b44cc0068ba880270034586400f94d200363208f0307d601cc00a8013001a003c0f6802d0afa00ac27f84fd0932127412880b50912220c14c83a7006d00ae00680730026003c78181ed002a41e411b83eb0c82147403290bf00b61b3c8cf80b7018a01a4245922b01ee00dc04192110056368c96e4069801e3c0c83c83eb0026147403286cf03da18ac24e8119231a4b52032d07907d6004c28e800f005a15f47818edb018e004c007802d0afa41e41f5851d00e63c0c76d81ed002a01a404c806480d3023424e4065801a004c007802d0afa41e40398e6109ce0fac7818089051d00b678181ed09ae4722007c013002a01cc7819079046e0fac007857d076e14842b5856d1db6132c0f2400fa0f217ac0398015001a00b403d80690c4e3c0c11b81f90042004c1f580650a423b6c02d80a7254648ec00740a7890e220c07b800f858600440078a09143e057c214407b802a003406f80658022049a016c00d00e600541f5864105760192006c02d1fce113400a8f0320f208dc03d800d0cbe029a03dc073005a004c00a8f0320f208dc067807b0c0e197c06540cf9e0607b47f39079046e0fac3208e6100520c3405a93de805b00540398103240200da009c013005a040c7819079046e09c402d80ef0a1a0054039912b006d00b600990791e0608dc01686070cbe01cc7f3844d002a029c065cfbd006d031e35a8708814f02240cb402d8026005403983eb20f23c0c320807b087a17ec9ef800d02623d0408980c68027048c00a807320f217ac1f58f03014e00b403d843f087a10cc2fd80ef0afa004c7a08113018e11440ef80cb074e0e22065c069008e11a407640c7851609fc1c48036805b3c0c05381ed20f208dc1f5802d0afa135c28c816b029a075a016d0791e0608dc0168607014e07b40398015018e023400985d709de00da063d0791e0608dc22b40a780e600b400a8f0320f208dc05380c70c0e019638486b50cba0192063cf0320f208dc00a833c814f3c0c83c8237002a00b4039833d0afa3c0c83c823707d6181c0538f8f02d621e2053c57d1e0641e411b81f900420fac03281e5121a138c798402d80e641e485f919f002a00b411f80130d66023604180378022011a009cf0303da0fac28d82cf002500b600a802d006e439c007839d01f500de83c90bf00e617ac01b8a87152629cc1c88a7e806f005483c90bf00e617ac01b8069964e2cc459e8391163500de31e802d1e0641e400a923d056642fc091807303be1a7401b834705120c4201bc69d0c7a1b7c2f58f27006e13c43fc8845011a22ac034408d978647a45f3406980d22f7c0798bd880d3208c8378c22806f1a74909402da17e005403990790bd6007c016820716022db452f8b6110461a7408a402da17e048c00a807320f217ac78181df005a18f41228037164e2cc459e8b1b0b6a194c4118447106d00de31e81231e06077c34e82e7052500b65268a9314e629fc34e82e7061e1dfc411401f871e3be200ac0731e062a7c00f8015004e15f4020802d0a1a0c846f086dd0e12042c641402d803e2a7c01380410afa049c03990790bd600b40818036805b007c54f8027008215f4093807320f217ac0168037806e300c5bf8291151900de1bb8699227e20e441987af1fc63dbc5f3808116d900b6013801f002a00b401b8f0320f208dc03c808d00d20a74264816d05a60ef4208408d80e641e485f919f004e15f454f801f002a00b401b92a30dba4124085800919261f5461b4069803e0054016803705b6009c54f92a30afa01cc381810b036d00de78181ef07d619046d0801304fa0bcc27f91bf024100b601b9079087a009c2be808d09da036c6ee888300e611ec54f81270da600763608f0307d61164a5882ff005a0074034831b08461ed41028357044a049201bd079087a009c2be808d1bba139c039847b153e049c00a801f1e0607bc11b86410c0e52ac169830d0d2200dc04cc65d0e1100de9818037020d02360139079087a12fc2be8a9f024e)) (q (ReplayFast.packedGroup 6 0x7540d88141035a129c0038009098a12dc21984b500d5002635983ff009a144c05640078c4a0ae40264001813a001c0008708800f3b7c23a856880030d641e2809d04660bb48c9901703aa00040db8ceb01ea0adc2b7801707fd00068ea814106b21acc04e919303aa0bb480b83c51152013c0c281ab0136000497884b3001a17fc2b783fe800347540a083590d6602745af919303aa1c0c1e2912f05da067400388830012005407f8000800f1acc1e2805d0206003477981dc800b007c002800700160ee400882ed07760ef40098ff1001e12bc013801105da405c06a80350b2e141428683ff20a208c40ea8079061a040c03f80b301b60072007c0d5006a004464c800905da405c23b800f01ee11249cd400f801252a41769017036e039406e91a1001e414485f88e6801f002423b84590b2e0bfc190851316a20ffc645823100d64e1c01490490b9a011420c827b18da319c64b855127ed001600583b901aa00d42cb8005001e001c009810a802f01549c3400780160ee406a80350b2e004417683bb077a004c00380190036050400f87031fe2005c0d680232646030405f80750042024404782ed0d6615fc2ca8dc5042a197c25b802500d612bc64d8c650cda3242012c6910a8201345ea402385da1acc2bf82ff01ba4d840578137044a0c842ca8c2f095e4c840268b510a82055c3609361069e1e2405786910a1e1424026834b00d6057429c928d24fa10747634017802e035401a8597002215fc0118c99095d008e0db8141030a026c02791a101aa00d42cb801105da1acc2bf86910046139402e8d25009a10f49c3806b0cbe046a011ce7f0da6053c1e6401f80160ee406a80350b2e001c00280670e11006e00891d5000a06e200cc0110afe006c04981ab030a047c0b74017a5724cfc0db40158afe1904193400b874a002a006d2550789002e0088003800e002c023800321ee0e9492080bb246e0d64050819f0789002e5af80038006480400b8003001a007c01187090b2e002c78880148017008c00f80190852193c00b863525c2002a011c071002e396c4198ee7003e008c001401f803210a43278071002e396c41d88010eda000c00689b3059a227c02885eb03be007c38393b1017251744ff401f803210a403880171cb620ec4008003001a26cc3b68273013e227c2f588331fc603e438492b7003e00e42d5401f8b02288c50c9041015627fa00cc071002e396c4198fe30006003400c801f0e1200945118039141a27fc22380032106307c50c922727c1007e001801f004b3e0c1dd80ba803f000c00680190e0e02e4360888b110e01c400b8e5b107a1c544198fe3107620043e38039141a27fc08480308033000c038864b04b2005c72d88331dce20ec40086352042006400f80238e0e02e4a118f110569007e8098a2e803319ac00bc003001a006400f801701c5007e90080028033000c1c680e8802f01c41ce8003240200f200ac0a31351004e1d583a70005003e38287030009000e0088101008e0124001838d021a003c009858f0b0a02e40038017002a10a200bc2e7016228340a58a22802b000c00880470d7e051c00983ad000e043400783d9008e14cc35f81470b0a039c2c78039021a0eec13186930d2a0bdc17c845d002a005c03b80cd081e013c0d940178c3a011c299829f0d7e051c2c280e7021a3cf400b80d3057a13742b283fd06b9005e02385850172163c0d982db032a15fc0544015849e0b0429a81fb13fe47c44fc40138022011c001810d028e06d4a4582dd0aba039c003400f871a022a001c013001e004402380bb021a000c05c855d028e0092009c00f0022011c2c280b90176000a007c01102020e4c0244003801e00440018047021a39f471e80eb1cda051c6ec400f8022011c2c8810d0b2e3d9a006c705000e00343328fcd21ee4f3c0088097001e04ec06981af1fde3c5c89e838d024e0bc447b8012801b003435c83d108a5004e003924d00224f7402b81590c6a00e425581c2801f0eec07080ba801b493400691ad053e001c007870302f6061c16687050022480404289a5012a26b2006c703000e003c382924d268e1644042801102024804006400fa68e1c14042924d000e18d4327801102021a7438191cd1f2620ec40084791416280c01d85ed14024ca4503400d853e0b340258857134e21544d2869b0291001e00b80130032165c00380871469001e00b8015003e003400c8a0902021c1c003920106ee114c007940d135d007e00b801903a20e941ac8022802b005c00980d70031001e00b80131f060eec003400d801a006400b870515de0054900800f1f61005e00c859723da01b2006c00d0032005c31e801f0cae00ac383837725c20e84214402b8cae18f4383837725c20e841cb839d009243dc080401f8e0a4cb200bc0190b2e148c00b8705003d005e00680190cae1bb400a84f30a4618f42238597002e1c1c1bb92e117f60e341ce88451f5215ec0ba804321fe3fbc555401f802e28d2006c01f003200ac00640138e0a0062006c5970e0a005c51a83770482196c31e8015088e2feca05867d031a3ed4422839d1f52004c00682750af500ae3838018803f47b400cc015006e00ac9e7924d0032007c9a38011020226bc214815f1411007e03086dd0b06007c0454019805600dc00c838d00c2022a015c0410056) (ReplayFast.packedGroup 2 0x3000a004400083c303a200cc0528282800300042cb870501a10006002801106b244bc1e2802d0002001c38486dd23c6014c37f850d035a0a1c017805e800f00140088359078a00b4000809d225e0bb45af870323261acc8ea90170b2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29331 : (runProg 6 (evenMask 217) (s29331,get4 s29331 0) p29331).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h62 h64 h78 h79 h91 h95 h96 h106 h109 h114 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s29331 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),(R Z4850 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1797,(R Z5818 u109 109),Z1797,Z1797⟩,⟨Z2701,(R Z7317 u47 47),Z2701,Z2701⟩⟩,⟨⟨Z175,(R (R Z4036 u78 78) u120 120),Z175,Z175⟩,⟨Z1114,Z5162,Z1114,Z1114⟩,⟨Z1969,(R Z6557 u47 47),Z1969,Z1969⟩,⟨(R u57 Z2922 57),(R (R Z7657 u47 47) u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4406 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,(R Z5336 u120 120),Z1299,Z1299⟩,⟨(R u121 Z2123 121),(R Z6844 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u79 Z637 79),Z4672,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1481,Z5569,Z1481,Z1481⟩,⟨Z2432,Z7071,Z2432,Z2432⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z4880 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1831 4),(R Z5863 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z236,Z4171,Z236,Z236⟩,⟨Z1130,Z5197,Z1130,Z1130⟩,⟨Z2005,Z6715,Z2005,Z2005⟩,⟨(R u57 Z3000 57),(R Z7735 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z436,Z4510,Z436,Z436⟩,⟨Z1331,(R Z5382 u109 109),Z1331,Z1331⟩,⟨(R (R u106 Z2188 106) u122 122),Z6910,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3357⟩,⟨⟨(R u79 Z733 79),(R Z4754 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u62 Z1520 62),(R Z5676 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2482,(R Z7115 u47 47),Z2482,Z2482⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),Z5074,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z6184,Z1871,Z1871⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7458 u47 47) u95 95),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4219,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1177 u95 95),Z5234,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2032,Z6743,Z2032,Z2032⟩,⟨Z3052,(R (R Z7787 u46 46) u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4594,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1391 91),Z5411,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2237,Z6976,Z2237,Z2237⟩,Z3424⟩,⟨⟨Z773,(R Z4777 u78 78),Z773,Z773⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5720,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u114 Z2605 114),(R Z7164 u47 47),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3988 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1070,Z5112,Z1070,Z1070⟩,⟨(R Z1945 u46 46),Z6469,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7528 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4293,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1222 96),(R Z5289 u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2067,Z6783,Z2067,Z2067⟩,(R u62 Z3176 62)⟩,⟨⟨(R u68 Z577 68),(R Z4624 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5538 u120 120),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2271 106),(R Z7032 u46 46),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3500⟩,⟨⟨Z869,(R Z4815 u78 78),Z869,Z869⟩,⟨(R u114 Z1744 114),Z5751,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2659,(R Z7275 u47 47),Z2659,Z2659⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z948 91),(R (R Z4855 u78 78) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1805,(R (R Z5828 u109 109) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z7340 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4046 u78 78),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1118,(R Z5169 u109 109),Z1118,Z1118⟩,⟨Z1973,(R (R Z6592 u47 47) u95 95),Z1973,Z1973⟩,⟨(R (R u57 Z2929 57) u61 61),Z7676,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1308,Z5354,Z1308,Z1308⟩,⟨(R u106 Z2166 106),(R Z6860 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u128 (R (R Z3311 u120 120) u126 126) 128)⟩,⟨⟨Z654,Z4697,Z654,Z654⟩,⟨Z1498,Z5580,Z1498,Z1498⟩,⟨(R u79 Z2436 79),Z7075,(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4886 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5914,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7419 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z249,Z4186,Z249,Z249⟩,⟨Z1137,Z5203,Z1137,Z1137⟩,⟨Z2014,(R Z6727 u46 46),Z2014,Z2014⟩,⟨(R u57 Z3011 57),(R Z7751 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4520,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1339 u122 122),Z5387,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2198,(R Z6929 u47 47),Z2198,Z2198⟩,Z3376⟩,⟨⟨(R u79 Z740 79),(R (R Z4760 u78 78) u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1531,(R (R Z5683 u109 109) u120 120),Z1531,Z1531⟩,⟨Z2491,(R Z7125 u47 47),Z2491,Z2491⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5080 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1887 53),Z6256,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2807 53),(R Z7476 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z304,(R Z4239 u120 120),Z304,Z304⟩,⟨(R Z1181 u95 95),Z5261,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2039,(R Z6761 u47 47),Z2039,Z2039⟩,⟨(R Z3075 u64 64),(R Z7800 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z546,Z4603,Z546,Z546⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨Z2241,(R Z6989 u47 47),Z2241,Z2241⟩,Z3430⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4783 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5725 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7198 u46 46),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4014 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1087,(R Z5134 u120 120),Z1087,Z1087⟩,⟨(R Z1949 u46 46),Z6493,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2857 u120 120),(R Z7575 u47 47),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4302,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),Z5297,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z6787,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4637 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1438 96),Z5552,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2278,Z7053,Z2278,Z2278⟩,Z3506⟩,⟨⟨(R Z888 u50 50),(R Z4821 u78 78),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5793 u109 109),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R Z2665 u113 113),(R (R Z7287 u46 46) u47 47),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z4869 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1815,(R (R Z5834 u109 109) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7358 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4126,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1122,Z5177,Z1122,Z1122⟩,⟨Z1977,(R Z6660 u46 46),Z1977,Z1977⟩,⟨(R u121 Z2940 121),Z7691,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4480,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1314,Z5362,Z1314,Z1314⟩,⟨(R u106 Z2173 106),(R (R Z6878 u46 46) u47 47),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3323⟩,⟨⟨Z660,(R Z4717 u120 120),Z660,Z660⟩,⟨Z1506,Z5654,Z1506,Z1506⟩,⟨(R u79 Z2446 79),(R Z7079 u47 47),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4897 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R Z6020 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7431 u47 47),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z257,Z4197,Z257,Z257⟩,⟨Z1152,Z5223,Z1152,Z1152⟩,⟨Z2022,Z6734,Z2022,Z2022⟩,⟨(R u121 Z3028 121),(R Z7760 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4538 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1375 91),(R (R Z5393 u109 109) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2215 u47 47),Z6953,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3388⟩,⟨⟨(R u79 Z749 79),(R Z4765 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5692,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u128 Z2497 128),(R Z7137 u95 95),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3959 u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),Z5087,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z6312,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R Z7484 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,Z4251,Z317,Z317⟩,⟨Z1198,Z5278,Z1198,Z1198⟩,⟨Z2046,Z6769,Z2046,Z2046⟩,⟨Z3087,(R Z7833 u46 46),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z555 4),Z4609,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5527,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2249,(R (R Z7005 u46 46) u95 95),Z2249,Z2249⟩,Z3470⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4790 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u65 Z1698 65),Z5733,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z7235 u47 47),Z2635,Z2635⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4019 u78 78) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1099,(R Z5140 u109 109),Z1099,Z1099⟩,⟨Z1954,Z6537,Z1954,Z1954⟩,⟨(R Z2881 u64 64),(R Z7615 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4312,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z5309 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,Z6798,Z2083,Z2083⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R u68 Z592 68),(R Z4646 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1449,Z5558,Z1449,Z1449⟩,⟨(R u106 Z2284 106),(R Z7059 u95 95),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3540⟩,⟨⟨Z901,(R Z4838 u78 78),Z901,Z901⟩,⟨Z1771,Z5799,Z1771,Z1771⟩,⟨Z2684,Z7297,Z2684,Z2684⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z4875 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1822 4),Z5846,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7377,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4146,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1126,(R Z5189 u120 120),Z1126,Z1126⟩,⟨Z2000,(R (R Z6692 u46 46) u47 47),Z2000,Z2000⟩,⟨(R u62 (R u57 Z2947 57) 62),(R Z7720 u47 47),(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,Z5368,Z1322,Z1322⟩,⟨(R (R u106 Z2183 106) u122 122),Z6895,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z3351⟩,⟨⟨Z669,Z4726,Z669,Z669⟩,⟨(R u62 Z1510 62),Z5662,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2472,Z7107,Z2472,Z2472⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5057,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z6129,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z7447,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z275 u78 78),Z4206,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1162,Z5228,Z1162,Z1162⟩,⟨Z2027,(R Z6739 u95 95),Z2027,Z2027⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7773 u47 47) u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4549,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1387 91),Z5400,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2222,Z6965,Z2222,Z2222⟩,Z3417⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4772 u78 78),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5704 u120 120),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7149 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3980 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z5107 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z6377,Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z7506,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z330,Z4278,Z330,Z330⟩,⟨(R u96 Z1210 96),Z5284,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2058,Z6774,Z2058,Z2058⟩,⟨Z3098,(R (R Z7843 u46 46) u47 47),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z563 4),Z4618,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5533,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2264 u42 42),(R Z7019 u47 47),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3489⟩,⟨⟨(R u65 Z845 65),(R (R Z4795 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1734 u42 42),(R Z5743 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,(R Z7254 u47 47),Z2646,Z2646⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4029 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1104,(R Z5157 u109 109),Z1104,Z1104⟩,⟨Z1963,Z6549,Z1963,Z1963⟩,⟨(R u57 Z2917 57),Z7644,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4401,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5331,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),(R Z6825 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z606,(R Z4660 u120 120),Z606,Z606⟩,⟨(R Z1471 u61 61),(R Z5563 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z7063,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3548⟩,⟨⟨Z911,(R Z4844 u78 78),Z911,Z911⟩,⟨Z1789,Z5810,Z1789,Z1789⟩,⟨(R u114 Z2694 114),Z7301,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z943 u27 27),(R (R Z4851 u78 78) u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1799,(R (R Z5819 u109 109) u120 120),Z1799,Z1799⟩,⟨(R u114 Z2706 114),(R Z7329 u47 47),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4037 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1115,Z5164,Z1115,Z1115⟩,⟨Z1970,(R Z6560 u47 47),Z1970,Z1970⟩,⟨(R u57 Z2926 57),Z7661,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4407 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,Z5337,Z1300,Z1300⟩,⟨(R u121 Z2125 121),(R Z6845 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u79 Z639 79),(R Z4693 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1495 u95 95),Z5571,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2433,Z7072,Z2433,Z2433⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R (R Z4882 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),(R Z5865 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7393 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z238,(R Z4174 u120 120),Z238,Z238⟩,⟨Z1132,Z5199,Z1132,Z1132⟩,⟨Z2008,Z6716,Z2008,Z2008⟩,⟨(R u57 Z3001 57),(R (R Z7737 u46 46) u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4517,Z440,Z440⟩,⟨(R Z1336 u122 122),Z5383,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,(R Z6914 u47 47),Z2189,Z2189⟩,Z3359⟩,⟨⟨(R u79 Z735 79),(R Z4756 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1521 u32 32),Z5677,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u128 Z2483 128),Z7122,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),Z5076,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1874 53),Z6193,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7464 u46 46),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z281,(R Z4222 u109 109),Z281,Z281⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨Z2033,(R Z6744 u46 46),Z2033,Z2033⟩,⟨Z3072,(R (R Z7788 u47 47) u95 95),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z532 79),Z4596,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5412 u120 120),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2238,(R Z6978 u46 46),Z2238,Z2238⟩,Z3425⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4779 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5721 u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R Z7167 u46 46) u47 47),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3996 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1076,Z5114,Z1076,Z1076⟩,⟨(R Z1946 u46 46),(R Z6477 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2846 117),(R Z7533 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4294,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),(R Z5291 u109 109),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2071,(R Z6784 u95 95),Z2071,Z2071⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z4629 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1429 91),Z5539,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u106 Z2272 106),Z7048,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3501⟩,⟨⟨Z875,(R Z4817 u78 78),Z875,Z875⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5789 u109 109),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R Z2660 u113 113),(R Z7279 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R Z4856 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1808,(R Z5829 u109 109),Z1808,Z1808⟩,⟨(R u53 Z2722 53),(R Z7349 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4047 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,(R Z5171 u109 109),Z1119,Z1119⟩,⟨Z1974,(R Z6620 u47 47),Z1974,Z1974⟩,⟨(R u121 Z2935 121),(R Z7678 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4419,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,(R Z5355 u109 109),Z1310,Z1310⟩,⟨(R u106 Z2167 106),(R Z6870 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3317⟩,⟨⟨Z655,Z4705,Z655,Z655⟩,⟨(R Z1499 u95 95),(R Z5581 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2437 79),Z7076,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4888 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5989,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z7428,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z250,Z4187,Z250,Z250⟩,⟨Z1143,(R Z5204 u120 120),Z1143,Z1143⟩,⟨Z2016,(R Z6728 u47 47),Z2016,Z2016⟩,⟨(R u57 Z3013 57),(R Z7755 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4524 u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1340 u122 122),Z5389,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2210 u47 47),Z6934,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3382⟩,⟨⟨(R u79 Z742 79),(R Z4761 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1537 96),(R Z5684 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u128 Z2492 128),Z7131,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z5081,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1888 53),(R Z6280 u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R Z7479 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4241,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1182,(R Z5264 u120 120),Z1182,Z1182⟩,⟨Z2040,Z6764,Z2040,Z2040⟩,⟨(R u128 Z3083 128),(R Z7805 u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4606 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1410,Z5523,Z1410,Z1410⟩,⟨Z2242,Z6995,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4785 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R (R Z5728 u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7199 u47 47),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4015 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,Z5135,Z1088,Z1088⟩,⟨(R Z1950 u46 46),Z6496,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2871,(R Z7594 u47 47),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z351 4),Z4309,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z5303 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),Z6788,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R u68 Z587 68),(R Z4638 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1439 96),Z5554,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2280 106),Z7056,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3527⟩,⟨⟨Z895,(R (R Z4822 u78 78) u120 120),Z895,Z895⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5795 u109 109),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2666,(R Z7290 u47 47),Z2666,Z2666⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z4871 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1816,(R Z5836 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z7359 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4134,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1123,(R Z5183 u120 120),Z1123,Z1123⟩,⟨Z1978,(R Z6664 u47 47),Z1978,Z1978⟩,⟨(R u121 Z2941 121),(R Z7693 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4482 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,Z5364,Z1317,Z1317⟩,⟨(R u106 Z2175 106),(R Z6879 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3331⟩,⟨⟨Z663,(R Z4718 u120 120),Z663,Z663⟩,⟨(R u62 Z1507 62),(R Z5655 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u79 Z2447 79),Z7083,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4898 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z6061,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z7439,Z2753,Z2753⟩⟩,⟨⟨Z258,Z4198,Z258,Z258⟩,⟨Z1155,Z5224,Z1155,Z1155⟩,⟨Z2024,Z6736,Z2024,Z2024⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7763 u46 46) u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z493,(R Z4539 u120 120),Z493,Z493⟩,⟨(R u91 Z1376 91),(R Z5394 u109 109),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2216,(R Z6956 u47 47),Z2216,Z2216⟩,Z3390⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4767 u78 78),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5698 u120 120),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2502,(R Z7139 u95 95),Z2502,Z2502⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3971,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),Z5103,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1909 117),(R Z6336 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z7486 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z321 79),Z4260,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1203 u32 32),Z5280,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,(R Z6770 u95 95),Z2052,Z2052⟩,⟨(R u128 Z3095 128),(R Z7834 u47 47),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4610,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u27 27),(R Z5528 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,(R (R Z7006 u47 47) u95 95),Z2250,Z2250⟩,Z3471⟩,⟨⟨(R u1 Z814 1),(R (R Z4791 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5734 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,(R Z7244 u46 46),Z2639,Z2639⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4020 u78 78) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,(R Z5144 u120 120),Z1100,Z1100⟩,⟨Z1957,Z6540,Z1957,Z1957⟩,⟨(R Z2883 u64 64),Z7621,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4374,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),Z5311,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6802 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z595,(R Z4648 u109 109),Z595,Z595⟩,⟨Z1450,(R Z5559 u109 109),Z1450,Z1450⟩,⟨Z2293,Z7060,Z2293,Z2293⟩,Z3545⟩,⟨⟨(R u114 Z903 114),(R Z4840 u78 78),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1773,Z5801,Z1773,Z1773⟩,⟨(R Z2689 u50 50),(R Z7298 u95 95),(R Z2689 u50 50),(R Z2689 u50 50)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R Z4876 u78 78) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1825 4),(R Z5847 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7384 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z219 65),Z4154,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1127,Z5191,Z1127,Z1127⟩,⟨(R Z2001 u47 47),(R Z6696 u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2950 57),(R Z7723 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4499 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,(R Z5369 u120 120),Z1325,Z1325⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6897 u46 46),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3352⟩,⟨⟨(R Z676 u46 46),Z4727,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1517,(R Z5672 u109 109),Z1517,Z1517⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7108,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5059,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z6145,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7449 u46 46),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z276 u78 78),Z4210,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1167,Z5230,Z1167,Z1167⟩,⟨Z2028,Z6740,Z2028,Z2028⟩,⟨(R u121 Z3039 121),(R (R Z7778 u46 46) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4550,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5402,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2224,(R Z6967 u46 46),Z2224,Z2224⟩,Z3418⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4773 u78 78),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5706,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u114 Z2598 114),(R Z7159 u46 46),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3982 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z5108,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,Z6409,Z1928,Z1928⟩,⟨(R u53 Z2822 53),Z7516,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4280,Z334,Z334⟩,⟨(R u96 Z1213 96),(R Z5285 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2060,(R Z6775 u46 46),Z2060,Z2060⟩,⟨(R Z3102 u122 122),(R Z7844 u46 46),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u4 Z564 4),Z4619,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1424 91),(R Z5534 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2266 u42 42),(R Z7023 u46 46),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3491⟩,⟨⟨(R u65 Z849 65),(R Z4796 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5746,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨Z2647,(R (R Z7261 u46 46) u95 95),Z2647,Z2647⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1105,Z5158,Z1105,Z1105⟩,⟨Z1965,Z6552,Z1965,Z1965⟩,⟨(R u57 Z2918 57),(R Z7648 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4402,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R Z5332 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6826 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u128 Z3242 128)⟩,⟨⟨Z607,Z4662,Z607,Z607⟩,⟨(R Z1472 u61 61),(R Z5565 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7064 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z917,(R (R Z4845 u78 78) u120 120),Z917,Z917⟩,⟨Z1790,(R Z5811 u120 120),Z1790,Z1790⟩,⟨(R u114 Z2695 114),Z7302,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3801,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z944,(R Z4852 u78 78),Z944,Z944⟩,⟨Z1802,(R Z5820 u109 109),Z1802,Z1802⟩,⟨(R u114 Z2707 114),Z7337,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4040 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1116,(R Z5165 u109 109),Z1116,Z1116⟩,⟨Z1971,Z6561,Z1971,Z1971⟩,⟨(R u57 Z2927 57),(R Z7674 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z384,Z4409,Z384,Z384⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u106 Z2163 106),(R Z6850 u95 95),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4694 u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1496 u95 95),(R Z5577 u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2434 79),(R Z7073 u95 95),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4884 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5867,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z7407 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z242,(R Z4175 u120 120),Z242,Z242⟩,⟨Z1134,(R Z5200 u109 109),Z1134,Z1134⟩,⟨Z2010,Z6719,Z2010,Z2010⟩,⟨(R u57 Z3002 57),(R (R Z7738 u47 47) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z461,Z4518,Z461,Z461⟩,⟨(R Z1337 u122 122),Z5385,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2191,Z6917,Z2191,Z2191⟩,Z3373⟩,⟨⟨(R u79 Z736 79),(R Z4757 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1527 96),Z5679,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u128 Z2486 128),Z7123,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z5077,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R Z6224 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),(R Z7465 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4233,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R Z1179 u95 95),Z5259,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2035,(R Z6745 u47 47),Z2035,Z2035⟩,⟨(R Z3073 u64 64),(R (R (R Z7791 u46 46) u47 47) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4601,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5414 u120 120),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2239,(R Z6979 u47 47),Z2239,Z2239⟩,Z3427⟩,⟨⟨(R Z780 u15 15),(R (R Z4780 u78 78) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5722,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7168 u46 46),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1079,Z5129,Z1079,Z1079⟩,⟨Z1947,(R Z6480 u46 46),Z1947,Z1947⟩,⟨(R u117 Z2847 117),Z7568,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4298 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5294 u120 120),Z1235,Z1235⟩,⟨(R Z2077 u120 120),Z6785,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z4634 u109 109) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1430 91),Z5541,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2275,(R Z7049 u46 46),Z2275,Z2275⟩,Z3503⟩,⟨⟨Z885,(R (R Z4818 u78 78) u109 109),Z885,Z885⟩,⟨(R u106 Z1749 106),(R Z5791 u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2661 u113 113),(R Z7280 u47 47),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z4858 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1813,(R Z5831 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z7350 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4048 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1120,(R Z5174 u120 120),Z1120,Z1120⟩,⟨Z1975,(R Z6644 u47 47),Z1975,Z1975⟩,⟨(R u121 Z2937 121),(R (R Z7682 u46 46) u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4470,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,(R Z5359 u120 120),Z1311,Z1311⟩,⟨(R u106 Z2169 106),(R Z6874 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3319⟩,⟨⟨Z657,(R Z4710 u120 120),Z657,Z657⟩,⟨Z1500,(R Z5583 u120 120),Z1500,Z1500⟩,⟨Z2444,Z7077,Z2444,Z2444⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3862,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4894 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5992,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),Z7429,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z251,Z4190,Z251,Z251⟩,⟨Z1146,Z5205,Z1146,Z1146⟩,⟨Z2020,Z6732,Z2020,Z2020⟩,⟨(R u121 Z3026 121),(R Z7756 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4526,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1369 91),(R Z5390 u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2212 u47 47),Z6940,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3384⟩,⟨⟨(R u79 Z744 79),(R Z4763 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z5686 u109 109),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u128 Z2494 128),(R Z7133 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5084 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1900 117),(R Z6284 u47 47),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),(R Z7480 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4249,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨Z2041,Z6767,Z2041,Z2041⟩,⟨(R u128 Z3084 128),(R (R Z7812 u46 46) u47 47),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4607 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5524 u109 109),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2247,(R Z6997 u46 46),Z2247,Z2247⟩,Z3456⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4787 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1692 65),(R Z5729 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z7212 u47 47),Z2613,Z2613⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4017 u78 78) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1090,Z5137,Z1090,Z1090⟩,⟨Z1951,(R Z6524 u47 47),Z1951,Z1951⟩,⟨Z2878,(R (R Z7601 u46 46) u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),Z4310,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5306,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2081 u120 120),(R Z6789 u46 46),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3211⟩,⟨⟨(R u68 Z589 68),(R Z4639 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,(R Z5555 u120 120),Z1447,Z1447⟩,⟨(R u106 Z2281 106),Z7057,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3531⟩,⟨⟨(R u114 Z897 114),(R Z4823 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1765,Z5797,Z1765,Z1765⟩,⟨Z2671,Z7295,Z2671,Z2671⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z4872 u78 78) u120 120),Z966,Z966⟩,⟨Z1817,(R Z5843 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R (R Z7366 u46 46) u95 95),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1124,Z5186,Z1124,Z1124⟩,⟨Z1984,(R Z6676 u46 46),Z1984,Z1984⟩,⟨(R u121 Z2944 121),(R Z7694 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4486,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,(R Z5365 u109 109),Z1319,Z1319⟩,⟨(R u106 Z2177 106),Z6886,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3337⟩,⟨⟨Z664,(R Z4719 u120 120),Z664,Z664⟩,⟨Z1508,(R Z5659 u120 120),Z1508,Z1508⟩,⟨(R Z2448 u109 109),Z7089,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z6077,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7440 u46 46),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨Z264,Z4199,Z264,Z264⟩,⟨Z1158,Z5226,Z1158,Z1158⟩,⟨Z2025,Z6737,Z2025,Z2025⟩,⟨(R u121 Z3036 121),(R Z7764 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4541,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1377 91),(R Z5396 u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2220,Z6961,Z2220,Z2220⟩,Z3413⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4768 u78 78),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5701,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7141 u46 46) u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3977 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1059 117),Z5104,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z6340 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z7501,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4266,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1207 u32 32),(R Z5281 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2053,Z6771,Z2053,Z2053⟩,⟨(R u128 Z3096 128),(R (R Z7837 u46 46) u47 47),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4611,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5529,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2252,(R Z7013 u47 47),Z2252,Z2252⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R Z4792 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1706 u113 113),Z5735,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2644,(R Z7245 u47 47),Z2644,Z2644⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4021 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5145,Z1101,Z1101⟩,⟨Z1959,Z6541,Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z7633,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4386,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5328,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2097 57),Z6819,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨Z599,Z4653,Z599,Z599⟩,⟨(R Z1469 u61 61),(R Z5561 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7061,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3546⟩,⟨⟨(R u114 Z905 114),(R (R Z4841 u78 78) u109 109),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1782,(R Z5807 u120 120),Z1782,Z1782⟩,⟨(R Z2690 u50 50),Z7299,(R Z2690 u50 50),(R Z2690 u50 50)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R Z4878 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z5849 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7385 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z225,(R Z4158 u109 109),Z225,Z225⟩,⟨Z1128,Z5194,Z1128,Z1128⟩,⟨(R Z2002 u47 47),(R Z6704 u47 47),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u62 (R u57 Z2953 57) 62),(R (R Z7727 u46 46) u47 47),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4501,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,Z5370,Z1326,Z1326⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6898 u47 47),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3353⟩,⟨⟨(R Z677 u46 46),(R Z4751 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1518 62),Z5673,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7112,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u68 Z1016 68),(R Z5065 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R Z6156 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7450 u47 47),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z277,Z4217,Z277,Z277⟩,⟨Z1174,(R Z5231 u120 120),Z1174,Z1174⟩,⟨Z2029,Z6741,Z2029,Z2029⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7783 u46 46) u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4551,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5408 u120 120),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2230,(R Z6968 u47 47),Z2230,Z2230⟩,Z3420⟩,⟨⟨Z758,(R Z4775 u78 78),Z758,Z758⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5717 u109 109),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u114 Z2599 114),(R Z7160 u47 47),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3984 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z5110,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1931,Z6412,Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z7525,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4282 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1216 96),(R Z5287 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2061,Z6781,Z2061,Z2061⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z566 4),Z4620,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5535,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2269 106),(R Z7027 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3495⟩,⟨⟨(R u65 Z851 65),(R Z4798 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z5747 u120 120),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨Z2649,(R (R Z7262 u47 47) u95 95),Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4034 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1107,Z5160,Z1107,Z1107⟩,⟨Z1966,(R Z6553 u46 46),Z1966,Z1966⟩,⟨(R u57 Z2920 57),(R Z7649 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4403,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),Z5333,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6835 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u128 Z3243 128)⟩,⟨⟨Z609,Z4664,Z609,Z609⟩,⟨(R Z1473 u61 61),Z5567,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u106 Z2385 106),(R Z7065 u47 47),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3566⟩,⟨⟨(R Z938 u27 27),(R Z4846 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1793,(R Z5813 u120 120),Z1793,Z1793⟩,⟨(R u114 Z2696 114),(R Z7303 u46 46),(R u114 Z2696 114),(R u114 Z2696 114)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z945 91),(R Z4854 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1803,(R Z5822 u109 109),Z1803,Z1803⟩,⟨(R Z2717 u120 120),(R Z7339 u46 46),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4045 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1117,(R (R Z5168 u109 109) u120 120),Z1117,Z1117⟩,⟨Z1972,(R Z6577 u95 95),Z1972,Z1972⟩,⟨(R u57 Z2928 57),(R Z7675 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z387,Z4417,Z387,Z387⟩,⟨Z1305,Z5352,Z1305,Z1305⟩,⟨(R u106 Z2164 106),(R (R Z6853 u47 47) u95 95),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨Z653,(R Z4695 u120 120),Z653,Z653⟩,⟨(R Z1497 u95 95),Z5578,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2435,Z7074,Z2435,Z2435⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4885 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5870 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7417,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z248,Z4177,Z248,Z248⟩,⟨Z1135,Z5201,Z1135,Z1135⟩,⟨Z2012,Z6725,Z2012,Z2012⟩,⟨(R u57 Z3010 57),(R Z7750 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4519,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1338 u122 122),(R Z5386 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2193,(R Z6928 u46 46),Z2193,Z2193⟩,Z3375⟩,⟨⟨(R u79 Z738 79),(R Z4759 u78 78),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1528 96),(R Z5680 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u128 Z2488 128),(R Z7124 u46 46),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),Z5079,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1885 53),Z6253,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z7475 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),(R Z4238 u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1180 u95 95),(R Z5260 u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2038,(R Z6760 u46 46),Z2038,Z2038⟩,⟨(R Z3074 u64 64),(R Z7799 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4602,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1394,Z5416,Z1394,Z1394⟩,⟨Z2240,Z6986,Z2240,Z2240⟩,Z3428⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4781 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1659,Z5724,Z1659,Z1659⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7185 u47 47),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4013 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1084,(R Z5130 u109 109),Z1084,Z1084⟩,⟨(R Z1948 u46 46),(R Z6484 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),(R Z7574 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4301,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5295,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6786,Z2078,Z2078⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z4635 u109 109) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1433 96),(R Z5551 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2276,(R Z7050 u47 47),Z2276,Z2276⟩,Z3505⟩,⟨⟨(R Z887 u50 50),(R Z4819 u78 78),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1750 114),(R (R Z5792 u109 109) u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2663 u113 113),(R Z7284 u47 47),(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R (R Z4868 u78 78) u109 109),Z956,Z956⟩,⟨Z1814,(R (R Z5832 u109 109) u120 120),Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z7356,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4122,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1121,Z5175,Z1121,Z1121⟩,⟨Z1976,(R Z6657 u46 46),Z1976,Z1976⟩,⟨(R u121 Z2938 121),(R Z7685 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1313,Z5360,Z1313,Z1313⟩,⟨(R u106 Z2171 106),(R Z6875 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3321⟩,⟨⟨Z658,(R Z4712 u120 120),Z658,Z658⟩,⟨Z1505,Z5585,Z1505,Z1505⟩,⟨(R u79 Z2445 79),(R Z7078 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4895 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R Z6016 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z7430 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z254,Z4192,Z254,Z254⟩,⟨Z1151,Z5207,Z1151,Z1151⟩,⟨Z2021,Z6733,Z2021,Z2021⟩,⟨(R u121 Z3027 121),(R Z7759 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4533,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1370 91),(R Z5392 u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2214 u47 47),(R Z6942 u46 46),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3385⟩,⟨⟨(R u79 Z746 79),(R (R Z4764 u78 78) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1568,(R Z5689 u120 120),Z1568,Z1568⟩,⟨(R u128 Z2496 128),(R Z7134 u47 47),(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3911,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),Z5085,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z6309,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),(R (R Z7483 u46 46) u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z316 79),Z4250,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1195,(R Z5277 u109 109),Z1195,Z1195⟩,⟨Z2044,Z6768,Z2044,Z2044⟩,⟨Z3086,(R Z7820 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z554 4),(R Z4608 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5525,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2248,(R Z6998 u47 47),Z2248,Z2248⟩,Z3469⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4788 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u65 Z1694 65),(R Z5731 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z7224 u47 47),Z2634,Z2634⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4018 u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,Z5139,Z1098,Z1098⟩,⟨Z1952,(R Z6533 u95 95),Z1952,Z1952⟩,⟨(R Z2880 u64 64),(R (R Z7602 u47 47) u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4311,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R Z5307 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2082 u120 120),(R Z6790 u47 47),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3229⟩,⟨⟨(R u68 Z590 68),(R Z4640 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1448,Z5556,Z1448,Z1448⟩,⟨(R u106 Z2282 106),Z7058,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3534⟩,⟨⟨(R u114 Z899 114),(R Z4825 u78 78),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1770,(R Z5798 u120 120),Z1770,Z1770⟩,⟨Z2683,Z7296,Z2683,Z2683⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z4873 u78 78),Z970,Z970⟩,⟨Z1818,Z5844,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z7371,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4143,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1125,(R Z5187 u120 120),Z1125,Z1125⟩,⟨(R Z1998 u47 47),(R Z6680 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R Z7702 u47 47) u95 95),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4493,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,Z5366,Z1320,Z1320⟩,⟨(R u106 Z2180 106),Z6893,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3341⟩,⟨⟨Z666,Z4725,Z666,Z666⟩,⟨(R u62 Z1509 62),Z5660,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2454,Z7101,Z2454,Z2454⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4902 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R Z6092 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z7441 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨Z1161,(R Z5227 u109 109),Z1161,Z1161⟩,⟨Z2026,Z6738,Z2026,Z2026⟩,⟨(R u121 Z3037 121),(R Z7766 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4542,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1381 91),(R Z5399 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2221,Z6964,Z2221,Z2221⟩,Z3415⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4770 u78 78),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u96 Z1644 96),(R Z5702 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7142 u47 47) u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3979 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z5106,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u109 109),Z6361,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2820 53),Z7502,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z327 79),Z4270,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R Z1208 u32 32),Z5282,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2057,Z6773,Z2057,Z2057⟩,⟨(R u128 Z3097 128),(R Z7838 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4617,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1420 u32 32),Z5531,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,(R Z7018 u46 46),Z2259,Z2259⟩,Z3488⟩,⟨⟨(R u65 Z843 65),(R Z4794 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨Z2645,(R Z7253 u46 46),Z2645,Z2645⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4023 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z5147,Z1103,Z1103⟩,⟨Z1961,Z6545,Z1961,Z1961⟩,⟨(R u57 Z2916 57),(R Z7640 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4390 u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5329,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),Z6823,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z605,(R Z4658 u120 120),Z605,Z605⟩,⟨(R Z1470 u61 61),(R (R Z5562 u109 109) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7062,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3547⟩,⟨⟨(R u114 Z908 114),(R Z4842 u78 78),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1788,Z5808,Z1788,Z1788⟩,⟨(R Z2692 u50 50),Z7300,(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z5851,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R Z7388 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z228,Z4169,Z228,Z228⟩,⟨Z1129,Z5196,Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z6713,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2999,(R Z7730 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),Z4502,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5372,Z1328,Z1328⟩,⟨(R (R u106 Z2187 106) u122 122),Z6902,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3355⟩,⟨⟨(R u79 Z732 79),(R Z4752 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u62 Z1519 62),Z5675,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7114 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3611⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z5070,Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z6160 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R (R Z7457 u46 46) u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4218,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1176 u95 95),Z5232,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2030,Z6742,Z2030,Z2030⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7785 u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4592 u109 109),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5409,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2236,Z6972,Z2236,Z2236⟩,Z3422⟩,⟨⟨Z771,(R (R Z4776 u78 78) u109 109),Z771,Z771⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5718,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u114 Z2602 114),(R Z7163 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3986 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z5111 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6453,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z7527 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4286,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1219 96),(R (R Z5288 u109 109) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2065,Z6782,Z2065,Z2065⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z574 68),(R Z4622 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5537,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2270 106),(R (R Z7031 u46 46) u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3498⟩,⟨⟨Z864,(R Z4814 u78 78),Z864,Z864⟩,⟨(R u106 Z1743 106),(R Z5749 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2658,(R Z7269 u47 47),Z2658,Z2658⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4035 u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1108,(R Z5161 u120 120),Z1108,Z1108⟩,⟨Z1968,(R Z6556 u46 46),Z1968,Z1968⟩,⟨(R u57 Z2921 57),(R (R Z7656 u46 46) u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4404,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,Z5335,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6836 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u128 Z3245 128)⟩,⟨⟨Z618,Z4670,Z618,Z618⟩,⟨Z1479,(R Z5568 u120 120),Z1479,Z1479⟩,⟨(R (R (R Z2398 u78 78) u109 109) u126 126),Z7070,(R (R (R Z2398 u78 78) u109 109) u126 126),(R (R (R Z2398 u78 78) u109 109) u126 126)⟩,Z3568⟩,⟨⟨Z940,(R Z4848 u78 78),Z940,Z940⟩,⟨Z1796,Z5815,Z1796,Z1796⟩,⟨Z2700,(R Z7316 u46 46),Z2700,Z2700⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29331 ok29331)
