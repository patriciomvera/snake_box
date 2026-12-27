import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26930 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 95669054717996) (lf 7046766631) (lf 7046766631)) (node (lf 14027399365) (lf 5903633720499123699724) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 990874387702579222) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379454317793767374980) (lf 139646903238684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 61026184060967) (lf 1026916380605972526) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074416656582) (lf 8560226075896518934540) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974965) (lf 7674638256163890004000) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 16107233392) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 17046683732) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 1153025967741452302) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609204256988) (lf 936839988267057190) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2214813711) (lf 95665565057052) (lf 2214813711) (lf 2214813711)) (node (lf 4228325425) (lf 1135020364117508174) (lf 4228325425) (lf 4228325425)) (node (lf 128108474179749) (lf 103364025892884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 108864268386374) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 138550008840236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663115) (lf 828739301008424972) (lf 1663115) (lf 1663115)) (node (lf 16980484301) (lf 990882084149297178) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000833945388945089052676) (lf 94566926450732) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 131953475846196) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178595533) (lf 675618011176157198) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 1044938478381236256) (lf 1859795) (lf 1859795))) (node (node (lf 5838675991) (lf 1026932871938015239) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 16107110512) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 140747018584078) (lf 1810525) (lf 1810525)) (node (lf 140754603065534) (lf 972880885416919088) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 6375530511) (lf 983068) (lf 6375530511) (lf 6375530511)) (node (lf 8338874188302428700867) (lf 9298185951520720978006) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 720658405899059222) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473723) (lf 7674737355146901635140) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 1135001672419835948) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 8117288045344570212364) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114734831) (lf 120958896275482) (lf 17114734831) (lf 17114734831))) (node (node (lf 783705509597364358) (lf 1135002771930857479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7583703081) (lf 113262180548666) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 990869989521309710) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 1153035864554209312) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825475609) (lf 125351037140999) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 9298239979323086733370) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832836817) (lf 81370168901652) (lf 14832836817) (lf 14832836817)) (node (lf 3326217) (lf 8117540266714912718896) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 963883575726948380) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 140747018821646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 7231844335302459260950) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227975) (lf 972886377472131142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335897) (lf 98965106622492) (lf 335897) (lf 335897)) (node (lf 130304812916909) (lf 8412634127599762243630) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232238784583) (lf 8117396131735627300876) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419363561) (lf 990910671452045338) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956877) (lf 13691297868) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 138552156323916) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 7674593210272011567118) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 1153022670682914852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 32437539397643) (lf 131949449314309) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341807) (lf 1135019264605880396) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 6789194534027151147028) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7969876246530466807864) (lf 3293463) (lf 3293463))) (node (node (lf 8412526040113757855876) (lf 1135024762163740700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 7674485122781442850828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1153022669743390742) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 1153049062452035672) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 783720901215895596) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 846759202713157644) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1153049058022850582) (lf 7315693645) (lf 7315693645))) (node (node (lf 5033287691) (lf 810742499852582956) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943850287122169870) (lf 1035923579860729902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 1153040261258608652) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974931) (lf 1153018272367902752) (lf 974931) (lf 974931))) (node (node (lf 945853788350218387) (lf 16912449541) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 14362280022) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 1153029266276384782) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529118) (lf 1153049059096592422) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4228128791) (lf 98961684070428) (lf 4228128791) (lf 4228128791)) (node (lf 175926021652528) (lf 1144031961552699476) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229092) (lf 8117450179329202356244) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 140751448539216) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 8412553061706957799468) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 936825693675929612) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 103365904564250) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 918829990421299246) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 8412553066105004310580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 7010438366023221690382) (lf 14027432137) (lf 14027432137)) (node (lf 8389599349) (lf 7674728328156437577760) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 1080976068271767559) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 17046683768) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718491165) (lf 6789077440436839301140) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050865) (lf 140750106263600) (lf 17249050865) (lf 17249050865))) (node (node (lf 10551960982613844508694) (lf 102262634922012) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 55531042021443) (lf 1080981566367072342) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 855766396733440022) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 112161863598126) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323533) (lf 6789140486433576091660) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 990896377800671258) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837190347636870) (lf 12080685108) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849709) (lf 126456320278586) (lf 132503030849709) (lf 132503030849709)) (node (lf 48933972369429) (lf 6493974567954688507918) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 990879885260718112) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780631) (lf 138547391594580) (lf 10805780631) (lf 10805780631)) (node (lf 104466222637226) (lf 927853681478058060) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832771233) (lf 6789122476433113088020) (lf 14832771233) (lf 14832771233)) (node (lf 3293453) (lf 140749300285488) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1135020364117164060) (lf 1351717) (lf 1351717)) (node (lf 47834057990211) (lf 140748629237798) (lf 47834057990211) (lf 47834057990211)) (node (lf 108807751488355205353373736) (lf 8560009908611962896406) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3457357) (lf 972891875030270032) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187975) (lf 102263507337244) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 927837186387722286) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 103363489021964) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856689) (lf 1044956066809085978) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 125358150811726) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 8117360104038119899150) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 140748494979108) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521691) (lf 138547391594616) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 113257751412814) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 792714904586289172) (lf 1859779) (lf 1859779)) (node (lf 3359007) (lf 1153030368606601272) (lf 3359007) (lf 3359007))) (node (node (lf 88859811084653856798556166) (lf 125352379449372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 5534689831825006821388) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 140750106050582) (lf 811051) (lf 811051)) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 102266124582956) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 7674521151578461880332) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 855771894291628058) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 837764097616855084) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 1144009971320422446) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 1153049057351761932) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 7969822190140798730272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 102263507550266) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 131956697071716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 8117504219226196017166) (lf 14564384921) (lf 14564384921)) (node (lf 115457101795695841518534718) (lf 7969822198936891752496) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6375858209) (lf 12482723868) (lf 6375858209) (lf 6375858209)) (node (lf 4765294659) (lf 1080990361923141716) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1153035863748902932) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 120958896291932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 7896134299634698403884) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947140) (lf 1044912086343434252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 140749299908634) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891648401540) (lf 1026916381478387758) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 98964100251700) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 8559964868217642598414) (lf 16174948553) (lf 16174948553)) (node (lf 8389566565) (lf 8560172043696106668064) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 1144026464464650316) (lf 1253401) (lf 1253401)) (node (lf 12416516248) (lf 927843785873408058) (lf 12416516248) (lf 12416516248)) (node (lf 2072797) (lf 1153003977911222292) (lf 2072797) (lf 2072797)) (node (lf 3416479) (lf 1153025970023153712) (lf 3416479) (lf 3416479))) (node (node (lf 270365) (lf 112155823800348) (lf 270365) (lf 270365)) (node (lf 97926090784102505085681668) (lf 9372026978707803340900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 990874387567820822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3547567) (lf 8560262135479863541828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 125356003328046) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 7231916387398939181068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 107758448312346) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288473615) (lf 98964972666932) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 139650460008506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51132995510293) (lf 7231844330904412749838) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 140748226543648) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 1080989262411497479) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 1144026463994544204) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755873) (lf 8117288049742616723476) (lf 17248755873) (lf 17248755873)) (node (lf 3178773) (lf 1044938479991849016) (lf 3178773) (lf 3178773))) (node (node (lf 99517413499043) (lf 131948912214044) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 140752723771472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 1153012774138593302) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244369) (lf 1153042464845299792) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1384581) (lf 117653515763719) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 95665565368366) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 8117450174931155845132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419314353) (lf 140753058463770) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14027071633) (lf 15301640199) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 138552290541646) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 8117396132835138928654) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 8560081975002093977638) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 18143888187405) (lf 94563637493788) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341883) (lf 963883578008715342) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 7231952420594004721684) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227941) (lf 990893079400251448) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 1135033558256893980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 6789068428839538032652) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 882787996645490710) (lf 1941707) (lf 1941707)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 125355869110316) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 8559964867118130970636) (lf 13893198019) (lf 13893198019)) (node (lf 16175177901) (lf 990879885126008858) (lf 16175177901) (lf 16175177901))) (node (node (lf 24740957921293) (lf 1026915279751708679) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155279) (lf 12080283700) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540220432) (lf 846758103335731214) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007219) (lf 936852087324147744) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 131956831289446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1802450) (lf 1153040261392826382) (lf 1802450) (lf 1802450)) (node (lf 140204310388927) (lf 1153022671488221232) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228079631) (lf 14362001436) (lf 4228079631) (lf 4228079631)) (node (lf 14161584323) (lf 138546787582036) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 990873288190951444) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 882809986878046270) (lf 3309881) (lf 3309881)))) (node (node (node (lf 303109) (lf 3473785) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 9371909854331165917228) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 846764700271378444) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 101161378447386) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301985295) (lf 1080959577006932014) (lf 5301985295) (lf 5301985295)) (node (lf 7583703087) (lf 9372026952319524274228) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 828740400520052750) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7969930276531855818784) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 113257751363591) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909034) (lf 963872582892437562) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6376054863) (lf 103364025335828) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 1153030368069730352) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 112158239719452) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 1135039055815180400) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 6493974572352735019030) (lf 66527500754985) (lf 66527500754985)) (node (lf 3260741) (lf 140750642462788) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598023) (lf 3539327) (lf 598023) (lf 598023)) (node (lf 103915460059277) (lf 138550143057966) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1153018271025725452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 990906273405468698) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 98964972961844) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 125358016593996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974726248130400518164) (lf 1153009475066789902) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 1153018272636338212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14564139161) (lf 1144039658604183652) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 9371972922318135263308) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752254075040) (lf 6493992585651732906004) (lf 140752254075040) (lf 140752254075040)) (node (lf 3326229) (lf 855785090578890808) (lf 3326229) (lf 3326229))) (node (node (lf 125906229502117) (lf 1026938369496236060) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 5460875833932270125068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992018976014504) (lf 1153018271696814102) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3424597) (lf 990910671586295896) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646737) (lf 131948911755271) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 7674737324360576057356) (lf 114912858267791) (lf 114912858267791)) (node (lf 8892402629997261095088) (lf 747685505382268960) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812111379) (lf 15436144742) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 15435874388) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108004270019068054) (lf 1044938477173276686) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347548) (lf 1153022670817132582) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164982626875818004) (lf 1144008871808172060) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 139650796044462) (lf 1035941172046774350) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132933) (lf 8560117993903508357140) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 990899682778251332) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 1144046255204073500) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8117234002149041668108) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153035863883120662) (lf 1859787) (lf 1859787)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 783720898799976492) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 6124994649384040972300) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1153042460952985622) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 139646432673799) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 9298185929530488422446) (lf 61026184060943) (lf 61026184060943)) (node (lf 936862535504150670) (lf 1153035863212032012) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958547) (lf 8117360113933724549152) (lf 958547) (lf 958547))) (node (node (lf 14161191059) (lf 983045) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 125358687682646) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 7305793436785970806798) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060609204256956) (lf 1153035864956862502) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 4228128795) (lf 1135002771930857500) (lf 4228128795) (lf 4228128795)) (node (lf 4228325409) (lf 1144027563506466894) (lf 4228325409) (lf 4228325409)) (node (lf 130307497435301) (lf 1044938477575929876) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506477) (lf 140750777450566) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 103363488464908) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 90166262005786) (lf 16980484269) (lf 16980484269))) (node (node (lf 81000834017446539126980612) (lf 1135001673023848492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 12080578612) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 5903633721598635327502) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 140750106132512) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 1035940073407561804) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8120639529) (lf 138554572243056) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556749) (lf 1153049057485979662) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204243271870) (lf 990895283926433840) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375858199) (lf 16912449564) (lf 6375858199) (lf 6375858199)) (node (lf 1613893) (lf 9371972927815693402198) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 792716001010728982) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522875) (lf 891820484667686980) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 720652912501719052) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 12617236506) (lf 16175194319) (lf 16175194319))) (node (node (lf 927820697673220230) (lf 1135002772669693998) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703057) (lf 12482936890) (lf 7583703057) (lf 7583703057)) (node (lf 1728707) (lf 78071634018318) (lf 1728707) (lf 1728707)) (node (lf 138554908639412) (lf 8117540257918819696672) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5972959257) (lf 131950321729620) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559979) (lf 1135009369001230394) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248788697) (lf 1044916484389945364) (lf 17248788697) (lf 17248788697)) (node (lf 3195149) (lf 1153040263674527792) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1026933971449659420) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 124804636852246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 7674566193072293806102) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 990900775981645894) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598041) (lf 229381) (lf 598041) (lf 598041)) (node (lf 130304007577741) (lf 918829989548884014) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 828739303558807564) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363505) (lf 118753564753946) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715087) (lf 13690830855) (lf 10805715087) (lf 10805715087)) (node (lf 3959840787) (lf 139651667968076) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 1153012773601722382) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 103365099634724) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644179) (lf 131949449314311) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1144026463994839116) (lf 516155) (lf 516155)) (node (lf 843875) (lf 846773496901402644) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 8117450199120411656248) (lf 3326231) (lf 3326231))) (node (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8117206980551277395980) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 891816090379272214) (lf 909411) (lf 909411)) (node (lf 3178841) (lf 140752253075548) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 9297942734051098345516) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 7010438364923710062604) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 792721498568917018) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033385995) (lf 11543085061) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122137102) (lf 9298239972726016966702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 990868890144440332) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 846777895753285664) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 16912523388) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 8117459183229922230286) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 846777896827027504) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375612439) (lf 1026919677798285340) (lf 6375612439) (lf 6375612439)) (node (lf 175926021652512) (lf 1035953265466703956) (lf 175926021652512) (lf 175926021652512)) (node (lf 8707908163813707907236) (lf 1153029266679037972) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227955) (lf 990910677894529112) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 9297996777246626889772) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 972854491231764492) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 972874282441244698) (lf 7584211047) (lf 7584211047))) (node (node (lf 918813498284261508) (lf 927837185984806917) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 8486340042399976734772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 7231799294908138962958) (lf 16174948557) (lf 16174948557)) (node (lf 8121131109) (lf 7969876233336327274528) (lf 8121131109) (lf 8121131109))) (node (node (lf 963853893275631750) (lf 112159112495180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416614568) (lf 139654889193596) (lf 12416614568) (lf 12416614568)) (node (lf 1567303803253391388) (lf 846759203250028564) (lf 1567303803253391388) (lf 1567303803253391388)) (node (lf 141304291885296) (lf 8117423173124600873008) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 10551960982613844508686) (lf 1135009369000722460) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 55530505183301) (lf 9298239994716249522262) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394278) (lf 882787994900316182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440961) (lf 1153035866970128452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 113261375242286) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 7231862344203410636812) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 104459913379866) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 12080021511) (lf 1187857) (lf 1187857)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133264076869) (lf 6789122473134578204686) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 8560280130087163756576) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393367) (lf 139646903238740) (lf 12416393367) (lf 12416393367)) (node (lf 103366643826858) (lf 9298086866831360507980) (lf 103366643826858) (lf 103366643826858)) (node (lf 17248788641) (lf 846764700808249364) (lf 17248788641) (lf 17248788641)) (node (lf 3326221) (lf 1153049059767681072) (lf 3326221) (lf 3326221))) (node (node (lf 55528894341157) (lf 1144027563506122780) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687948871) (lf 140748629434406) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 1153009475603660822) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 8560262142076933308496) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 1253511) (lf 1253511)) (node (lf 130304812884109) (lf 7896134300734210031662) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 140750105968652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347121) (lf 140752253059098) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456909) (lf 688135) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 126457662455886) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 792711606051405838) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 6789194543922755797030) (lf 1040507) (lf 1040507))) (node (node (lf 15944730714125) (lf 1144052852743716988) (lf 15944730714125) (lf 15944730714125)) (node (lf 1040447) (lf 1135020364117213262) (lf 1040447) (lf 1040447)) (node (lf 1859747) (lf 1153018271562596372) (lf 1859747) (lf 1859747)) (node (lf 3490079) (lf 936849883871707192) (lf 3490079) (lf 3490079))) (node (node (lf 10847144904496058220550) (lf 1135032458745249820) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047028807) (lf 666609712409772044) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8117423158830949711894) (lf 614443) (lf 614443)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 7969669056758351577100) (lf 13758980291) (lf 13758980291)) (node (lf 16175177957) (lf 882793492458504218) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 918828890909671468) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 102266661453876) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396716465226540220488) (lf 666610811921399822) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023669) (lf 8117396142730743578656) (lf 2023669) (lf 2023669))) (node (node (lf 83418980732527781374738436) (lf 1026922978548154426) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 15301804132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 936826794127523854) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953199) (lf 8117396151526836600880) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1812127759) (lf 13690830876) (lf 1812127759) (lf 1812127759)) (node (lf 5033730115) (lf 126451891093588) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 8117540251321749930004) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 1044956072446328924) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1144008871808499756) (lf 12550774955) (lf 12550774955)) (node (lf 100344827885064449117683724) (lf 140746883809292) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 103366441500698) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 1026916379263352839) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 1144013269855010868) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 1153003977508569102) (lf 16174948497) (lf 16174948497)) (node (lf 8389566549) (lf 1153029267484344352) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 1144026463994478599) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 9298086856935755857978) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980353229) (lf 720657306387431444) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 7674728336952530599984) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 963882476215304220) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 1135032458745413732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 82469680529430) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 1153040265016705092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 126455514972206) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 7674638245168773726220) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 140750642249754) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 98961684070407) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328744) (lf 113263388508236) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762974726248130400632900) (lf 8117288046444081840142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1153049058693939232) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 125353252028516) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021037) (lf 963882478497087564) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248690337) (lf 720657310548230164) (lf 17248690337) (lf 17248690337)) (node (lf 3195157) (lf 140750106329144) (lf 3195157) (lf 3195157))) (node (node (lf 125905692565667) (lf 8053751836) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 140751984681048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855486620552901755048) (lf 846773497035620374) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260753) (lf 1044949469739335760) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646725) (lf 125353251864604) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 1135002771931168814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 882782499087351820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 7674584212968361459744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 15435874309) (lf 14027202705) (lf 14027202705)) (node (lf 31339638579221) (lf 139651802185806) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 828740403070435342) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436586065756268) (lf 1153018272770555942) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 51129505521685) (lf 1026915279751708700) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523341871) (lf 9298122896727891165262) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 7969822183543728963604) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 140749837156408) (lf 3260709) (lf 3260709))) (node (node (lf 1035920284480454790) (lf 1144040757645852700) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973352521) (lf 846758103201513484) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 1153029266813255702) (lf 1941675) (lf 1941675)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 126455380754476) (lf 12416589993) (lf 12416589993)) (node (lf 1695947) (lf 1153003977374351372) (lf 1695947) (lf 1695947)) (node (lf 16980484325) (lf 87967238717466) (lf 16980484325) (lf 16980484325))) (node (node (lf 42333143965709) (lf 1035922481221517356) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458762415) (lf 117659824472116) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226540187664) (lf 8117234003248553295886) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 972880884343177248) (lf 2023651) (lf 2023651))) (node (node (lf 98966046916740) (lf 1144016568860000314) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 15436021862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1802442) (lf 990869989656068110) (lf 1802442) (lf 1802442)) (node (lf 140754603131118) (lf 882808892869345328) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 6375563279) (lf 15301640220) (lf 6375563279) (lf 6375563279)) (node (lf 13624729795) (lf 139646433427540) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1153042460818767892) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359035) (lf 936853182406590526) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 1080958476622889004) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 7231844329804901122060) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 140749836845082) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 95666438078510) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288703017) (lf 1135006070466347060) (lf 3288703017) (lf 3288703017)) (node (lf 5704933395) (lf 103363622682638) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 8117504229121800667168) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 1144027563976278094) (lf 2214797333) (lf 2214797333)) (node (lf 11585104751532957909018) (lf 9298122885732774887482) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604055) (lf 936830091722440724) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 8117504237917893689392) (lf 3227913) (lf 3227913))) (node (node (lf 3422855203) (lf 1135019264605519900) (lf 3422855203) (lf 3422855203)) (node (lf 918844288368394372) (lf 1144046255204139120) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 6789122477532624715798) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342661) (lf 1153049061109858372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 139646903238663) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 139649654702126) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7010591487311040937996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 114355518177306) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 98964099989511) (lf 3288604689) (lf 3288604689)) (node (lf 1080961228892078224) (lf 126457528238156) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1761367) (lf 846766899428884494) (lf 1761367) (lf 1761367)) (node (lf 66528440164409) (lf 846777896021721124) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1946378259) (lf 1144039658738401380) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198956) (lf 9298194953222417596492) (lf 138551150198956) (lf 138551150198956)) (node (lf 140752254009504) (lf 6789140490831622602772) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162391) (lf 8560145035292481929272) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 1035945568885194780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 5534662810227242549260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909421) (lf 846777895082197014) (lf 909421) (lf 909421)) (node (lf 3490133) (lf 1153042465382170712) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384601) (lf 8926461980) (lf 1384601) (lf 1384601)) (node (lf 26941189349415) (lf 9371909855430677545006) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 7969930265536739541004) (lf 131405666967695) (lf 131405666967695)) (node (lf 9445818464107209818288) (lf 1153012774809681952) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 16107044869) (lf 1812127763) (lf 1812127763)) (node (lf 11363716797751741415444) (lf 16107044948) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1108004270018969750) (lf 140750105985038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224719037) (lf 140750106181670) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164982626875817996) (lf 11677319196) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17047216314) (lf 9298194954321929224270) (lf 17047216314) (lf 17047216314)) (node (lf 130307766132901) (lf 1153022669609173012) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309863) (lf 107764756758596) (lf 3309863) (lf 3309863))) (node (node (lf 2751782949) (lf 138546787581980) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 666609716973174796) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 972859989193064470) (lf 1663147) (lf 1663147)) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 7895990184446622285868) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 6493929530858903093260) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1044917583902130198) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 139647037456412) (lf 1812045835) (lf 1812045835)) (node (lf 91276186993368266130636814) (lf 9371972905825460846638) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074416656526) (lf 8117540246923703418892) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958515) (lf 792721501656055840) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 1089656) (lf 12013723795) (lf 12013723795)) (node (lf 134702859493557) (lf 126458199326806) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865689) (lf 7674728318260832927758) (lf 66526426865689) (lf 66526426865689)) (node (lf 1139544861982818492) (lf 1153040263003439142) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6375612443) (lf 1144009971319816220) (lf 6375612443) (lf 6375612443)) (node (lf 4228259873) (lf 117655797940308) (lf 4228259873) (lf 4228259873)) (node (lf 134705543946405) (lf 140750106034196) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522861) (lf 990906279848018000) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 7527109346167288709164) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 882782497342177292) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 91265773649946) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 1144008872278605868) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 138550545711156) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948559) (lf 6789077437138304417806) (lf 16174948559) (lf 16174948559)) (node (lf 1108019663920054450) (lf 855771896439357472) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 118207768879251) (lf 1035940073541779532) (lf 118207768879251) (lf 118207768879251)) (node (lf 8120639513) (lf 139654083887216) (lf 8120639513) (lf 8120639513)) (node (lf 51132995575837) (lf 675621309711040532) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249067261) (lf 103365904941104) (lf 17249067261) (lf 17249067261))) (node (node (lf 6375858191) (lf 17046683676) (lf 6375858191) (lf 6375858191)) (node (lf 46734412128323) (lf 9298194958719975735382) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143297191) (lf 828744798566563862) (lf 131407143297191) (lf 131407143297191)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9371756733043346669614) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8560009903114404757516) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194287) (lf 127555966140442) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91882494582086001678942224) (lf 117660227125306) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 1044913185855062030) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 972865486751203360) (lf 2023543) (lf 2023543))) (node (node (lf 5973155865) (lf 8926462036) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844221098) (lf 7896134317226884448332) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832836769) (lf 140747420680212) (lf 14832836769) (lf 14832836769)) (node (lf 3244301) (lf 990888681353740336) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1080977167783411740) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 87967574769696) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 8117288050842128351254) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 140750776680518) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598057) (lf 1089564) (lf 598057) (lf 598057)) (node (lf 103915460010125) (lf 9298077843139431333934) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1153022669072302092) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419347177) (lf 140751984590874) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11879456911) (lf 13825515598) (lf 11879456911) (lf 11879456911)) (node (lf 11289668610479358230546) (lf 13825114190) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 103367511432038939215151174) (lf 6789194530728616263694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466033208) (lf 140750106165284) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888236565) (lf 1135039056419192944) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 7674638249566820237332) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 882806688343162936) (lf 3391773) (lf 3391773))) (node (node (lf 56628003266595) (lf 1035953265466703900) (lf 56628003266595) (lf 56628003266595)) (node (lf 4899528773) (lf 639588119208902668) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 972880883672088598) (lf 909387) (lf 909387)) (node (lf 3211609) (lf 1153049062720471132) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548871) (lf 3211625) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 9371729710346070769708) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 7231799293808627335180) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 828750296124751898) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 11543814188) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510375) (lf 9372026949020989390894) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434573) (lf 1153042460281896972) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 7010591498306157215776) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 16912449543) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460757) (lf 139652339056726) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691900403601361141784) (lf 891790797853736974) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 14093884496544902398014) (lf 7010591507102250238000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228128783) (lf 1135006070465789980) (lf 4228128783) (lf 4228128783)) (node (lf 175926021586976) (lf 125352379449428) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003056068993060733092) (lf 8117504222524730900500) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375413) (lf 118759873036376) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 918828890037256236) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 990868890009681932) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523751535) (lf 990888681219162138) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046280383705464964) (lf 927837189676056622) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 9297996781644673400884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 8117243010447808053262) (lf 14027432081) (lf 14027432081)) (node (lf 8121131093) (lf 8117450185926272122912) (lf 8121131093) (lf 8121131093))) (node (node (lf 117657945956486) (lf 1135019265209892940) (lf 117657945956486) (lf 117657945956486)) (node (lf 12416614552) (lf 8412634134196832010298) (lf 12416614552) (lf 12416614552)) (node (lf 1567320846287667228) (lf 8117243013746342936596) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3162371) (lf 855780692532379696) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613844475918) (lf 1144016568389681180) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 55531042054213) (lf 9372026971011221946454) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 891795194289274902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473729) (lf 8117540277710028996676) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 11677630510) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 6789194529629104635916) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718415) (lf 140750239547418) (lf 17114718415) (lf 17114718415))) (node (node (lf 1140973581) (lf 837768495663366196) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849681) (lf 12483231802) (lf 132503030849681) (lf 132503030849681)) (node (lf 51133264076821) (lf 846764700405596174) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 1153042461624074272) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877015) (lf 1026938369496236039) (lf 14563877015) (lf 14563877015)) (node (lf 104466155454634) (lf 112158239785036) (lf 104466155454634) (lf 104466155454634)) (node (lf 17248755921) (lf 7674566191972782178324) (lf 17248755921) (lf 17248755921)) (node (lf 3162383) (lf 990895284463304760) (lf 3162383) (lf 3162383))) (node (node (lf 88253503491431971867082756) (lf 117653516222492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98530627489893313900199942) (lf 124807187660848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 738672808569372694) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457359) (lf 1153040265822011472) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 113254932381703) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 8412643134799017001006) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364581849158054887438) (lf 855760901323079692) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507057660081) (lf 127550328913946) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 131955220676686) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1153018271159943182) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 846773498109362214) (lf 1007675) (lf 1007675))) (node (node (lf 51129237069845) (lf 11543085084) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 1144027563506171982) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 846777894947979284) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 8117540271112959230008) (lf 3178789) (lf 3178789))) (node (node (lf 127005338427555) (lf 1144039658134208540) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 5903624713299868942348) (lf 5436416069) (lf 5436416069)) (node (lf 109412288176133264657432618) (lf 855766398881218582) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3244381)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 11879653541) (lf 11543412780) (lf 11879653541) (lf 11879653541)) (node (lf 1679563) (lf 8117243009348296425484) (lf 1679563) (lf 1679563)) (node (lf 16980517101) (lf 936836688792256538) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 918828887084204039) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 112162266251316) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 5903624714399380570126) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007267) (lf 828750298675085344) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 138553766936676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832787659) (lf 1153035863346249742) (lf 14832787659) (lf 14832787659)) (node (lf 141304358953151) (lf 828759094768107568) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4228079639) (lf 13825064988) (lf 4228079639) (lf 4228079639)) (node (lf 13356277955) (lf 1144040757645852756) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 972858889681436692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 17181409374) (lf 3211577) (lf 3211577)))) (node (node (node (lf 106501) (lf 3424633) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 963864886311043116) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 6493974566855176880140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 855785088431357978) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301739535) (lf 1026916381612605486) (lf 5301739535) (lf 5301739535)) (node (lf 62125695688749) (lf 8412679166894570913844) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855378520966094717072) (lf 720654007852548110) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566517) (lf 7674737335355692335136) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 113258623828046) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 102262635135034) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 792714901499101204) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 8117450194722365145136) (lf 3383707) (lf 3383707))) (node (node (lf 10805772432) (lf 1026932871938015260) (lf 10805772432) (lf 10805772432)) (node (lf 97926681115941660810297348) (lf 9372026979807314968678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1044917583901573142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 990899676470018116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 131953073193006) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 8117360102938608271372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 108857959956506) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 8855234388183685070992) (lf 13690896460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400632852) (lf 720654012013346830) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 846773497975144484) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 125352379449351) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971885) (lf 9298122895628379537484) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752254075088) (lf 8560009907512451268628) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227925) (lf 7969849224932702535736) (lf 3227925) (lf 3227925))) (node (node (lf 125905692598437) (lf 138546787287068) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 140753058463843) (lf 127008023060679) (lf 127008023060679)) (node (lf 1049465172316979368) (lf 8117360108436166410262) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342673) (lf 140751447769168) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1253521) (lf 126450682527751) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 8412679163596036030510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 8560172032700990390284) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464107210014928) (lf 1153011675298037792) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1204243) (lf 15436128358) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 14362001492) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068102) (lf 1153022669206519822) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1711436586065756252) (lf 828753597209968678) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 51129505521677) (lf 1080958476085461020) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551866543) (lf 9371909873022863589454) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 8117396136133673811988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 1153049060304551992) (lf 3309861) (lf 3309861))) (node (node (lf 1035923583082487942) (lf 131949449314332) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047094345) (lf 7674512144379207122956) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 891795195900248086) (lf 1958091) (lf 1958091)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 131952938975276) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 720652908340920332) (lf 13893197963) (lf 13893197963)) (node (lf 15906676941) (lf 1044923081459761178) (lf 15906676941) (lf 15906676941))) (node (node (lf 42334217805837) (lf 1080958477495304236) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 125356405981236) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 666610816484802574) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023635) (lf 990895282852692000) (lf 2023635) (lf 2023635))) (node (node (lf 98966248267908) (lf 112159112200268) (lf 98966248267908) (lf 98966248267908)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (node (lf 14765670602) (lf 1153042460416114702) (lf 14765670602) (lf 14765670602)) (node (lf 1153061708850118846) (lf 891816092124102704) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 6375858203) (lf 15435874332) (lf 6375858203) (lf 6375858203)) (node (lf 14161600707) (lf 1144052852273938516) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 140747421237268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391803) (lf 990896377935134782) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 9298239971626505338924) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 7674566187574735667212) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 114361826410522) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198713999) (lf 1135002771930857477) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288702993) (lf 1144013269855305780) (lf 3288702993) (lf 3288702993)) (node (lf 1761491) (lf 855761998686928910) (lf 1761491) (lf 1761491)) (node (lf 16980549861) (lf 936836689732173856) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 1144027563506122759) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957843482) (lf 8486529196882861523002) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8523604047) (lf 972858889278275604) (lf 8523604047) (lf 8523604047)) (node (lf 3260681) (lf 936845485825196080) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 1144026463994478620) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 140747018625038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 846764700942467094) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 8117504250012521594950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 98964972404764) (lf 335889) (lf 335889)) (node (lf 130304007577765) (lf 8412553062806469427246) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 7231952416195958210572) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 1044949469739221018) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 131955086458956) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7674584203072756809742) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528305946681) (lf 7231952429390097743908) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 126452763656294) (lf 3959660571) (lf 3959660571)) (node (lf 138551150149804) (lf 9371981929517390020684) (lf 138551150149804) (lf 138551150149804)) (node (lf 140751985574048) (lf 1153011674492731412) (lf 140751985574048) (lf 140751985574048)) (node (lf 3211543) (lf 1153025970560024632) (lf 3211543) (lf 3211543))) (node (node (lf 8412490009117514285188) (lf 1080981565829988380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 639588114645499916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 8117396137233185439766) (lf 893027) (lf 893027)) (node (lf 3359063) (lf 1044953867785846872) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646745) (lf 138547391594524) (lf 1646745) (lf 1646745)) (node (lf 26941189349391) (lf 8486529190285791756334) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 8117504218126684389388) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445818464106941382832) (lf 6789194540624220913696) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3422773267) (lf 16107217008) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740197) (lf 983124) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108003719927611542) (lf 7305766415188206534670) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304224653501) (lf 855775194974240806) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164982626875768844) (lf 963865983540641820) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 139650796044462) (lf 9371981930616901648462) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705812644037) (lf 936852086518841364) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326247) (lf 140750643232836) (lf 3326247) (lf 3326247))) (node (node (lf 3288670247) (lf 139646433427484) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 8559955859918876213260) (lf 14564270279) (lf 14564270279)) (node (lf 1071986468854513834) (lf 8560262110191096102934) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3424613))))) (node (node (node (node (node (lf 90119) (lf 3408231) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 8412499018511429255212) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 6789077436038792790028) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 140747555454998) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 783720902088310828) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 8855473078959908634670) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 972854491634925580) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974947) (lf 8560081971703559094304) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 983047) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 131955757547606) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691760790363645214744) (lf 882783598598979598) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 140748629196838) (lf 2089087) (lf 2089087))) (node (node (lf 2214780943) (lf 12080021532) (lf 2214780943) (lf 2214780943)) (node (lf 3825606689) (lf 1135024762163740756) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229124) (lf 855765299369590804) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457327) (lf 114361826525264) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 837764094328520748) (lf 3959791659) (lf 3959791659)) (node (lf 51132458688525) (lf 891789696731136012) (lf 51132458688525) (lf 51132458688525)) (node (lf 9298240007367613317292) (lf 828759092217905178) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552868493) (lf 11678031918) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458745999) (lf 139650057355316) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 846759202847375374) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 1153025968949411872) (lf 2007157) (lf 2007157))) (node (node (lf 83573018345606) (lf 1080976069681348684) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511308765289616048152) (lf 16912449656) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725718556701) (lf 5903633724897170210836) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249067249) (lf 1044938479454978096) (lf 17249067249) (lf 17249067249))) (node (node (lf 10551816850932691550222) (lf 1026922976333217820) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 55530505150531) (lf 9371981935014948159574) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 103364159553558) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375425) (lf 936856480941473860) (lf 3375425) (lf 3375425)))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 11068262641749675245580) (lf 102266258800686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301325) (lf 1153009474932572172) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718439) (lf 17181409306) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837190414786694) (lf 12080021509) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318524526761) (lf 125356808634426) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972369477) (lf 140747018027022) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523817079) (lf 1153040262600785952) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 8053751815) (lf 10268893333) (lf 10268893333)) (node (lf 104466222637234) (lf 8486430127586663841868) (lf 104466222637234) (lf 104466222637234)) (node (lf 17248788689) (lf 6493974571253223391252) (lf 17248788689) (lf 17248788689)) (node (lf 3260685) (lf 1153042462697816112) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 113257751363612) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47834058006599) (lf 124805307940896) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 720658410059857942) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375437) (lf 1153049061244076102) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605869320014184452) (lf 229383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 9371864819434403758126) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 990895281510514700) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057856721) (lf 120952588042266) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940559) (lf 13825064967) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 117661569302606) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 846773496498749454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496542763149099064) (lf 1153040262869221412) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236557) (lf 1144046255673950320) (lf 18143888236557) (lf 18143888236557)) (node (lf 516143) (lf 1080977167783460942) (lf 516143) (lf 516143)) (node (lf 1892579) (lf 8117360107336654782484) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 1153029269094957112) (lf 3490077) (lf 3490077))) (node (node (lf 10846892702916925472774) (lf 1080989262411497500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436416071) (lf 1152999579327774732) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 103364160110614) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 140753058463838) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3260777) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 98967589650476) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 7305586270103599759372) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 103364830691354) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 11543085063) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155307) (lf 1135002771931463726) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523155985) (lf 140746884366348) (lf 44535523155985) (lf 44535523155985)) (node (lf 679987) (lf 7674674284960909033504) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 17046741118) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 126459138850916) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384969) (lf 1153030365788028942) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544365527102) (lf 7674674293757002055728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375612431) (lf 1144013269854748700) (lf 6375612431) (lf 6375612431)) (node (lf 175925618933792) (lf 1144039658134208596) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 936830092662407188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391797) (lf 140751985410136) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 9371864818334892130348) (lf 11745468587) (lf 11745468587)) (node (lf 51132458639373) (lf 76972122390540) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 96763331870746) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891447050372) (lf 1026916379263352837) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 9371864822732938641460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579089) (lf 675618015739559950) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121131061) (lf 882793494203629600) (lf 8121131061) (lf 8121131061))) (node (node (lf 117657878806662) (lf 1144026463994478597) (lf 117657878806662) (lf 117657878806662)) (node (lf 101716906541208) (lf 9298077849736501100602) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810637) (lf 675621314274443284) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 8560145030894435418160) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 927853678659469340) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 1135024762164019286) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 936831191234068502) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 972885277960503364) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 97318390292645) (lf 117659421818926) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 846773496364531724) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718383) (lf 990899676335603738) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 132503030833297) (lf 138550948364346) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 7010483402019495477262) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1044923081460269088) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780629) (lf 1080989263820882020) (lf 10805780629) (lf 10805780629)) (node (lf 103916399665325) (lf 1135019264605585484) (lf 103916399665325) (lf 103916399665325)) (node (lf 14564335777) (lf 7969714097152671875092) (lf 14564335777) (lf 14564335777)) (node (lf 3244303) (lf 103366441812024) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 125351037141020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 140752723509296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 747680007824130070) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211601) (lf 990906273539784784) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1253509) (lf 8926167068) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 9298086850338686091310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 7969876222341210996748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419314385) (lf 17180639258) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11879587985) (lf 15301910628) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 13825409102) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 846777894545326094) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 792724800190939174) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 837764092583575580) (lf 51129237069837) (lf 51129237069837)) (node (lf 69823216705583) (lf 8486466157483194499150) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 7010591491709087449108) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 1153040264211398712) (lf 3195173) (lf 3195173))) (node (node (lf 783718705347707014) (lf 126451891093532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973286981) (lf 6493920523659648335884) (lf 5973286981) (lf 5973286981)) (node (lf 1958125) (lf 1153025968278323222) (lf 1958125) (lf 1958125)) (lf 3342685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 117659287601196) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 675616916227932172) (lf 13758980235) (lf 13758980235)) (node (lf 16175177933) (lf 972865486348091418) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 1026915281966759980) (lf 1155085) (lf 1155085)) (node (lf 131403519221927) (lf 113261777895476) (lf 131403519221927) (lf 131403519221927)) (node (lf 101553901283135817486237712) (lf 6789068429939049660430) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1153022670414479392) (lf 2007251) (lf 2007251))) (node (node (lf 83572884127876) (lf 102263507845178) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 139653278580836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14765670602) (lf 972855591146553358) (lf 14765670602) (lf 14765670602)) (node (lf 141304358887615) (lf 8560118009296671146032) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6375563287) (lf 688156) (lf 6375563287) (lf 6375563287)) (node (lf 13624713411) (lf 1144046255204073556) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1153040261795479572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 140753059151976) (lf 3277113) (lf 3277113)))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 9298122878036193493036) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 6789122472035066576908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 990893079265738778) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723147) (lf 1035923580733145134) (lf 5301723147) (lf 5301723147)) (node (lf 3288719377) (lf 9371909858729212428340) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 792711602964217870) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 8560181050895361425440) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 1080977169192976462) (lf 3825410071) (lf 3825410071)) (node (lf 34638576050203) (lf 1144016568389894202) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418639) (lf 828743699054936084) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178761) (lf 1153029268558086192) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1080976068271767580) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 1135033558257041510) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 140747554897942) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 1153042464039993412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204807) (lf 3506559) (lf 204807) (lf 204807)) (node (lf 95119232770189) (lf 11677925422) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 792710506539778060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 972891874627551258) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1080962875541815348) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 117661435084876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726246480931749908) (lf 8560009904213916385294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 7010555471708161441828) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 103916332548268) (lf 9371909871923351961676) (lf 103916332548268) (lf 103916332548268)) (node (lf 120960776274080) (lf 1153009475469443092) (lf 120960776274080) (lf 120960776274080)) (node (lf 3277077) (lf 8117423177522647384120) (lf 3277077) (lf 3277077))) (node (node (lf 125906229469349) (lf 139646433132572) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 140753059471464) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110232232) (lf 792716004097916950) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375445) (lf 1153049061915164752) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1384593) (lf 131950321729564) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 8486466139891008454702) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858300559) (lf 1153029266142167052) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818464107210014896) (lf 6494001599448057430048) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1543675923) (lf 15435874311) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 15301640276) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 972895731106496662) (lf 103363623239694) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1711436586065690716) (lf 8560118003799113007142) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 51129237020685) (lf 94566053412892) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819316910) (lf 9371972923417646891086) (lf 12819316910) (lf 12819316910)) (node (lf 107598678076771388835266596) (lf 828743701605318676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 104466221875262) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583015338118) (lf 1135039055815114780) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 7969660049559096819724) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 936831192174034966) (lf 1958059) (lf 1958059)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 11543707692) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 792710503452590092) (lf 1663171) (lf 1663171)) (node (lf 15906676909) (lf 140748226035738) (lf 15906676909) (lf 15906676909))) (node (node (lf 80999653353768227677749252) (lf 1080958476085460999) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 126455917625396) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 1153002877996924942) (lf 14027448525) (lf 14027448525)) (node (lf 2023603) (lf 103364831199264) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1237015) (lf 1237015)) (node (lf 8120639541) (lf 139653412798566) (lf 8120639541) (lf 8120639541)) (node (lf 1720522) (lf 1044913185855619086) (lf 1720522) (lf 1720522)) (node (lf 140754603131070) (lf 936852088397889584) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 4228046863) (lf 16107044892) (lf 4228046863) (lf 4228046863)) (node (lf 14161633475) (lf 1026938370838528086) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 1153049057888632852) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440955) (lf 140750239809598) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 9372026947921477763116) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 7969714092754625363980) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 118759872987162) (lf 16175194343) (lf 16175194343))) (node (node (lf 113811198697611) (lf 1135002772535476270) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703085) (lf 112162668904506) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 882783596853805070) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 8560226086891635212320) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972893717) (lf 117656670355540) (lf 5972893717) (lf 5972893717)) (node (lf 11585104749883086422042) (lf 8855464078357723643962) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1576329145188270158) (lf 990873288056193044) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3293449) (lf 1153035865627951152) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 113255335444508) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 140752723230734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 7010483406417541988374) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 1153035867104346182) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 98959536390151) (lf 598033) (lf 598033)) (node (lf 103915728511117) (lf 9297996778346138517550) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523139655) (lf 7674674273965792755724) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312604388730732592) (lf 140751447654426) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 12483338298) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 13691191372) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 1153011674090078222) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 8117396144929766834212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 32437539397651) (lf 1135033558861054054) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 9372026965513663807564) (lf 1564735) (lf 1564735)) (node (lf 1153042465383121056) (lf 6494001592850987663380) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3277079) (lf 7674728341350577111096) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 117655797940252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 5903597691702104670220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1007725) (lf 828744801116946454) (lf 1007725) (lf 1007725)) (node (lf 3424599) (lf 140751984640088) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646761) (lf 138547525812252) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 8855464071760653877294) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 936825694615896076) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818463007429755056) (lf 846773497706709024) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995749) (lf 16912449620) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 855762000834707470) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 1153030367398641702) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214813719) (lf 1026916379263352860) (lf 2214813719) (lf 2214813719)) (node (lf 17047216302) (lf 9372026966613175435342) (lf 17047216302) (lf 17047216302)) (node (lf 134705812644005) (lf 990895282047385620) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375405) (lf 972886383780364358) (lf 3375405) (lf 3375405))) (node (node (lf 3825541159) (lf 1144052852273938460) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 1153002877862707212) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 1153040261929697302) (lf 7584194661) (lf 7584194661)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p26930 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d440546558caa202e15c8a528cab0ae43648fd70caa04b47048bd50d52293c89b84ff0dc220e4411880b0b2a138c7f35137a266293a781cf090cae3c0a89acd23030239c2898c5d7226144ce7048fe109be3f9a898d12f164e2c8c7a585b5163944be59182b914b128f67a58f430dbe3c62505ca3d05720afc5054a3d95160acc51e4bb9951e0ae45dc512d890e12141cd83dc897f12fc2608032a2573a8c7a983871e5118ce3198596a253039c23b912688eb11d480f5127812a030a892c04f00a60aaa891c53d0a762dca890c4150a3d447e30581cb0491393e7b983871da11226015841d09110e861fe8403074136260b2817118593256321841109092f7e65a8bdf02d63252668ccd11b82064c7094cd39c3237140c98cd298e33624727816b18e1418e32184a10cf51e6e37490628de71ba437947358e6a1e6a88ec6b10c0e41723c0c8230f01446e7728d8505ea3d4a88cce0b1a8e05ac61a51178c86129424351159fea0e2a37ac6e90de94006114900084a309442fe51139aae311c0b58e1ea0af190c252867a8de71bcc426d05710991f3641187cca223444461c816b1c1d44460b281711845418e831879aa127212c39983888fff1ba484986f285ef0b7c17b479385ee1ffc4118792a21f00f402082c9045e09c2812d0250d2143d687a8066a21b190c2528674a2170b241ae5109807a010433b85f704e1441e31f85aaa20b3dd4770856f1ecd440e80e87a6a203208c3ff50ff8c66165239dc82f0e76019a4adc49b12b6019a87ec7fd106e21123adc83b0eb520a642188290d2143ee3f28753907a1d4a87cc3ef0a1943de033809f21eb1d0c39c50f3829a049a244c3dd091120ae41b882b0d211e3e421878e8fcf20bc3f3474d90761d32878c7cf0e8720f43a150ef82ae03bc04050ed81e20202875c3a309a543a6286873d80ce1cf43f4495b8e7620bc3e84771905e1dc24acc95912b60202873cff50711439616486450559438e09b814509cd438625e839d07b1435634e8516a0e3146c28c85f521a9204e867851d0bfa13142618235046200ca37bc60f0ded1c76327871c8fbf20dc3ef45ed8bda196483888128f471ec43d150df9046202a86ec2b305112136426879b0e171bac385868b0671436e2f88516a1b3407441f50d78a3e435634e87228b33158c2cc50d38d9a18cc38450d181ca030a867c5f90d421472866c3cb0b29086e10d8332a19702741d78436a1930acc1c650c788221142862c4050101430e39e80668f331fd43cc50c186ea1c8285fc5a30ba91cd639a877ea17b185c33a50bb82ce092a85cc62d0e11205e40b85eca16f190438d50b58c32106c84a50b38daa1c6a858c3cb1f8942be37486cf0e19421635182ed05de2106842851e8e631cc442050ad891a1972855c23906ea193c391869f069942a611c83750c9e0d14853c69f0e451c3e375870ea14b18e438750a38c821c82850c84110861ea284fc643208542761a682d78d461462169c2d700ee0b4a84dc6e90ded42662fa8ffaa12f1acc27dc60d0de113de27d869d09ed425632185fc8de31bac3789093a0ca424637586cd0c661c2a847c41120dd2ac63598ab08e3b0dd438e508d842608342c4508b8e6a204c2f650898df2421e2f6883f109e204a842c421083e00ca209c417082600ca841c3530c4609ba840c2bf0cb541fe4048852a0fb1b3c29b8708a0f7211c3e4c8230f9141e6302848d081e027421a50778cb641d64208843103941ce7f9881aa0e3213c40d506f8c4a410a836c62d20d71bac38550698aca1af430d8588a0cf159430f9042a0cb415c42650638e6a20fc3794809906e2022830c225056a0a1a2ccc3cb0b31417e300905d8dd21bca82dc4b909c91c263758708a0b3148428b5057909e20fa3c3c8230f0d04a606480c7004e01d4094505580ce1e5c39ec8190e7916761ca83da852f014c2ce829703e10c6e020820d0382077a188c3110d320c6a149c053041e0a4c0f75053897a1462080c10302021a92828c2e7068940e62d183ff2071413e2b385a50bf941360e081dd03b6412e3608314a09307040ee5047862a0c4436082190ba9411602a839b08220f62821c2330bf9410632484110bf940e60299038a07f0ddc327837aa07b08bc312903b882a17f281cc1f300620f7281bc155036940d602a83ff010140ce76986571d81205605480ab0c4a09ba054c03d0151201e2f68597102a210c4035031907a1dba817c20d00a607040f9502d80a6083c0fa40018022001c0008067079a1cdc3dec83b0f791c0e30d86bd0e0540ae2048080a053409c37c883f0e6a1e6c41383390bd21a42813c5dd0bc21a4419c9025905620dc3cf502381fe046a810c4bd1ffa147c80fc41f07b54076427879aa03708f411f8feb9fd6147a80cc5650b0d405e2f98704a02b105428e50138d2e1472808c6eb06e20574807c2270679403642c87af871a1cce39987aea01712f4804c41b0a2d401e20d851ea00b1ad430786f2a00721443cec8430f39400616f83389fff10142eb4ffd88363fee25e851e865b1bac31d82250e1617b4428884310290cae196807b06553fe6354860d0de53fde159863b06d20e243858ff58f4e3fce427884c9fe31474351834a9fdf02740bd4fed897a145a7f5c4c3098a00ca7f4c39b07c1174603a807b05b5173e2e7807f0ba1) (q (ReplayFast.packedGroup 6 0x1c6a08cc119120240e636a9029a1321c6a810c6e9045242227fbca550e36193457680b91a42031c06480e3004e3b440938d0d9cde05fc70349018232295458c8b2506e63fdc29e8aed083612f428b85210a6214bc57d8b23212e2b72260c4f709ea13040934587875e15ca08cc1191a1a2c1c480853b0a722c94576864d225a106c07285869a1b04648138b2116323fdc7f385b31622408458c8b210b662c44813902d1632343478386930b2640644218fc4a04f08742eb50218c3e0b4a807c7df09c934365838a5516321c6c32683df15da0f2c05c8d0d200303940634ff794aa1dbe3b78b24890717d424141199202046429885130aa936262e78b110b663f9a427cf730dbe3f7a421c39507b920f6326871a9077075439748378a021b8241ac5310e0120be37490288913013c89d402180421222416c0412099205601e88148bbf177c81348278dd63fda411c6d12199208602a90208c67158c319481982e6362240bc6ed200120462b190fe901f1bb480746f78dd21bda194c14b06512016318906082530144094411d807a047219ec6ed067915ce2b08572822300dc08845958ac616520e7c039039d073601c81cc876700ec1d943b180760ec21dac03b0769028e01a80a2813f00d404f40a1806a0282091c0490245045601b81148177011c05d41e9809607a20f5c04b03d5079e02581e6876f00ec1db4113806e044a1e7c04d079d0f4602683d0879b01341e643d3809a0f4a386c6eb0e19165e2b185968ecb210c3b247fb90861fea39fc84f0e7d1fde42788048fbb213c3ee4769909e1da23dcc8190f711de640c87788ee720643b9474790321d1a3e9c819101d1f0e40c87d28f8320643e142e5905e0b923dbc82f0f6d1d5641787548f6320bc3e047858f621e123f0c7f70fc11f6e3fb87da8f971fdc3e5476b8fee1daa3b3c7f70ecd1ff641188168feb208c41047f1906e20d23c8c8370f211f6641b87d88fdf20dc3fe47a58f4a1fba3ddc7a50f751fae3d287ea8fab1e943ea47c58f4a1f123dac7f510211e263fa87888ef71fd43bd47758fea1dd200bc83d002d1e2e41e87b483ab20ec0ea477790761fc23a0c83b0eed1a4641686908e7f209c34842e58f160b92033c74100cd1ce639f80668e6f1ce4033472f8e6e019a00bc72f002d408e1d786090d6e10dc04b8275039215da80fc6eb21490ce6376833886771bb419d433f8dda0cfa37cc6e90df13fe63748ff88e231bac38845758ac215d22bbc5610aed401602a901e88eb015423a4fe9809e449a1d0c56907413f1e02890f29e73013c8684f318ace441a64ac4a119293c2630b90629e0b01548704ef9845e4392773c64f21810a5e10782969cf71594846459d80aa167273ac2332105374631c907c97ab08348244a3d842640e20f7c05303dd07c602981f083e7014c0f941f780a607da1eec05507b90f8602a83e087b701541ed43d980aa0f621efc05507bd15ae02a8fe883eb014c0fa41dd80820772057c03d015d02ae01e80aa838f15ac0e3411b807e046a08bc03f022d031602780c48193013c06445ad8ace16b2405c03f204504ae028812a825f0144097412d80a204b2063c04f018d030602780c08187013c06140ad807a02b2058c03d0161049e02881268e5b00fc08e45898aca16222c6c5650b1916ae2b385aa8b53159c2d441db8082076a0f0c04103c1077e02081de877b010c1de43bb80860eea1e0c04307810efe02183be8787010c1e146558dd240122c5c5650b15163e2b2858e8443013c89441218c32443a08cc12d16322c1c52a81190bde17c432a8b210e5a0f7c5768221079601dc79c81f502423bfa396cb2114aa04b4896848107ba00ac01880c103ee038c39681211e051cb67838e7b0316374232ac655044217c42f785868cab01dc32a85d71e95161e89685870901195603b865482330464583872d164a14ec52a876f86e60dfc7cf472d960e2c6432683df15da14e485841e58c1a2b7208cc11916322c1c52a8b2311fa04b459081e50d5201dc39685cf0aca088489d912c8e5b1b4431b856317ae3d2c704913b1a4609fc784859703ee2014018884f07ba20c47e384e10dc1088652a8b0716320f7c57680c701720f2c68741d58e5a005a08cc1d5160e23f459081e50a262c642d98b110aca23f411086df1e0a40bc0fb908d1dce00b4360811915420bd46cb42219ede140457d41d5963229540f185af11fa2c840f2880b0b66088458881d5056628722c3c0c100560f720f2c5d72262161c04081e51642175c40541e59642195409681f514aa048477c86df0a263c12090cb190b662c442db8b070412032c2c9827f03ca28f473a876f028204846e5476f91fe23ec0338739107a1dbc5ea4e7581c6343c89683de97ab23ec1598387063e073450e8aa103b239d251ecde119ea038c74b818b1ee519560fa85d714aa3dd4784827f1a46038c1c38ed28b0f195452b8b1b05723d2c2d88b130aca07d477985931e720f7c1ee8367006210641ca8f310bfa161c2c583770d8208cc0ed465583ea19545ea8a3d02ae0534781ce891bb205fc7184bd580ea3c0c89e8bd5029204bc7698027018244d289ec5b50cae294c5e8827f1a2a44ee0608093227302542fe4bd59c122f540ab8ed302fe39c289bc06702221d4c39c4bd5857244da32ac6551017144c51e46558caa) (ReplayFast.packedGroup 6 0x20fc7f986930a86161c3148b250a7a14ec5768b0709ea0f5c58c836b212118a64cf85430a962bec34b912115ba148c359860d0df2212c399884722021a4c5908bc503620e2c18f8aa10d822c441d785730b5e16cc36f8b191d56191c1e083950b51161e2a3869722422b7429186b30c1a1be441f8ff3108a1f7c2c38b251642434c58c86c70e1218a431c8aed083612041e283d722862c1a2c3c99f0a86152c34b912115ba148c359860d0df2212c399884722021a4c5908bc503620e2c762831f0dbe2a8436085871621079657d8b2303ca44ec36d9053160e14e45768acb8836146a133c2670bf91b6e36d90f31d911b6e08c8b210aa23f642809053160d13a60a4812683cb2c8c57d86b30dd20464290854b0a8e14bc0f2854315ba267c4238845107e2124425860d0f921da43b387330e5606c43ef87d916421b6c5658aed0836193424083c51ffa2c1c25c86cb0a0213a475c84d3032e10ac0bd4acb836214e458384bd0daa13e408f8bc507160c7c5508bc702ba147c56585f922a12f1e207817b034e02742328a1d22d210c25e2c35f06ce1c8c3278a548db73b145e38bc50a022c1c25e86d509f21a9416e8105024e052c0a38e951aa61b6c264882aa28712e48a1516b8ea61cda8b4c3a3075e2c448b3c1d922cb187c2c750119596404450e516386a21c128b0c4b909a50d161198344a2a30b9c35242f38fb21fc441584d505e61b9289ec6070d621be284cc09301911ed611990508b8f023c05441198232455c59285c70d261a5c3da853d0a762bb458386490836402c1eb84f50a8212023dac5c70d2e04648ab8b2522422b7484c8b230d7a14c457d8b110a2e0ebc20f87b4a1332bec34b912115ba183435385230df220fc7f98b21201f1b1c8a845c78232455c59290990b8e2c8c7fb853115ba1c042f8861b0a2e2c4457d84c3075e1ed61e08fb88b8f2bec59086a90232455c59286c70b8e2bb43248ffd160e140425c8fdf227a106c0f28541108a403c24045c78d52455c59286c70c721c2442a885310a21f343ec87df0fe21cc40f28fe30a462b7489084bd160e171c3da515f90921d9c0bd515d87ae12028adc36b203d45661cc83baa2af1b4c323871aa2ab183c82e5153a0ca1c228a8c36b0e19403e1e2900ea1c71ec43e84f698b5e0f142d448fb9ed213846f0480d817234023dac7310d522c44303913b0df1171e2b686a90b2223ec47f850109721b8437284e507d6438c10583c90b8e20343da878b0e7202d48a88add081e123c23751518ada108c1d9913b09a5453e2d7914d89fe1b828a5d06520b945263ed8848a1830e541ec5061a0ba436419d4ff78a6a4302260c6470da60ff420585a88947084c0f74119823201e403e8ff70946106c2608ffd160e14ec592864d09020ff48a444c19fee2bec20d8119094601fc58c84c1160e2c842808fdf07fa102c7e284811fce19442c981f51e0d3fde57690611fed43362fa851e9fef2bb408c807d1632130458383cb1f8a0ff41f083f91fbe00bc7dc811715f636262678d9c8983046403e8b191fee12f42878b251642362486988510e62433459186a903ca145c2aa85f108020fec20490190d2613028a4c1b50ab9451e04e8c42a28b0ec43dd8066a287140427251418c361af4380513f90461b8489ac7f71061422618e83128233422408c8b25213314f429d8aed1ffa2c1a08cd08916322c843648119063a40e4583853915da20f420d869d15f641f428b85010d5a2c8c37281e5211b1cc4419508996322c843648119063a36248448ff7164a434c42988510fe21cc48668b230d521b9427f9135097a079428b85590aaa105484c5089960e42348448155029605647688e071fbe15740c384e11a4211e47e25021881e408289ecfe32277149c4cf513590a21cc480581e522631acc57d512d8296049a7fbd0490daa425c5768a551fee02e403a80c71a4143ce0d8899ea1c31aac2d986e2909f08e41a24119a1e604644278b070a762c94686c41b107a1a7428f484f9632412459090e11649046608c807b1642175c7f3884f02ae05346868ed09c9f393c7a451298a62402a893c5b3221f18242c3510783b20c4a879c11900f643cc84685111642175c87fc84f1fcd43ce57680750a7214f45838b25097a144436a90b309f217d40a485170aba14bc25a50e58c1e1be2868c20b03fe18ca763c1230eb61cba08cc1191d8e2c948688b070a764222868c1191d8e2c9458c8b2121a214f457690e1a0161484298852f15f62c8c56e86ad0c1a0dac37850d196423b1c5928b1921a621443988d89219a2c8c35484bd03ca3f8c28b841515ba14a44cf41e58a4214bc0f286f89d8f425c0968b071642422429c8aed15f6144c280899f1bfe06c40d08ec71a3202f40da50cd8d7a186c41a50c18c421c02852c5f10e01426607884b4a12f193c859508d95da2c6458383df21611dbe327872089f7183437c41199632295408c876f20c22bb424f8add211a2c9429d8373160e402c290853116462c8435484faa11b20f48248b210d3a2c1c20d851715f6144c2a48501133e06c476350618a7214f4583903916491dbe52a90610ede42226c4cb211b122c62844cb0716422bec28990838a023f7a83ec41b0a62145a831d0d90679418608c8a5515da02e4690904d81ce031a3b7c76f2093193485949018bea))) (q (q (ReplayFast.packedGroup 6 0x33b40f684a5233913c627884f30d4907160258ce3252a071414991d119e90a4e1c3838319da0a4c6805295841e0844676838719e94a4e3a98110a523052c3be812b05d6041c352494d9a32012c671804d1a1e210c684902f147a337c2c68d230ade25044a6850112a94a3e07f814702554a360e081daa51703ac05444a38b5a128c2d452898b1e086480c52518d564942771cc691dc609147925285a10a4a12943c4150a5e146a942c34d203717ec80d525f875e497a8a9c155066519fe31c91528cfb19fc2f7867c9047158c4115283a2aa41d484052818df24234370527f8b2a1b841e284ff09e949f61e2848b090144fe31785630b6a44fa93dc14b02591fde3fb883ea4f3211c3fa8658a297452c83543d787ae1b5c27a5277a2961c2293ac5bb0dc141062b390409b133ee46c48fdea4e7214c3f886e0a4e310547fd526f8836120210ac21505a1493e92786e0a26b1b8489a8594a4db41ac2f3833889931e443f8882b05f21324372526b8dc649a63f8881ea4cf0afc12442f7863e0bda840c6052101499632090b2a4c71b7c2695261a38a41aa92fc57308621f2c400525d8432078292dc40507853fde3948ff6a4b3440c1c45257857e0e22924c62d0d8e16ec924906aa18f127c8635255883e0ef2844c85510a644043f885750dc60724844524ba496215284dc4150a3540360d8836b201a41aa40ec60121351fee3fd881ca3bf477c42952538b7615d492786e2a4a316ec2b9524f8ff620ca8c6d101231949367f9906aa4971fd432d51718c3e45c2924d0730cb104960168027024a472a923c101247546b61ee83d9208a46b2922c107020a1a92921c08d01c202a405591eb01824906208865122fd1ec606980a10e8a1ec423183cca47f133c22dc0f70229114e22d85f108a548f6227843f0bf908f6176823d069548a61f28391022648a41d8523b829e045a91cc61f0b111f1600380a08efb052c108832e83d3164c0f483d30f8a1df291bc03501b21cba91ac59f09d60f72919c6130ba948c6360858ea45f1f143b14487899e0e441d844838906121a916c04d009237d23c4c6470e450b1639c87890589467603d919ca4570ffc1ef517f8c4a45fa914c7bb0eb1489e80e92258f4e0e2a911c6571fcd48863a081e6a43f05641984825897a13d23d7c7af1049487607f8116a0ef180483b521b87d61cea90cc07f05b1485e30092158d6a4172909c6230d7e1c1221dc43b089217f2908c2030072012409b90c2a41f04fc07b84e10245017602d805d0dbe0c9a906c41508ad482e23c80c4a41300ac055520785d60cba902c0f70225129e25383d8a40708640168101061e48062bf81dea3ff08340f751fd8b0217628fdc5a30bad47e62c083bea3ef03e40b58112a3eb1b5c27c51f3a3420282007c2f502221d5c3a387730142003c0e751f1872a0eea8f7c083017547b62be83bea3d7023407080c28e173fcc80e870aa3d31ea43d3879d1fe61c2a3d0c6ed0d0e1ff43d088550e151a1e343868d23cf41ac8f2d0030671478e04780ed015541de83b86f8a3c306dc0e781eb0ada16442ea50c580864312009d0c300ce1d7c3e2812300260f328efc7f10dc547762ed906a893343f42b944938926017c24c51db8c7608a437951d98c8612128ebc4cd0225475607282990911474e03e807f0661472603b91c8a3a3052c19851cf8c1e4736359905c957b473455e86bb1735473635686af1565472e25f84f890231b34848907f1021472603a8330851308a4144484387f2210a8e3c787051147163f88852a38706dc0e651c18532039416851bf84660d3c173834aa37b054c39651bb8d320d2a8dcc09d02f946de177834aa36b419437a51b381d202c28d8c149025946be07180c6a35b19242fe51ab81c202c28d4c193199d469e08782f8a34b1aa437a51a38c1215da8d0c7470ead467e16f833aa33b01d416c519b84720d328ccc6c70e190a2e0f1828aa32f036424e9195a1e2028a8c9c60d213544ee1b3822522751c3e42b88490e1e1c342ed86810df14646363917aa31f01d408b518d839215d28c5c6490dae0f5c2d45189881617628c3c1cb0d7215d28c2c6b30de9460e1178272a30308bc156517f845e17f28bec64f06ea1c8a2bbc3af0aed0ece2b683b2a20f1b04883517b8df245e6832870ca2ef1b5c352515d8c9245728bac6c12031439635a90e489cf140427351738a02134a8b8c1d90b1145be1738346a2db16bc2d55169856244ea8adc6b50de944ee05c863d051144a639f883ea02317ec1394bc7829a04b2576c61d03b907962d78588823304640f28bc70e4a2c9429e853b15da44a45834bc7933e04640f28afb16421c94592836b0d8e1c3442987f110a21e748088add0a6214945e38f9d06f60d447c850118a621ab4363862122421a5c25e8705160e1404372831f15420d541a89011133d43ce25a85569f5b0acc1c44ead82aa0cc25e3cb2115420cac18f8f70978b057419d462985ce0c522c3c6d50e450796591811915f61acc0f2869722422b7430685230df220fc7f985870a2e106c5768629164a1b6e29e915a8c531a5c2c38517083e17d457d912115ba148c359860d0df2212c399884722021a4c3918b2106be43cc56e8afb07160c7c55086c116220f041d78ead0ae6154436f8fac8b0f2bec34b912115ba148c359860d0df2) (ReplayFast.packedGroup 6 0x80c1058ed51e4e01841ff840b080a3c747908f1b0642358c4aa82f103be15b40e24321a6123c2c1058f2704063b540ff8eed03f200b45e6832080c34c24785820b1e4e080c76a81ff1dda07e40168bcd00c20c862d0920280c34c2478581ff1dda07e4016806103e507162678391241e34741da4061805e4c2478582031daa082c79391f91e36358c0ff8eed0636374c03085910b463c748238f2112aa138419081c4a08f411c9848f0b04163c9c1018ed5005a07e40ef857b03b607fc776831b1ba6008c98882731c5205fc73f931582ae4652823c02f26123c2c1018ed504163c9c8fc8f1b1ac607fc776831b1ba60bc41758315208e1a4c34b85a31e3a255479084fd0a264c4e0ab9306a62300b411781eea61f16440f945a18b4207ca4aac4e100ca018491f84cf12a94c369698e7e92832504283530b8b4607ca984c31b1ba607e475693079cfe4c160bf8e28a607374c980c4df1e494bfe0f78eeca5fb05ac96c52fb880a0efa97cc3ff07b94bde0b58c4f01d24bd622580aaa5e74a4c62752ed82b2102c289431b86364bb2977c0230036100487652938846125e07480aa863703fc6b18e2903f200b401781ff0406082c7768ed51e4e07cc2d18f1d23f23c6c18d814d02923c8473f8165105a4a4a18dc20b1e4e07e401681ff1dda07cc2d18f1d005e080c76a8bcd0b42491418d91f91e360e44178859101fe358c032806101ea125c79084cf022a1d443de83d1105b13747924497805e080c76a820b1e4e2f340fc802d03fe3bb40f985a1248a47e478d857f063a03fc082882d0486168c78e8d631c52102c289849725de4bc60b28e7ea5df136c94992eda5da3c2a949c0ff1ac6019403081f901ea00b45e681ff0406082c7768ed51e4e07cc2d185a10b223c74922839106360f4417892930f7d125e011801b010217648ca80e301e2194c6278ce71e3e118c24b52ed829607e419852eb81d202a2974c0c319cd4b9e0558c4ea403041c016924505fa4802972c1f31dd94b8e0c08e28a5c3133c96fc3bb1e354b761ca83f907754b6e06c842b01414b6604280a0a5af087c04052d587fa0f62969cbcd030e4b469218ce6a59f023407080aaa59b193439052cb843e0cca90dc04d24350c1e00d802301010406080811685fb0c1c17e86a4a59310bc05052c788960eea962c04d07224512961c6490b55023e04780910bf94b062c083bca3f310148fc528d841a4a3294ec03725394afe01b813f07e64a7295ec3910b260f3a95dc0830856028a167c619059d4ae607080a8a32b00f40748080892f0fb4069842b0106465424b447788ee11ec2fe52b78c9a1c8a95ac361102d4ace354905ca5630d94113870aa4270d54909447d87320f0214ec47d08fe17f2148c291053a17f2957c0f902da134491452ad87c601e43d98487084602aa955c0f905ea04428fdc2450145093603d807d23f5091e12385e1049940161ff85a3200947f620291fc863715fc18d52a981f205b409f84cd254f255408952a580560312951c1fb036e073a002c7c1218600141e6502b81e640aa1d9c409096a174c21183b2a54300ec1f790c286130c2468c529f84de09d407580aa971716d45c5529da1861d5c0894835906a188c34a929b8a621c1290ec041007a09d20a3c14724394a6622380aaa52f039414c82d8a52b42fc08b5291811a0312924c125010145c603b80750665337e2ff9248906b1a543118cdf1069440e0a7872c971b2e342d88b92a1c716d42dd89e4a17f009c0554d1d8f721d7a167c2cf0cf5218642e8861010127be4f489f50b6227ba68cc1510e593426428879d0675337e37f90ce977f07cc1544a3d859219da4a3c5f90d42147a46dc6bd0e09234e881838c8efb18b4363906a8e7b1b048b8458587fe28f2004c049001232ca1eac73d0a0d0c3e8718494838b0fa41c884cf07a214243e087e880b3053427684f2801307140268d0f11b613b468c83d5061e327c0048d09072a2534360857d0b0a348a004c30f193e013468788db09da346426d804b19c6133c00488d3128e15b418d8cdf05ea1df467a4009899e136c004805700b20bc408a89558eb21fac283430f87aa013468788db09da34640e2804b19c6202c18783090d82337c67a894d1a1225546918a3d842642fa4aac6df0ade25524a6c395077d0f560268d0f11b613b468c84db0096338c03f83d507fe0fec1fc902f03e6348c6848cdf005a15bc4a384cf193e48ec2ae4947801a015c02c8507076a25063dc87e891b7012c671804d1a1e28f4691894d1a32236c03e807f07f204ac68480ff193e133c4a386df066233d246dc94d1a320134687804b19c628f469188db025605240a3814b193e33d436f8947099e13346848d1d072a0eec220855c91b7071401780ff193e161436083bf1a12133c4a389410dbe15bc67a830719bd16160e2804b19c61df467a86df128e236c26782f51a12337c2c283be929b0134687814d09e70ff428941c58096338c0268d0f177e07140a684ed07fa04ac01792450b4e0f72278c3d90527106c24241c5838a33640a4804b19c601346878bbf0526169c92281268527012c671804d1a1e2efc274802f005a04140f984f100fe0f720e2c04d1a1e2efc0e284f1129a01346878bbf038a012c67185a70d4a0e7492284f1035e4a440958cf500fa0e1c14983d90aba)) (q (ReplayFast.packedGroup 6 0x7aa12bcd63013219bc007802f00ca42fc03080f5019603b495f8f1e824b03d4017806502261d643f5866f00c2008c2228f1f257e0fcc06580dd0a0e431473f81492605019626784cd1e363c8c20292c6801f358c04c866f189e003c03282571e4204fc27680f502261d5c3498061005e12bc2758125253a4afc95083e91e3e3c6c78e857d07b2176425083bc824b0c1c79080d501b2033473f8f1f19ce052409284bf1e3913b603080f507c610241d9929c89d7313c00780991ac6019412b8f210d26008c00d9249095f03d409f81130eae19bc030802f01964afc9508f1f1e3615f42ec84af0779095e337806101ea008c00d802f081647b478d82571ba604cc989808101964a741f6857e84af102c337806101ea008c00d814d0102032c12b929d07ca016478e42579c52021400d840b004605340408063027604f473f8f0b05fa168407192ed1e3e339c26d84ed1e3a0e443d840659ac62f340328133027e04f46e98f211e161eec9224065989e003c04c8d6301ea008c00d802f0226019406580d501b2033473f8f1f19ce102417e80811e42052425f8f1d08f2095c09244bf9ba61d443ad920e824b008c00d802f08f204941ec4065989e003c04c80f51ac619bc030802f253a0f8c0328423097e0fbc96f44bf9ac60264627800f00ca108c33780f500c24a741f1802f1e424b7c1f1802f179a0f941f68f1d1e3e48d417e92451cfe4c146e943ab88460f8c2b683ab077a3c6a032c0f502261d5c3a3806484af167c1ed400f8cde02646b1803700c200bc0078f21027e133c2668f1b1e4610141dd842308823c7c06c83f30e6e1d0c032c0a1010a38a2007cd63005e102c12b8f2309a23c6c8f683bf077615b4211840b0132019476a8d6300c203d45e691531ba604cc25f815702b239fc78580d5001d12fe6b18bcd0816454c6e98133084602640328ed5004e008c00d802d060e144c06584bf095a3c7c27586a5240e38a4785808523e64aaa275c4db1ac6374c0998049006e01842758f1d1e4a0f9c2308012a2a70534825d245089713bc28942579c5215140fcc2571cfd02666b1809903f2112c627816b1c51112e013802301d202ac8238f21099e133478d844b1e45411e2059314902b03b422391e3102940d626792e108963c6a04ccd63013207e23e0c1651c5102666b187c11a3a374c0328ed5206a313c0bb8f2301320c1c82385451e41411e0788f1f019604cc024803700c203d41f990c30eae045413bc2f105ea454c78540999ac601943e08d1d1ba640d462781771e4604cc0248ed5006e018407a802d02ae05547908f0b05ea04543ab8773013207348e180151dda09dc9858f1c84ef0fa4190409980c2026486183f30a923c7a136c26d0be609da81ac1331daa018407a8027004600b48ca80e90152055440a82431e1608bc17a81150eae1dcc8e192fe9a3b008c714816502d639fc627814923291f0603c83e307fe102420584051e3a3c7c7908f1b027e07120fcd2f11c51071601b8061004e2f34714816b189e490c0558ce7084640d2032cd63006e01840138023179a01946e98e2903f2129c73f81490f8234740e2816b02da313c791919501d2490c055844725ee0ffc67384231e3e3c6c78e903581a64b1268ec02f23f23c6c26784d11e4225562a28f22838b358c0328dd30f8219bc2538e7f029207e403080f5004e008c00d81c5253a3c6c0658081206a102478e8f1f2452036421192e68f832f3409f813d1e423c2c90087bb89de4bb2337c02d0cdd1ece9688c4e8cdf01340258f1d26163bb2253ce2904af061479241f980ca374c01783e303f23c740e28f1b07de0fb47908f1f029a13b4253830680cb019478e83ff038a3c6c12b83ef07da3c842bfcf1f1e4a0bf40c58e7e876b064c71442fd82ae03c4183425780ca3c740e28f1b07fe358c0998049006e0184011802d005e095c91a83b500ea032c39d874505fa4c1473f919501e2038c6278f1f19ce4aec12181db03ba0bac82542fd804e008c00d802d179a4bb425f82fd065d0ed600d93132069095e0328f1d038a3c6c1ff8d63005a3c841da856d0afe076c337857b0ada133c1ff8133009200dc03080f5004e00bc5e687bb076e1ecc3c5875b0e6e1f0412b80ab235a136c09147c1989e09cc06c80cd045e3c7c9058ce68f77009c21180ab189e10bc2158f231e3e151c794466f899e04cc024803700c203d401180cb00ce4a743dd83b70b4239fc0b892d3189d168603a919501e2313c2158f1e8aff0ed42bf856d1ac6019478e81c51e36133c0998049006e0184013801b05e20bac0ec923f062a1d5c3dc90c3076e032c2119035015a055462780d51cfd0ed60e28f1b1ac604cc07a802d03be0bc491f87510eb64c0409143b381b23c7a18dc4e10266012401b8061004e00b41c884cf064248fc17881df0ada0ed43d9878b0f7a0c6c39b432189c2012403080270ea21d5c3de90c306370f34065845d016a4ba2032c06503f30f940e28f1a80cb358c099803700ca3c840e28f1b03f2138c79241f98722102c024806101ea008c00d812303f21d743af85910f161f0486183cd0196117404081571cfe037478f83b30cde3ca20fcc123245e0f420e2c02f23f10196016802f00ca47e478d4065a41e1d743a98133038a48fc2b682f103bd018601681f900ca0c6c6e993091e16) (ReplayFast.packedGroup 6 0x4c1473f800f00bb01ec03b81b480b710ec055402387c60fd41f38f271e3a2f341f683f31e363c848f692350d49003e00780ff1ba638a40cb8f24801f018407a80270046006c6b18037001e3c9c02d80991e420fdc02e8e29029604940a481df1e3e03c497780811e360fec2678f1d009a4b1494e842302d64b9a0efc05d024a052404c8f211ac6077c2678f1b03f201340238f1d19ce0fe4071830683f3009c6b18e29024a026479081df099e3c6c2668f2325ee052c0078f2707ee016c01b8061005e1cdc3a181f900f203a49708c4f08464b620fccd6301ea009c02e8e29024a026479081df099e3c6c2668f2325ee016c0078f2707ee01840a5803721861d5c08882f10e6e1d0c01692f5189e021404f824303b63b5417a83291e15077e092814b00ba38a40078f2701323c841fb805b1ac600dc03080f5004e00b45e681f91a3a05ac0b68079189e3c8c24b924325ea108c6738f1b008e430c39b87570f16077c08a41f980ba04940a4814b001e3c9c04c8f2107ee016c6b1806101ea009c011801b253a044c0268047000e00343ab8f1d19ce1d1c3dc80e301020fe478d92db25e60ec20a5c05d01323c846b1802f0296133c2668f1b1e4607e473f80dd01aa3c7c6278401206907e6065802702924bbc97a830e829707e478e80cb00ba003c79380991e420fdc02d8d6301ea008c00d8257010234740a58f0b0dbe20b41da425784ae07e478e8e29001e3c9c04c8f2107ee016c6b18027005a100478d83910636313c95687bd065e0c841e8432f81323c840fc882d1e390c6e06580cd23ee339c3a880c30f7a117441683cc84af2f3412b8f1e83f302647908d63005e07e426784cd1e363c8c1fc92dd206a1104187c3b3189d07e602e8e2900b6358c07a8bcd03f2044c8fb8d1d189e490c1fd832e83f3032c02e800f1e4e026479083f700b6008c00d87590fd607e478d83f90102052c78582778dbe14320fcce2903f21d643f587570f721f0c02e80cb001e3c9c04c8f2107ee016c0138149060e0fec78f80d901a6313c67390f9252647ac1db845d0b76124a02ec00f1e4e0264790805b1ac603d46e9805d04ee3c6c267930102261d643f583f70a0d09de6e980991e424c04983805d001e3c9c04c8f2107ee016c6b180f5004e008c18d8f1d07f209dc62780e925ea46547918155099a3c2c36f83b484ef0c6c78e83f900ba374c024800f1e4e026479083f700b6358c01b806101ea00bc1878f0b02aa0c1c06580e30e6e4a74673874304ed0c3e78e83f907ee018407a802f0dbe0ed4970830f099a3c7c225c4411e450c3e024830e876b044c87d8508863701746e98049001e3c9c04c8f2107ee016c6b1806101ea009c017831b241e1d743ad87530226133479192f5189e48dc78f840108824b82190c5910b264b9218dc3f7006e018407a802f00f2032c07480e324364a746278ce70e8a09de97080830846028202ecdd30092003c79380991e420fdc02d8d63006e0184016805d1e3a13843e08e7f04ee3c6c1da80cb01d2038c078921b0e5e313c6738f1f0e9e1ef423191ef07a609e42c992fe84ef0264790800f1e4e0fdc02d8d63006e0e4418d83211daa09dc91f43b59ac6009c1da8f1f079e313c0bb84478a923c8a1e7c44501550ed601381b500fa0ed462792f5088e3c8a1dac00f1e4e0264790804907ee016c03080f5061f0f3c91b405d9ba6003c79380991e420fdc02d8d6300c201741fd83f91e3e3c6c2679301061d077e1db82f10ada15bc0ef8ed4861f012401b8bcd07aa095e06c830e80bb374c024800f1e4e026479083f700b6358c01b80610046006c12b84db0f8239fc79283b50ec21d7c3b1879921861fac065808102aa3c2c02e86df021e1422223c00f1e4e026479083f700b6358c07a8023099a05dc627919502aa3c2c36f85090fc60f3e3ad812284af374c12b8f25076b0264790805b01ea137c0914257805e0f64024800f1e4e026479083f700b6358c01b8061004e008c00d875f0ec6430c3f580cb01023c9426f83b51e3e095c23c8e7f19ce05540668f0b189e1b7c0558509088e133479143b587ee037473f850b02aa1b7c785432f9e3e034c67342fd88ce3c9212bc17102e6313c79180ed2531026604c8125894e39fa04ccf2504ae3c7404c8dd30092003c79381251e3e0fd40ab805b1ac600dc0308bcd09c6118417e84031e360e441e687bd0e5e48dc187c0d30f650bf6011801b0102038c0d08ce684af02646e981570046006c1fe808101c60ed46734099820e151428c4065809a38a41fa803700c20194627816b010a036487a92da80cb38a40139293255e255202dcd630262018c09d8133027e04f473f8dd31e423c2c714805b189e05ac04280991e36016478e839100ca3c7c092c40705f902660178bcd0806112c92283bf0d820cba032c42b25b61d143db83b109a2255202dcd63027e3c8409d8e7f00b6018c098800f1e4e009c011802d232a0ff420184071e3a3c6c78f806525260c3c1c892bd079e4c3c776406588c23c92007cd630046003c032813b027e39fc8238f2080cb003c011801b00ca3c8420590471cfe026404080e125c6339a04cc023208e05349868dd280cb003c04c8d6300c203d4017806502261d443ab87410f72095c21181251e360fbc24383b707623c742b6801507fe16142ea8eed0b22)))) (q (q (ReplayFast.packedGroup 6 0x412c84fc23306be0d3434f86a3219a1c8a825d04b213d43b679c8b2aa1c303bc0da4a8d857e0acc546494d929a145a7b6c64b03da071c92e85aa9ec73db46ba84cf1ec5434618f8aa6a13b09cc96791809e730d7c37f851da13a17ec28d42ed85722832157c53102250aa611c835306a2186c35e82a9215e0bb41a642a984720d4c1a8861b0d7a0aa42fa834d0d461472154c5650bfa106c20a8421083e0aa41dd928d0b1d0aa61548f39055d43161b38a5aa1830eec85dd2890bae4062857cf2700fe10140ed8588a0570d7c395859d16462c9c58e86ad0d9242bc8158a20a15f0d7c8b7509f86ce2962849c6050495412e1af8a2116460afc2ce917d163a1b1436a904aa05718ac2da902b0dc640be18f8aa49fff08cc30f859d0c9e45f43499051055240bc73d85891ffe163a828c61f04b616242c79027880a409a825c62b164e288458586ad0b6a1814280865b24d21b82823c331062d40d607282da80cb1ab4032502ba4d24202793c58f2512076a78fc36b0a7642ba64ac6170c86104464a8481011a168422a43098a6a0c22137c5bb0d5617fc40a877d056221548c6826e9e3b186433d4f0b84724142776c2b91029374e2dd81ce9a3b447441f901d1fe61ac43039061067a1a2c2f3906a99cf181c3588574989f182c142484182ce0e32175c6a305d621025eac6c70d521ea43d387311fe6477482e4285856642ec86441eb845215d42b986e30dc20c8c19283ef039a1db481887410e6e0adc1c680cf05120a1431b81ea839f18c40e74bcd8a32146c262842100652e2e20a906e92ab0104038803f00de0cc4188494d8d4217f24a0c5ff0b7644043fa87610852196246dc5bb105b477c3be48238d561ac45cc4817843e176240ac62d0bfe1df42dd924a8fd30acc112911e894720fc2f384a28fc708bc30c85fc8f870ffc1ec47bf8c32106c84f47bda4d6196a3ddd21521b2205a3dcc2df17891ede2dd8b8a83f707ec8f0400387d2000a187c3ef061d0f961f292c4800b013400243b787e60eda10bc6b3042d07e630081f8839f18040e746878bc61a1a13bc3f704ed0c6e028831a8f6704f495547b181ae47ea043c41f010d100636490e0865f1004197478b843247f23c4c40525811d8e36a917c8ec317fc928475d8c6a208a3a8c0cd23dd19be36690d08c671b34319411d829e0472046c08d2571002602380088b430fe44a6459f81c24a422cec6d30f11164636091668b0b0fe4860447587f611d22bfc3f90b3915f60208bd48a130ae425744ed830e062c67944eb8572424c90b439185d60e4217bc6af05ed130e8bf843d04e112fe09f92a6895f0d8492c92b48947407419c448783620e2a225c5db0bc2479a223c22f0945054620a8fec80270544009444187e6037c397443b81da02c21e9c4070a250c26310870480270c240804003809a1384009800500061d7c09143d1809204e439d43cf8c860b6211dc23b054a44e21e6c0f9027e05b48eb43b788ca12521dac6190cf109de0a28276876300ec3db873b001a0ec21d9c2a10bf90eae10e902a87230ba4019432f8886160c1de432980620772190c1c123fd0c6e0a490ec861f25041d843078c2e104464a82fd8522095e0728488842f148c8b0420d881e10c20fcc2bf22aa07a683a865c839f0ae432d41c58c9e1c6c34d85fc836f053c0da414b8ac618ac84541258d2e1c12089c61b11b5018e03184508133074c0e3408789861472032c6d10a0244fa031c6250152114a030c63f0b51017e0e58ed480b304cc9024023a18600563f4850a801f003c00a84db0132374c03d812c802b01647908f29002a3c7404c8dd31e4a008c07f8d631c52061473f854b25523c8a02cc01500ca3c72011c0991ba6008c79383f700b23c82011c02f0132374c083810500463c7c02f806301fe358c714800f00ee018407a80270426086410f8eed1daa3c2c17a80651e42052c08a87570e8e1dcc8e192a304860eac97e83ef189e3c6c22280ac80cb026402c8dd2802b02646e9800f00f601fc0178bcd002a0fa41f283eb1e423c6c79391ed2095005603180991ba603fc6b18e29001e01dc01380871dda08341098f27002a05940b6816b1cfe3c8c62792f7102a3c6c78f81c5099e019479040158132374c07f8d63001e021c77682111e16083476a82f500c638a403f8061005e4aac3a887570f7a1dcc7928113079a00541c881cf1e3615b41df4113801e01dc013845d08ce4ba2043c08719ce003c03b8027018602646e9807b1ffa04b2043c2fd0132374c026806301fe358c01b806101ea021c00a83cd0f7e1ef43a9872f019e034c73f8f1f024a044c0a5854f1e41049604c8dd301fe358c714816d088d021e02680630132374c07f8d63006e38a4007807700c2009c04383d3079a164c1c88f271e36086410f8ed51e1606dc86187390eae1dd4955812502d6313a0dbc00f00ee009c06980cd036d021e04c8dd31c52021c026806301fe358c01b800f00ee018407a80270f7e1ef400b872f0722034c0668f1b036f3c7c1e78c4e80c702646e980ff1ac638a4007807b00ee01fc030802700c604fc09e8f211e16084402c8217043e3bb478e8ed51e4e06dc28984db1e4a07a40cd8ce683d3030c060845d04f207a20efc3d925860f720a5c00f00fe00bc26784cd25c2112c78d412585ea470c12180a88133) (q (ReplayFast.packedGroup 6 0x1ff2007c11d001e1c942b98b4315760b7c1b18abb13f20bbc4fd45738e4a15cc18f87a906c60b7c17789a28f5315cc18f872506b226ac08781b1250e2cbc2928ff122e2346481b8d4a8ae71c941ac8aad131a0574392832b13f238ca264c6ad0991003e08e800f0ae60ac43928acf06c6268c0ae81b1071a288481d87a88ae71c94593811d0e4a1c9c0078801118208bc32782790ae5230e51f8ccb1ec52006393919d0e4a2304870902f06ee200470881b1134522f636992b689cf3b3c66b81a11b9109d62f885fb04e9130e11784c30f4d003e3938725023a139c1ad800f134605745918e29057e2882007c72506b61c9c5158b4113560afc00744e78e4a2c9c08e84e7118208bc32782790e4e1c942b9d2870f4e15cc400c15d1345130e312822f0aca16440ec84c28f4f159430f8591055e429a2b9c11906c6268c5708909121a2c540d88525075e1d8440088030ece1ccc0bd838b071a026c19185728eef010401e826c89cf1c9c392811d09ce282c1ad877714be260c0ae8e288eef1c941ad8727141640bc3bb82291c5205744fb863111791dde392835b0e4e282c8178a2b1682089431888bd1c51139e08e872509ce297c547898302ba06c43bb8e0b0aa2152c71590530a0229e23bbc725130606c408e8a5f02ba22fc4618a8f0e4e2a2c81782c305824a1c541877689cf1c94817872709ce2d0c4fd8bb9045205744dd44e78e4a40bc39384e7168227dc114815d0f4d139e392902f11821c9494384e7004b16448538043004a2a0e0158031083e3faa273c631057242b40ae84e691831c9456748bd894e3c941c6819b238e1eb23edd231213e16223d3c33d203a1e9c8978f0c8eef22f44608a650ae6429c54145738c06149435685bb075e15cc3fc88010fde40743b487670fb6207c19e833b02f2179c116868f021a19642698441091a14043a68777017614fc0d550ad845218c415c84e713770cf480e87a71e19139e4dd85d113d50e661cc909e89531b2c27343bf89520efa853c5910e7a427e20283baa0771e74407502f86c60d9c52f45d1875e174280bc61720753fc67a6854b1d153d868b890369e1b0d9c0d8838c9cfb0274308824a9ae301ec03a82d09adf35fc63381711d3921fe3099230823b047439387291655213e7428e0b032e36e2176c6110ff90476427811d0e4a21fc1768375225d33366668dbd03423a7a62dc42d09392ae60bb8e9c947f3d8c26684d11ec10bbe35d8a3e85db1c9417687b513f20cac1198725069a38d4177811b1ade268c14d816518b527c603289f090ff1c941768ab906ea21fa652cca51bce063c6534ca58316061c67b44ed89da3292665cd71099635ca652ce951b76068466544ed89da377c0c78ca49993383474a81971b752ae61768725237e2ae48df919d21c21cb44fc832b134606c4552810f1a912ae6392832b13f2389c78a8ab92206332255cc1851cfa15442a58ab898b7152c74647b5869e1ed243fc233069a0d2417382ef1e1a0cac4fc811b04be316c6b78e3502d621fc43e90849e1b0cac4fc8f0c9eab18bc8564cc9999239f2790c5b50cb527e68178b2685db0bb439289f92152282a4fcc2ed0e4a27e41ba8f130a963c8443f887d1ac3406c6b04f2185a606c473f4f138a32146c35185fb0695332671381851e2927e61a483470bee429a176c72506ba0b9c4fc82d314160bb42a589a303623a146648e0b032e051c6dc4cc983623c4c6a3819b02d633240468c349e2706c4705444d869a17dc2fd90d685db1c941ae82e713f2282c16990cf250e147428c851b0e2a1a5c20d8421015e11341768ae1248e1494788cd671c5a05ac62a42ed85da040403e807502a643ca226c725134510f621e844d0bf927e61ba919a823b04744fc872a9ac342141a54c619c6e3a4c0b38c60977746748704bb18a62484a55ec5ff24a52ae67898f11099a35824fcc3530466188c1a5869925351e3e04780aa8ba317fc2dd87610ff6196a08ec11d0e550abe1cb85fc855303ac058411d8a62047210dc39707810476154884f023a086c169823906961a6438285f11fe10476298821b023a0b9c35f90170695086e37e86ff06a2086c08e429b9eae35bc0b984cd1d1a15447aa421b85623ce41c487ad2202288c10d82af13f1086e1698f390ba21cb411c821b219e0a6c7ab8e3502da35ba08ecabd1446047455c89f917622eec08781cb03620c7c3c782fa85db0bb484f817321890abe30289ed13fa263c2dd918685530aa4157872a801f06c40078e7f0aa2152c91d8f211e4613346b150af9e4e42bc1dd50fb872e0eea87cc40d0bf90aa615483510e55125603387d509290aa642782a906b943d603c90ed80fa06d286dc98f063e27f2557cb63063e2aba862d09f02da382a84fcd3502d2351a626c9fd13c62a3636585010dc90bb67418d6702ca38b2154c6ff0c3615941958f3905da08e4154829b023a2c9214dcf3906560a6c2fe841508424a2c57189a5144602742928c60823b3ce419589a514460afc08e8f12947f043c0d882f90f1f0e2c3c787a8823b389c0b7816902da313473e811d1ac10aa61958f3905da1bfc15442ed86fe0b4c7868a8d05da28fa815cd751c6e05ac6304f39a1a22ca2427cf39109e1c9484f902a909f3ce4595835f218a213c34c86a30a62436c382504b80fe144a79ccf3921da) (ReplayFast.packedGroup 6 0x179c2f5822b045a1a3c17182b1058600d400281630ace40f40d688e3152a0eb42618ad8835b159c11786011006117c0d6898d05ee187c58188f10a021f2c10b85c3074a20ea22fc48d0cb208342d785c3074a16a41e2846d008e20ea17bc4bd2016150c1eb41ad952e130c574416391ee2a7c1d688c1161d052e11786b30c02417442287f10f22211c86f9101066a1bbc0a5899d0ace40f44c988031336187c3d385fd06b2261c21082f703924a7a0a5c62b0b6a1b242ca87cb0dc20f144cc84ff0dcd02ee2da8acf0702196a002c2af00962012001c5fb04e10006359860120ba211c3c3883f203a212c39988f30ed221143f887f521be1ba431585b50d922b3c157859520ee19643e586e106460c9402582c3070e122c000845f08c2118c0a581ab035a08ac0b1812303ce1de43af400187d20f14001800500021fcc29f81ad016602ec241874f11561cea479c2b90c62297c1448181071920163f886010dd2158c31585b50d922b3c157882b0dc241dc32c8323064a06fc91084408b2f18ac790428b80fe07c208ec119001e04741458acc8a3b0ebc26b428b8c024734425873305160ae478689a0892316c4887428ba156295a08ec00f023a4a1c14542af8c5616d4364859685170c7c30086b309220a2c5128847108a212c86f87f50fe21ccc50888f3057e2b242ce835f13560e32145c6010516211c959428ba2020a2c55f82af15250a2e3fa87870c020ae43188dd3039e19742d785b509162aac323828b01660a4c55f848d1581124630086b30a3a4acc42388451096437c3fa87f10e66124440288f911e718ac2da86c90b2a420437087cb078a13fc3738a16900b0d7c1ba8a01057e332c1c644918fea0c94191831f1ba6073c2e185b511f21fd40e785af0c0218c415c865d04f21e1c3c0835f0e2a1c5c24889830b5616a450c8a0f06422aea248c2b90c0223cc47b8adb1436124411288050e6e092481892a28a3b0c7c18e86012566211c42291010f0e437c3fa87f10a3a248c3da859d153d249615c8f0c9247180438a871706ea253415c86311ba6073c32e89230b5e122c2d585a905160c8496e80b3052638ac492494d86ea292c521880305ce0d3c8838a50924b2b642468ae892472a7c58782e7069e441a28ec6b30c5616d43648595039e1b843e583c509fe14743da8a9b0dcf1b54412451d8e2a0dd44128a4e823b003c08e851d24e21b9c42287f114562b1228ec9250a3a1804359905d108a212c3f88733159e248a492c9250a3b0d7c297851c924b08cc31286010d6614bc20a9271129a191c327905d108a212c3f8873314562b3c5a18a768dcf1804959411d801e1b9c3598925159e047455f86b30c02148c37c884b0e663182665c1b112f531861c589ab83622642373c6010d661b9c959884510961fc43998acf1356248e92b83890572332a373c6010d664acc422884b0fe21ccc56786e714962d0c1af892294972b6c6308a488dcf1acc30092b3108a1fc456786e713570d7c47cc59d11f223d494246e78c024acc42391011006148c35988450fe22b3c42587330f221f643e48e8b0d161b148be8b431c521b9c29182330c021acc5298a510c8e419c3d3841b1486292c17c848d135538a6362917d0d121acc2d786d909a60e8c71486470b560c8471a4e8b959e1b8c2d78b431c52191c36985ab0b5245f419092dd1c6b2944715c61f0b1538a65298b0f1c5242a2512c6b30df245542918a24924b180441987312565248e2ce892512464a12714c3751ffd335e66b854b0a8e3af266bcfcf0aa63b22665ca0114363186369917c98bf187480c473f81f204420ddc6e90ac2339c39f81bb03992aae59e873d15552ee601b803b09ad0a2e32386d30b3a16ac1af828a96870ae41c44acf8b6a1b243714abd8c3a162a55dd2dd0d821632157c803158e291c2b290a70b22187c327822f055d0476564835f0b39003e007811d16512ab679c832b1aea440c396811b18c22a3e03a90be951b12341064a5f86c208a419e4837863e20da51fc2271cfa0274407838502f50476007811d147e1ca45924a3f801e2caa1dcc03107723c9a3e5c6ad0f9528ae3568a8c93ef12e48b943ad8bfe158437691010ffa1d84115822d075a0ea441d49bb8c5e14d24d5c4cf04192636328841b0bf920de16f91a690070ebc3b047fb8ca212023e5c6cb106d1eae62f842918b91e4e03e807b0bb11e1630281cb0b762af42ba868b0f251e0e79182a918cd14d62468658853718bc2dd85ff075e12343b087fb0cb10476007811d053614d4568465f8a9a154c76145358ca61cac29a86ff1446269432f928715c5197e15f82270a4a39f43c187cb20f22b2c579453594460afc32f85350612044c35f8b1721a20cac55381cb0b763d4492e8eda8cbf089c2988ae30c0a044c58b85bb075e1d8440187ef0f0a207c849865f085a3e4c92d8f788f1b059471b429b801e194c39586ad131a26ac868832b154e0b7c4dd86ff134a043c17c878d0f2240743d589f706c60a6a4fbc9a5154e0b7c1af833b071605a46ba811b0207040c28c49bb954e0cac4d2810f1ada440c7458e3302d214c47a6429b9eae0a6c8818e8d02d238d24d5c00f0ca62ec4395498d801e047456849838c621e1c3fa88052102078c8b648c18b221cf481384c29003191c36985aa8f53140426a45738446))) (q (q (ReplayFast.packedGroup 6 0x15447c881851d3902ee17d831f001e000439382b70f2e20fc80e88450fb2211c8808795066a1acc37785690a86152c2a386d9097214043bc84d50b7a0d8452f8349017600941ac898f02ca3a6a05dc9ed017605940b58b77187e190c96782928ebf3ce40128b168db30adc000872714b60d8417d831f001e000439382b70f2e20fc80e88450fb2211c88087950d6608a419c868f0ef2147455b80251745147641f901d1ffa14722b4c0010c32003c30682fb0e4e0adc3cb883f203a21143f887d9108e44043ca86b30dd22b2c82987bb097214043e58779042e16bc1d185bd06c215a22dec5bd004a2a122b4c349159608a428d8519081a1a5c3fe90190c7a2dda28ec75f14b615a457942fb80021c9c571800f00021c9c15b8797108a1fc4515884b0e6620fc80e87950a3a0bec25e88050a3e150c2a385f10db114fe52f8985147e283228ec00f00021c9c15b8797108a1fc4515884b0e6620fc80e87910fb21e5435986190a7e20142a185470db2313453d883706c208a455b838b067200940b2868f0a3a2e8a36cc6b3097a3ff428f85f5083e1d7c22b86d90d8a13d236cc84b0e6620fc80e884722022114359838908ae0ac4344868b0cf20ce436c83ff04522a142e583da900b1acc56590530f7729ec5ba83610ad30d2405d453f801e000439382b70f2e20fc80e8a5f14b512a625c84a885f728ac53d8a3906c23eb215bc0010e4e2b44943800f00021c9c2b482fb0472191435986ef0f2a0adc42388451092212c88087c90fb21fc43b387330a7e151c3dd89a505123ce45718a2306be0b9c306809d036205f41c682b1100a19e42d787cb221e2c3458b84bd0aca1b0428f86a5081a1b1421b84cf0dc120162f886130a3e2c5c25b87788a7f003c35980010e4e15a415b88450fe21f6442391010f2a1eec8298b0d15c63ce425c85010f961de410b85af162e0e8c29f47bb905e003c35980010e4e15a415b884b0e660bec11c86ef05120d7c243456980020bec322861905921eec255852f082a40f41da845120ce15a497d47bb80020bec16486450e4e003c3598795237e1e5c42287910fe2201479c87bb0a8e0ed42d786e3154e1a2c8d347bb9456414c3dd4805801e000439391bf0f2e21143f886b321b631348298547100915de25586170a5e483217dc0010e4e2b4494380010e4e0bec00786b3056e211c3c0882f1446296c2bb8ae2905f000439389a48fe728e45ab857714f50bee94380010e4e46fc79c87f30a8e003c00087270f2a18648df8797108a1fc43c887d90d662014553810f05f60be40e4868f0d16135c37183a30ade16bc2c58b16900b1e5430c879710961ccc42287f1108e440411986b3110222144de8c4d210a12f41a6851f06be17d41c4845705621a2434586c90cf21b644f985cb13d91fce0008727001e46fc79c8795237e1e5c42287f11456414c4f187bb956e043c55647958a461e523cbc6b30dea3fe43cac52713790ade8aa8ff9145d005e00b838d056e1cda3bcd10f075e498a36cc7d90d661ba42b0910f075e20ac36c84d288af212c39988450fe20e2422b86e28ebf0d8452d474f856209ca346c64506fd0a1630782848b7b291418f8a908aef08941598e7c8a7f184c8ba4285844a0a1222bc5af056219e21dfc457077e1162263c2eb094f17e4352449187ee008a22fc23306b90bae17482ea875b0e4435243a58aee2c5a1a4c5e90d1a0ce217bce9f0a963e42144c34d06920b9c1ae41d982d631020ddc3af041906b632884848003003c00086ef0e550006000811882c7103c3fe411d8326346a05dc60d0c7a4082000c00f023a00041b186b30c02417442387870fea20fc80e884b0e6602ec3c091011342149c00281630b3a295c50f8b1b0c9e1c8c34e86c50daa44845848adf097220bc16f8aa31182124458941638d66180482e883f0a4e211c3c0901d10961ccc00287870fea02ec424876722021c5c483890314ae287c0ae87b90362121c19d8aa3071a05e4103813d0d1e1a2c15882c3064e130c3ca8797162640c486185bd037502ee300822905721eec3188289039e0a1c1c683890cba011c06782011206050419383f520a90006007811d00021acc300905d108e1fd442287f101760d841af86b30c02417442287f10f221f6419a86ef0b3a294c4ce864f0a4e20dc3918a9f0d261a7c36a8b050972140451587cb09aa0c742dd810b062a0c5c58781d906b502ee31580ba82971b842638760800b089c15f880f1082424a000c00f0d660474300905d10961ccc41f901d108e1e1c19a86ef11e600041ad8005057e203c1c6815d030a0604253897b1eee0a6467b4005866a1bbc1ad86b30c024174425873310921d9c41f901d108e25b4447888b0a4e05743dc81b1090e0cf419d8a0f071a05e418e8323064a179c2f582dd05c60b0c08583ad062a1b0450c4001801e0474359860120ba20fc4238787203a212c39988f310921d9c3fa90df108a06b42ce80010c9e052c293815d0f7206c4243833d06760e340bd8323064a179c2f5868f05c60b0c01a800502c50006359860120ba20fc4238787203a212c39988f312f6294c2938000835b1acc300905d107e211c3c3901d10961ccc47988490ece21143f887d90fea437c3e687c922020cd438a871706ee052c293815d0f7206c4243833d06760e340bd8323064a) (ReplayFast.packedGroup 6 0x39412b83cf018d38a60cb8ddc822b1d5c08a4d678c2e12ac33c4d098cc6023a67bc4a10c8642f25dcc6171771332e07b929c905f182c4174c958d66147255cc17115710ee630e83b898c312948ec4c4d86d23bb21dbc0d3076d0ade30982b694b71b3c52d4c418d6e468a3f9c6b30fe5289635b910e90471adc41149018c16461a05bc725016d11be355908885e71abc17943c780ee176205bc531016e1c045128693120102de2f785f121aa1c6a05ac40f091a18bc2378469016a02dc1e3415f8da6057a5dcc4ab0cf52e8e201851296ef177490a4b438e3640fc38f461b80fa2d0a0fbc1c303ed003e30d800e96eb16842d44b598b96162a5abc4bd0836402c1eb854122b92d0e03a84b495a31c9c9324abf84520ce255dc6031ea90ef61ca83bc947b18643228a3c956f122c33c4aaf8c5a1962176c63905d92ab62b3864b20790ade31f82b69557183430389b482c718340b14a858d5649d220ec41d090920ee1fb873a878f0f1c41d4a838c8a0aaa53dc48d16d529de2da875c86af0cd41ab4a678a32146c34b90a494b718e429b871084bb09740ac855894a717c42fa867684bb15641e9855a849f093c12e85fc949710840554a458cb6196422086e0947f14740ae906294731a7438d4a2f8896452a4c7c567131d289680987008b7b1ab42de48298c3219da2f1c8290bba178c29f86f8927b1ab41d7893c944714ec8bd4a0d8c7e139200bc6ad002d26ae30086f8931f12f48bb498582961df24c1d245025d2536114863c927b16ec927876085db103c17649338d5a449a460c21303e920a637488291056214442288c08b2b16d42ca492f8d8e42e2491c4a11929240e801877c91f30dbc31d822923cd23de0ae83711a1241aa0a5c5bb0ac21b1c37586ad10aa214c88087f1029620aa31ec63d081e422a478c52722b509ce2fb827291c7184c80c48c1a3ba1be2455cff3203a49b2442c6390a7a1c22319c5b30c6520de8c5914f07ad20be2d9918689cb1b2c28084b90fbe1fc42728f690f95209e16f91292429204e07180c2900b083c16a47f38a4613ea23ec21b08fa147a3f1c15d14bd1eee7f685f521651ea636a86a48f3f0ed481f90b28f2f0c7c36388268f0b089c3c142ff85fe1a92263c4c71ff51e0e31c840f0f411db61b486868ebf0acc89d45738f9244042b086090ae6408a0eac2e305c207543b681cc8db314047ed46918a66426a284c6eb0a111a1e31d906a8cbf18b4300914a8b7b16ec3b084cb0dc115a618f838a8a7f493441f451d8a4e1bd226ac6452079134e37f8d6689930d9436386eb063e0b7c26984c90f3e1352284c4d30d2220ac3d184d590a649b2269c5e90d0d11b631d8369236a41aa22fcf8f1efa133c6c240a38106033405144578c8a1f8a183c3071e110ed636a871e875301e490c43a59d9a366c0b88c8c868b0c7c27543378d3e113217dc45f06990ade2e58678850b0d8c19e41eb86a60d120b0c31f0f09057e32385a8804b0ae401240bb863e1422012c6310cb9003e02180410b1d000600780010e4e2ca2007d28700021c9c0078ae2802f12e43d4400f801e0adc00087270f2e21243b3883f203a211c3c08795066a1bbc012835b002e057c2a1854b02c207ac1c08383017639fa0f5c3350dde0d6c0f586d9161907ae71f880f0a0228e20b0c4bd0a3e10840578a23134a089c73e9111013a0e1c0be415f802e0adc19a800f0dde00941ad80010e4e1e5c42287d90f2a057c28082171f1615342a88f851d3a10ac1c3878281773a6c33886df1d41005e15b8335001e1bbc012835b00021c9c3cb8017108a1fc43ca86b31456057c2a58547161a21243b3883f203a211c3c084bd0a3e10840578161134a444405d83371446027473e838502f905862f88645107e407422b868b0672089c511415fa0a62c3205dca3f1445009600780010e4e1e5c00b8645108e440435986190592009405d85470cf216bc887875e8177009400b80010592191400787270f2e21143f8879520a62c3428087cb0b5e0ed42a6865f070e3d02012c017045e000432282c9224a048430c800f0c1a0adc393879704f2212c39988450fe21e4442387c922021e543598a2b01760e2c0128a8302be150c2a3867908ae16bc36286c9221e05845d385cb1745058625e8ffd09ea0ffc1ed85cb02ba27b20afca2b045e44948298813189a103441b8167156e10dc26183af174502ee164822f0c32183432283350d661bbc1af8ef9213a4b3c1ac8271098607241d240258c32090c4258733107e407442287f10fb2211c3e686530d660e241c5833d20c2036c2f385eb0d1e1a2c5dc86e50dc6115c28185050412122c25282c5009a011c236893c802f003c0008727056e1e5c4258733107e407442387810176299c4de836114be005c1428a2e802f0adc00780010e4e02ec53383610f2e20fc80e822906720b84345868f14be26f40b0815f05f62abc499892f06460c9418f884b0e6621143f887d9108e1e1c88087950d66090c0128b590c0e07ac36f85bf09aa134c0b283a9002d02ee00780010e4e0adc3cb88490ece20fc80e88470f021e5419a86b30dde02ec1ad853f0ad2150c2a5851d0b7a1b662808f8d030a3a6a2dec7f313c515a60008727056e003c3ca8797108e1e0441f901d10921d9c05d853f066a1bbc1ad86b31596414c3dd85011f16)) (q (ReplayFast.packedGroup 6 0x18fc34988b30d2e1c240a886c10f7e0ebc51285af1e6216a42d088411f6a3ee42a18faf09f21b7c7b2821123a12106349810d0c7a214c50682bd106f1afc58547bf857a1afc5704785857a043431e81510d7e1e1442a82bd021a054435f863b0fea04642ff85bb0cb60ad48df8a208f0b214c3f8885522022a2c2dd88030f9629949388a788e131afc31e82bd0e1214944d14709857a1afc4598ae08677043436381510676447441f8ff306ca1c3219dc10d066a18f438381510d821afc34983650e121fbc3f8837b06762c2c28087cb091e16cc08c8a0d16390cee9388ae11f3e0ebc51289330e563e642d78b1d0c7e2dd2116c285101e0cec2f0822d03aa15d23bac6970d2613d2384c36510a64662345c04912b5192620d8c608c7b1afc57f82bd82a20af42b9d00f0219135e1b5917a891f1b1c49791c51509083635f8afe821b22d4106810d0d4e123c59a89a90a3a20fc7f9836b0db63c7c8488b3116722d5c564448f934215cc45a820d02a2181c3538529223a20fc7f9848f06d61b6c78f86f116d22e145ab8b92891f15cc45a8151223a211c8df8607075e1f2429486970a3e103421b809d143d0af615e8850821b135c45a81510c0e04343538697041a0d9488e88470f9215cc28f85190836148424782c915de1e1450f448f8c8a123c57e45738d2e448456f420d841a2ca226bc20d09ae0d841b28a9089af22d4106815109ae2a4468e8a7102a21a5c8908a63075e22d4291810d0c0e1a9c1068a910ffe2a2431f911d10961ccc42387c90a3e2604206848f086e0ac442044d7916a054488e883f041a181c37485610d4e1a5c11491db22422d8c31e90071705123e20685f10c0e0ebc34a84310b5e2ada106c10d040b1a4c0fdc727216d06e63bd877503f5058e0ae914b0d164182086cafd021a1a5c8038aee821b22d426b87bf02a21a5c29b810d175244843848b52821b3fec20a8adf082a1b0410d840d0be21efc31c8151116a181c38386eb0ac21afc1788523075e1fcc384884712c2258c88087c902c62894620820d086e27d410283f50372123c04e8a3b039a15cc818830d0e6e1cac0868d8a89af1efc590815109ae22d4324870915be49c458447098bfe148c1d788370fe5192634b84d71ba2214439887f302a244f429391211371135e31681510d821afc35386970d261c2442a885310a244043ec873112fe40248908521227a2d844fd83af144a16bc2d88973176e2ebc32484b90b52135c2d08fb90a96151c757829302e24b3c639497f82a21afc5c0913d0a4e271a384c7090d9e2bbc4bf8b57161125fe8698b1a92e716bc2d8918b176d22d635f8b2691671a5c89047bf8f7e2bf2457cf2709f5213607984b4906f41ec54647bf80022ca43498697219a1c6a34ac523144a43f437c45b780022bf215ec731223905463608b130d82054457b42bb9f162c0a0a8cb2d107e3fcc52286c70eda16dc52286c1116a22c40a8835f06ca4a1452e41519ed21b042db8695140e183c4bf8527116622bc596883f1fe621143f888470f021f2452286c702a241ac3be85e70bca18e453f897312461efc5308a75013a39f43e58a2b086a0af415d832507ea256a34ac6c10d2a266a3dfc6a70d2e20da34acb2d107e3fcc2db8a450d8e3da436086950c76213483589b506be1ed234ac6c70d821a5c34a8a2914ba1ed41af906b0efa18e453f87bf14d928a61b2906b0c723e4a4dac76d14b925ce3b68a6c8b6f3da40a886c10c9616dc51487f30d4e1a544b9851d171626d2514c6c102a229144228a290c961a4c5ab8b030a761392514ca450b6e20fc7f982390d8e1afc7f8863920d60d7c51445b7948a1b1c36085b715d218e4596883f1fe63f6c8354b2d9ed21b0434b87f322422b62522c151165a00048ab45b78d2e401a0a8c5b71ed21b0434b81510d8e2cf43b688510e621fcc5224b3d8b6e05443638f690d4e149c236484d8c7608a41b7884d192905463608151162d2cb63608b16948b44844da41518e0e00040a849a7a11a1fca0a8c5b70d261b047b48b0f0c6e1a9c85b8b11057218042da90770a4605422dbc6c1134e2942281c6c9148a0b142db85030dc1269e36089a70d262c5c3278a3f80021c6a4ecd0a1090d269e4d3835f1ed21b044cd86a70a4e2c3c8da9090934f3eb47b486c10d7e3fb44ec89a7047228a63da828892e71bd48e7852712e5269e3538695167a269c29386f10c0218343078b3f165a191451449d99ed21b0451f88510e62473c64a87f30d2a3ffc4da897324e2135492089d913ce01944e14fff8d82279251fc6c70d4e424483585e7147e27927f6cfad0d32466c7f64ff18d822ba27f6c6c11fb70d945634fad8d8229427c9d00714d928a681e8a289f173ff45744f858d9218042da92808fef180415787f70df1291615785b503ce1d045224f798a96323a7b4c6bf0d822c525c6c6c723be24ba3dbc7b7171916f642387f5039d054629085b50d9218ac32d881f0fde1fc42de87cb15b205445814f638d8e16f27abc64d09013d56316853b0d9e1c227a8c31f1e9b0dac88a91989e83468402c4f27a0ea0092791c62d057e4032790c53d203d3be620492d69ddb0c7c35786e29d8742dc34e91209d371b1c3844e8d846e2632745c2b9071938fe7f9876c851b083c0e1828d03dd38d6242841925f10f3e1b589ac84af) (ReplayFast.packedGroup 6 0x13963118353046646ec38244d9830233fa263c6cf0a761c4225dc68520b908463688210875b01842fc84210759129e253851e8947018425e86d5098d123e25c86cf0a11112e07282d8886f15843039087223910c63cd833e87af159c2b285d487831fcc87e8c40874f1bcc1d3868523c90e9e83586810de50c661b187b8845b16b42d5839b0f85084631a859883cb1bf40f2865a841b46dc08d42059fe641b20a8c68f0d121a0c1b2844b145e128c82e414b80c201c4020803f00de411a009c0610626004c18c410da1b22afa030c0610d2e08442fa85170a42191c3268205021a052c365820d0a02054435f86a70d2e4484116893d042e2c8a116c501045a20cc398913d169610c45ad422d8d9614043e58a850b662c62108c06104220832102c20500c1052e0a58061045a1a4c814422d8d2601840fd8837045a04340a8911d108e1fd46e98b06845b01840a58693216e052c1168b0714aa0184349871d0f3d052e106814b000108b635f814b041a000411680610d262964327871a845b0834030814b021a054434b869309ca0004890871b0c9e2922106c693021a018410681510c0e4acc1eb88470fea0434106822d02a2181c34b833b22422b52116c0610d2608b41d3883d0e4e2bea1d3c1fb16cd08b657280610d264adc1af810d02a2083430383c12566211c880876100761a9c2dd884b0e6620fc80e82f10d2e23ac8908ad5132e0e9c243832304590f061e08ac288631b2c1e586350a690f061e080610d260f5e0fd8afa87871c9c8ab43c18d7e2bfc086869300c245f40a8911d0b76211c3fa81cf14990c368aa90a121910186030830c87433fbc519422d86c60574116433b8c5e0f5a182c6ed1299086e364927e839b185c25584150a5e1142030c14b0d7e2cac34b912100c106ee2478a2480c30544303806102961a9c34a8ae280c304340a885bb029607340dd821b16be16cc5da8b970b5e085c5d6918b00c22dfa0e6c1bb02a204342d9814b043607345ae8b950a460ebc36086a70d2e0cec5be86432012106c2528293090227cc96785a1000214747d58c77108e211406c91010fb20c1219dc1bb02a204342d9814b043607345ae80611729073618681bb043607340a885af02960434030821715e6462c586430d82962c0215ecf370ade3b6210dc10d02a2052c2d98b1f021a05442dd814b0d2616bc10d85a90c7e2c9210dc10d02a216ec0a5821b16490a363659142843716bc31f86931e62105430b904f051a359a0ddc14b0d7e2caa030c523081e05441d784230c0e052c08686c10d2e000489e829b042e211c42291010f921f645128933086e06ec2d780d9057a0c142d0821b07820f0c1d08060860b05446208039021a28942e085bf029600041d782f10d4e3df4182830d1ece362c3bc83250dbe12ec7d985451d6605c4441913680c31a4c3ba8bad00c22e9a15ec48b1f6e086c1e083c307421552108c14b0d2628fa0e6c6bf039a2d3c349814b16ca191c51f8b64839b052c0e682110c8e052c1088693147e2b52108c79516a107360a58ae315aa073456b810d0d9614040a581510d2644f442287f1150a2b7400090b6839b2b54323814b000242ca0a5c36b039a08440a886070d2e448435382bd0296402429086f115b5052e15e81cd02961a5c890853d0a762d1419d8b46857b0af40e6814b0d2e448429e8ad2857b07340a58697224214ec5ab8ad6839b043410881510c0e0af40a5853d0a761b1c17886a7075e148c3f984e5108e211441f91010f921f643f88ff3144a310449985bf0b8200e426c850506d641ac2f284370862036424d895b0fa2002c3b881cd219621d45ab88708a0b1a9c08686c7057a08440a883af0a461fcc42287d90fe213644239101188228942e085bf107e3fcc3e484e50c0e052c29e82f10c6600e421b843101b2126c3e8877112b6002c0e6809d10d9136628286e5027a1362319c5e50ba30dac8354211829614f41084573875e1b1c31685bb0ec217443fc91011fe620e483583810dc5084634b900704210cee08681510b661b1c35386970d260cea10bc501075e1fcc8a482168a6b16cc89a45038c0e16ec88e84f58c5a1b1c4238845107e1fd43f88ff30cb61b8c1c0877c89cb200c247d0fd0fe50f5e2dd8534857b0af40a5853d15c90cee4089091078a214c27a87f122990af6106836b02a2181c35386972012148437882bd15f2106c8ae814b0a762bd215ec10d041a0dac0a886972012148489e883f1fe61df430386a70de2052c252854117220f5c29d8b0684231afc57841bf94f62d3a0a5c709057a0cec086863d02a21afc35386930422052c0df857310a61e1432584e5023221548808803161649c4570414b968224bc2dd848f02962e3442a88530a021a3c88087d916761de49388b2e837f1b0410885cf057a0cec086870702a21afc39581bf168216ec7f341bf842215cc3c282790ae6214c3f888550fea437c15e863d021a054435f86a7023224344848b1d0bfe18b42dd848f02962e3484086330cde196c28281bf0586140a108c5730e120af4086863d02a21afc353885510a644043ec87f104221efc42088b30b661f2c58548b396b62e9430b84ab0a5e105428084b921d61142420c3af126627dc5d247bf84222154880810d0c7a0af40a886bf24e21efc4998b1c8423043431e88552202))))) (q (q (q (ReplayFast.packedGroup 6 0x184c2c592310b5e0c3c371435780e201bc198820f008a241409086a922aa20fc12186ef0e0e01b4329862d057e1cac16d92b11e32237c221830e8243223409088fd045e083c02289050d5200f402080430c5a18041ab82710562417c42387f50cb616bc2dd858b11dd0d5e1078045120a1aa430f850311dd070e316860124ed011623c890b099611e40e1890b06ae0114449847f12150d5e485800f08f2070c2b783570ae60c7c038806f066600fc03989131122244409089150bb221a42dd810f1af115ce10784c911d10d5e007820f007a010446a8889119e08bc090862504e2011446b82b106ae23322b7c90b03862554299c35511190d5e1b288148387242c23c81c3099601c4037835705e20ccc0e580410a660c7c76d4533807e00f40208043063e3b8476e8d5b18921bfc76f84d102ee21ba1abc357099724ac23fc621007a010c23f435786ae2554464435791c20d5c464835111bd0d5e121835711d2083c0a5806105ba0d944c28ff711f911fe20a853308b111e6485800f11de2414474820f08f21adc2b988fc88f30484446860911d21adc10784790886052c16e88df06ca089c247878311da3ff44724479875e01c403783311192010402181cb061e3b72235c0491d8d112e01e804319223eec2158fd688870b9c0a5441786b625521fdcd4f187e05ac70b43f98336064c6e343bd99aa065c651439b920a0c3e18f88c885ab38448d48dbe854b39cc75f856f1d5107666a881d91c31083e107890e853f149c440429d863e3d4a145cbf31a96059c69c4269828235ca107c20f11d224140378073212e144c01f803d11da14047328d97191205ac43242459c2e133c699423b8796416a107c00111d107de489800f1231070e477800f121501161a9804481c31584845877f223d02364d387ca801f1af40074045845e188c90e400d8096011c9168dcf195e0034022808d182e070c07086170c3a15f411d8dcd1c0a07dc6eb8245113e2264107856f1bee110c6f841f781ca2012070c00d245a07dc30980e104d237dc0258dcf038600340fb86130afa37340468c170856225449082450ade375c3348e0484d3012c6e781c3001a07dc309857d1b9a023460b922d07f619b433383bd1bae38146f882450ade22620fbc047195e48b40fb8df701ce24220fbc1f71c0a083c13441f783ee070c0468c17008a00340238caf0096373c10985790af637c46e6842b112a09146eb80e505a909a60e1808d182e227c494809d10f107de0e1808d182e012c6e7922d0afa08ec6e68e05041e2544494856f03ee0ef46f841c3811a305c006804b1b9e48b431286190c3e08ec70281c307f607dc6fb820f1251070e006861f0c3218940238caf245a0ef46f881c31bee039c45a41c3a45a012c6e7800d0c32187c11d8e050c4a023460b820f085624a2046c045001a011c657804b1b9e48b42cf84791bee023431282690c32187c6e6823b1c0a083c0e189508477084c1ff85a30ba50236023808d195d07de1fd83f91bee10ac6f84045808e32bc0258dcf054637b414a8dd7008a00342f88e070a96146a0e1c56f01c337c402bc3f9077901161c28dc6801b011c657804b1b9e48b45e1800d01ca039c6fb8045053e0a9405e85fd200a07dc7024045808e32bc00680e71bee038460b80e51bae01dc0258dcf245a07bc0fa8321038616942d18dcd04e2381433c8245041e227a006c047195e012c6e7922d17860034022829d0386015c0f7420f8896195c6eb4057a45a012c6e780570b4638140238caf001a011423f84791bee083c0fbcdd70cf2195c47f4057a45a012c6e7800d008e32bc0228bc303ee0a72022c0c5005600a40498095209e0a2c1ed400d808e32bc0258dcf245a01145e1829f052a0a8c152823b053a375c2fe840d200a0e6c702800d11fe19e433b848b07f611d41ec85a703da167402b885b0a9a472a02bc8e7008e013423587cd10aa19bc483400d808e32bc0258dcf245a003402b8bc30ca6195c6fb8e0707f611e425a84230a8e15347008dfb082e0a7c15285fd208a10e426d8df109960c3a20bc479116603142d28417012617f2225c6530096373c0238caf052a083c225490987f622d623c84b49167039c1fd8479254a0f6a441d1bd10eb0184080487184a6171a436c60924bd118e4368fa708c63e8a436c46708ca3e82420c16501f24a7241cc4e107a920de07881b4906704cc665481181d206da39acbd70e6a2f423e1c0e3206d048e07b813302451cde06c87368f7f03dc89b47af8b6616c4590479f8cb641d482f479b80022c023c2c0e3036d0c0e1818d188ef30c7c25742d180e201b4168477580022e723b8c14903691d8631592828e6b195c5e747118e22355c0ba8bfe8e2305cc388471d9dd23d241228c8e8e2305dc62343478c1e4aca17dc2fb068d1afe35f8c8c8e130acc15f88b88e0b38fc41846f38c1a1aa42da927909f51afe76681671cd51a9e7e78d1b08c63f0a34acd1508ce3efa347c6a91f091a267ea8fc508c6348227ec6d5097a13f2341cc831cbe05ac6c8466f8c723a6a31ec3fd080e120227ac6010d5213d49594635810e2f32319c2b90f5e00922f2c22521b913f6028805509f9170618f84868b7f189486345a9815602c430c808e8b33188c38245879ff617d42c34535a56a1cd43f443a78c760e9a282c3511e15) (q (ReplayFast.packedGroup 6 0x16bc0e5401f8c1a485200cc045003600fc45c848d0c5e022445f860d11921ad4036807304ea108c25a8019018a00f400e801f008601c40f883db116e02ec15e829f08ce31fc780842f061d0a7e022801b007e22e4246862f011222fc30688c90d6a01b40398275084612d400c80c5053e3384187c6f90b2649e215ec089008a22fc01e8c79085e1bcc45d403f857a02e400d801900da011413a80c500de00fc01e8877036a06c45ef42bd80da01cc00d8275084612d400c8045018a010424682bd0172337215ec01b057a0114036803f00e20b6415c8d64857b232400d804500da01c417a82bd05b20ae478742bd80de01c4199429f807a010c682842f17c1073e002808912d6252c14f80050036259c13a893b119202244b586010d6a011446281cf126212344574275857a09d20e7c00511920114462808912d6006c4b39217107e407495a891b108e1fd40e785af0f0201bc036807100e609b42cf89590fd2229215ec30f057a011415c88a6861f006c47e42bd8112242c464804500da01c400d82d9000a01bc19982bd05a32c8418f8f190002250a15ec8c90d6a011490b884510961fc439982bd11760c7c5678389116e0d7c45e42bd91920e6c1b384ea850f0d643bb401b9192006c13ac005121d006e038806f066624140388073003615b413a801b063e010402187272209006e020804300360d5c477401b863e01c4039872715a2006c13ac3c30ba9006e01f8d7b00863d9c037801b003e01cc2b7851307ba3dbc267812b11f624fa125c0891215090687288470f02447c47741f782e2059460f41cb83de2002067c31f1ee902ee2318d051a0e11846814089800a02dc487400f8c86129493740058396003c0448579120a1b1c125885510a221643c0879d0e660da4002894f0176033c48a8275045222744078c4f10ed02ee0028905008a01b4038808905b2072c2bc80411cea22743cb824111ad0016482804500da01c404482d90396003c2bc851d0082313400281f71cea225c3cb824111a900162bc8905189a0da4363824b10b21ccc428879d10aa1e040e5800f011202ec46a8275112e0014439424b8eda15e2120c35112a9033e36380890af2245406788d68397147448541b9885a3cca070c7070e55033e16f88f881131474485857906aa072c363876d10b21ccc159800f01123c3443940898af20da431d835503961b1c3b688550f0e17942b0860b065a022430a822505660a1c42c87330f020384121804505a201bc036803f00e201cc1c6824b0492033c0dc8d6312aa05c443041b9807e0104021807100e609041878f37057a10947a580a103721d22187c40d007a010c37f845910d6109c212830e848305c40ba84d31ad5072e070857906aa0da4112851d03961db442a885110b21e043ce873312d2003c4a988d912aa0d4443d8917189e203a0e5c51d12161b3430a800f01c215e41b48355044a090c31d8045003200744a9895d11b2182c2b3863f12aa0d4448b824121f21e82070c35504860114168857905660da4112863b0a3a1bac020879708021b344b4800f0c2a254c4ae860b0a6a072c2b3863f01c2245c76a8ed7081a0d0c2fe44018af20d543cb851d0eda21543c087e912d2003c4a943558af2147420084550c2a255423f83550eee487415882330a050d56200851d0af211544aa8615008a132c44488a10d561b1c168835488ff10042bc895508fe222445082df0d8e23e223fc4010eee255446482b10af210044aa839b095d115645189690eee1864158921d12aa08cc46e87791231100628e8401114625a430c85790a3a00f402086c708aa2464119834f04e223741b4876d05620c7c87344558d8e15e428e836f04521a1c428879d067a057443e44018a66100439483530af21154158847f0a07245c46686c7063e0da4873868688ff0ac42bc847f05be15cc47c447f8af208a431d836f23d200fc01e885d071a06bc38885310d7d115630a800f0af218ec01e804104e2442411185f70b5e11541b7870b0ff215c446a847f0a0623422b8c5790c760dbc01f803d0082010c16f88f90d8e21ec4a985a51aba2ffc6c585710f422ee4212892a8b4b043c4a244558af2147448b81f7119a1b1c355831f0e0a1b8a200c8a10af20114168851d099614cc44486b90c2a1b1c1aac31f0eda214c3f886e3080216bc44d863f0e5219da13ac04500da01c41aa82d90eed09b60208043157907a63128601007a0104021826d04ea0ac422c84550a42122c0f489aa8b3f0114036803d008201c4312823305b209c22bcc045114d0e9e1b783a68ae71b1c48243a784520e9a28ec51d11d115be309856e8a3b1acc02288a706d22414363868710a21cc428e88648adf01040218b588a07289446744cb9146003c44b4479821e35ea1e0c62d0cb50c3e0218f350dfe3c6a176cf3708563162107c62d210106ee30890ca82430124419404591d20c3c0228121041e241435486c70782237c11391cf108e211441f91010fe23fcc0dd88e108f223f431685bb1ec61df4371838120ed06ee88085610dd6085c0dd893305da23b42d788f52316239223cc04303990f061878121008a241411c8443119219540e5884707824404470882f120223d42dd85670c96405c47e43578c26162a187c20f008a241409086a922aa21143f886c706ae010402188ef11fa) (ReplayFast.packedGroup 6 0x37da2d8ce830cae3b2a2d3ccbf030e36aa2d2c4ed070e11622cfcdb30b37063c65044198c9a1214241841907b912ee2758cf88763396c0c58dae85ab0b5425d8cb5033e3682134c2691a9904861d881208afb368c0c28dd68af305fc0c4818b1c95134e6ef81851b4904d609d813487d71c541a086a487630ec475a8dc31a9a0fac75f43b18cae134a008c3b10af200ec39d8745085e4b2400891448af31d143e244d389a60f9c75b42699a8e195c6aa405f80be1d343a84201849e09a2090cd471cee3a1c10081208aeb04f409d81331b7515ce3ab874725f9110e0278442899712ec265818d031232821d9d03f07660dda06ac57301aa03746294573986a036474045719c3e33640c98dca8a3b0fe428e41219d023a1c6dc83f5024115be78b83831e5d04d60a081351a5111661fc84588acf1804354879e8933447435884988a7f0ae450445359bc238ec0c98cf48a67397c760817f1bf114766498d33030e3492281c12b0e2a49121f5c3eb02410bb602482ec89d7063c0c38e04875710b41d544d39aaa04846e441fd89a613ac10481fd1ded13ae2698eeb04023c5a269c1ff0416081c778428ba2220a2a265cda91c22061c65e44bb897606640c18195194512ee16a818102fe32a2257c16702ca2ffa1fcc3bd07f205fc0c28cae877b12bc1fc83bc895f32d46d081a11c35027e7a0809e89471a2423284611a1d001e1f680068943173c1ff857f2175123e36789988903089c30784bb0671049683e85310249086e2da821a88ff0afc501406d8ab215540aa80f100d911be11782ff8aca187c2fe429780c20bfa127c13f028605146a441c18b020ca43c440f381e619cc20484b480a7070414b8053080a16042be824f061e4952234c6e9104d118e030916287f306041fc4459996e382c0c38da288ab14c4533411f823e334c0bf81871981112e71c8d4105ea388a221c0e5010110de7b8842d1ed5109e2138c8b17f605b46174427884e399c0bb8d40884f05ac0b78d988427014c1098080884b36740b28ed0882f38c472f86571ce1104e0d18db6882300ec01c8035189510066d9818719850f9615082210bf90ba6210803283bb0ba40ee41ef8192031c014807703dd0f6e114836f06790db620f836c87b314fc64a42418d561fbc3f885750dc6072418e8240878739ec0f743b98d760b7c24743ad9bf210ac60d421f8432087c037421586ca41ac801919e813308c404c40ef81de096c10a405b811e016a1d5c0d925f90e6e05780b1004e463a1c8c035007631d462e86df18dd08fe30e85fd20de08fc1dc8032800b0014251436d800a0eb21abc0050c690d560028d608687001494242eb800a0baa18dc00506350cee0028390865b001480d4317800a0eaa18ac00521090c4e00290ee861f00142094307800a3faa019c00500650206002808085db04e441c41b985da06e479d842b1e6906e621781b885db3154629842918a10b66320868c8423084483f8a5a85a31a8434e869713050af630688ae83ab00e40ea42b58dd210da14fc5ff067500f6246803c845b17d411642878d5a27da13ac6a90fed052e355814a803304cc00c426d80c218a2125c06122a109060308312846f018418a422580c21b0a006c049001902d629c80b483e30db447941e980c211ba0eac2df03a9077e11b8f6c82c31abc0b041cf8c0a499a0e5c6c10fb506de363882c82971b1c46d411180760f92050c6031519006607b8110800f10ac1d887450142001c0088018819b03347538ed1034a3362066c0cd1f3e063469040cd8322063c68040c5830232b205dc4d101ee04cc91440898a5213ea039c351022501c667b8f09043a1284321841109020c1c1ff83d680df018418b406d800a3be202fc035019a1cba022c43b0156098c047404380f201dc2eb40418d521ad4558403f82a6220a01ec40f0c5e11a200fc0f1036d007606880d717c5006e1ec81df07ba166c2424019807610ac1f69144800b011445380050032237a002c24b000a010c1b0801b0b22052c16e8abf0f46212c88e88ee803700640028089082d006622180058112011400e80710036073c00c801f0b5e00144b2892d04da255c2d881cb12bd001600f85af0032073c0028041008600f401f891f0b1a162c48e86930bde28fa01fc019007a006c493801f0b7624aa01ec01f0b5e006c1368073007a227444b85bb114100f600f85af04da011400d803d117222c42dd88ba807b007c2d7826d119200fc15a8631044a1ad401e804303f2122c2298521048100fe039801f0b5e09b4022806d00e2006c16c88c9011201044a7870906ba017a00fc04500da01c400d82d900322324002806f003e249c039889d0e120ccc168401f803e0114036807100360b644648089000a01bc15c803f066625a44a4831f00023c62039c04500da01c400d82d90112167c143403f8b7a485a00fc0450036006413a88c9011222fc45c88ad11521ad43179283110e167c1ac81e88033007c13a8019000a000449a401f80360114036803d008601c400f803f05b20bb201fc2750032006c49b801f00da01cc21184b5039e01c432b844b22ae175a00fc2750032006c49b8045115a0ae4036801b008a01c416c8275003601b40398423096a3cfa00cc1cf0032011400d803f117212343178089117e1834464801d00e2007c42387f50cb2))) (q (q (ReplayFast.packedGroup 6 0xd6c1ac86250e7a0efa049c09309cd03065e386530006455c2a682d7259a15bc20c829905a60ea48ce80c08787101c42642d7816e194c001854d00c619e47738b4305ae1a7c1ce83c308390e761ce876f200102962e980a48a9b15342b280030adf150425745658ca615342038297096915365e3800322ae194c130800305ae0e0a299c64d24dd140e14b81b485af15142a781570006455c32981b521c2038c02182ff05d20b5c0bb800322ae10641fe8533178e140a299c4a3085a26ba257c83d0d3a40221d6c3ad1be50f5e88984af07ae3512281cdf91faa068468a44f388ce3442275cdb7031639ba265c60902ce05945f844c19cd6366c0b58c8c84d3130469d82691c291306260826902ce2fd2260c56f1a9912ee2be884e888f160c2fe42c7820605b470741f783ee4462144c08f015105660ac8417051205941634175903207640b4817517d5110e0bb8c22880705ac63543d782e230ca1e1c35b06b2096c90f806e874b38246ec86571bf10e7e6748dd5032638b21cec29920010e66058828a8707056420b817f0a663c0c32b8e08864305946c14303804e030a17fcc591922195c64142e99ad6367c32b8d9085af3f447a386571fc9060666885a7030205fc655425f84be0aa20c3c57105ae331c0c38db685af06040bf8cb285ab1c441d242c79ad6195c6cf41d98cda076208fcec11b22059472f40c58d42047c0628cd28513105c0ac81651b2108b6144835a83fb363463e816b1cb105668198e888243399c0bf8e00820705cc0b48d38814f106c31e40038a862b2c2a1800302a6040a001cbc70005024e27580a71961006e72a818b1b59000e00182970ca6018c16d855100361c4c369871501260b5200dc003052e194c03182db0e4a15442a68707003647ac06380c32156193c015835b02b21c8c96a828b054616b4130848303fa048200dc0030a9a1c94163840b25da194c130806307ae006c2a8841c8037191c2ce835d06b60b5c12585ad045a0e7400d42d786ba0d6c1738375064201ba163c003052e194c03182db0aa215342654093818e024c06142a5854a0b1c6a141f78cd207dc0b38bee858f05c4618426982ca05c461441dd846e07741884003a50e000a052cdc91d9e065c70e400384d2153400182970149000e3298063052e09a4001840b04c246241eb8647058d000e14b82690006057c90492d4800709a48f582d70aa2000c38381d3178e12ec66642d785ae09a414b85650c3e1c5c3c742d78a8641c2052d2cf0c9a0292163c61f0f1d09a613481530a86040e081811684d3000c2a885430e0e18d412ac001132d000e4a38002824300040904135880643ea053c18b1a3d018e03f825480071544329800304be0964135806308164bb41308513029a04d482091eb0b4a0ef2031c00304be1c942a88707026a09a4031803f028e0c0c38a86d303a6490c22183bc80c71c94001813504d20964132825f014e018c34f815900dd018e39282250aa215342a180630e2e140c21e85bf058d018e2a8854d0a864adc39191eb0bea018c2018513029a132a053c725000604d4134826504be15442a680a7029a490c26542c7a3d6132a053c1590aa215342a187070a26100c26081d3014d09a6135825904ca1cf491c858b06b21a6421e871705f504d61638002814f13cc5e38483026a09a405385b107063ac2163c2970a8602ac048851a852f01e403a85128007000c2a186970a31098620585d704ab01ec28940038006150c0e841d380021eda0e8c69d0a31000e9438543000617d428d40038e4a194c39181d30a060d64001840b0a2601ec8c485d7214e16443d3803125ba111a001c54315961c941ac803f0a86074412a851b0a86000c163921f05ad09562a186530cf209820acc1592096487a0e8c72506b2095412d82670cee0a5c0e89125073e131417441d38e46140c2a68653046645f41f5868d08160e64289807b00ea46242eb861f22ca074c17f83c309120a4c11646a1823e36c2346c6530cf2150c1308267083619da241c5d3090615f233cc3a9233a144a33bc5510a9a096c13384210192132e26583bc882b023c20a423184620c1a2bec57d031605fc71742d785ae01ba130c0030a35094613082508b6316c475d466d903234fc0b38bf88cd307dc69a4609984205c469b441d994a0ef2152c16502ce2ff2053c2a51d6a182475e8dc309c62ad2052c41d0155018e05280a700c5199e6be81651c7917be2f8901084e717bc13946358c6a35bc0b9817517e518d661c8ab91a95105620a80aa8aeb194c31a4135826a15d232acd55188a05ac70e4635a1c627ba1fec3fd07bd099e12a82668adf05ac61e4503829a140a221c4430ca6173c2b7438388523adc9578e1c87030e0c1c083871d490e0e79683831d09087610e90348a7f0afc29f46298c9e0aaa049c02901262efa30ec2bf141d000e2f880028c233c54713819b19c918263048d4c8c1704f494e46099d1e0bd473945e5827621022ecc25b05a5048609080d581aa17622bac5751a4e04dc6a44443870a0e1c7ad40c181ca110c16380c1018e00ac04a83dd1ead0046217801081ab036c06a45d981aa037c06b8c3c8ba7174c0bf81851c09174e6da818b1cd916f60cb8dc289970fe422c85bd0907195c1d8441989060ff420c42d589960b522dec4eb19890ec61d8817f030a) (ReplayFast.packedGroup 6 0x17e420a425984b209ac2fe460b8d261a5c27c45a798ce169c720459f8b3e2a622d1d02b0b4605bc0b68bf08b4730840bb8d368923290c18f8a568043124401042cb85962bba248c46108ca342a1f8c6df0921093e127860b1f960fc47d2424d81ee11aa021c24d0b46010a0b8c17117ee059c69e417182e20594615460f8c1e3ae41f78ea88c1f0fcc1f68eaa849f0fcc30741419d721b7c75f413b8276093c748813d0282353a307c3ed07ea3ec2305c3ef07ee3ea2304c001156517fe3338e988bdf34ac6d3816b181109ce41a82728ba716d42dd8a7c8b7f0fcc1ea45bd8a96414a139c2330c4609cc2f785fc8b633e342708de68b5b03ac438923c8b4f05ac6bf45a59af638ec0b58c648ae315c495b459f863e2bf22cdc31f161115f60b58d928ae71b1c18f82df06ca22ac912423b8da208ea2b8c69d200d15be4a3908e8acb13742718de48ab735dc63181771ee105ce2ad856502e605a469b45658f1a35d22adce0d1d2605b46a444e78d9e139a2a6c6f7234a464c516451d80022d42289c00116d90ab632582ac8a07036424a44fd828e0a2a279c14707ad0c5e8ce831689d7152c56544e78d8e2c2226cc52715a90d268ac834889a319bc265d065234912d63638686895b4a1c56944698e0e000457d4397a14e16440158031072e0c1a1fccf811efe137c6f14349a1f6147a182d01d06c20d24182423582da3602118c41b07f208d41184451a23a41743078a18887b16d42b343db86de240c1ed42ff8d6a11a20a9c6e90d6612e48948c948153132c17f4091816202a40a9923d087a185c0488450864339141908ea0894719141648f1c893f361475181651c8d12661a9859884cf099c0374425884a39ba17fcd49186e05ac706405f808e017a174c5f10bea19d2100c2e904020bfa20ac5f10bea1052224ce0f032e36f221fc43f08923a92240c44f1c22068c6d040d1840e0344305424d87fe0934109445b88b611640ca8cae88df0424019445b8332116221fc449087d116667f8e4b032637b216ace671c02065416a4453827204fc0a28d28831b06340c184d8831b392c0c68cc2889311242bc8db3032236a2227c197033a36fa224c18302fe37b2118c41b04620fe2222cf9f0312381a221c2eb046d10ee7c88f8d099a36020f4c5bb03d1054e0768153087510fe70d81951b8d015e02b82b7108510e6328846e878f01e41e3441d9a124a2a20cc37312f50ef630783bc8817089435244078d524642200c79d0e6212021fcc61921290f4e2f885f50cf50f3e7378c8f02d636721dfc3bf1aa6310c0b58e1a878731fc6c7816b1cb50efe1df8d4102ce2fea1dfc17102ca30ba08ece01023a399a166c40b080e19f2165c31f152d020616582cd01010ef63038a1885233fa414843a98336333a1cec39d075206540cc8cb28753331c0cf8db6873b34046f781931c9906069388180870b0fe41de84010316166a100c16b082d060605580911ff5037606e81810cae16f2003c0d9000d06ee29281ba827704ec10043818c0e126216dc13308b5070610c81c0800b13f400241e58d7a07920b1c37102c50b5e31586f285ab37ac72481971f390b1e1b183ce84c336741308f72851f37d470285931b9d0a265658fe90a35098617a8ee884a703642b941e19faa488c7a441c5838a3f3c645842b1f6907761c08f151eb20e1474a41d9a0da41cc1e041d18f5610b42178f5e838b0714639842918fd0716216842f1f4d06067678e850cae3af206ece0b1c3a195c70a40db8302037406d8f3c83033a1406f8ebc82eb0ae415f8a04820705d46a581031afd05d61638e9d02ca39020a9c449051104860ec8175024230740bb8d32824305bc0b68bec822317fc3028a18818307740f040a799362f8c0b58cc0803705b422140038036054c001864d014e144a05dc0bb024206140c58db0817738646e281971d91018e0318e1f1b96065c768406389d605fc0c28e068007000c00d80bb251e018c1ce81868177006c0a9850280c7006c0a983d30ca6000c8ab826100c64a3c1c140638036054c001865322ae09841e987350a8a018a049cfe7032e3822031c1d1007d011685d85ce804313cc7de401b978e018c00186530042006c022844f087e030433c404580c60084329800301d602c4055826304a602440e2867880370b54001804505b6000c8ab80450846018c01082d507fa0e7416b8445018a14741fc83bd030205cc00d80bb0b3d0116031802101d60b540018093107a193434d80448127000c0494045808a156a060c76f051e0712049c6530786156a010c2d50042150400191570ca609841c1402185ae024c24f8093000620f434d864d05ae101c03182d50182455c921802081270b5c203800300c60b5406091570ca60ff48f584b508b2108c1308445012615c410480db02210b6e24f855a8043008405542d785aa000c2ad4111818a14741fc83bd030204ec00d84d102210b5603180e902ae06d212ec4a30d2a1a22060c0ed0ab5018e5e380c10a5e09741d486530006455c060826100c60a5c33c855b05b63b9c3b7828f0c4a2d0c14c81c50d2610e462f915705aa15d4049425d818214bc00180c10ca6455c13083a90ab612b424f825d077e413411080c31dce1dbc15081c50056188416b912a877f116427683870ae10ea606081570a9e15145d1845285af)) (q (ReplayFast.packedGroup 6 0x15743238521044a46fc06e810081cb1574289825101ca14e428e87750d52022442587330a4203f49678225031a46fc1af85c10c1103f629083bf044a46fc06e40e580022e2206ac00b000a157429080d50362183c072836b01fa0504323815b83620efc7a68c431c363af40a38325064600d406c815b08d6099a0a0c1b10a763d348078c431d8a3abc75e86dd10a2140421587310dea2d3a07ec0d501fa2dc451a8b530a7a451a07ec0d50a761b3c1df816703760374185887e81cb06c4289851d000228cc5c4809d0a72310a06ad2cf015e02c41c2802700ea04aa005c947000a15742908231200e192496780b301ca002c1ad80a589fa1132005c947200e131425b864308361174329833506860cb41aa835f0bfa0d7433586130cca0bc406a824f014a14ec0eb81b100162d545c38a37043a2e82005c6c7049e1aa45ea85e30282121c07e831d064a0c8c32a83910936256c3e8800b05c9075e51a8b9f04c62e145a9809d030a075a052c0d5077e051c1858117001a12ec0528411026208244ad83b11d7903963ba851d04a21aa412f808910921d9c1348185032e0b440724269877e042c00081b1237228ca0a0c1b10c1e0dac2a68bd5107e121c3b4831d064a0c8c0a081a707221a2a131cb85146a2ebc5a98c95013a06c48af425f84a21aa404488490ece00040d883a084a300045cd41bb84a229045b08baf17022e640dd8bb284a345e42a642258ce618641df8225251e19141be843e844b251c1df8167251e0d641c2843f061647541be82a104e106ee52d840f10aa1f240dd421d813a075e1d78c3a830f1b240094175a51e061a072cc011b8610ac6e040e1a002251c0728290800b05d400280e081bb051c396811b00ea009c262900701860e12009c62b0b29001600980050aba1cac4a38147070a490c319871501ba01ec43a872c83a718342034005800a05d6221855c82b300044ea40eb8002274a002c00501c31574234872a800b157439580e1000a157439580e10b0e004c2ae872b01c21c5c075835902b103ae4a3872b0e2e1b5425e87631ff60c541aa85f10f520d74112821d02ea162a070c0130aba03840eb825f01d61cac2ce86730d420a941ad873d03a503ae009855d03ae097c39587170e2a251c030815905d6129c1ad8515043a0944075425f8e560d64350871702b1075e009855d04be0d0c4a382e700c21cac38b8715065a1a9428a82d10bfa46fc313858d03ae037212fc0130aba0384195872b06860c541aa87170e2a0d7434a821d928e096413285151c56102a0acc3210bfe0a2c0ac865704c6192a070c0e10ab906b620d81ac83ef0d944c840dd814a0e1494b84bb090603720bac5d901d709a407582a482b3251c14585ff064216b432b864a820319cc1df40eb8cae07da063c159093e097c1eb401381d6157406380130885031e0a384f707fe17e2009c0eb0aba1ad42408061073604042c880c70c9a106c242821d02ea0d6c4a3841b05d6401c34e92b7002615ec1d941758a42051c2d790ab0976282c2a688450fe2046429f81750f960afc50a40c78a4212040a380c706b611360b38449889206140c58da68203251c2e787930da60402063c94705d601840a390ab089a1c540808075018e0e12240c1470e5a046c03a802d004e131418390071fd20e120b3ce4305ee059c634439b873616441e387930cf10fa621f83e9090215e46d44633887e12042bc81910ccd099e6d98c1702ce371a0dfc9c9138e26fc04689ae81d7157407583eb0d6903ae133855d097a1ad43738043037e0d542c38377128e0a2c28f92cf082a17ec0758628837f00142d7852106b21d8c2c38ffd06be046438386b90d7e180c00081b1037e18cc53946bf80022d3a35cc601103a211c42587f50e661ae44dd82cb090d1ae638386b780022b5235ac72b0ab91aae83a89ba8d430a2c967818c8d371df47908aee8d1b26ac35986a913a5191e29e853b15cd0ea629e8b70831f0644240418d831e06340ce8191034a32d20c6c18f031a386c0cc8cd4831f191c0c783a91c21063e0c2818f1979191e0c68ea4830f0f5c967818684cf157413384438e560fae383825484cf1a6c133828b088647248e980b10b22205a133c69b0aba0fac395835b0b22173c3c986d30c8e251c030868d043e129c198851504cd1a6e2ae83eb06b219cc14543eb8d360d544a3834f05ce0184395852121560d0c19682d306be1c5c1f585150bfa189c2bd806f063a472405881f70232282c4ec881c8d370cac39587070ce61a5605480010b3d1a3618a82eb06b11a2629e853b13810aa631686391389098e13182a88d0f00044eb4673a59e19cc1c24187830e19ce0968a8f025d0fb61f68686889f166c54d43178ce60c5a1f4c185089d0bb61f482ec8d0f10ac06c92db21e2127233cc52f252919de32086168ceb4a3c1eb440786d6101a2becc850afa3982336c6610cca023a334c16b1a61199e6df8c0b02ce36a232ac1410caa1b7c64081671cb9195663d81671cad185e33e92330cf5006e00d8bf302de34e215bc2b70c2d192e73f87c11ac518f636392610dc90fee1fd8fcc830303a40c04635901646f4396807d0bf1189611985c687f7195c7f0417182e20fea152c2a50ca918864ad8eb88b5b03ac2d6878e8c2f08944c7405b81da016a2fcc4bd09ee13e436b882084d7) (ReplayFast.packedGroup 6 0x16e15c847e800b14c4002403b83623d42012d0e70ef9001601280050062026c01d81fb0a8e428c1bb869d094a455c2588ad107be12ac259899900b649ec096812f00f600b401381f30186147c2fd862901e602644d0405b870a088408b835b00b5026e01880050a8e0094773803b15a21294255904d070a49ec4d08999013216bc0798e4f0a7206fa04cd0ff0a72265201dc025000a151c0318d0d207204b4297861a806300142a3802522ae00c429790390076026c25981fb21461a741bb851f0bf608840e58147025a04bc04c807b005a0b240f986288137151c297861b20722d0c096869d039500ee773803b096619040fd81790d3a40e433a81ca8077413481c803a80b70fe42b285b08077186c0968384806300142a38d0d004b00c44d18025000a151c29784bd0282072a012c05b006200142a3852f004a448c01d40258a8e122c252841b01361b1c01d853b16aa2eac1b586030efa337c7918855174228dc3fa8439004a29e204dcbaf036214ec768405b965600c604d8005006212ac02d852101fa269202dc09b000a00c4255805a8137001401884ab094a151c290817503da026c06a41ed93c6275c4e589fd0a02075e29c8fde83a714ec1d44175800a00c425581748283051c0e94079a09a0a9c0be40318a5e050429081d7006201e441f8ff31ffa2694154801520d60d7c1a182c683af0504002805b8a8e12f402d863503a5016e03084bd05d6147c4c785f10bf617d423a805b09e613da0e9c3d70a3e03b452541418a5e074c0188521134a075c03c848f0281075e4ee89d106d61b3c3598a2283a700140bac54702ea018a0e5c51f04420e1202dc94700b506ee4a3866c8353251c12c4091928e02420d3c9471d1906364a3841c8313251c85a417d928e0f92029c94700a505ee4a3823e807f251c01f4179928e16a20b8c94705f9059e4a3825682c7251c26a415b928e490209dc9471319045e4a3845681bb251c5c540db928e092a047c947011d02c64a38476815f251c92240ab928e490a054c947248d02964a384888143251c821407f928e17f202fc601155d00ee0d88ed0800b14bc002400b8996403a002c521000a0e8c005803b0e0e4b742ae81590e4e00c403c88470f92000429989b113a202844df403b800a4b74005805f00fe20942ae86c50dae268c96e85210e56003c1b580af230a20fc7f9803a80ff017c005848f000a0e8c290807f13c227ec4ea8501050e14ec76287d71fe61f743868189095101fe005805f0aba148406d872a80f31be4346913080bf002c02f40318c0218344db40158d8e2682005c947002a157400292dd0dce11f401583bb00f201fc00580990062187c1ac828b0f1e1c5c350409986b60e62005c02b077601f408b800b098a1c5480380a480ff4b7401583bb080a057c03f807d08fa0c541aa832d068642ac8e9812d0e2a1c5c0fa800b01520d7483380990842145423740a9928e092c0378515088d002e4a3887500150296339818d0c6604bc096802700ea030a018c39708f900564a380050a421ad4329855d08fa15b4309802b077601e403e807f07c6101401890a701ba0ccc00a92cf015610541c280270a3e12f40954031805602c4052856d06ba072c1858301002b0a941df8171027602a410586df04a2172429d87d3002900ae0158031083e0c1a08dd1c9060644b2005c11b0e5a00bc0054141907e0dac102410188361fea072c1630d021a1447b400b80fa0eea002c00500161c9c2ae400b801603942ae86870a42268c07ec0af1ffa03f44dc89af0a7a134207ec7f3107e3fcc36d8994815f274c36386a91ffa02ba072c00b000a148402f89a30aba036e06a80db0137026c07288510e621fcc29e89ae81cb14ec36d89c08137123c04d89b909a226ba04dc6b30c1a1fcc33f809a81b7192400783c501b6039429d89b281cb251c321841b0d66123c30687f3107e3fcc29d836b0eda1bc44be89db017e401c183869d03da3a3433285aa81b7123c06d89b913660dac38787e10519036e359860d09ad03564d889cd13a614ec0e940af936226fc442906509f5026e4e086cf09ad017e343855c80774244835863915d5008e36483230b721b8a005c00b09b60014329852101aa12f401181b106d6183c02f86c7013605747fe851f0842039442c873307160e34192832305622bc429e8eaf02b6036c01d92cf015e3354121804701720b12072c4bd0a3e3ff41b586db21221db45998b7b14de0c541aa86d7056e0db4885409b8362183c1b584db0a423ff404d885110ae21643b2876b0e6605e40bd838b071a00dc09e80d706462bc429e824d0351026e1b581b1097a1b6c8488b6b16f61b5c27c8147048a384a02fc1b117322d847fe8b810a7a1b6c7628eaf1d7a214421584cf0eca05f2011c0d5000a002c26d852103620dac30780230d8e1aa48d28bd508da20fc424838b071a3fcc3b48767064a0c8c15886db2122017c0ae8ffd15823ff418a82b715d5017e0bc817b00be00dc06b824c80470dac0d8809b2326008c41f884b02ba3fcc3998ffd0db642441c68b7916620ac418a82b681372d3464a883f1fe61b6c7fe8b4880470dac0d884db0ca6464c41f884910963fcc3b387330db605e40bd838b071a00dc04d8207027a3ff449c80230c41017e0bd805f034d03563cd855c8017001400580d501ca)))) (q (q (ReplayFast.packedGroup 6 0x44c0ad840f0c062644107824910aa1f243fa8435053e2aec04b8a19056209ca0bac0fd0c5e1484089815b1322083c12488551282139450c415b8226056c2cc820f06ca337c50c415b80c2056a07ec2ad0e060a6a05ec0b7017a265418080fd0d7a05d414dc9ed0536275a0bac6bd00c2083c124815b10aa26443fa8353053e28620adc36519be273c264898a81fb02f435e84230ca627f412488550fea03f205ec5311342265431783010c0602f40ad824910aa214c3fa87911576196416082c30b86219c0ba8bb1130e085636386af063e0b7c2b984c9042a179417c4175841e25b20adc40f0c5e180c15687012282188c4b686ed044e05d205ec303055a1c043118305135a25bc05e815a860b0ab48a08351060a0c1c05b89ec860f05844c343058e02188c4b64303841e25b424c899082eb05d44cd4301891a265217ed0390556414a177d21705cb20fc15acff30493092436d8ffd13290926316848f0ba1083e4d081f78c0a0afc36381f7041e07641b482b512f507de2dd899b05ca16bc3638605057e18b483481c905de07dc83588550f020924113899085df0b942dd82bf133601cc120836b00490b964d1836b037d0ad627a89a31322181415f86c703b20d7c2828605057e1b1c1e0881f0fe23bb44c342ad8e4a1a1a0eac62b0f790166266817700b106de3578365063e06da086c64d0add022e2a480048047447441f901d14be21143f8884722021ac41b08607021a08a431b85b300460ad41c08ce701160e4c0ea425f80022e3a120c9a1063e261a0d6cd7121c104061a882e7048103f64cd899f1342264c14f8994817b2b34156825f09b62b04327871b0da612bc07e802b0a9204040d683dd017a43b2156c25f055a117426d864f0e361b4c56483cb1f8a0f7c1fe922b23a643fa156c53904bf425c562420da0ca403a0adc653057e097a087cbb1021e0cac79c842302b6083416c8aa7220611e2106c10f084608320adc42302b6083600082d882b706c474b410f821e2ec421182d902b60dac1678acd05be0ee4938859b05dd056e9388aa306d61df442988590fe21ccc0d889250716113c52187cb155a16d454f410f85ca1a640f5806106fe056c1a98233041a0cac21182ad15460b640878d6d059614f46c042ad85ca1a640f5806106be1af41a982330c4609bc1678a9c82d305a4795412d8ca60ae409640b381660ab2175c7f50f92180c21a865d012e0ac48c142e586a60c22142c1b102ba0a141b188d285b31a4456a42cf86d606c43be8ff50ad10b3605c86370a760f2c3ae847108e616bc24585eb22d219f2107c62d041d0b2618f83630362489c18c40958c1a02547fc42c58f46212c90a42b7897a414c28f854107a50ace2ba886c81cf17dc2f980e7014901ce1a880730e060aae2a3854b0a86063a148c2b900d9013e0278290844b013c1124231809e08c20c7c04f031d03f602780fc8063013c0184005809e0012015c04f00550aa602783168103013c040417b809e05ea153c04f06d909d6027834284c7013c1aa41bd809e46520cfc04f062501ae027830e8067013c01940138d52180437c88450fe2211c3fa90df0ac618ac2da82750d1e1b242cb8acf0026098c32c8145081a11043fe874104f606f40f340138c5616d4009927d0cb101a660b819317c9013e027806b00d206d2028c19f1b65013e027805107090a966fd81931a2d083e958881b041d008601086a683171b1c939877c82ff3324269818b02fe38e2076c2b312e902b607680ac85430ae44bd429180c20cec253405580aa00ac1f040b58a3614642fa8a38807b12345578abb007a08241e480b482e3106c324864302e2415a146c42b0a0509a671981971bb5099e74b8e3b030a3dca131c2070416196a12fc2d300d909666f3817f1d3d02be27491b10daa02ba11fc23f09de2f1a086c10d20b9092e1f9923684270fcc0a28738829b2b2c1254143828620ea07fc0ff247504ae073828880db097c82982671bb2097c0368f43029a0144095802d06ad01b61338dd900da35ac947825f20a501b6109825f1e8e13fc1338dd900a201b47a583f704b2136c131425984ce49ec6ec421384be3d1c10983cd1c61084e78c821318b2097c7a384cd0eb21e94718816d04be3d1c7a4852b08464b3c134421384be3d1c26687590fd609dc3d287570ee60a347a5840904be3d1c0bb82671bb20964744814901e20c6c10982191de63b64295852d05ea4a8c2178380851b13fc2aa825f851a3d0c2a2825e851b099c6ec805109fe00147188f4904ce37640a4819b19da0a2e07181b484d3066c67642679e92065c7184263a55238c212fce8904b33d240c28e30822b03dc90882f50229095e25982ce84a30dfc16c82aa849f0dac1ec424d899a141a125cf050a31091627184dd1bf9001e0b584cf000d08fe0578fc6846341240018225800a156210ed05f108e20fc4258787203a1ccc0f841418f021fd40a042058c0626ea0f6c62b0879079615f8a12839f0c7c30e41cba332283442941bf8d521b1c32f418f800a155a0bcc367061901fe84c807f019105d62b085bb0bd905060e7812f83920792096c12d0f5e2a1c2dd8a88825b2a042e98a7e81fb0014079cbc700c50356166867681873e7c753818b1bdd028621f818f07d1026e30c80a081330dc45664095860a20fa03fc09500fd) (q (ReplayFast.packedGroup 6 0x2bc0498e70819f2c4c54e832b019d02260018224807703c44cd803b162a04dc044403b93361c1c329803a81e32a744cd82cf1625022604480f1107d022690b8089153a2b649388b0302662c547aa88510e62417c09bc6a9162504ce5d88a1913362c0c3678f2281e318b47f9836b0db6131c15d403b96262c5c3638b1117623c8c50c400b9626002c58a85310c2a1ca40b88ae90a7a266c0be803b1539037e589800b81e2037c56c899b0a52002a078c53d0a760aea06fc0df0a7649c458140df96261aa4383899b0aee49c40e680ab1606192457485850cde215442887870f9a437c3ce873108a2058c528837301721f8c56380dd046618fc587821107960b340f18cfd0cc60942029c13300a5015e1638f6106be015c78583510f6a08e4116407b86b6013202bc4191349014e02480370f7d00461f78010809f00ac02740438086065c0298c8f0aa631fa029c14d02ae053c0218195032e03ec0c9804902aa01ec5fd8c8b084e321c6318be518da133409e8c57040e037c95f4043829a05240aa814f02ae04c403d8be91826301c0298c15079a13343ab87590fd61e9460d80f1182e06742958c0b04ee414c60c813d180a081c2a98c11180a108c01b848b07e610a406f8137181a430c26e804b181e300c02b804281e303c45ed414d829205342a58c1a829b065c7bc413da3824a5c14c861902cd03c60c9819b182d014e60a816d17d10086010845500131cb401081b521ea01740de805321c2038c2d2800901e2066c1e740f1993e05ac5f3400980da081c078868301c600240658d45198e30cc01b813d02ee0134260835906ba151411983cf1cca11941f9895b051a194c1008e53078e1e2c30f8270828b066c0cb8cb2817b064c69040a3817a068c0d2819d194100863968021036a03c487a805d037a028c0a28bf502da30a20a2c16f02ee34ea051c14d0042152c2a881b501c6032c87a805d037a014c8708273031a05bc0bb842d0b4634f401a8465008e05141f983b7092a1f3c10381ff04061d0c6af8d590146090c946418d829a43d402e81bd036a038c0108273031a066c5f5418d80a643d402e81bd0a96168c010816d006e053487090f500ba06f40da80cb01c603c41398465008e154409e8c1f1856081c26683f307aa125426e8423031a47c4613427384e62f640b68bdc84e705bc0bb8c92829b152c87a805d037a1cb421340218a9606d407880e321ea01740de805300421cb42d184eb059500860a6802084d309a44fc40a7998206846d8402f8b46109c4fc82690afa029c03b8047033646c469f8c2d09b6020c01742698a4e167a129c54b009906162a583ce80ef029c03b8193030901de61680771a7d093687f81e11641092e14b818e849309a47a7423f8f2a27fa10dc52909b107f63938bb8831b30942148c288303089c14240ed92f60a84076417d80c21c042f8851a82f70ce419e82df02ba261a09bc13f0499001e09f8006822b04dc08a40bb8cd60632053c0bb014d022e2a0808a81a3011c068406b80d605ea048c5c70121006e00d85a680bf017c4c940bb8176426c96740e7852a400205dc1fd0302051c05d40b188f605f407380b084171d6c12541fd8f0a06020c2cd2d02d630520c0c121024f038c14440ff81c61dc203bc0ff1b6100be08580970242017487a813f02d600dc0a48077024e0c6c87085a3005e07f4788820707e208642df8e690e86133c63883bb23f2108c3d88e2081ff025c085816b014e06847334053a2e206d2026ce47007237a40cb8f94807300e47518f95030a391a01cc0ff2362361401c8e470302100a01ccf951c8e00e463580ab033633ea01cc20b2362136c7c7821b1f120fcc7ca8d851c8e03e425f845f027e00dc06c824925b2108c96e8f83009a118411f87d1093601dc3298f530072014c1f88ee50f163e5a124c745047f082c7c7821b1f120fcc8d884db1b0a04fc3f3850b1c8e1d5439f80770539086e2a490532361082e5e3854520a501de8e88077206d014e7a982031dca3d4c0ff820704163bec79480531f2d00e66c2803903923d4c88d831104061ecc42f916a843304fc01b83f30e6d083612991f68383108c0e041f98432160419491f880a747e4017805283ef018411f415b9b0e35040ca8d2e82b3116405ec0bd0336065c65440bd997a06846d44065841a0d1a02fc0bd13462654180806502b2056c124885510a21fd4398829f00be1fcc2d789cf0e7a0bbc4c4415b8492214439887f303ee25c20acc06502b2274a032c0651349056617287f281d714f429c89e280cb03ac1559157133a265405e899702b227ec2da86ad0c5e180c4dd8065103e278440487f10daa12f410d4159860202f407585210556455c4ca840f132e05640ad862f0d660b5c13985af0fe60af40fc884712f625dc3b783750c3e1cf41ac82ea84e726544cb86030d561fca0adc9e913d60b5c4f241598ada208c15940fd8c3620da075c0fd016a1c1c07540fd932e265405e815906021c1c07e82d700021eec8ab80030db2276a07ec0fd0f76278400186d882b3148c07e87bb22ae27c44f040fd8e0e056205ec0b7017a265418080fd13a614c408989e90ac227f4375840f0c5e180c1d7815b0866025c107824912ee215431187f50ffa1974111874e82eb083c4bb415b856a1f1a07ec0bd132a0c04298817501fa) (ReplayFast.packedGroup 6 0x1e743dc8acc806300e455189df058e26a41dc8996804b00e40058623024a2684394800b1642007408781b103a60bdc56f852515f9002e01882ab004a044c039803d00160d943be8a1902221b1c05481e905ba261450a400b807a0aac01281132426188c1b2800b189a16ec13781b7045e290a01ec2ab004a044c01e92130c4602242cc86990c46044c11981eb06be09bc0054089932202241678aa881133134523822f06d609ba01ec2ab004a044c0398a19007a0dac04b403d855600940898073143216ec08886c700c20c241b5877d102a215442981e5220204044018a26804b01cc15586fd004a2ec42318a11004a1ca45d88073143a0d9400e80250e520aac37e8463176201cc363862d0efa214442b88590f3a1dac399896d111e222c044827906f62f140d8815d201a1a14170838b067a0ac416182c10072088c2f08a17007a14ec50d80b3035502261b2877d10b21ccc1bc82d314020ae41ed81691d1500f63be88550fea437c2da82af0112062a012c08f0062009454982cf13210096018862d0dfa01cc363801d06ca1df442a885110b21e1c3e687f50f3a1ccc0128a0f118e232c0f88a4302f6261c01c822f0bc208ac0d888f7021e2a6c09d838b152a0b8c29d8a97064a00f2012c3650efa214c3c8862d063e06dc26480250b8a170c47582c30429023e37d80730e520aac24c808e8153286404bc815039e052a047c11912da0b3c50740738e5201cc08c408185563c4a039c36b0c0a0afc04086c705561df440a81d910aa216400585af0f021ccc089906903920e241c68247063e023c0398f230481023e04b81af15260c2c090820e81030aac1b28227006218b415f877d102a215400580810225022655781e70ef6084a040c605028101f6873870c80bf26f429d8ad6809f0aac0364045803a1caa004c009011100fe87a805d0bad00e601c808b20a500e601c85bd00fa063a01cc03f001212f428f85f10bea00e40a490e10cf6046201cc4bd007e147c2108455031e13bc7e3804f020a011417d835900710116004805f023100fe0048119007e01140c7805f00fb150c829405f95a20dfc0c7850f0a22020415b403f807e0116829854521ea17e201fc18f20a6150c01f8045088a3b42022c1a30322372a01fc543018500c639481188013002493884bd200e414c28f82ab011617c401880050a1e04d401f838301c20e1201fc05f0ca600fc1eb80ab070900fe8de803f00c21b5c0224031897a147c2f8865320a6401c004854523ea182c27b85f9094201f404582ab21c207841d28197082d00263299271097a051c82982ab0116401c28f842100be00c42748149092e438408282010012018410f898f21ea175a004d0530a6212f4803927100be00c40a48008806300c49389053097a0aac80382fd0116051c571805f023e12345794031a4e2414c29884bd0556401c02f851f0842022c0a3808f015200c4063851109de013c9658147018a14f424680b6818b0b2c13340a9811e49c48298531097a0aac803805f0a3e10840458147092e02a4578853d091a0f0a054c6030c5a1a0c2468ae501ca1fcc560883f04ea3fcc1af869a811f49c482984bd0556401c02f851f0842051c569853d084a125c1e740778b5e16ec39e800a803b1c1c000801d158601dc38380010e4e0aac392811915fe18041b186a920ba20fc80e80a9233e2a64047905315e902a60ae8996811f4a1c3938707000201dc08c872515fe1aa410e8a4d0c9e136c001860120ba0aac42390df011e0b44054869d0e46021c3fa8ad5019e20040af82a3132e086c062855321ea13c2067c1190b5e08145658ae481531aa4300905d108a1fc442390df15f216d40f680cf0ec20ac42e784c31429023e804851715ca0a9c53b86d315f101de38385b6803b007413a405188b605640288cc280b7133494e402f832e066c656402999e6064c6ef401d803a0dd41558029031e2b2c8298519209a0b441c2402987d6007438a82ab007e0484055838505fa2f1a00ec72706ea2eec15585190d2e02bc0148375026646bc02e8ead05561c9400e861100ee0e7a00ec02922060dd409991af00ba3ab487a85510aa61c5c39382ab0e4a007401780770b46016c076407784d2090202dc0dd22b2230c0e88ad4805f1a8c01487170e4a03a4017401d8d2e02bc351805d1d5a042c0108075003a00be0178625069500be1ae826b0351007600e802e80530dd409991af00ba3ab487a85530e2a1c5c39382ab00c20b9c06d80af015209b4037834f01de00a402d8077026d016e3938725029a03b4505852700b60462014d2eb236600a4576808e829b0aac383928722b206e435b413781da0e7a099c2ab1595042e12080f19c6e38a47b840df87e60f4205bcd8f1d7a059472d403b8e8a4b62005c093162e00ec0058b108127024c00b8b0300762c4456880df162d005e01d8b1100162c5c00b8093816e2c5200bcb130dd21bbc01d8b1100162c5c39386410d961aa457b850109721c6c39091570d3e1a7458791210ac62b643068523011a1be42d78847108a1e1c3ec87f105e6005c5158a9d02160c7411b80931dce28f41ad409394a20ddc8df8d0d14321d7c574403b8076024c0008af6819f1b2c2da8187055e1b841e2824503c6138414740939626266c0d8803b162e194c8ab8b0f0b9e16d40678ed300c2))) (q (q (ReplayFast.packedGroup 6 0x2600e8008812f007405a4095803a20f203bc1b300ed024e17a8cda80970e5419740278126003408d8027012607bc013809301ce0034151809503b9009e049809b235e012c73c8093013640040648eef004e012c006912d012d026e049800d012a012c73c809b1dfa060c712409b8096024c00682991dde026c73c838702363bd204dc093001a025604a8812813319f41264097870e3bd204ac02709d1024e0068ffd05a2401a047cd8903f20982044c1951c0d01ee0628525018d000601c800080ef18e4354863d0dc613447fc820902861fb429540619c063f8c0cb8e6a805f03ac06d809c805702740264023823a00bc053401781ba26444d0802b0d8e0d940df80230d52005c03d899f132a18e48a5860d02c6264a015c255134a008c00b90971332265429c802b22ae0f84858899c8047268400b807b0046095402680b100c200f44d29097012626644cf8077000608c401f80af226500f625284a28047268403d8017045e26441b281bf0312267a00bc9a1007a00748ab801712f601ec4c8804d0162164401c88430046003c7618995012a264a011c06120a201b415c899e802f002c01e801d12f601ec121899122ae268400b88670046267201ec9a500f626444bd8361074e00f441889a1107e469429084b510a61f7c35481510d8e02dc4c38acb20a626644cb86070c021f2c28085af0e7a279c55589c3202a14dc11d869d0396279203dc08f00f625e41638039133214ec075837b1eed01ee03d8991058e100442886871e3e002a03fc0ef13ad01ae15c8a56807b08a41b7863b0e1500c600e876f20e200741da85710062151404c80cc806300742b8803d076a00c201ec097235e0012012c01d004a089436a80f2804b009419b86d506ea1c6400e86d30d3a1a7c349803d0a9202d201ec05d21ea07d48d88617035a4384119809b0c3246fc0a7834b05d2042408585d5038e01ac01e4025866e1b548d88375003a0094369869d0d26448428f802b016a43d45dd803f0be243042a2806d226604b408c4031819a46c41ce4025803a3b9c36a8a4f0daa007408780250e321b4c0898a170062186403f809b0ad60224070840d01720292070cce31dfe3c1c2338ae681732b9c12e82a9160a02e468785931a45029600e86d30daa1b1403681fd10522b5c2d780a5050209fc13d8bc1177a039430687fd108e3fe458440a59796338c77f8f07179209f4141846701c22dbc3068806811323048168a5280631b54087835f00622c240728b07068a022454d40318daa293a012c6d5149e1b5458486d501ca1b54369801d021e1c640898a170062009422780890231009636a86d3022600740878a17021a2b5c30686a90e3200c45828b0705720092018c61904ae0294018410f803a044c36a869f0ae2047c0878121140a20345184121803a1b543da832b089e3d7208fc367149d043e087834c82271b548558b0901ca266452786a9036205e205ece6f017a381a088cdb70342331a087c2392131042e12d809c8203112412c8e428003000489140ef800208fa076c00113f10116000804481d700041ad40e580022c2a070c00116e5037600089a2819f00044ea40c780022e72062c00116c9030e06b90f6816300041ac40ada35602b414940a18d1203ac4e5409982520282046c01d17760022038c01305be12e435d80710d96023405b80c5018602c404c82c5067103162f085e905fd030e3748431067e177481240b785be1ba4429885110561cc45bb40b1811a01c4365801305be1aec04c9215108a1f7c0ca819d0951026637484b90bba18340a9882b108a1bd42908acb134a3744256408d80e21404365801309721aec26d801d05be1ba404685dd0bbe20ac1af88450e421c7c37a85f50d3a4162046d15705be485417f883f0bd2158c5e9901d0672000c1af90a3163101c60098071003a455c16f8b1b0ac61b440a989a080e3004c16f84b90d762ca436780990a11004e0008013016e2a8c54c8a9b154a02c4553801d018620f40388693011a2a52061ca97016e2a6c29c8a9701622a9c00e8013016e2a6c06181fb0da62a7c1fe90b081872a8c0588aa7003a2a6405b90831535004e54c8aa3016e2a6c28080b1154e2a84001801d0026075c54b401380022a4c55180b1154e2a8400e88cb118e2a94376864d01262a7c0098521095d02de0588aa701671b5400e8b4281632a6454980390e0e00045518aa715360dc455286c70a761c344288731192a261a049c01d22ad02363f988450fb2148c0468217050e16bc1d188e3012502a673782ab1ccd0276000835c812f41348d7855e811f007403d4089800209e432986310572011403682d300ee159a03dc00100f502060008359009901e67318d9502d6321a039c0b100f100f62c4858f0b9a43ea012c6c9004900c6252910d1c6a445a005c0391331000622a801d0e52002c0008b24804b16d40ea4001807a0094005800105560074156803114662cdc90982c9156500c600582ad007a000400e8031166d00f6012800b00021ca400e82ad01020d4c1a88b9715660b64519831f02c20afc0d8825f071e1eb43fa87810c0a027473e82470bce04ba012c5b70017002c3948b21004a05d4012872900162c8401c84e71e46287a018c2bf0301009600587290556484c5518b21003a00e4273802506a600c404c906d10a2) (ReplayFast.packedGroup 6 0x38c0da804300ba04f43e1878500060024012801108a600340d78553004e008406b8207003237dc6978e0107e603e402d40219ad23d1479e84cd085a008200cc2070031009e6bb8f6b086e03c426680208033035c01a80191b32363c21680df0075006606b8085006a006412180c3013e0fcc2668cd6803303ac04e834105e201bc00c80530eae0fdc1f783f30e8e3f4c7d381c125f9004600f80050156038c0da8043010a00d400187c30f0a114c02e813d09fe15547b9806d1b3a381c0308073040e035c266809f00220bb438e8fb900963f12012c01f000a02ac07181b50086021400187c30f0a114c00684ff0a96022c02780991b3a381c07c8f73040e035c01a84ff1faa36741f992bf0186014c121808e8013001400f80ab01c606d4021808500061f0c3c2845300ba04f40068f250492379c10380fb04a604f479280d71b0213fc7c8843b013e004495f82431dc63dec7c380c10b0601ca001c005004e000c0128fc90aa63f7a001c00500ba43d400e803922ae00248d880330a9e000a013c00500ba43d42458027003a00e48ab8009236200cc001c19f0006026a019c01f000a00cc6fd807903261e1468b4027800a007c0128fdf055600fc7ec80270066321c04280d9085a0fb496c8faf0e961f5424e849307ce0fd422e8fc11fba15fc1ca804525f500ce02e90f5037a02ac0a482a4804f05b40b78d951022321a012c00502ae06d40718551003e010405e837b03ee002c04e8f94803f0014012801f1cc61544737401f804a0014038801f00d6396c06980d9198602ac617401f80fa00140128037004e00cc0a78811003e00f46178e5b00ce1f54737803f18b602a2019c04700fa00140128037004e350401990e90a1a1f943a9803d029205546d98e3905b6081c178844b1c5e042c721403d804a001402e90e11c5e081c1988e38806700946a08047004e001473782ab0aa600fc72d804d00ea05240aa8db31c7203dc36f81151cda388c019803d1c5e081c95f8427011a0994721404d804a001473785531cb600fc15580a900ba43d40da81bd01c630bc2138cc3085a0954067808300ca465a023c025008e01dc038807d00c614040028025006e051c91d804d1b6603d4235407d804a04fc09c8d41028e36ca03bc025000a43d406581b5029e350426780491ca101c6012800507e6396c035c5531cdd018e0128063009a011e0238d40809b0094002814f028e1e1487081b5014a081c0264063800a009401b80270e721e640238d41029e440c0da82f1064e01368e48e38808f13340544037806e00d46a08811185d009e023802719850096012804d022201560028051807246c2012c04d000a017405580e301fe1e143e181b50262055c009808b004901269438348804b009409e8048809b001415581270001004e0938004800301341558023007200741558013250e0002026c2ab00a10126732806d1b6e30cc71d8e5f1a8a137c0248123040e082a009cacb0141002600e8009002d000610d809715960004009402588263932002c04d004a00141c280518a32414c168404d804a0e1401c8bc6804b00e401280148057022c0954025804a146c144822104950096155806303ee0012010c13f0419005600d826300160272007c0a300a1002e8df832b001e0094405800b0f0a05fa005d1bf004a202c195800f002a13b40a780210016095429a4025804a005401589a5001714ec0054025a37e0cac00780250556099c2d2807b015614d2012d1bf0656003c00a8055009a0684012807b02e501568df832b001e02ac2d1404d99e2325c0b68cb8804b3774694816d1b4900568df8015001e0cac0128021029e05246ef8055009a33ca02ac0ab0ab60aac7b9404d832638e2012d1bf002a003c1958e9502fe38e440581651aed005601c91bf004a09544d0836b002a1c34428873110a61fc401f800f046601ac4cc80dd132a219c4318f4d00fa28ac03b4025a37e0cac0078f72801300940048054803702c402680710036202c08040718036005c15581028037005c04080b10036390c2a580211f22053c11a401b802e006c038807b8292008200dc081002e01ec65d80ab00fe053c2a5801a80ff01ec1458cba80f7005c0cb80210292053c65380ab0bdd01c60cd81a11b4d01067cf81991a41004e03f821b00f5003e007802b001e167c0768013063e2b3403880b3089d003e2cf80ed00823ce400786c7015a176c31c905d059620fc7fe8ff31e3e113a056c0ed049e0902007cf390b3e003c1658aa301da00e42278dd110a21cc44788240814f2a0c08c40098ca6002204dc0d50231025633b8118812306ec08c408d81220462043c0bb023101ae0c4811880ab42dc08c40458b96046201fc653008900f633881188067198408c402b804a07ec004400f8072113c79c800f0a7612441bf836702663e7a007c03909ce113c07680410a7600fc007802b007a070c08c400f8072113c29d8651083603b402082ab008a145c04384a5001e192408b86a30d3a13142d080bf12460ef401980ad03be07141b587ff15b500fe20d9287087200ac15580450a2e021c3098697034e42ba004d287011a009408c801d2156025481c80090006455c8d780fd00aa00fc04d825d07f601ac535850114d102966eb8e2f032633aa046c045023209e40468290813701b4046c08d0231)) (q (ReplayFast.packedGroup 4 0x4f40158094801b00e400280ab003e038c0da80430f0a03fc87a8003032e004c94380490a96022c33483ad00bd002e00d805d1ec2002c04e8ca7047a33bc0a3807b03b632640498986801303fc02e814921c246c4274837f005a04140838239014e002c1a581f30dae00ba001c00500a2000c00f8005001a0024018800f0156004400b80250032015c0ca8ddf1bae081c06b802302b603e401382ab00420b5426692be804f007c044801880471e140024019801200947968ded003e003c0558011001a000c00287850f8600640ad8f5905aa016410387530432008a012c01f0012003c055801100060014870814f02b6006416a83cd0eae1d1c1d58021032a008e7cf85531f35008670385531bed0066004801f000a152c70381951f3d005e00f8009001e02ac008800502d61e140ad4011982e06546364009800a002400c80110a9602f2008c003003e001401180bd0aa60044034801707e6036421692d90e961f5401f849c802f344c0c98df68023000c00f800501d2204481b8011005213341e687590fd609dc2a980210326347c00b803f001602449754021899a03e46578df707e6034400b80a5007e002c04340198012007c00280bd0556008c0b7816d00d22044008cc9d032634ba004c00501561e140048185084d002600280ab003e) (ReplayFast.packedGroup 3 0xa007c0018197033a000400580ff1bde007c0018197000a017400080090116002c05580ff0f0a038c0da80430f86151487a813d009e37fc6988df91bc2081c00380491be5002e000801f0006065c0cd805519650026000800500ba43d400f8003032e066c0098145063615540fb800a800300fc001800d0002003400a8005003e000c0cb819b0012003c41b855503ee32ca004c00d003e000c0cb819b000a0024870800f829232ca004c00d003e000c0ce819b1a02001487a805d0116003c006801f0006065c0cd837b001232ca007d15701290036002805d21ea0034018801d22ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26930 : (runProg 6 (evenMask 217) (s26930,get4 s26930 0) p26930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h64 h77 h78 h91 h96 h106 h109 h111 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s26930 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z5058 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1857 68),Z6749,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z7287 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4046 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1136,(R Z5300 u124 124),Z1136,Z1136⟩,⟨(R Z2024 u111 111),Z6872,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2914 57),Z7428,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4356 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1325,Z1325⟩,⟨Z2245,(R Z7008 u64 64),Z2245,Z2245⟩,⟨(R Z3205 u125 125),(R Z7620 u111 111),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4781 u78 78) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1611 32),(R Z5750 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2602,(R (R Z7134 u30 30) u111 111),Z2602,Z2602⟩,⟨Z3531,(R (R Z7751 u30 30) u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z5100 u27 27) u91 91),Z1018,Z1018⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6768 u77 77),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2787 117),(R Z7316 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z250,(R Z4178 u124 124),Z250,Z250⟩,⟨Z1169,(R (R Z5323 u27 27) u91 91),Z1169,Z1169⟩,⟨Z2059,(R Z6901 u77 77),Z2059,Z2059⟩,⟨(R u121 Z2942 121),(R Z7451 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4491,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1409,(R (R (R Z5503 u27 27) u91 91) u124 124),Z1409,Z1409⟩,⟨Z2348,(R (R Z7035 u64 64) u111 111),Z2348,Z2348⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7647 u30 30),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u15 Z723 15),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1706,Z5805,Z1706,Z1706⟩,⟨Z2648,(R Z7173 u77 77),Z2648,Z2648⟩,⟨Z3594,Z7797,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R Z5190 u124 124),Z1070,Z1070⟩,⟨Z1961,Z6789,Z1961,Z1961⟩,⟨(R u117 Z2834 117),(R (R Z7358 u30 30) u77 77),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4247,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1200 32),(R (R Z5420 u27 27) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),(R Z6928 u77 77),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R Z7478 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4567 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,Z5582,Z1474,Z1474⟩,⟨(R u112 Z2491 112),(R (R Z7065 u77 77) u111 111),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3359,Z7678,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4850 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),(R Z6099 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,Z7194,Z2681,Z2681⟩,⟨Z3645,(R Z7824 u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3988 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1117,Z5252,Z1117,Z1117⟩,⟨Z1982,Z6835,Z1982,Z1982⟩,⟨Z2890,(R Z7388 u77 77),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4322 u27 27) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z5452 u27 27) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6965,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R Z7521 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z607,(R Z4709 u124 124),Z607,Z607⟩,⟨(R u32 Z1555 32),(R Z5705 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7107,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7707,Z3428,Z3428⟩⟩,⟨⟨Z916,(R Z4874 u78 78),Z916,Z916⟩,⟨Z1817,Z6725,Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z7247 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,(R Z7848 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z5070 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z6754 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7292 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z188 1),Z4126,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1153,(R Z5304 u124 124),Z1153,Z1153⟩,⟨(R Z2029 u111 111),(R Z6877 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2921 57),(R Z7433 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4361 u27 27) u91 91),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1330,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1330,Z1330⟩,⟨Z2266,(R Z7015 u64 64),Z2266,Z2266⟩,⟨(R Z3232 u64 64),(R Z7632 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4789 u78 78) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5760 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2608,Z7148,Z2608,Z2608⟩,⟨Z3550,(R (R Z7758 u30 30) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z5109,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R Z6773 u77 77),Z1935,Z1935⟩,⟨Z2806,(R (R Z7333 u30 30) u77 77),Z2806,Z2806⟩⟩,⟨⟨(R Z275 u78 78),Z4206,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,Z5334,Z1177,Z1177⟩,⟨(R u112 Z2067 112),Z6908,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2947 57),Z7462,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4499,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5507 u27 27) u91 91) u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2368,Z7042,Z2368,Z2368⟩,⟨(R u112 Z3304 112),(R (R Z7651 u30 30) u64 64),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4823 u78 78) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1720,(R Z5811 u124 124),Z1720,Z1720⟩,⟨Z2660,(R Z7179 u77 77),Z2660,Z2660⟩,⟨Z3615,Z7806,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5210 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1966,Z6795,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7366 u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4254 u27 27) u91 91),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1212,(R (R Z5426 u27 27) u91 91),Z1212,Z1212⟩,⟨Z2140,Z6934,Z2140,Z2140⟩,⟨(R u57 Z3001 57),(R Z7483 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4582 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1497 u77 77) u125 125),(R Z5660 u124 124),(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u112 Z2495 112),Z7071,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3378,(R (R Z7686 u64 64) u111 111),Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4857 u78 78),Z864,Z864⟩,⟨Z1776,(R Z6445 u64 64),Z1776,Z1776⟩,⟨Z2692,Z7200,Z2692,Z2692⟩,⟨Z3675,(R Z7834 u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3994 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,(R Z5258 u106 106),Z1121,Z1121⟩,⟨Z1998,(R (R Z6845 u30 30) u111 111),Z1998,Z1998⟩,⟨Z2898,(R Z7393 u77 77),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5458 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,Z6978,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7565 u64 64) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z656,(R Z4722 u124 124),Z656,Z656⟩,⟨(R u32 Z1562 32),(R (R Z5714 u106 106) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7115 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3460,(R Z7717 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z940,(R (R Z4891 u78 78) u124 124),Z940,Z940⟩,⟨(R u4 Z1827 4),Z6731,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z5088 u27 27) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),Z6758,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2763 53),(R Z7298 u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4134,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,(R Z5311 u124 124),Z1158,Z1158⟩,⟨Z2046,(R Z6883 u64 64),Z2046,Z2046⟩,⟨(R u57 Z2929 57),Z7439,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,(R Z4382 u106 106),Z461,Z461⟩,⟨Z1335,(R (R Z5495 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u112 Z2275 112),Z7023,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3237,Z7638,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z715 15),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u1 Z1663 1),(R Z5779 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z7162 u64 64),Z2613,Z2613⟩,⟨Z3566,(R (R Z7763 u30 30) u111 111),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z5139,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1945,(R Z6777 u77 77),Z1945,Z1945⟩,⟨(R u53 Z2810 53),(R (R Z7342 u64 64) u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4230,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R (R Z5379 u106 106) u124 124),Z1182,Z1182⟩,⟨(R u112 Z2073 112),Z6915,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2951 57),Z7466,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4510,Z546,Z546⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5539 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R u109 Z2377 109) 112),(R Z7052 u64 64),(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3331,(R Z7659 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4839 u78 78) u106 106),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1734,Z5859,Z1734,Z1734⟩,⟨Z2667,(R Z7184 u77 77),Z2667,Z2667⟩,⟨Z3620,Z7810,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1104,(R (R Z5216 u27 27) u91 91),Z1104,Z1104⟩,⟨Z1971,Z6821,Z1971,Z1971⟩,⟨(R u117 Z2848 117),(R (R Z7374 u77 77) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4274 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R (R Z5430 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2154,Z6938,Z2154,Z2154⟩,⟨(R u57 Z3013 57),(R (R Z7487 u64 64) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4679,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,(R Z5671 u106 106),Z1533,Z1533⟩,⟨(R u112 Z2499 112),Z7078,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3412,(R Z7695 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z895,(R (R Z4864 u78 78) u106 106),Z895,Z895⟩,⟨Z1789,(R Z6670 u64 64),Z1789,Z1789⟩,⟨(R Z2714 u124 124),(R Z7226 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3691,(R Z7839 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4015 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R (R Z5274 u106 106) u124 124),Z1125,Z1125⟩,⟨Z2002,Z6859,Z2002,Z2002⟩,⟨Z2903,(R (R Z7397 u64 64) u77 77),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4347 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5462 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2230,Z6988,Z2230,Z2230⟩,⟨(R Z3179 u64 64),Z7576,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z663,(R (R Z4758 u78 78) u106 106),Z663,Z663⟩,⟨(R u15 Z1569 15),(R Z5722 u124 124),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2579,Z7120,Z2579,Z2579⟩,⟨Z3491,(R Z7727 u111 111),Z3491,Z3491⟩⟩,⟨⟨Z966,(R Z4896 u78 78),Z966,Z966⟩,⟨(R u4 Z1834 4),Z6737,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R Z7269 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5096 u27 27) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6762,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2783 117),(R Z7303 u77 77),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z242,Z4167,Z242,Z242⟩,⟨Z1163,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1163,Z1163⟩,⟨(R Z2054 u48 48),(R Z6891 u30 30),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2934 121),(R Z7447 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4414,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,(R (R Z5499 u27 27) u91 91),Z1339,Z1339⟩,⟨(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R Z7030 u64 64),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u77 77) 109) u111 111) u125 125)⟩,⟨Z3255,(R Z7642 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1694 65),(R (R Z5786 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z7167 u111 111),Z2639,Z2639⟩,⟨Z3586,(R Z7773 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z5164,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z6783 u30 30),Z1951,Z1951⟩,⟨(R u53 Z2820 53),(R (R Z7350 u77 77) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4238,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1191 32),Z5414,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2086 57),(R Z6921 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7474,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4543 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1469 u30 30),(R Z5556 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u15 Z2419 15),(R (R Z7058 u30 30) u77 77),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3352,(R Z7672 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4846 u78 78) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5869 u124 124),Z1744,Z1744⟩,⟨Z2675,Z7190,Z2675,Z2675⟩,⟨Z3637,(R (R Z7816 u64 64) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3886,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1110,(R (R Z5220 u27 27) u91 91),Z1110,Z1110⟩,⟨Z1975,(R Z6828 u64 64),Z1975,Z1975⟩,⟨(R Z2880 u64 64),(R Z7384 u77 77),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4302 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1233 u96 96),(R (R Z5448 u27 27) u91 91),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2162,(R Z6945 u64 64),Z2162,Z2162⟩,⟨Z3060,(R Z7511 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u68 Z592 68),Z4690,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5697,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7083,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3420,(R Z7702 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z908,(R Z4870 u78 78),Z908,Z908⟩,⟨Z1813,Z6713,Z1813,Z1813⟩,⟨(R Z2718 u124 124),(R Z7237 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3710,(R Z7843 u111 111),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4035 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨Z2010,Z6863,Z2010,Z2010⟩,⟨Z2908,(R Z7420 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4352 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),(R (R (R Z5468 u27 27) u91 91) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2238 u111 111),(R Z6999 u30 30),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3183 u30 30),(R Z7587 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4767 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5744 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2598,Z7126,Z2598,Z2598⟩,⟨Z3503,(R Z7744 u30 30),Z3503,Z3503⟩⟩,⟨⟨Z970,(R Z4900 u78 78),Z970,Z970⟩,⟨(R u68 Z1848 68),Z6744,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7282 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),(R Z5063 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6751,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),(R Z7289 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4047 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R Z2025 u111 111),(R Z6873 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2917 57),Z7430,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4357 u27 27) u91 91) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z5475 u27 27) u91 91),Z1326,Z1326⟩,⟨Z2256,Z7009,Z2256,Z2256⟩,⟨(R Z3206 u125 125),(R Z7622 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4782 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1612 32),(R Z5751 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2605,(R Z7135 u30 30),Z2605,Z2605⟩,⟨Z3533,(R (R Z7753 u30 30) u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5101 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1924,(R (R Z6769 u30 30) u77 77),Z1924,Z1924⟩,⟨(R u117 Z2788 117),(R (R Z7317 u77 77) u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z251,Z4182,Z251,Z251⟩,⟨Z1172,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1172,Z1172⟩,⟨(R u112 Z2061 112),Z6902,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2944 121),(R (R Z7452 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4494,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1412 32),(R (R Z5504 u27 27) u91 91),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2365,(R Z7036 u64 64),Z2365,Z2365⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7648 u30 30),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u15 Z724 15),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨Z2649,(R Z7176 u77 77),Z2649,Z2649⟩,⟨Z3596,(R Z7800 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5193 u27 27) u91 91),Z1076,Z1076⟩,⟨Z1962,(R Z6790 u111 111),Z1962,Z1962⟩,⟨(R u117 Z2835 117),(R (R (R Z7359 u30 30) u77 77) u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z329 u79 79),Z4248,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u32 Z1202 32),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z6929 u77 77) u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7479,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4574 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1475,(R Z5584 u124 124),Z1475,Z1475⟩,⟨(R u112 Z2492 112),(R Z7066 u77 77),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3373,(R Z7681 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4853 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R Z6222 u111 111),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,Z7196,Z2683,Z2683⟩,⟨Z3647,(R Z7827 u111 111),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z3989 u27 27) u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1118,(R Z5255 u124 124),Z1118,Z1118⟩,⟨Z1984,(R Z6836 u111 111),Z1984,Z1984⟩,⟨Z2894,(R (R Z7389 u77 77) u111 111),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4323 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1254 57),(R (R Z5453 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,(R Z6970 u64 64),Z2207,Z2207⟩,⟨(R Z3074 u64 64),(R (R Z7528 u30 30) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4711 u124 124),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5706 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7108 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z7708,Z3430,Z3430⟩⟩,⟨⟨Z917,(R Z4875 u78 78),Z917,Z917⟩,⟨Z1818,Z6727,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7250 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3725,(R (R Z7850 u64 64) u111 111),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z5071,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z6755,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z7295 u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4129 u27 27) u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1154,Z5308,Z1154,Z1154⟩,⟨Z2030,(R Z6878 u111 111),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7434 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R (R Z4362 u27 27) u91 91),Z440,Z440⟩,⟨Z1331,(R (R Z5479 u27 27) u91 91),Z1331,Z1331⟩,⟨(R Z2267 u48 48),Z7018,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7633 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4793 u78 78),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5774 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2609,(R Z7151 u64 64),Z2609,Z2609⟩,⟨Z3557,(R Z7759 u30 30),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),Z5113,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z6774 u77 77),Z1937,Z1937⟩,⟨(R u53 Z2807 53),(R Z7338 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4209,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,Z5335,Z1178,Z1178⟩,⟨(R u112 Z2070 112),Z6909,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2948 57),Z7463,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4502 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5508 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2370 u45 45) u48 48),(R Z7043 u30 30),(R (R Z2370 u45 45) u48 48),(R (R Z2370 u45 45) u48 48)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7656,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4824 u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1724,Z5812,Z1724,Z1724⟩,⟨Z2661,(R Z7180 u77 77),Z2661,Z2661⟩,⟨Z3616,(R Z7807 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5211 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1968,Z6798,Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R (R Z7367 u77 77) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,(R (R Z4255 u27 27) u91 91),Z334,Z334⟩,⟨Z1215,(R (R Z5427 u27 27) u91 91),Z1215,Z1215⟩,⟨Z2147,Z6935,Z2147,Z2147⟩,⟨(R u57 Z3002 57),Z7484,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4586 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1498 u77 77) u125 125),Z5661,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u112 Z2496 112),(R Z7072 u30 30),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3380,(R Z7687 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z882,(R Z4858 u78 78),Z882,Z882⟩,⟨Z1782,(R Z6447 u64 64),Z1782,Z1782⟩,⟨Z2693,(R Z7201 u64 64),Z2693,Z2693⟩,⟨Z3677,Z7835,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1122,Z5259,Z1122,Z1122⟩,⟨Z1999,(R (R Z6847 u30 30) u64 64),Z1999,Z1999⟩,⟨Z2900,(R (R Z7394 u64 64) u77 77),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R Z5459 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R Z6979 u111 111),Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7567,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z657,Z4730,Z657,Z657⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5715 u106 106),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3465,(R Z7720 u111 111),Z3465,Z3465⟩⟩,⟨⟨(R Z941 u27 27),(R Z4892 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1828 4),(R Z6732 u77 77),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7261,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),(R (R Z5090 u27 27) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2780 117),(R Z7299 u77 77),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4142,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R Z5313 u27 27) u91 91),Z1160,Z1160⟩,⟨(R Z2051 u48 48),(R Z6885 u77 77),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2930 121),Z7440,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z462,Z4398,Z462,Z462⟩,⟨Z1336,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1336,Z1336⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7024 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3242,Z7639,Z3242,Z3242⟩⟩,⟨⟨(R u15 Z716 15),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u1 Z1666 1),(R (R Z5780 u106 106) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z7163,Z2623,Z2623⟩,⟨Z3568,(R Z7764 u30 30),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5156 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1947,(R (R Z6778 u64 64) u77 77),Z1947,Z1947⟩,⟨(R u53 Z2817 53),(R (R Z7343 u30 30) u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,Z4231,Z281,Z281⟩,⟨(R u32 Z1184 32),(R Z5381 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2076 112),(R Z6916 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2952 57),(R Z7467 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4511,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5540,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u109 Z2382 109),(R Z7053 u77 77),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3339,Z7661,Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4840 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1735,(R Z5860 u124 124),Z1735,Z1735⟩,⟨Z2668,(R (R Z7185 u77 77) u111 111),Z2668,Z2668⟩,⟨Z3632,(R Z7811 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R (R Z5217 u27 27) u91 91),Z1105,Z1105⟩,⟨Z1972,Z6823,Z1972,Z1972⟩,⟨Z2859,(R (R Z7376 u64 64) u77 77),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R Z4275 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1230 u96 96),(R (R Z5443 u27 27) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2157,Z6942,Z2157,Z2157⟩,⟨(R u121 Z3036 121),(R Z7488 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4682 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1535,(R Z5677 u124 124),Z1535,Z1535⟩,⟨(R u112 Z2500 112),(R Z7079 u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3413,(R (R Z7696 u30 30) u64 64),Z3413,Z3413⟩⟩,⟨⟨Z897,(R (R (R Z4865 u78 78) u106 106) u124 124),Z897,Z897⟩,⟨Z1790,(R Z6685 u64 64),Z1790,Z1790⟩,⟨Z2715,(R Z7228 u30 30),Z2715,Z2715⟩,⟨Z3692,(R Z7840 u111 111),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4026 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R Z5275 u106 106),Z1126,Z1126⟩,⟨Z2003,(R Z6860 u111 111),Z2003,Z2003⟩,⟨Z2904,Z7405,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4349 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1291,(R (R Z5463 u27 27) u91 91),Z1291,Z1291⟩,⟨Z2235,(R Z6989 u111 111),Z2235,Z2235⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7577 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z665,(R Z4762 u78 78),Z665,Z665⟩,⟨(R u15 Z1573 15),Z5723,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2581,Z7123,Z2581,Z2581⟩,⟨Z3493,(R (R Z7731 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R Z967 u91 91),(R Z4897 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1836 4),(R Z6738 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R Z7271 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5097 u27 27) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6763 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2784 117),(R (R Z7304 u77 77) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z243,Z4170,Z243,Z243⟩,⟨Z1164,(R (R Z5318 u27 27) u91 91),Z1164,Z1164⟩,⟨(R Z2055 u48 48),Z6897,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2936 121),(R Z7448 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4418,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1340,Z1340⟩,⟨(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R Z7031 u111 111),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7644 u30 30),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u15 Z720 15),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1698 65),(R (R Z5787 u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R Z7169 u64 64),Z2645,Z2645⟩,⟨Z3589,(R Z7784 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5187 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z6785,Z1954,Z1954⟩,⟨(R u53 Z2821 53),(R (R Z7352 u64 64) u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R Z4242 u124 124),Z304,Z304⟩,⟨(R u32 Z1193 32),(R Z5415 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2093 57),(R (R Z6922 u30 30) u77 77),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2956 57),Z7475,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4550,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1470 u30 30),Z5557,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u15 Z2420 15),(R Z7062 u77 77),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3353,Z7674,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z819 1),(R Z4847 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1760 u106 106),(R Z5870 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2677,Z7191,Z2677,Z2677⟩,⟨Z3641,(R Z7817 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3971,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5221 u27 27) u91 91),Z1113,Z1113⟩,⟨Z1976,Z6830,Z1976,Z1976⟩,⟨(R Z2881 u64 64),(R (R Z7385 u77 77) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4303 u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1234 u96 96),(R (R Z5449 u27 27) u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2189,(R Z6949 u30 30),Z2189,Z2189⟩,⟨Z3062,(R Z7512 u30 30),Z3062,Z3062⟩⟩,⟨⟨(R u15 Z600 15),Z4692,(R u15 Z600 15),(R u15 Z600 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5700,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7084,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3422,Z7703,Z3422,Z3422⟩⟩,⟨⟨Z911,(R Z4871 u78 78),Z911,Z911⟩,⟨Z1814,Z6714,Z1814,Z1814⟩,⟨(R u53 Z2721 53),(R Z7238 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3713,(R Z7845 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4038 u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1130,Z5284,Z1130,Z1130⟩,⟨Z2013,Z6869,Z2013,Z2013⟩,⟨Z2909,(R Z7422 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4353 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1314 u30 30),(R (R (R Z5469 u27 27) u91 91) u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2240 u111 111),(R (R Z7000 u30 30) u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3197,(R (R Z7596 u30 30) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4769 u27 27) u78 78) u91 91),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5745,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2599,(R Z7127 u64 64),Z2599,Z2599⟩,⟨Z3505,(R (R Z7745 u30 30) u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4901 u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),(R Z6745 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z7284 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z5064,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6752,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),(R Z7290 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4048 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1150,Z5302,Z1150,Z1150⟩,⟨(R Z2027 u111 111),Z6874,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2918 57),(R Z7431 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1327,(R (R Z5476 u27 27) u91 91),Z1327,Z1327⟩,⟨Z2258,Z7010,Z2258,Z2258⟩,⟨(R Z3209 u125 125),(R Z7626 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4783 u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 Z1614 32),(R (R Z5758 u106 106) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2606,(R (R Z7136 u30 30) u64 64),Z2606,Z2606⟩,⟨Z3534,(R Z7755 u30 30),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z5103,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1931,(R Z6771 u77 77),Z1931,Z1931⟩,⟨(R u117 Z2789 117),(R (R Z7329 u77 77) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z264,Z4186,Z264,Z264⟩,⟨Z1174,(R (R Z5325 u27 27) u91 91),Z1174,Z1174⟩,⟨(R u112 Z2064 112),Z6906,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7458 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z523,Z4496,Z523,Z523⟩,⟨(R u32 Z1413 32),(R (R Z5505 u27 27) u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2366,(R Z7037 u77 77),Z2366,Z2366⟩,⟨(R u112 Z3293 112),(R (R Z7649 u30 30) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u15 Z725 15),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1717,Z5809,Z1717,Z1717⟩,⟨Z2658,(R Z7177 u77 77),Z2658,Z2658⟩,⟨Z3613,Z7803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨Z1088,Z5207,Z1088,Z1088⟩,⟨Z1963,Z6791,Z1963,Z1963⟩,⟨(R u117 Z2836 117),(R (R Z7360 u30 30) u77 77),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨Z1205,(R (R Z5422 u27 27) u91 91),Z1205,Z1205⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6930 u77 77),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2999,(R Z7480 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4578 u106 106) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1495 u125 125),Z5654,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u112 Z2493 112),(R (R Z7067 u64 64) u77 77),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3375,(R Z7682 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R Z4855 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R Z6337 u111 111),Z1765,Z1765⟩,⟨Z2684,Z7198,Z2684,Z2684⟩,⟨Z3651,(R (R Z7831 u64 64) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z1986,(R Z6838 u64 64),Z1986,Z1986⟩,⟨Z2896,(R (R Z7391 u64 64) u77 77),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4326 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1256 u27 27),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2210,Z6971,Z2210,Z2210⟩,⟨(R Z3075 u64 64),(R (R Z7530 u30 30) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z653,Z4714,Z653,Z653⟩,⟨(R u32 Z1557 32),Z5707,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7112,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R Z7709 u111 111),Z3452,Z3452⟩⟩,⟨⟨Z930,(R Z4889 u78 78),Z930,Z930⟩,⟨(R u4 Z1822 4),(R Z6728 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z7252 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3726,(R Z7851 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3794,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z5072,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6756,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7296 u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4130 u27 27) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1156,Z5309,Z1156,Z1156⟩,⟨Z2033,(R Z6880 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7435,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z453,(R (R Z4363 u27 27) u91 91),Z453,Z453⟩,⟨Z1333,(R (R Z5480 u27 27) u91 91),Z1333,Z1333⟩,⟨(R Z2268 u48 48),(R Z7019 u111 111),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R Z3234 u64 64),Z7634,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4797 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5776 u106 106) u124 124),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2610,Z7159,Z2610,Z2610⟩,⟨Z3563,(R (R Z7760 u30 30) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R Z5135 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,(R Z6775 u77 77),Z1939,Z1939⟩,⟨(R u53 Z2808 53),(R Z7339 u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z277,Z4210,Z277,Z277⟩,⟨Z1179,Z5338,Z1179,Z1179⟩,⟨(R u112 Z2071 112),Z6913,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2949 57),Z7464,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4506,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5526,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2371 u45 45) u48 48),Z7049,(R (R Z2371 u45 45) u48 48),(R (R Z2371 u45 45) u48 48)⟩,⟨Z3317,(R Z7657 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4825 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1726,Z5813,Z1726,Z1726⟩,⟨Z2665,(R Z7181 u77 77),Z2665,Z2665⟩,⟨Z3617,Z7808,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1102 u30 30),(R (R (R Z5212 u27 27) u91 91) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,Z6818,Z1969,Z1969⟩,⟨(R u117 Z2846 117),(R (R Z7369 u64 64) u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4258,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1218,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1218,Z1218⟩,⟨Z2149,(R Z6936 u30 30),Z2149,Z2149⟩,⟨(R u57 Z3010 57),(R Z7485 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4599,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1499 u77 77) u125 125),(R (R Z5669 u106 106) u124 124),(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u112 Z2497 112),Z7076,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3382,(R Z7693 u30 30),Z3382,Z3382⟩⟩,⟨⟨Z885,(R (R Z4859 u78 78) u106 106),Z885,Z885⟩,⟨Z1787,(R Z6454 u30 30),Z1787,Z1787⟩,⟨Z2704,(R Z7212 u111 111),Z2704,Z2704⟩,⟨Z3684,(R Z7836 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4007 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,Z5262,Z1123,Z1123⟩,⟨Z2000,(R Z6853 u111 111),Z2000,Z2000⟩,⟨Z2901,(R (R Z7395 u77 77) u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4334 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5460 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z6981 u64 64),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7568 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z659,(R (R (R Z4753 u27 27) u78 78) u91 91),Z659,Z659⟩,⟨(R u15 Z1567 15),(R Z5716 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2560,(R Z7118 u30 30),Z2560,Z2560⟩,⟨Z3488,Z7723,Z3488,Z3488⟩⟩,⟨⟨Z956,(R Z4893 u78 78),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6733,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2736 53),(R Z7262 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5092 u27 27) u91 91) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6760,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2781 117),(R Z7301 u77 77),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4143,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R (R Z5315 u27 27) u91 91),Z1161,Z1161⟩,⟨(R Z2052 u48 48),Z6886,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2932 121),(R Z7441 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨Z1337,(R (R Z5497 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z7026 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3244,(R Z7640 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z717 15),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1689 65),(R Z5782 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7164 u111 111),Z2634,Z2634⟩,⟨Z3582,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5162 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1948,Z6781,Z1948,Z1948⟩,⟨(R u53 Z2818 53),(R Z7344 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4232,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨Z2079,(R Z6917 u77 77),Z2079,Z2079⟩,⟨(R u57 Z2953 57),Z7468,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4514 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R (R Z5548 u106 106) u124 124),Z1447,Z1447⟩,⟨(R u112 Z2388 112),(R Z7056 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,Z7663,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4843 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1736,Z5865,Z1736,Z1736⟩,⟨Z2671,(R Z7186 u77 77),Z2671,Z2671⟩,⟨Z3633,(R Z7812 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,(R (R Z5218 u27 27) u91 91),Z1107,Z1107⟩,⟨Z1973,Z6825,Z1973,Z1973⟩,⟨Z2869,(R (R Z7380 u77 77) u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1231,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1231,Z1231⟩,⟨Z2159,(R Z6943 u111 111),Z2159,Z2159⟩,⟨(R u121 Z3037 121),(R Z7502 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4683 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1544,Z5678,Z1544,Z1544⟩,⟨(R u112 (R Z2501 u111 111) 112),Z7080,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3415,Z7700,Z3415,Z3415⟩⟩,⟨⟨Z903,(R (R Z4866 u78 78) u106 106),Z903,Z903⟩,⟨Z1799,(R Z6709 u64 64),Z1799,Z1799⟩,⟨(R Z2716 u124 124),Z7234,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3696,(R (R Z7841 u64 64) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4031 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,Z5279,Z1127,Z1127⟩,⟨Z2004,Z6861,Z2004,Z2004⟩,⟨Z2906,(R Z7410 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z387,(R (R Z4350 u27 27) u91 91),Z387,Z387⟩,⟨Z1302,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1302,Z1302⟩,⟨(R Z2236 u111 111),(R Z6991 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7585 u111 111),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z667,(R Z4764 u78 78),Z667,Z667⟩,⟨Z1594,Z5724,Z1594,Z1594⟩,⟨Z2582,Z7124,Z2582,Z2582⟩,⟨Z3495,(R Z7732 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4898 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1837 4),Z6742,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7275 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5098 u27 27) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),(R Z6764 u77 77),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2785 117),(R Z7305 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z248,Z4174,Z248,Z248⟩,⟨Z1165,(R (R Z5321 u27 27) u91 91),Z1165,Z1165⟩,⟨(R Z2056 u48 48),(R Z6898 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2937 121),(R Z7449 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4474 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1394,(R (R Z5501 u27 27) u91 91),Z1394,Z1394⟩,⟨(R (R u109 (R Z2346 u77 77) 109) u125 125),(R Z7033 u64 64),(R (R u109 (R Z2346 u77 77) 109) u125 125),(R (R u109 (R Z2346 u77 77) 109) u125 125)⟩,⟨(R Z3259 u125 125),(R Z7645 u30 30),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u15 Z721 15),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u65 Z1700 65),(R Z5788 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R (R Z7171 u64 64) u111 111),Z2646,Z2646⟩,⟨Z3591,(R Z7791 u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5188,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z6787,Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R (R Z7356 u30 30) u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z317,Z4245,Z317,Z317⟩,⟨(R u32 Z1196 32),(R Z5416 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6923 u77 77),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2977 121),(R Z7476 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4551,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1471 u30 30),Z5572,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u15 Z2421 15),(R Z7063 u77 77),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3355,(R Z7675 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R Z4848 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z6097 u64 64),Z1761,Z1761⟩,⟨Z2678,(R Z7192 u30 30),Z2678,Z2678⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3986 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1115,Z5229,Z1115,Z1115⟩,⟨Z1977,Z6831,Z1977,Z1977⟩,⟨(R Z2883 u64 64),(R Z7386 u77 77),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4306,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5450 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2194,Z6953,Z2194,Z2194⟩,⟨Z3068,Z7514,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z602 15),(R Z4698 u124 124),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5701,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7094 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3424,(R Z7704 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z913,(R Z4872 u78 78),Z913,Z913⟩,⟨Z1815,(R Z6715 u77 77),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z7244,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3716,(R Z7846 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4042 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1132,Z5298,Z1132,Z1132⟩,⟨Z2016,Z6870,Z2016,Z2016⟩,⟨Z2910,Z7423,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4354 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1316,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1316,Z1316⟩,⟨(R Z2241 u111 111),Z7002,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3199,(R Z7602 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z678 u30 30),(R Z4775 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5746,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2600,(R Z7131 u30 30),Z2600,Z2600⟩,⟨Z3506,(R (R Z7747 u30 30) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4902 u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),Z6746,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7285,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3786,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z5067,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6753,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R (R Z7291 u64 64) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),Z4122,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,Z5303,Z1151,Z1151⟩,⟨(R Z2028 u111 111),(R Z6875 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2920 57),Z7432,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1329,(R (R Z5477 u27 27) u91 91),Z1329,Z1329⟩,⟨(R Z2264 u48 48),(R Z7013 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3211,(R (R Z7631 u64 64) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1623 32),(R Z5759 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2607,(R Z7142 u111 111),Z2607,Z2607⟩,⟨Z3540,(R (R Z7756 u30 30) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z5105 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1933,(R Z6772 u77 77),Z1933,Z1933⟩,⟨Z2805,(R Z7332 u77 77),Z2805,Z2805⟩⟩,⟨⟨Z270,(R (R Z4194 u27 27) u91 91),Z270,Z270⟩,⟨Z1175,(R (R Z5326 u27 27) u91 91),Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R Z6907 u30 30),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R Z7460 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4498,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1418 u27 27),(R (R (R Z5506 u27 27) u91 91) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2367,Z7038,Z2367,Z2367⟩,⟨(R u112 Z3298 112),(R Z7650 u30 30),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4820 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1718,Z5810,Z1718,Z1718⟩,⟨Z2659,(R (R Z7178 u30 30) u77 77),Z2659,Z2659⟩,⟨Z3614,(R Z7805 u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1097 u30 30),(R (R Z5208 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1965,(R Z6792 u64 64),Z1965,Z1965⟩,⟨(R u117 Z2843 117),(R (R (R Z7361 u30 30) u64 64) u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4253 u27 27) u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1209,(R (R Z5425 u27 27) u91 91),Z1209,Z1209⟩,⟨Z2138,(R (R Z6931 u64 64) u77 77),Z2138,Z2138⟩,⟨(R u57 Z3000 57),(R Z7482 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4579 u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5658,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u112 Z2494 112),Z7070,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3376,(R Z7684 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R Z4856 u78 78) u124 124),Z859,Z859⟩,⟨Z1770,(R Z6338 u111 111),Z1770,Z1770⟩,⟨Z2689,(R Z7199 u111 111),Z2689,Z2689⟩,⟨Z3671,(R Z7832 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3991 u27 27) u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,Z5257,Z1120,Z1120⟩,⟨Z1995,(R Z6844 u30 30),Z1995,Z1995⟩,⟨Z2897,(R (R Z7392 u77 77) u111 111),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4327 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5455 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,(R Z6972 u30 30),Z2212,Z2212⟩,⟨(R Z3078 u64 64),(R Z7560 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z654,Z4718,Z654,Z654⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5713 u106 106),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7114,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R Z7711 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z938 u27 27),(R Z4890 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1825 4),(R Z6730 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R (R Z7254 u30 30) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,(R (R Z7852 u64 64) u111 111),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3797,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z5073 u27 27) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6757,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),(R (R Z7297 u30 30) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4131 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1157,(R Z5310 u124 124),Z1157,Z1157⟩,⟨Z2034,(R (R Z6882 u64 64) u111 111),Z2034,Z2034⟩,⟨(R u57 Z2928 57),Z7438,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z459,(R (R Z4366 u27 27) u91 91),Z459,Z459⟩,⟨Z1334,(R (R Z5494 u27 27) u91 91),Z1334,Z1334⟩,⟨(R u112 Z2273 112),(R Z7021 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3235 u64 64),Z7637,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4798 u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5778 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z7160 u111 111),Z2611,Z2611⟩,⟨Z3564,(R (R Z7762 u30 30) u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z5137,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1942,(R (R Z6776 u77 77) u111 111),Z1942,Z1942⟩,⟨(R u53 Z2809 53),(R (R Z7340 u77 77) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4229,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,Z5362,Z1181,Z1181⟩,⟨Z2072,(R Z6914 u111 111),Z2072,Z2072⟩,⟨(R u57 Z2950 57),(R Z7465 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4509,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5530,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R u109 Z2376 109) 112),(R Z7050 u111 111),(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3319,Z7658,Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4838 u78 78),Z758,Z758⟩,⟨Z1729,(R Z5814 u124 124),Z1729,Z1729⟩,⟨Z2666,(R Z7182 u77 77),Z2666,Z2666⟩,⟨Z3619,(R Z7809 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R (R Z5213 u27 27) u91 91),Z1103,Z1103⟩,⟨Z1970,(R Z6819 u30 30),Z1970,Z1970⟩,⟨(R u117 Z2847 117),(R Z7373 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1224,(R (R Z5429 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2151,Z6937,Z2151,Z2151⟩,⟨(R u57 Z3011 57),(R Z7486 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4678,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1531,(R Z5670 u106 106),Z1531,Z1531⟩,⟨(R u112 Z2498 112),Z7077,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3385,(R (R Z7694 u30 30) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z888,(R (R Z4862 u78 78) u106 106),Z888,Z888⟩,⟨Z1788,(R Z6490 u64 64),Z1788,Z1788⟩,⟨(R Z2713 u124 124),(R Z7224 u111 111),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3690,(R Z7837 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4010 u78 78) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,Z5266,Z1124,Z1124⟩,⟨Z2001,Z6858,Z2001,Z2001⟩,⟨Z2902,(R (R (R Z7396 u64 64) u77 77) u111 111),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4346 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R Z6982 u30 30),Z2225,Z2225⟩,⟨Z3158,(R Z7575 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z661,(R Z4754 u78 78),Z661,Z661⟩,⟨Z1568,Z5720,Z1568,Z1568⟩,⟨Z2576,Z7119,Z2576,Z2576⟩,⟨Z3489,(R Z7726 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4895 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1833 4),Z6736,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2737 117),(R Z7264 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z5093 u27 27) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z6761 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2782 117),(R Z7302 u77 77),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,Z4166,Z228,Z228⟩,⟨Z1162,(R (R Z5316 u27 27) u91 91),Z1162,Z1162⟩,⟨Z2053,Z6890,Z2053,Z2053⟩,⟨(R u121 Z2933 121),(R Z7443 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4410 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,(R (R Z5498 u27 27) u91 91),Z1338,Z1338⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7028 u111 111),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3246,Z7641,Z3246,Z3246⟩⟩,⟨⟨(R u15 Z718 15),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),(R Z5785 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7166 u64 64),Z2635,Z2635⟩,⟨Z3585,(R (R Z7768 u30 30) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z5163,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,Z6782,Z1949,Z1949⟩,⟨(R u53 Z2819 53),(R Z7349 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z296 15),Z4234,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1190 32),Z5389,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2083,(R Z6920 u77 77),Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z7472,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4538,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1461,(R Z5550 u106 106),Z1461,Z1461⟩,⟨Z2418,(R Z7057 u77 77),Z2418,Z2418⟩,⟨Z3351,(R Z7666 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4845 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R Z5866 u124 124),Z1738,Z1738⟩,⟨Z2674,(R (R Z7187 u64 64) u77 77),Z2674,Z2674⟩,⟨Z3635,(R Z7814 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1108,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1108,Z1108⟩,⟨Z1974,(R Z6826 u111 111),Z1974,Z1974⟩,⟨Z2878,(R Z7383 u77 77),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4298,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1232 u96 96),(R (R Z5445 u27 27) u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2161,Z6944,Z2161,Z2161⟩,⟨(R u121 Z3039 121),Z7503,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5679,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7081 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3417,Z7701,Z3417,Z3417⟩⟩,⟨⟨Z905,(R (R Z4867 u78 78) u106 106),Z905,Z905⟩,⟨Z1808,(R Z6710 u64 64),Z1808,Z1808⟩,⟨(R Z2717 u124 124),(R Z7235 u111 111),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3707,(R Z7842 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4034 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,Z5280,Z1128,Z1128⟩,⟨Z2007,(R Z6862 u64 64),Z2007,Z2007⟩,⟨Z2907,Z7411,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4351 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),(R (R (R Z5467 u27 27) u91 91) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2237 u111 111),(R (R Z6998 u30 30) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7586,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z670,(R (R Z4765 u78 78) u124 124),Z670,Z670⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5742,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2585,(R Z7125 u111 111),Z2585,Z2585⟩,⟨Z3498,(R (R Z7738 u30 30) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R Z969 u91 91),(R Z4899 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1838 4),Z6743,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7280 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6767 u77 77),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2786 117),(R (R Z7306 u64 64) u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z249,Z4175,Z249,Z249⟩,⟨Z1167,(R (R Z5322 u27 27) u91 91),Z1167,Z1167⟩,⟨(R u112 Z2058 112),(R Z6900 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2938 121),(R (R Z7450 u30 30) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨(R u32 Z1407 32),(R (R Z5502 u27 27) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R Z7034 u111 111),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u77 77) 109) u111 111) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7646 u30 30),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4809 u27 27) u78 78) u91 91),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1703 65),(R Z5804 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,(R Z7172 u64 64),Z2647,Z2647⟩,⟨Z3593,(R (R Z7795 u64 64) u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z5189,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z6788,Z1959,Z1959⟩,⟨(R u117 Z2833 117),(R (R Z7357 u30 30) u77 77),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z323,Z4246,Z323,Z323⟩,⟨(R u32 Z1197 32),(R (R Z5419 u27 27) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),(R Z6924 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z7477,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4554 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1472 u30 30),Z5573,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2422 u45 45) u48 48),(R Z7064 u77 77),(R (R Z2422 u45 45) u48 48),(R (R Z2422 u45 45) u48 48)⟩,⟨Z3357,(R Z7677 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4849 u78 78) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),(R Z6098 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,Z7193,Z2680,Z2680⟩,⟨Z3644,(R Z7822 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3987 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1116,Z5233,Z1116,Z1116⟩,⟨Z1978,Z6833,Z1978,Z1978⟩,⟨(R Z2885 u64 64),(R (R Z7387 u64 64) u77 77),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4314 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z6958 u64 64),Z2196,Z2196⟩,⟨Z3072,Z7518,Z3072,Z3072⟩⟩,⟨⟨Z605,Z4702,Z605,Z605⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨(R u112 Z2506 112),Z7095,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3427,Z7706,Z3427,Z3427⟩⟩,⟨⟨Z914,(R (R Z4873 u78 78) u124 124),Z914,Z914⟩,⟨Z1816,Z6716,Z1816,Z1816⟩,⟨(R u53 Z2723 53),(R Z7245 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3719,(R (R Z7847 u64 64) u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4044 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,Z5299,Z1135,Z1135⟩,⟨Z2022,(R Z6871 u111 111),Z2022,Z2022⟩,⟨Z2911,(R Z7424 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4355 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1319,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1319,Z1319⟩,⟨Z2242,(R Z7006 u111 111),Z2242,Z2242⟩,⟨Z3200,(R Z7617 u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z706 15),(R Z4778 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5749,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2601,(R Z7133 u30 30),Z2601,Z2601⟩,⟨Z3527,(R Z7749 u30 30),Z3527,Z3527⟩⟩,⟨⟨(R u4 Z978 4),(R Z4903 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R Z6747 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z7286 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26930 ok26930)
