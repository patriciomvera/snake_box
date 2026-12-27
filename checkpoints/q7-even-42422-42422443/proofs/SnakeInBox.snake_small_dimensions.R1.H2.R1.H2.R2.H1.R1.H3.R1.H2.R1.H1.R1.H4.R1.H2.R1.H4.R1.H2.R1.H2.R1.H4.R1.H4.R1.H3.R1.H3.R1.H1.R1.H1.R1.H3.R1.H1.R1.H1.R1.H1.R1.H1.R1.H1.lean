import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26647 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10604306544) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 983084) (lf 11879653543) (lf 11879653543)) (node (lf 100949364581849158054887438) (lf 1144027563506270286) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389566549) (lf 5903651739295679725588) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624254603) (lf 138547391594586) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 95665028595758) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 15234859020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105598) (lf 90170288537626) (lf 2105598) (lf 2105598))) (node (node (lf 1220629) (lf 954865381221548060) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 138550948364346) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 1044959919126413348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 140748226543648) (lf 3375425) (lf 3375425))) (node (node (lf 105014166282395) (lf 13691502668) (lf 105014166282395) (lf 105014166282395)) (node (lf 127008023044291) (lf 16912449656) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 6936669403027247153164) (lf 7315693645) (lf 7315693645)) (node (lf 3408241) (lf 8560226100085774745656) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335443) (lf 954858787440328750) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 116556286296108) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 1035944470581657684) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 11812372500) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 112160789856284) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 7822257255745224917044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1022401787740766228) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 107762474844186) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879251) (lf 1144027563506122780) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341807) (lf 13825212494) (lf 4228341807) (lf 4228341807)) (node (lf 9076843046387410583718) (lf 17181311075) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391821) (lf 891813893100847160) (lf 3391821) (lf 3391821))) (node (node (lf 53328528777241) (lf 963883580558852174) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159881) (lf 963872580879171642) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 936845488912203788) (lf 8523735119) (lf 8523735119)) (node (lf 3506553) (lf 17181409340) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 1106016) (lf 581639) (lf 581639)) (node (lf 97318524510351) (lf 810743596478529582) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 125351037239386) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 140747421237268) (lf 2056379) (lf 2056379))) (node (node (lf 1140973581) (lf 125351036813340) (lf 1140973581) (lf 1140973581)) (node (lf 101716906541208) (lf 954862083492184116) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311240331416) (lf 1022435872735952918) (lf 119311240331416) (lf 119311240331416)) (node (lf 3277083) (lf 936845490254381088) (lf 3277083) (lf 3277083))) (node (node (lf 5973155865) (lf 125351037190172) (lf 5973155865) (lf 5973155865)) (node (lf 175926021685280) (lf 14362034262) (lf 175926021685280) (lf 175926021685280)) (node (lf 128108541313192) (lf 1044959921408114758) (lf 128108541313192) (lf 128108541313192)) (node (lf 3178841) (lf 104465416568894) (lf 3178841) (lf 3178841))) (node (node (lf 12013838499) (lf 139648580960346) (lf 12013838499) (lf 12013838499)) (node (lf 5302214667) (lf 8412643151291691417676) (lf 5302214667) (lf 5302214667)) (node (lf 958547) (lf 114358605185036) (lf 958547) (lf 958547)) (node (lf 3506559) (lf 1153040265150922822) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1384581) (lf 963883579015348302) (lf 1384581) (lf 1384581)) (node (lf 97318457376912) (lf 7600977388355065577518) (lf 97318457376912) (lf 97318457376912)) (node (lf 117112149942421) (lf 8053981280) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544902529086) (lf 6936804516513626652694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7674638256168252850316) (lf 1135006070465789980) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227824150620029098) (lf 1026919679140855860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018385) (lf 124806382223392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 7674728328156437577760) (lf 3522861) (lf 3522861))) (node (node (lf 102265185853586) (lf 8053981212) (lf 102265185853586) (lf 102265185853586)) (node (lf 117111747289283) (lf 15435874400) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941675) (lf 17181925470) (lf 1941675) (lf 1941675)) (node (lf 3490145) (lf 140751985311832) (lf 3490145) (lf 3490145))) (node (node (lf 10846892702916925472774) (lf 927840484519739436) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082829) (lf 1144026463994773580) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7305658328797149446158) (lf 2023651) (lf 2023651)) (node (lf 125351036682245) (lf 1044953867785846872) (lf 125351036682245) (lf 125351036682245))))) (node (node (node (node (lf 548875) (lf 139648581034110) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 102262634922028) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 8412679184486756958292) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852433461) (lf 792721505279803412) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476885643) (lf 8926462048) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 112162266251316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1022399588314824718) (lf 135804250415303) (lf 135804250415303)) (node (lf 3416479) (lf 882802294323183642) (lf 3416479) (lf 3416479))) (node (node (lf 83418980840614172431630340) (lf 927853678659469340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107757) (lf 117661435084876) (lf 8389107757) (lf 8389107757)) (node (lf 9003074085041039229092) (lf 1022431475763118118) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522881) (lf 936845490522816548) (lf 3522881) (lf 3522881))) (node (node (lf 87421577519247) (lf 1294426) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466154191170060422) (lf 918836585008037946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 6789122472035066576908) (lf 7315497005) (lf 7315497005)) (node (lf 3506545) (lf 8560262128882793775160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 106501) (lf 98964972896308) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 117655797940268) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 1144030862041350228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577781975) (lf 1153022669609173012) (lf 16577781975) (lf 16577781975))) (node (node (lf 96216999387275) (lf 10603937820) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857884217955877012) (lf 837768494790950964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865689) (lf 1022418280415428628) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 1153040262198132762) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1035944469373550620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911243935) (lf 13825409102) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500755045) (lf 15235219512) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457359) (lf 101166881685560) (lf 3457359) (lf 3457359))) (node (node (lf 6509830161) (lf 1144027565653999694) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 102261024571450) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 1044931879969292300) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 118760007204926) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 1089656) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 113261375242286) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 138546787385434) (lf 14295916691) (lf 14295916691)) (node (lf 1711436586065756220) (lf 792721505414021142) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5435957261) (lf 138546786959388) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 963869282746941492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 1022407285701640218) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244321) (lf 1044931881311469600) (lf 3244321) (lf 3244321))) (node (node (lf 10805780629) (lf 139646433181724) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 14362214486) (lf 13356277955) (lf 13356277955)) (node (lf 892971) (lf 124808529166416) (lf 892971) (lf 892971)) (node (lf 3342681) (lf 13154779204) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 139648580960352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980235) (lf 963882476886474828) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 9396011020) (lf 974931) (lf 974931)) (node (lf 126452897726469) (lf 1153049061244076102) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1646737) (lf 116557158809684) (lf 1646737) (lf 1646737)) (node (lf 11879645328) (lf 927837187193028654) (lf 11879645328) (lf 11879645328)) (node (lf 134704470204565) (lf 1144052852273938528) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 114359276273686) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3422724115) (lf 14227767324) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 1135006070466281524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 1022431475360464928) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 1153030366995988512) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 139646433427484) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 17046683744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958059) (lf 5682263784414951669772) (lf 1958059) (lf 1958059)) (node (lf 3424613) (lf 17181311070) (lf 3424613) (lf 3424613))) (node (node (lf 8486285992611741450374) (lf 98963563118636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697860) (lf 963883575995449422) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056403) (lf 1153022669206519822) (lf 2056403) (lf 2056403)) (node (lf 126452897726492) (lf 2097246) (lf 126452897726492) (lf 126452897726492))))) (node (node (node (node (lf 1138821) (lf 360455) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 112156226453548) (lf 15637881001) (lf 15637881001)) (node (lf 8781587041621250719886) (lf 1026937269984690260) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443547861) (lf 87970862596116) (lf 16443547861) (lf 16443547861))) (node (node (lf 42333143965709) (lf 1035953267681312868) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915996995749) (lf 12080332852) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 124806382075918) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 96767358779418) (lf 3178761) (lf 3178761))) (node (node (lf 810731505810817156) (lf 1035940071326973980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 126457528238156) (lf 68723570810909) (lf 68723570810909)) (node (lf 57731273252903) (lf 101166881726520) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260741) (lf 17181212708) (lf 3260741) (lf 3260741))) (node (node (lf 7010483411371519295630) (lf 1294448) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436416071) (lf 927843784262795322) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 1153009474932572172) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 140749837156408) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155205) (lf 13825515598) (lf 1155205) (lf 1155205)) (node (lf 11068532865973856059428) (lf 139646433181740) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 941365585509941392) (lf 1035945568885276758) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466033208) (lf 107762072190996) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 113810124955787) (lf 10604183580) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639529) (lf 918833288083767348) (lf 8120639529) (lf 8120639529)) (node (lf 103972048137830297584074776) (lf 15234924564) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195157) (lf 140747823890458) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 1144030862041055260) (lf 1677910037) (lf 1677910037)) (node (lf 105015844126878) (lf 14227816532) (lf 105015844126878) (lf 105015844126878)) (node (lf 66528037642341) (lf 1022431477373730878) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375445) (lf 972880885416919100) (lf 3375445) (lf 3375445))) (node (node (lf 10805821592) (lf 117658348159062) (lf 10805821592) (lf 10805821592)) (node (lf 14564335817) (lf 1135009369001033786) (lf 14564335817) (lf 14564335817)) (node (lf 16040714415) (lf 1153022669072302092) (lf 16040714415) (lf 16040714415)) (node (lf 3473789) (lf 7674737355146901635140) (lf 3473789) (lf 3473789)))) (node (node (node (lf 598041) (lf 102263507648570) (lf 598041) (lf 598041)) (node (lf 105015105904783) (lf 11677728814) (lf 105015105904783) (lf 105015105904783)) (node (lf 1744981) (lf 138546787516506) (lf 1744981) (lf 1744981)) (node (lf 141304224653501) (lf 87970996813846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879456911) (lf 918833285130780700) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559987) (lf 98962489688116) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825498701915) (lf 1022425977399590938) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 101165807632416) (lf 3309861) (lf 3309861))) (node (node (lf 14563942553) (lf 139646433230876) (lf 14563942553) (lf 14563942553)) (node (lf 14161633475) (lf 786522) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 15235481688) (lf 811051) (lf 811051)) (node (lf 3473755) (lf 140750777352262) (lf 3473755) (lf 3473755))) (node (node (lf 88255274414891845003001860) (lf 1144040759793533030) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 1026932871938179148) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1153049057351761932) (lf 679987) (lf 679987)) (node (lf 229383) (lf 13959413840) (lf 229383) (lf 229383)))) (node (node (node (lf 7379454317793767374980) (lf 117656670388310) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840787) (lf 954858786567913518) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 138546787582064) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445881521099734106302) (lf 140747555454998) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013707411) (lf 15301640220) (lf 12013707411) (lf 12013707411)) (node (lf 4094124061) (lf 116560715481146) (lf 4094124061) (lf 4094124061)) (node (lf 827491) (lf 124805307940896) (lf 827491) (lf 827491)) (node (lf 3309881) (lf 1153035864554209312) (lf 3309881) (lf 3309881))) (node (node (lf 33537051025421) (lf 95668115603502) (lf 33537051025421) (lf 33537051025421)) (node (lf 8412670172895966150788) (lf 138553766936676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1663147) (lf 7231790286609372577804) (lf 1663147) (lf 1663147)) (node (lf 3424615) (lf 103366441533496) (lf 3424615) (lf 3424615))) (node (node (lf 1384489) (lf 13825065004) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 963883577471844430) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1153035863346249742) (lf 1728691) (lf 1728691)) (lf 8053293063)))) (node (node (node (node (lf 1204359) (lf 8926396460) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 113257214492716) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 1026937270790029396) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 828759098391986196) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174300680324) (lf 138547391594608) (lf 79174300680324) (lf 79174300680324)) (node (lf 103916265447573) (lf 12080578612) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1022435872199081998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 103364428267546) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 113255738097692) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 139651667968076) (lf 138551150198964) (lf 138551150198964)) (node (lf 131407277777095) (lf 124809066709080) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 140749300875302) (lf 3260743) (lf 3260743))) (node (node (lf 855771900802154638) (lf 102265185501242) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5973286981) (lf 8412670162993851039802) (lf 5973286981) (lf 5973286981)) (node (lf 7584210991) (lf 828759097855115276) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 936852082894962748) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 1089626) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852390) (lf 139646433230892) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 1153040261795479572) (lf 1007707) (lf 1007707))) (node (node (lf 7600770206283894702214) (lf 102258474057756) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416614568) (lf 927840486801653812) (lf 12416614568) (lf 12416614568)) (node (lf 119311374647496) (lf 1022408384944848918) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227927) (lf 1153012774809681952) (lf 3227927) (lf 3227927))) (node (node (lf 2214797333) (lf 117655261069340) (lf 2214797333) (lf 2214797333)) (node (lf 4228358201) (lf 14227996756) (lf 4228358201) (lf 4228358201)) (node (lf 128108608659657) (lf 1022431477910601798) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539285) (lf 140750106263612) (lf 3539285) (lf 3539285))) (node (node (lf 2617548835) (lf 10603987034) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 1144016568390123578) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662138960) (lf 1153025967607234572) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3383707) (lf 140750642462788) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384583) (lf 1026932874152804428) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 11677925422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623812) (lf 1035953265466703968) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153060609606910140) (lf 936845489583292438) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14026940557) (lf 98962086723612) (lf 14026940557) (lf 14026940557)) (node (lf 103916399648923) (lf 1135006070466150452) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 16845586458) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375405) (lf 846764697184600096) (lf 3375405) (lf 3375405))) (node (node (lf 10404224881745549475850) (lf 1144039658134208540) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 55531042054213) (lf 983130) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 15571116136) (lf 1958125) (lf 1958125)) (node (lf 3375457) (lf 140751448440912) (lf 3375457) (lf 3375457))) (node (node (lf 8412526037914533249156) (lf 1144052854421438588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688531386436) (lf 8486529206778466173004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007267) (lf 84671925010446) (lf 2007267) (lf 2007267)) (node (lf 116557158711324) (lf 1153049061915164752) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1812062219) (lf 117656670634070) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 95665028546606) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 124806382059532) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249059068) (lf 6936696432321592819738) (lf 17249059068) (lf 17249059068))) (node (node (lf 14161207443) (lf 16912449564) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 125356808634426) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859779) (lf 1022425978070679588) (lf 1859779) (lf 1859779)) (node (lf 3473723) (lf 10738188320) (lf 3473723) (lf 3473723))) (node (node (lf 33537050976269) (lf 98966650486836) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 139653412798566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389533805) (lf 792716007184711692) (lf 8389533805) (lf 8389533805)) (node (lf 3457387) (lf 107764488110136) (lf 3457387) (lf 3457387))) (node (node (lf 3825541157) (lf 786476) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 1144027563506221134) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131109) (lf 1153049057485979662) (lf 8121131109) (lf 8121131109)) (lf 1294469))))) (node (node (node (node (node (lf 548869) (lf 10604290168) (lf 548869) (lf 548869)) (node (lf 12416524455) (lf 927843783054671916) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 113257751642190) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566517) (lf 6936669407425293664276) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403045515) (lf 125353251864672) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286613) (lf 95665565466670) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 16845471756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105596) (lf 91269800181786) (lf 2105596) (lf 2105596))) (node (node (lf 46732801187861) (lf 102260621656092) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 139650460008506) (lf 4094074909) (lf 4094074909)) (node (lf 107598678076773038304280612) (lf 124806382272550) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 1153049058693939232) (lf 3408193) (lf 3408193))) (node (node (lf 88521357582479) (lf 13825720398) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023109831) (lf 17046683768) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 84671790792716) (lf 7315693613) (lf 7315693613)) (node (lf 3441009) (lf 1153035866164822072) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597587) (lf 12080685108) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1144030862041055276) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192721) (lf 116556286525524) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 96766956126228) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448974183116652550) (lf 113260301500444) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 7896044232040197341236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426882133) (lf 1022407285298987028) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 108861986488346) (lf 3260685) (lf 3260685))) (node (node (lf 118208171548823) (lf 963886874261880860) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 125358150811726) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 17181311099) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457357) (lf 936849889374634040) (lf 3457357) (lf 3457357))) (node (node (lf 53328528777233) (lf 113260301598798) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490512069) (lf 963872581281824826) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 972874285931233292) (lf 8523735087) (lf 8523735087)) (node (lf 3539321) (lf 114361960628286) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1171591) (lf 15301910628) (lf 1171591) (lf 1171591)) (node (lf 105015240155303) (lf 810743597954924590) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 126450683084890) (lf 6107586579) (lf 6107586579)) (node (lf 2072701) (lf 1153049057888632852) (lf 2072701) (lf 2072701))) (node (node (lf 2214731791) (lf 126450682658844) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 954862085102796852) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002698) (lf 15234940950) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375389) (lf 972874287273410592) (lf 3375389) (lf 3375389))) (node (node (lf 10268893333) (lf 126450683035676) (lf 10268893333) (lf 10268893333)) (node (lf 175925887434784) (lf 14362083414) (lf 175925887434784) (lf 175925887434784)) (node (lf 128108407095464) (lf 1022435876628267088) (lf 128108407095464) (lf 128108407095464)) (node (lf 3227993) (lf 1044939578966605886) (lf 3227993) (lf 3227993))) (node (node (lf 11476983971) (lf 125354929586272) (lf 11476983971) (lf 11476983971)) (node (lf 6107521035) (lf 927853681478058060) (lf 6107521035) (lf 6107521035)) (node (lf 958515) (lf 1153035863212032012) (lf 958515) (lf 958515)) (node (lf 3539327) (lf 13288325190) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1646725) (lf 1026933973664432206) (lf 1646725) (lf 1646725)) (node (lf 11879694504) (lf 918829987938271278) (lf 11879694504) (lf 11879694504)) (node (lf 134704738771141) (lf 138546787516512) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093884496544902398014) (lf 7969822184643240591382) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 12482723868) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1035926877858742324) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018337) (lf 1022418281220735008) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359023) (lf 107762877497376) (lf 3359023) (lf 3359023))) (node (node (lf 102265185853578) (lf 138546787516444) (lf 102265185853578) (lf 102265185853578)) (node (lf 125907840311491) (lf 917600) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958115) (lf 140753059471464) (lf 1958115) (lf 1958115)) (node (lf 3514795) (lf 1441886) (lf 3514795) (lf 3514795))) (node (node (lf 10847144904496058220550) (lf 954862082686615596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323589) (lf 8412670173988967317582) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023635) (lf 936845489046421518) (lf 2023635) (lf 2023635)) (node (lf 125353251864604) (lf 140751984640088) (lf 125353251864604) (lf 125353251864604))))) (node (node (node (node (lf 286739) (lf 98964972404780) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 1135009369000722476) (lf 15637749925) (lf 15637749925)) (node (lf 131405532684431) (lf 963886876006727764) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980549861) (lf 6789122476433113088020) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624369291) (lf 138547391594592) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 113261777895476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1022401787338113038) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 936845489851727898) (lf 3514795) (lf 3514795))) (node (node (lf 117108257235091) (lf 112156226453532) (lf 117108257235091) (lf 117108257235091)) (node (lf 8389107741) (lf 13690945612) (lf 8389107741) (lf 8389107741)) (node (lf 9003056068993060733092) (lf 1022435873809694758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3547567) (lf 1044931881579905060) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031895) (lf 1294432) (lf 105014032031895) (lf 105014032031895)) (node (lf 8486466157489772093574) (lf 918836586081779770) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 6936696424625011425292) (lf 16980484325) (lf 16980484325)) (node (lf 3539313) (lf 1153040264211398712) (lf 3539313) (lf 3539313)))) (node (node (node (lf 172037) (lf 98964972961844) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 1144031961552699436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858317001) (lf 117654187360342) (lf 114912858317001) (lf 114912858317001)) (node (lf 66527500640313) (lf 103364025614356) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 113810124972175) (lf 10603986972) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424645268) (lf 9371783757939645825076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584173128) (lf 1022425976996937748) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 10335535130) (lf 3260687) (lf 3260687))) (node (node (lf 963853893275631750) (lf 116555749425180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 140200551866543) (lf 138552290541646) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273498665) (lf 1044959920468590648) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178833) (lf 1044936280431722552) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164750401552) (lf 1026937273877037140) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399365) (lf 102262098313274) (lf 14027399365) (lf 14027399365)) (node (lf 16040911023) (lf 140749300662284) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 12751454270) (lf 3391869) (lf 3391869)))) (node (node (node (lf 204817) (lf 16912523388) (lf 204817) (lf 204817)) (node (lf 131403519221903) (lf 116559910174766) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 139646433230938) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065690684) (lf 6789122477532624715798) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 5436088337) (lf 11677319196) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 963869283820683316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 1022408385213284378) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277089) (lf 140749300826144) (lf 3277089) (lf 3277089))) (node (node (lf 12416393365) (lf 126450683084828) (lf 12416393365) (lf 12416393365)) (node (lf 13624713411) (lf 14362280022) (lf 13624713411) (lf 13624713411)) (node (lf 909411) (lf 1044959922079203408) (lf 909411) (lf 909411)) (node (lf 3359067) (lf 1044942877501489220) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 1035953269224816740) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 963882477960216652) (lf 13893198019) (lf 13893198019)) (node (lf 974899) (lf 127552744914956) (lf 974899) (lf 974899)) (node (lf 10604306460) (lf 118761215164496) (lf 10604306460) (lf 10604306460)))) (node (node (node (lf 1384601) (lf 1026937272199315540) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 8486430111093989425198) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109380) (lf 9371981942711529554020) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141304358953151) (lf 1153035863883120662) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1812127763) (lf 14362001436) (lf 1812127763) (lf 1812127763)) (node (lf 1548349) (lf 1144013269855240244) (lf 1548349) (lf 1548349)) (node (lf 1585320401457315872) (lf 1022435873407041568) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 114359947362336) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477275) (lf 1294380) (lf 33537319477275) (lf 33537319477275)) (node (lf 7822338331541218279556) (lf 126459138850916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859787) (lf 5903624713299868942348) (lf 1859787) (lf 1859787)) (node (lf 3457381) (lf 140753059053672) (lf 3457381) (lf 3457381))) (node (node (lf 1035920284480454790) (lf 1135006070465789996) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 936861435992506508) (lf 963883576398102606) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056371) (lf 108861181181966) (lf 2056371) (lf 2056371)) (node (lf 8926396444) (lf 17181769832) (lf 8926396444) (lf 8926396444))))) (node (node (node (node (lf 1204357) (lf 116557158711340) (lf 1204357) (lf 1204357)) (node (lf 8560118009301034123428) (lf 112156629106732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656526) (lf 1035944469373648980) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16443547829) (lf 1153009475469443092) (lf 16443547829) (lf 16443547829))) (node (node (lf 42334217805837) (lf 125353251962980) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996995733) (lf 12080382004) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 1022418280012775438) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211529) (lf 6936804518712649908250) (lf 3211529) (lf 3211529))) (node (node (lf 954846693886673028) (lf 112157702848540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570745373) (lf 13691125836) (lf 68723570745373) (lf 68723570745373)) (node (lf 108203214782563847118798918) (lf 124807724531780) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 828759099599945766) (lf 3342661) (lf 3342661))) (node (node (lf 720663361889681550) (lf 1294456) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5973286983) (lf 927843785336537146) (lf 5973286983) (lf 5973286983)) (node (lf 7584211047) (lf 90169349013516) (lf 7584211047) (lf 7584211047)) (node (lf 3539315) (lf 1153049060304551992) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1220741) (lf 13825531982) (lf 1220741) (lf 1220741)) (node (lf 11068532865973856059404) (lf 125351037239340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912791199888) (lf 117655261151318) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496542763149099064) (lf 114359142055956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 113811198697611) (lf 138549069316124) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 103972048137830297449857048) (lf 1044959918052671508) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277077) (lf 1153049058291286042) (lf 3277077) (lf 3277077))) (node (node (lf 2214797335) (lf 117653784674332) (lf 2214797335) (lf 2214797335)) (node (lf 139650796044462) (lf 14227865684) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227497) (lf 15235268670) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424597) (lf 12617908284) (lf 3424597) (lf 3424597))) (node (node (lf 10805821584) (lf 1035945572643422294) (lf 10805821584) (lf 10805821584)) (node (lf 15638077641) (lf 1144016568389992506) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992464) (lf 103363488743436) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3506557) (lf 8560181070686570725444) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605869320014184452) (lf 1026922978548154426) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 125356003328046) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933972369477) (lf 139646433362010) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153060609606975724) (lf 1153009475603660822) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14026940559) (lf 927840484519739420) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559979) (lf 98963563429940) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690001999) (lf 1022431474957811738) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162407) (lf 1153022670414479392) (lf 3162407) (lf 3162407))) (node (node (lf 14564139161) (lf 1035953265466703900) (lf 14564139161) (lf 14564139161)) (node (lf 8338874188302428700867) (lf 15301640282) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007659) (lf 124809066037336) (lf 1007659) (lf 1007659)) (node (lf 3490139) (lf 13960085584) (lf 3490139) (lf 3490139))) (node (node (lf 125906229436579) (lf 139648580960368) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921869) (lf 112157703012428) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 792714907807285262) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1105948) (lf 127557308317776) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1138699) (lf 1026938371710943318) (lf 1138699) (lf 1138699)) (node (lf 12550840499) (lf 963865983809404974) (lf 12550840499) (lf 12550840499)) (node (lf 1098995421161226388) (lf 1022395190134030348) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061709118619838) (lf 1153049058022850582) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14161191059) (lf 15435874332) (lf 14161191059) (lf 14161191059)) (node (lf 8389107771) (lf 117660227125306) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1044959918857977888) (lf 843875) (lf 843875)) (node (lf 3359035) (lf 118757993938976) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 95668115800110) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 81373255860236) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457383) (lf 846777891324133432) (lf 3457383) (lf 3457383))) (node (node (lf 2751782949) (lf 14227767340) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027648652) (lf 9371909873022863589454) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224480056518695862450) (lf 9530228750) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139646903238684)))) (node (node (node (node (lf 1204363) (lf 8926461996) (lf 1204363) (lf 1204363)) (node (lf 3154468899) (lf 963886874261880876) (lf 3154468899) (lf 3154468899)) (node (lf 53331750412365) (lf 1026937271326900308) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 846773496901500948) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 138547391594616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 15234875406) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326217) (lf 846761398649716762) (lf 3326217) (lf 3326217))) (node (node (lf 1252013892092182534) (lf 113256140750876) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16912982202) (lf 116562057658446) (lf 16912982202) (lf 16912982202)) (node (lf 9076870068535266394310) (lf 1859760) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 1153040263003439142) (lf 3293511) (lf 3293511))) (node (node (lf 855771350710796430) (lf 927853684028194892) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028805) (lf 954865383100809274) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 846773496364630028) (lf 8523735143) (lf 8523735143)) (node (lf 3424633) (lf 118759872987196) (lf 3424633) (lf 3424633)))) (node (node (node (lf 122887) (lf 786437) (lf 122887) (lf 122887)) (node (lf 11142328850567594852366) (lf 138546787516460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5839167571) (lf 1035945570093285462) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 9932881940) (lf 1007675) (lf 1007675))) (node (node (lf 7600842263877932630150) (lf 112155286667292) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416614552) (lf 927840487338524724) (lf 12416614552) (lf 12416614552)) (node (lf 119311374647448) (lf 124806382141462) (lf 119311374647448) (lf 119311374647448)) (node (lf 3277079) (lf 828759099197292576) (lf 3277079) (lf 3277079))) (node (node (lf 3825410069) (lf 117655797940252) (lf 3825410069) (lf 3825410069)) (node (lf 4228325409) (lf 14228062292) (lf 4228325409) (lf 4228325409)) (node (lf 128108541542600) (lf 1022435875957178438) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359063) (lf 936853187909517374) (lf 3359063) (lf 3359063))) (node (node (lf 2885984291) (lf 10604118106) (lf 2885984291) (lf 2885984291)) (node (lf 6107537483) (lf 7896134317226884448332) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792527921232) (lf 107761535320076) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3408255) (lf 1153049061109858372) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1646727) (lf 112159112429644) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 138550143057966) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623764) (lf 125351842578528) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1139548161054703804) (lf 11812388886) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11879587985) (lf 98962489376796) (lf 11879587985) (lf 11879587985)) (node (lf 103916399583387) (lf 1144013269855109172) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 1044959918455324698) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391789) (lf 1153024869437767712) (lf 3391789) (lf 3391789))) (node (node (lf 102815008776339) (lf 126451354222620) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042086981) (lf 16912449626) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 2097251) (lf 1941731) (lf 1941731)) (node (lf 3408225) (lf 14496956504) (lf 3408225) (lf 3408225))) (node (node (lf 1026919682161262724) (lf 11677319212) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531386380) (lf 1026932873280389196) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007251) (lf 792721504877150222) (lf 2007251) (lf 2007251)) (node (lf 116553869918215) (lf 14496284760) (lf 116553869918215) (lf 116553869918215)))) (node (node (node (lf 9597722763) (lf 125353251864666) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 95665565417518) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1022425976460066828) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249059068) (lf 7674566195271317061658) (lf 17249059068) (lf 17249059068))) (node (node (lf 12013756563) (lf 17046683676) (lf 12013756563) (lf 12013756563)) (node (lf 33539064438813) (lf 126456320278586) (lf 33539064438813) (lf 33539064438813)) (node (lf 1859747) (lf 1022431475628900388) (lf 1859747) (lf 1859747)) (node (lf 3506491) (lf 127554087092256) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799962124) (lf 98966650617908) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98531217821732469624815622) (lf 983152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 82472767504396) (lf 7584194637) (lf 7584194637)) (node (lf 3539307) (lf 1153029269094957112) (lf 3539307) (lf 3539307))) (node (node (lf 7046766629) (lf 15301640236) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 1026933971449806926) (lf 52232238784527) (lf 52232238784527)) (node (lf 8121131093) (lf 5903633724897170210836) (lf 8121131093) (lf 8121131093)) (lf 1294471))))) (node (node (node (node (node (lf 90119) (lf 138549069406332) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 954865381221548076) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1135020364117442638) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852564565) (lf 84672327663636) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476787339) (lf 126452897726560) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1144009971320225838) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 1044959917515800588) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 846773497304154138) (lf 3162371) (lf 3162371))) (node (node (lf 83417800140907063963435012) (lf 102262098051100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389107765) (lf 113263388508236) (lf 8389107765) (lf 8389107765)) (node (lf 128108474179749) (lf 1022424878693253158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 828759099465728036) (lf 3440961) (lf 3440961))) (node (node (lf 105014166282391) (lf 14228373588) (lf 105014166282391) (lf 105014166282391)) (node (lf 7896134315035445444742) (lf 139654889193596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 1153006176397639692) (lf 8389501005) (lf 8389501005)) (node (lf 3457393) (lf 118759604551736) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597603) (lf 954862085975212084) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 117653784674348) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 1135023662652325972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 6936804515414115024916) (lf 17114783975) (lf 17114783975))) (node (node (lf 9961593089371192508422) (lf 116558836432924) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759956) (lf 837768492777685044) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769431) (lf 1022408384810631188) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 114359544709146) (lf 3162383) (lf 3162383))) (node (node (lf 118208171532435) (lf 116554675683356) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 126457662455886) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1022431476971077688) (lf 1908841) (lf 1908841)) (node (lf 3490125) (lf 972878686393663544) (lf 3490125) (lf 3490125))) (node (node (lf 6509830173) (lf 113260301647950) (lf 6509830173) (lf 6509830173)) (node (lf 14027399367) (lf 963872582355566650) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 11812306956) (lf 7449731119) (lf 7449731119)) (node (lf 3187075) (lf 8560226103384309628990) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 15436128358) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 102266258800686) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 7516979290) (lf 14430150867) (lf 14430150867)) (node (lf 1711436586065756268) (lf 5903651740395191353366) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 7516553244) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487963) (lf 9371900851529957670964) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844703002650) (lf 124804636852246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178785) (lf 11812470816) (lf 3178785) (lf 3178785))) (node (node (lf 10805780631) (lf 7516930076) (lf 10805780631) (lf 10805780631)) (node (lf 1597507) (lf 125358687682646) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 15235416144) (lf 909421) (lf 909421)) (node (lf 3277145) (lf 140750240481342) (lf 3277145) (lf 3277145))) (node (node (lf 12013854883) (lf 126454441230432) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 9371873843126332932172) (lf 13893214411) (lf 13893214411)) (node (lf 1007735) (lf 118756651761676) (lf 1007735) (lf 1007735)) (node (lf 113258757996549) (lf 17181491270) (lf 113258757996549) (lf 113258757996549)))) (node (node (node (lf 1253521) (lf 113258624057422) (lf 1253521) (lf 1253521)) (node (lf 11879694480) (lf 7896134300734210031662) (lf 11879694480) (lf 11879694480)) (node (lf 119311307415701) (lf 139646433362016) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544365527102) (lf 101165136543766) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 13690830876) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150619963546) (lf 1035926878395613236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689952801) (lf 1022424878290599968) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408175) (lf 8560172043696106668064) (lf 3408175) (lf 3408175))) (node (node (lf 102264984453258) (lf 139646433361948) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377182403) (lf 983136) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056431) (lf 792711609138135052) (lf 2056431) (lf 2056431)) (node (lf 3375461) (lf 15570698344) (lf 3375461) (lf 3375461))) (node (node (lf 127005338427555) (lf 963869282075574316) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 954876378217087054) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 11812323342) (lf 2023603) (lf 2023603)) (node (lf 125351036682247) (lf 1153049062452035672) (lf 125351036682247) (lf 125351036682247))))) (node (node (node (node (lf 548883) (lf 360453) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 1144016568389681196) (lf 12416589993) (lf 12416589993)) (node (lf 1071971074416656582) (lf 116555749474388) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980549845) (lf 6936696429023057936404) (lf 16980549845) (lf 16980549845))) (node (node (lf 7453250302387237781643) (lf 139646903238752) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447603) (lf 116560312827956) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 1022405085873045518) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 972874286870757402) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 112156629106716) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661785629) (lf 13690994764) (lf 33538661785629) (lf 33538661785629)) (node (lf 9003074083391570215076) (lf 15235072038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 101166076067876) (lf 3195205) (lf 3195205))) (node (node (lf 105014032031887) (lf 15302115428) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 7674566187574735667212) (lf 15906676941) (lf 15906676941)) (node (lf 3359091) (lf 12348801080) (lf 3359091) (lf 3359091)))) (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 6443188268) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858316945) (lf 117655261102166) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466164312) (lf 846758100114833428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 113811198713999) (lf 125354929586204) (lf 113811198713999) (lf 113811198713999)) (node (lf 1515577) (lf 918833286070501428) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1022431474555158548) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 127553684439066) (lf 3326223) (lf 3326223))) (node (node (lf 963857191877664902) (lf 116556286296092) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 140200551866527) (lf 139651802185806) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642343) (lf 1022435875286089788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244369) (lf 140749837828152) (lf 3244369) (lf 3244369))) (node (node (lf 88521290481808) (lf 116558836662356) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 1144016568389943354) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 6936804511016068513804) (lf 17114718415) (lf 17114718415)) (node (lf 3416479) (lf 17181425726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 17046741118) (lf 335889) (lf 335889)) (node (lf 105015105904807) (lf 117659421818926) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 1035953265466703962) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675347516) (lf 7674566193072293806102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 9731956877) (lf 12080021532) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 963869284357554228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 124806382174234) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 6936804522011184791584) (lf 3326241) (lf 3326241))) (node (node (lf 14563877013) (lf 7516979228) (lf 14563877013) (lf 14563877013)) (node (lf 14161584323) (lf 138552827412566) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 140751447810128) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 140750643134532) (lf 3391835) (lf 3391835))) (node (node (lf 55528894341157) (lf 125354929750116) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893197963) (lf 112156629221452) (lf 13893197963) (lf 13893197963)) (node (lf 811091) (lf 17181016076) (lf 811091) (lf 811091)) (node (lf 229381) (lf 972891875030270032) (lf 229381) (lf 229381)))) (node (node (node (lf 1646745) (lf 116557158940756) (lf 1646745) (lf 1646745)) (node (lf 3959857203) (lf 9298086850338686091310) (lf 3959857203) (lf 3959857203)) (node (lf 972894631594852500) (lf 1144039658134306916) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358887615) (lf 1153040261929697302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10134659219) (lf 737308) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 112162668904506) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457250336) (lf 15235022880) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 936836689732173856) (lf 3473717) (lf 3473717))) (node (node (lf 15944730714125) (lf 10604183596) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 15301738596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 792714907673067532) (lf 1859755) (lf 1859755)) (node (lf 3506533) (lf 7010609525898806263864) (lf 3506533) (lf 3506533))) (node (node (lf 1035923583082487942) (lf 12482723884) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 8412679181188222074958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 1153030365788028942) (lf 1859795) (lf 1859795)) (node (lf 8053293061) (lf 140753058463838) (lf 8053293061) (lf 8053293061))))) (node (node (node (node (lf 1335429) (lf 6442811397) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 112157702848556) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 116555749523540) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16443416757) (lf 792723704303091732) (lf 16443416757) (lf 16443416757))) (node (node (lf 80999653353768227677749252) (lf 125353252028516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 99517816152213) (lf 126455917625396) (lf 99517816152213) (lf 99517816152213)) (node (lf 972895731106496662) (lf 1022425976594284558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227913) (lf 101165404979226) (lf 3227913) (lf 3227913))) (node (node (lf 954862087049461892) (lf 112158239719452) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139100906021045) (lf 13691191372) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798886) (lf 124807858749510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162439) (lf 11812519974) (lf 3162439) (lf 3162439))) (node (node (lf 855771900802187414) (lf 16912728188) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7047028807) (lf 7896161328929044070458) (lf 7047028807) (lf 7047028807)) (node (lf 8523751535) (lf 1153011673955860492) (lf 8523751535) (lf 8523751535)) (node (lf 3252619) (lf 104466221613116) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1351813) (lf 14228168788) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 7516979244) (lf 1433647) (lf 1433647)) (node (lf 114912791167120) (lf 1135024762163822678) (lf 114912791167120) (lf 114912791167120)) (node (lf 1024123) (lf 1153035863748902932) (lf 1024123) (lf 1024123))) (node (node (lf 113811198828687) (lf 98959536521244) (lf 113811198828687) (lf 113811198828687)) (node (lf 11511308765289616048152) (lf 927840485727911988) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441764553) (lf 1022401787874983958) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 90170691190816) (lf 3162391) (lf 3162391))) (node (node (lf 3825410071) (lf 117654187327516) (lf 3825410071) (lf 3825410071)) (node (lf 139650796044446) (lf 125358553464916) (lf 139650796044446) (lf 139650796044446)) (node (lf 66527500738633) (lf 1022425980218163268) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473749) (lf 103365904941116) (lf 3473749) (lf 3473749))) (node (node (lf 88521290481808) (lf 117658348355670) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638143177) (lf 1026922977138868282) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792662171752) (lf 846753702068322316) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539325) (lf 1153035866970128452) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1187975) (lf 102263507779642) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 126455514972206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 139646433427546) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445872513900345131196) (lf 828759098526203926) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805715085) (lf 954862082686615580) (lf 10805715085) (lf 10805715085)) (node (lf 105016045559963) (lf 1144013269855060020) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 1022435873004388378) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 7969840204539308245024) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 125351842578460) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 15435874394) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443)) (node (lf 3539291) (lf 114361021218896) (lf 3539291) (lf 3539291))) (node (node (lf 810740302977712260) (lf 138549069316216) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 1135019264605683788) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 81373390077966) (lf 2023669) (lf 2023669)) (node (lf 102263507337244) (lf 17181573200) (lf 102263507337244) (lf 102263507337244)))) (node (node (node (lf 1006739467) (lf 1035945571099918422) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 963865984212058158) (lf 12148170915) (lf 12148170915)) (node (lf 1098997070629994644) (lf 1022407284762116108) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1153061709118554302) (lf 792721505682456602) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10403111059) (lf 917532) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504365) (lf 12482986042) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 140752723378208) (lf 1876195) (lf 1876195)) (node (lf 3391803) (lf 972865486751203360) (lf 3391803) (lf 3391803))) (node (node (lf 33537319477269) (lf 12080889908) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 15435956326) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 1153002877862707212) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 1153024871048380472) (lf 3359083) (lf 3359083))) (node (node (lf 3825541159) (lf 14362001452) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 113256140849230) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 17181032462) (lf 2007157) (lf 2007157)) (lf 10604306476)))) (node (node (node (node (lf 1335435) (lf 138547391594540) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 116554273030188) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434573) (lf 9371972926716181774420) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 855780696156258324) (lf 8121147479) (lf 8121147479))) (node (node (lf 112159649513604) (lf 98966650126364) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702591025301) (lf 139650057355316) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 1044959917650018318) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 1153024869035114522) (lf 3178765) (lf 3178765))) (node (node (lf 10256777027746147745798) (lf 113257214492700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16912982196) (lf 117661569302606) (lf 16912982196) (lf 16912982196)) (node (lf 9076870068535266394278) (lf 15235154014) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342663) (lf 846777896827060280) (lf 3342663) (lf 3342663))) (node (node (lf 1318945) (lf 112160790020172) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 954865383637680186) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 855780695619387404) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 972880879913992252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 1089632) (lf 188423) (lf 188423)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 117655798153302) (lf 6107603027) (lf 6107603027)) (node (lf 2072827) (lf 127553281785876) (lf 2072827) (lf 2072827))) (node (node (lf 7600842271574581174406) (lf 6040158236) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716906541208) (lf 7896161325630509187124) (lf 101716906541208) (lf 101716906541208)) (node (lf 977398781112287384) (lf 1022425977131155478) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293463) (lf 846773497706807328) (lf 3293463) (lf 3293463))) (node (node (lf 3825475609) (lf 1144031961552699420) (lf 3825475609) (lf 3825475609)) (node (lf 4094107681) (lf 138552693194836) (lf 4094107681) (lf 4094107681)) (node (lf 128108541542568) (lf 15235334214) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408215) (lf 972881984928546878) (lf 3408215) (lf 3408215))) (node (node (lf 11208532131) (lf 10604183642) (lf 11208532131) (lf 11208532131)) (node (lf 5302214723) (lf 927853679464792140) (lf 5302214723) (lf 5302214723)) (node (lf 974965) (lf 1153029266142167052) (lf 974965) (lf 974965)) (node (lf 3441023) (lf 114362497499206) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1187973) (lf 112159112495180) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 139649654702126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530437) (lf 126451354222688) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 1044931880640380950) (lf 2089087) (lf 2089087))) (node (node (lf 14027071633) (lf 98963563118620) (lf 14027071633) (lf 14027071633)) (node (lf 105015911276699) (lf 8486529193584326639668) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 1022407286104293408) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440941) (lf 7969849211738563002400) (lf 3440941) (lf 3440941))) (node (node (lf 102815008776331) (lf 126451891093532) (lf 102815008776331) (lf 102815008776331)) (node (lf 97926090784102505085681668) (lf 17046683738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056429) (lf 2097379) (lf 2056429) (lf 2056429)) (node (lf 3440993) (lf 118759067730008) (lf 3440993) (lf 3440993))) (node (node (lf 1026919682362613892) (lf 12080021548) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12249124496039062568972) (lf 1035940072535146572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007219) (lf 87970459942926) (lf 2007219) (lf 2007219)) (node (lf 117656804573212) (lf 127557845188696) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 10403029131) (lf 8926396506) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 1144009971320176686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 1022431474018287628) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249059068) (lf 87971265249306) (lf 17249059068) (lf 17249059068))) (node (node (lf 14161240211) (lf 918836583665713180) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 12483166266) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876069) (lf 1022435873675477028) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 17181179936) (lf 3522875) (lf 3522875))) (node (node (lf 88521357615255) (lf 98966650683444) (lf 88521357615255) (lf 88521357615255)) (node (lf 98531217821735768226848774) (lf 16912449648) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584194605) (lf 5903651734897633214476) (lf 7584194605) (lf 7584194605)) (node (lf 3285391) (lf 114361557975096) (lf 3285391) (lf 3285391))) (node (node (lf 7046897705) (lf 15435874348) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 1035941170838765646) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121131061) (lf 6789077440436839301140) (lf 8121131061) (lf 8121131061)) (lf 102265185689658))))) (node (node (node (node (node (lf 548871) (lf 139648581017726) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 102262098051116) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967695) (lf 1144027563506401358) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564533) (lf 1153006176934510612) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624270987) (lf 8926396512) (lf 13624270987) (lf 13624270987)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 1022398488803180558) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 855780696558911514) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 1135009369000722460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009373) (lf 116561923440716) (lf 4094009373) (lf 4094009373)) (node (lf 9003074085041039229124) (lf 1022425978204897318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473729) (lf 846773497975242788) (lf 3473729) (lf 3473729))) (node (node (lf 105014166282383) (lf 14362591318) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 7600977394952135344186) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 792721504742932492) (lf 8389500973) (lf 8389500973)) (node (lf 3482023) (lf 972878680890736696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 1026919680013271092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 117654187327532) (lf 12550758563) (lf 12550758563)) (node (lf 101553901283135817486237712) (lf 1144030862041284692) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783959) (lf 101165002326036) (lf 17114783959) (lf 17114783959))) (node (node (lf 9961593105863934074886) (lf 117658348077084) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002839869819446395028) (lf 837768494254080052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 124806382125076) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 118757591285786) (lf 3211535) (lf 3211535))) (node (node (lf 711652314142883974) (lf 1026937269984591900) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705583) (lf 13825343566) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 1022435875017654328) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440975) (lf 12349472824) (lf 3440975) (lf 3440975))) (node (node (lf 6509830169) (lf 113260301844558) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 9371909862027747311674) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 96766419255308) (lf 17114718439) (lf 17114718439)) (node (lf 3219847) (lf 1153035866567475262) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 1089648) (lf 1368199) (lf 1368199)) (node (lf 105015240155279) (lf 112161863598126) (lf 105015240155279) (lf 105015240155279)) (node (lf 14295916739) (lf 8053850202) (lf 14295916739) (lf 14295916739)) (node (lf 14020088513050675347516) (lf 84672461881366) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214731789) (lf 8053424156) (lf 2214731789) (lf 2214731789)) (node (lf 32439015923739) (lf 963869282344288308) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844702937114) (lf 1044959918186889238) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211553) (lf 96767761432608) (lf 3211553) (lf 3211553))) (node (node (lf 14563877015) (lf 8053800988) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 126458199326806) (lf 4765294659) (lf 4765294659)) (node (lf 893003) (lf 114355853836368) (lf 893003) (lf 893003)) (node (lf 3293529) (lf 936856486444400708) (lf 3293529) (lf 3293529))) (node (node (lf 12013887651) (lf 138549069316192) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 954875279242330188) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 1153040261258608652) (lf 974947) (lf 974947)) (node (lf 125353386082309) (lf 140750776680518) (lf 125353386082309) (lf 125353386082309)))) (node (node (node (lf 1384593) (lf 113258624122958) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 927837186790375470) (lf 97318457376912) (lf 97318457376912)) (node (lf 134704738771093) (lf 138546787582048) (lf 134704738771093) (lf 134704738771093)) (node (lf 115457101795695841518534718) (lf 1153022669743390742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812111379) (lf 13825064988) (lf 1812111379) (lf 1812111379)) (node (lf 9224218816401005428890) (lf 98964100481076) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1022425977802244128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 108862389141536) (lf 3457327) (lf 3457327))) (node (node (lf 18143888236565) (lf 138546787581980) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 16912449632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1958091) (lf 78074720927756) (lf 1958091) (lf 1958091)) (node (lf 3391845) (lf 2097328) (lf 3391845) (lf 3391845))) (node (node (lf 783718705347707014) (lf 98962086723628) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 9371900865823608832078) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056419) (lf 140749300678670) (lf 2056419) (lf 2056419)) (node (lf 125353386082332) (lf 15570108510) (lf 125353386082332) (lf 125353386082332))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1089580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 927853678659469356) (lf 15637815465) (lf 15637815465)) (node (lf 936862535504150670) (lf 1144030862041104468) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980549813) (lf 7674566191972782178324) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 1035953267547095140) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1022407284896333838) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 11812421658) (lf 3383707) (lf 3383707))) (node (node (lf 117110136316053) (lf 1026932871938015260) (lf 117110136316053) (lf 117110136316053)) (node (lf 68723570810925) (lf 125358016593996) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1044959919260631078) (lf 1892455) (lf 1892455)) (node (lf 3227973) (lf 1153035864822644772) (lf 3227973) (lf 3227973))) (node (node (lf 105014031999119) (lf 15436333158) (lf 105014031999119) (lf 105014031999119)) (node (lf 4899528773) (lf 7896134307331279798330) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 87970325725196) (lf 16980484301) (lf 16980484301)) (node (lf 3391859) (lf 17181376568) (lf 3391859) (lf 3391859)))) (node (node (node (lf 565253) (lf 13691297868) (lf 565253) (lf 565253)) (node (lf 33538124849165) (lf 7516930092) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912791199944) (lf 1144031961552732246) (lf 114912791199944) (lf 114912791199944)) (node (lf 13872496543863466164280) (lf 1153024868632461332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 96217938911371) (lf 126454441230364) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639541) (lf 918833286473154612) (lf 8120639541) (lf 8120639541)) (node (lf 103972048137830297584173080) (lf 1022435872601735188) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3178773) (lf 17181130778) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 1135023662652096540) (lf 1253401) (lf 1253401)) (node (lf 140200551768223) (lf 117661971955796) (lf 140200551768223) (lf 140200551768223)) (node (lf 66527500754985) (lf 15235252284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 936852088397889596) (lf 3342673) (lf 3342673))) (node (node (lf 88521290481808) (lf 117658348109910) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012101) (lf 102262098362426) (lf 15638012101) (lf 15638012101)) (node (lf 17114718383) (lf 101164465455116) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 140750239809598) (lf 3441021) (lf 3441021)))) (node (node (node (lf 598033) (lf 17046683655) (lf 598033) (lf 598033)) (node (lf 96218744414351) (lf 11677679662) (lf 96218744414351) (lf 96218744414351)) (node (lf 963886882651390098) (lf 8053981274) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141304224719037) (lf 7969714098252183502870) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805715087) (lf 837768490630152220) (lf 10805715087) (lf 10805715087)) (node (lf 94905178115550791936065562) (lf 9371909858729212428340) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 1022418280818081818) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 7969822190140798730272) (lf 3195173) (lf 3195173))) (node (node (lf 12416458905) (lf 138546787385372) (lf 12416458905) (lf 12416458905)) (node (lf 14161600707) (lf 139652339056726) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 14496325720) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 936857585956028486) (lf 3440987) (lf 3440987))) (node (node (lf 88253503491431971867082756) (lf 126454441377894) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 927853687049044106) (lf 112157702963276) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 140746884366348) (lf 811059) (lf 811059)) (node (lf 1089564) (lf 1153040265822011472) (lf 1089564) (lf 1089564)))) (node (node (node (lf 1646761) (lf 116557159006292) (lf 1646761) (lf 1646761)) (node (lf 3959840803) (lf 7896161322331974303790) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070630109332) (lf 1135033558256975974) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153061709118619886) (lf 17181098006) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403094675) (lf 786460) (lf 10403094675) (lf 10403094675)) (node (lf 4094124077) (lf 113262180548666) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401054597152) (lf 16845635616) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 8560226086891635212320) (lf 3522869) (lf 3522869))) (node (node (lf 33537051025429) (lf 11678236718) (lf 33537051025429) (lf 33537051025429)) (node (lf 8412670170696942895236) (lf 15301804132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 6936642381429482881036) (lf 2056395) (lf 2056395)) (node (lf 3359079) (lf 7969840217733447778360) (lf 3359079) (lf 3359079))) (node (node (lf 1035923583015338118) (lf 13690830892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697804) (lf 8486466157483194499150) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 114358739402766) (lf 1859763) (lf 1859763)) (lf 8926461980)))) (node (node (node (node (lf 1138823) (lf 125353251864620) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 113256140750892) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 8486529211176512684116) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 126452763656294) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447589) (lf 12080513076) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068054) (lf 1022431474152505358) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3260681) (lf 1153022670011826202) (lf 3260681) (lf 3260681))) (node (node (lf 954862087250813060) (lf 954876376337989660) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685099188) (lf 138552156323916) (lf 12685099188) (lf 12685099188)) (node (lf 108203214782563297027211302) (lf 124808529838160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211591) (lf 1044931881714122790) (lf 3211591) (lf 3211591))) (node (node (lf 855771900802187406) (lf 102265185370170) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5436416069) (lf 954865382027067450) (lf 5436416069) (lf 5436416069)) (node (lf 7584211023) (lf 91268860657676) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 114361826410556) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1613957) (lf 14362386518) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 138546787385388) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912656949392) (lf 1144031961552781398) (lf 114912656949392) (lf 114912656949392)) (node (lf 1040507) (lf 118757188632596) (lf 1040507) (lf 1040507))) (node (node (lf 6420178585566483398790) (lf 360476) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716906541208) (lf 8486430114392524308532) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764505) (lf 1022405086409916438) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211543) (lf 91270202834976) (lf 3211543) (lf 3211543))) (node (node (lf 5972893719) (lf 1026938369496236060) (lf 5972893719) (lf 5972893719)) (node (lf 139650795946142) (lf 126458065109076) (lf 139650795946142) (lf 139650795946142)) (node (lf 66527500738601) (lf 15235317828) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490133) (lf 1044938479454978108) (lf 3490133) (lf 3490133))) (node (node (lf 10805772432) (lf 1144031963700510806) (lf 10805772432) (lf 10805772432)) (node (lf 1663051) (lf 1135009369001164858) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 104463000387596) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3359103) (lf 17181474884) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1253511) (lf 1135009369605242938) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 11677859886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1144052852273938522) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606975676) (lf 882802294054748182) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11879456909) (lf 963869282075574300) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648939) (lf 98963563479092) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701903) (lf 15234973722) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 103364830920736) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 125352379449372) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 917594) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 1859678) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3318163) (lf 1044949474571255888) (lf 3318163) (lf 3318163))) (node (node (lf 1026913085091496068) (lf 139648580960376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388872717) (lf 1144026463994642508) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 792718206342217742) (lf 2056437) (lf 2056437)) (node (lf 116553869918213) (lf 140751447769168) (lf 116553869918213) (lf 116553869918213)))) (node (node (node (lf 1812045835) (lf 117656670568534) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 95663954804782) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1022408384273760268) (lf 1761367) (lf 1761367)) (node (lf 1148555360443678910) (lf 6789122479731647971354) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013723795) (lf 983068) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504349) (lf 12483035194) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892579) (lf 1022408385884373028) (lf 1892579) (lf 1892579)) (node (lf 3440955) (lf 1153040262600785952) (lf 3440955) (lf 3440955))) (node (node (lf 33537319477261) (lf 954862087652933684) (lf 33537319477261) (lf 33537319477261)) (node (lf 98530627489893313900199942) (lf 15436021862) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194661) (lf 5903633720499123699724) (lf 7584194661) (lf 7584194661)) (node (lf 3391851) (lf 104465953177656) (lf 3391851) (lf 3391851))) (node (node (lf 7046766631) (lf 737324) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 113257214591054) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389599349) (lf 140747018584078) (lf 8389599349) (lf 8389599349)) (lf 95668115922990)))) (node (node (node (node (lf 1597579) (lf 11678031918) (lf 1597579) (lf 1597579)) (node (lf 3154468875) (lf 116555749425196) (lf 3154468875) (lf 3154468875)) (node (lf 62128917192783) (lf 1035944470044786772) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 936845489449074708) (lf 8523800679) (lf 8523800679))) (node (node (lf 112159850864772) (lf 1294364) (lf 112159850864772) (lf 112159850864772)) (node (lf 103915996881045) (lf 7527109350565335220276) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1022399588717477908) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 104463939911706) (lf 3195149) (lf 3195149))) (node (node (lf 1252047977019793414) (lf 113257751363612) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1564735) (lf 13825163342) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 127558583976040) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375437) (lf 882806693846089784) (lf 3375437) (lf 3375437))) (node (node (lf 2214830105) (lf 1035940075085283404) (lf 2214830105) (lf 2214830105)) (node (lf 7047094345) (lf 9371900854828492554298) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 882802293383659532) (lf 7449927727) (lf 7449927727)) (node (lf 3473785) (lf 127555966140476) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 786439) (lf 319495) (lf 319495)) (node (lf 105015240155307) (lf 7822230230848925761582) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 1144031961552912470) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 17181081620) (lf 2089211) (lf 2089211))) (node (node (lf 1187857) (lf 6442811420) (lf 1187857) (lf 1187857)) (node (lf 12416516248) (lf 954862083089530932) (lf 12416516248) (lf 12416516248)) (node (lf 119311374549144) (lf 1022431474689376278) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326231) (lf 855780696961564704) (lf 3326231) (lf 3326231))) (node (node (lf 5972959257) (lf 6443188252) (lf 5972959257) (lf 5972959257)) (node (lf 175926021685304) (lf 139652204838996) (lf 175926021685304) (lf 175926021685304)) (node (lf 1049465172316979368) (lf 124807858077766) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424599) (lf 12752126014) (lf 3424599) (lf 3424599))) (node (node (lf 11476967587) (lf 138549069316186) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 927853679867445324) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 108861046964236) (lf 958563) (lf 958563)) (node (lf 3473791) (lf 1153035867104346182) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1253509) (lf 1135019265209892940) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 837765194645454894) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 126451891093600) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 140749300744214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14027202705) (lf 98964099989532) (lf 14027202705) (lf 14027202705)) (node (lf 105015911211163) (lf 1026919678603984948) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 1022408385615937568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 104464342564896) (lf 3457325) (lf 3457325))) (node (node (lf 86871821664394) (lf 1135033558256893980) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681115943860034904068) (lf 15301640288) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1941707) (lf 2097403) (lf 1941707) (lf 1941707)) (node (lf 3473761) (lf 1044953872617767000) (lf 3473761) (lf 3473761))) (node (node (lf 1368103) (lf 837768490630152236) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9371981929517390020684) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1153009475066789902) (lf 2056439) (lf 2056439)) (node (lf 6442680325) (lf 17181638744) (lf 6442680325) (lf 6442680325)))) (node (node (node (lf 11476770955) (lf 8926462042) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1035923578652721198) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1022435872064864268) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249059068) (lf 1153009475872096282) (lf 17249059068) (lf 17249059068))) (node (node (lf 7748434236364146507923) (lf 927843783054671900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 12483231802) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 15235055652) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 1044923081460269088) (lf 3350935) (lf 3350935))) (node (node (lf 88521357615247) (lf 12483543098) (lf 88521357615247) (lf 88521357615247)) (node (lf 118211393151171) (lf 17046683760) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501029) (lf 6789095450437302304780) (lf 8389501029) (lf 8389501029)) (node (lf 3375473) (lf 936849883871707192) (lf 3375473) (lf 3375473))) (node (node (lf 11342766245) (lf 917548) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 113257214640206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 82473304375316) (lf 8389566565) (lf 8389566565)) (lf 116558836834388))))))
set_option maxRecDepth 524288 in
private def p26647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4012709ce131b2205b473f4e79887e136c26247298f0e1ca26c5c4db0cbd36063798d8b02da39e2379c16702e63602326c64d0de5425631a90950c8d441624285f28ed7073488246ed84fa17ca144c2890ed61e1c37651058c0e13c42c182170602140c11886dd8ed21e7436e46e38f721b8a687c1f31a1d30de61b8052a207408c3804771806600dc238849f09d11d2e3a587b90eb213a2393c7710f3a1c9a352c7870ed5029601d87a50d4a0292880c03b01491a563ca869500a51b3639781ab0dfe1b32396c72d00a51b3e02986cf039d43fe3b4879d0f5d43f624581988e831d0435ac7a50d6943ee3b987508f1f1eb43c785d2a1e706ac87986b88d631e9c3584c37a1e21a4a617c0e502392fce61784cd099e13445f94c2f985e300426c8c36985f136c26e8bea89bf2fd426f8c2a97f330bc2698bf897d3135426b8be8986b051c09346c79892136c61a469f8d8e1a7a4f5c303060e27aa3c8c79d0f22174a374c7ad0dd11d0e3ca8742a1f31b1487bc7a50d4943d63a190f38f2a1b22878c7a70d3d43be0a880db00e143b606e8070a1d70d5422c46cf8d9e1a4a874c4b30d2f014c34b87448e5b1a543ca872ca1cf010c12f4ff381a601c23a9cff3067d199e0a9807082c7188426d843f098a1d4c3b186fb0f820b342a7866682c3058c00d8160a1cb3fdc30085470c8911d616686fd099511b623685db08e9438e06e81b521c301b421a50df84f609e483e508f8c7e16bc84746fd8dfa1c2c3aa50dd8c7e18942d38670a1b713b480fd01f0e95199631c84d106461992835c0db03691cfe3ce873e8eeb155c2d9906b0ee943667da84ff1e1d435e06f8070a05b18ec0ab902ca1ab1c2c37e47738f0e1dca330c6370cc2172c16450d38eb613aa868d0230f51433e21f84cd0985433606f8437219701bc13450c98eb213b2863c57d0b6d431630f859b0cbd430e06880b8a0eb0dd428947618ec241d2860c53d217f083416050bd86120d0285dc69700a542e610585408de31d5c37850b7887e120a85ac641065619d2859c595210d414e347865e8f6f165432f47798ef2155a3d5c6270cdd1a2634487aa8e9b10742db468f8c721edc3dd868f0d121ea43a690530a8e192a833c6390776161483350b1844615ca857c64104460cac2d786770bca0ba2856c0b5082542ae1b483e8a10f18e43b0908720e942a62ee85f108dd429e3208223065616bc17085e50ced42963808340a10f1d2c32f868f0b7a421a851c7b90e9541d631c84c7098a153483a50a18c6e199284fc75b09d942762d08664a02f190480b509b8f561eb438147618c6a1edc3dd868f0d121ea43a6909a8d171a2c3b0509b898e13142a385c10c894266306846e8977128424144b9897201b425d449b888e112401342658c820cb433b426384ca019c13144958936178c24a5097879a0f2c0135095a09a424e31b861f0b36198228bc4f30a2d424627b85a9070618a4291508f865619c2846c20503fe14220f4c4f709f607a2845c68f0eea155a844c68b0ea5421e3d48644a10b1614841c4dd0c6e420432287a90d1e1d2c3db9012a10313741df85a10c6e16f42e0865f0866130a83fc7ad0e9941f61e483c7004d10ce219874ca0f7008c0af507981160d4407e8026a0ef416c3de50758b92197a839c4f909f6009a391c7870e4541c62da906f8f561eb43c0506d9fe21dfa835c7b90efd41a61dd863720cf1eec344874d0f6e1a3c3d486450b82130a832c59520c718dc33050618b1a15ca82fc4f50c16162c284505d816a088c194825aa09b41343db505b8f3a1dc282cc21704710aee15d8556a0af035c13350558aae1d443c38778a0a718e426185c10c91197e31b865ea0a3087411c504f8e9641363dc87a88dcf1e1c373504b83ce16ac0f546978efa1a5a155c349070d0a8615085dd0555412606d81b6a08f1ac4363c7a70d8d03ce07980f10be5411613982e0a08717942f884929ddf3aec0fe8ec89dcb06f40eb4ee19dc23b941cb8eee9dc30e7c1cd8ee0a07b054c1da903ca08316a481fc3c50ae540f6023820300e140ee0778110a0730cc42d78334a06f03bc0a58110a06b13dc31f86250be5026601880988d9f1e9c367502f808e40ba818c1ff206140ce0a781b4a063011c0de81eaa05f07ac00a80708e2b1e9438a464d8d1e1ea4326502d859e1744264502b8c7a162c3058654a0530ecc0385027834a13aa812c5b1082d408e3dc86f2a0434044274501f8f721d62219c6890f7510be2178069086540761bf80269b73024c6dc46f58c6e1bd437d86890d161eec3a9865f0a9a131a80dc273055140660ca82470325141e27a8506a02f0b8c17285dd0ac2196a80ac6b90f2a1aa2809c6370b420efc32f85c909851c263e183410d1b1a3438450119fe21d62807c64b0a920b22806c4f506d21432805c6030b0e0c3c32350098f76401e3d686f4a00b09b4164500385723b4a800c3af0a813ffe31b874b0e9a1a3c34487a90f7619142a2865e9ffb1a943d2872a8eef18dc33187bb0d121d341dd85890eee173426147778c6e168c10b86610aae1eec15dc7ad0eed0ae615d806b05713fee252861d1ff317f415786309fef18e421e84c29feb168c192833f0cc23fce3808ff18f721eda7f7c60d0cb506ce0d28307068106c60d88065036514f6032806b04d114ee29d806f0a79) (q (ReplayFast.packedGroup 6 0x1ea28e0c6950d5146fe037806b098112ee21d84baa37b17dc89b51bb828e04b2574d1bb15d20bdc5db51bb86220bfc55351b9888a11ba8dbc14f057d46d61b0846aa3670c2c32551b18d161e828d7c065086d46b613982a4a3570b540b051a98c4e19da8d3c6b10d21469603284c0a34716341b751a18a8e19128cfc3150cb5467617782190599466e2d88572a33318842508663202213aa8cbc2730be546561118336a327190c341472d873e07f4213c72d084d461630c9184a32315fc2ff8644a31f089c114849aa31b01fc04c518b887a45ea8c4c383081945fe8bf84eaa30f18942d3866ea30b17dc7ff51838b0e0c243234fff9ffe130c2a3854d0c8a413432f517b8c021e4c7ff84c30f7645ea8c0c4a509d545fe3ad87590d123fc432285450cbd45f67f884c322f7153432f5179803a09f28bbc52506e6146a8bac525093e18b28b9d04d0c8d45c60e081d4a2df0d241c2516d8b4e18941d383b50a3545ae2d386250a46146c8b4c2050a85459e222846a81530894054825aa2cb08140f3428f851e04428b1d07f09851bfe1ae86ff00a545862c5860b0ca5457e39d8796a2bb088c12f51438b16450a82cc35b20b1456e3448798a2b3054c260515784221502869c4a10f26434a8aac7490e9d454e12d825d044207aa8a8c14b0221453e27a836908e245360798110a01f16048075059a0b21e928a5d04f0c8d1e4e83f86890f25452608e91478d6a1a1a8a2c6110a0d450e3058506a2830f14855c58d2155430e04190c2a27f020c05c476f87761dba89ec5af0f5544ee80f84eaa273116439b876ca26f161432251358b1a18441b48506a267413c32451318b0a433c897d04f0c89434686882cc817b034c05e512d8b1e1952895c5ad0f5544a62c78652a24b129c27450e581ba06ba867c43f20eb0eec2615069877e130a82cc4590e661d3a816c5fb094e18b2809c49509261134093500f86b614027fac4a50c593c6e10785409cff16b43374e7981a202f2617c2170ed1103e2b3840e8f733c6c2888fc08f5b0d241c447a7894618b23d2c3bb1fed11d631d84748f3b18d4807479b808644923cac3bb2059058e31d81628f2718d4872478d8c6e3fd2311c62320e91e1e2bc90688f0b137480946f382ea1bca3bec63b1cfd1dee01e8c2e8ef318dc73c476f8c72433a3b3c59920b10b3631d82cc8a0313c4280410580560412289c4f30a25074601681d0839f00b40e7435d805e0d7204ac0290129025e0148096823b00f408e411f807a047a08dc03d023504260158108814700ec05140a78076029a0f1c03f03c5078601f81e086bf00bc1af41078056041a1bcc04106f10dee020837a86ef01041bb437d80820df2331c6370cc5145627985148db71eb436d47218f5a1c823b1c7ad0ecd1a663dc86988e771ee43b747198f721cea007c77d001d1c463be87108d471df435146ab8efa1aaa387c77d0e311c2e3ca870e8dab1e5436a46b98f2a1ae2377c70b0ddd1b8638586e08e6f1d8c39b47258ec61c923b4c7870ef11d5e3c387848e931e743cd46eb8f3a1baa399c79d0e651c4e3ce87688dff1bfc389472f8dfe1d2238ec6ff0e5d1c3637f871c8daf1d5c36b46d18eae1b42369c7a70e191a163d286848d371e9436945d38f26174a34cc78d0ba5155e3bd855680a71a6c02946938d32014a348c69300a51a1e3488052801f1a1c007509d8c6e4272164c63b05910b2e31d82ca859f18ec16746458c6a1912325c6350c95131e31c84c6899718e426544c38c72130a262c6390989132631c84c88a0713c42814c35808a30d2861c043218542d62d790b48f5718fc3d5504b808e412a893c0d701313fbe31e8feea11b13d484642ab80920aaa82ec5b120b9411632090449dcb07fc7725037806640da81dc0332075079e02381e683d7011c0f541ef808e07ba1c4c04907110e1e0248386870b01241c2438b80920e2a339c63f0ce519c631f86708ceb18fc33a466f8c7e19ba33bc63f0ced07b602381ec83af00d40eb42e98c820ba232bc63d0cad0276018809c839313ec0e4435389f20d4a08ac0330229044e0198112822300cc08840bb808602ea291c4f70a4504a6022812882570114095412d808a04b205ec043017902de02180b68173010c05c409b8062026a04fc031013d049e0228126822f00cc08b450989ea1422285c4f50a15148627b85208a3f13dc28f451d89ee147228dc4f70a35075601a81d483bb00d40ee41d9806a07620edc03503b50db601b836c86d700dc1b54371806e0dc21b7c03706dd0b8632082e085c7190417142e58c820b92173c64105cd402e31a900a8a1b13d4286465b8c7a196a32cc63d0cb1195631e86548ca718f4329511b8086446a0f4c04703d11a16342800ea24b02dc0429123810e15ca722cf6b1ec218ac7964d779aee37ec0b68e44a24315b411482270be6447e225844d004d44762b6856b011a41ca88dc0d30806021c05c51198086011c12c51178b06073411849bf938e13444df51159c52059c74b5113879a02c4046511182a206da887c16702e6360a15bc153056d44361e28412a21738ec0b98dc8a213005c00c815e9c6338c4750816d1b7522ce4e381a51165193631a864c8ecb3fc43b251078bfe15fc323c6350c8d1b7e3c386dea00b0efc7fb4e759cea38240b68d868c9318d43244e7f843a) (ReplayFast.packedGroup 6 0x6c09092149def04ac07cc0f901ee17ca774c07b019a0262736c0e502110fce2ac856707d90fae1f9855f07d51b3606586cd084939ae13c822705cd394e0a481129bcf032c36481aa9bbf0dbc1b5858d207d36ae35a811a987712e4260806b239215024dac02901921a1a358c0c7005200f407286910d6226d2581c5610ae20fba514c021003a05924dac173020d26ce0738167020d1ee6309850c882b1c3435f440f881e105235cc5a70ced0e2e1928321160504b60968fe88353377c2a0412d945236ac09684d3083e06a43dc8f19130d06a609683f51b56461c1c581a9086a037c0698f5107fa379a0d4c12d083e3d647df83fd24f637c2096ca291b5606a41e88421025a1ee435c8ef11eb2138c7e786d5097d1ae64cf86b88f7301a403782671d963d6427183b11ec104b60d48421145236ac78c8c3b00da01bc15f812d1cd60ec41d983a50f723d842718eca8f7316bc33a8f19230e090c3dc84e31e063b4c729862b08f626d23dccfe51cda3f043dc89b29cd73bc42718e6b1f9d30ee0d4842107a228a46d586b91faa267e06f84368d733b2c7ac84e3086e490c7b041a9945236ac31f81a9187613942718ee90b5e19bc33a85e1133e1ae425f853d1ecd1ae67b08fcf01ae08fc35c499f8b5e19bc2f086751e32461c31f8e6b1ec23f3c121823f07c20ecc1d2899f0f723f92735cf1900da04b42d783b1074e3d647df8e6b24f211fc20a89a09dd33ba477b806900de0ec41338f589def12fc035806504ce3d9a774c2631ec1364606c843498773b2c06b8c3b1de2138477b8d9104ce3ae60378ddf80d612fa6c8d1870b5e3c6433a82431d72364429e84be9b2301b41da83a7025a3c0c7748e530a2226ce23f89b29877035c67a91870c7e098c2d78f190cea090c11f8eb907c210dc1d983a507623c0c7748ef70a2211e44d946b987c210da0d4ca291b56461c35c80bf0352108c7658d911de203046ef927904ce49a4037806b041e08041068405097e3c0c75c8ed31dd230ec77b46b9945236ac7b3927b24fa36446ef927f0d723b4a36ac06b23e51ae603a91010d521ae436a82630a7a08d42d78f19025a19d47298243026a3ae40fa811b0016078293fc20d0a7a0afa93ed27b034a37349258df4a4f7098c93cc5af048e19d293bc14f036d30ee23c862b0a2230ea886c5ad221949d62ea85e308dd28a66d58a291ed705445398e4580d206da514ca2903623c641318e449e3316bc19786749cbf15642b383ee9c8b3da47b084e11eb128a66d5918714ce16b433a8e45065e06c250dca29094e129450d4a29944212845144e4581ba3c645399271036206dc7b48f61030a01ac0a78e5f0a82391423d8b4a9e3301b403783b3074a0ec415f81ed04ce3dac7a88f611c8a3c647b4851108f230ea539c151097d299e06e843500da06da532ca65099a134c5334a6594e6133c532526d82a60afa871c06f00ce10d26d5c6270ce644f4895847724da10bc93483d11ed2438c7b083b1086a02fc06e80d301b23b2c6f38dab034e069403a80970d421a7435c90f722020ff47a8848b023e397a052c079014949b689e8f6724da49c477e527381ea30d2938c0db04ce01ac0db526f81aa444291dc579247549b61318f6909ca3d62935c3950d29438e24f84e31d96438c06e8185086a0e9424a526981be10d4933c06f04cd49963ab870687cf183c32d43e187c20f9c2b9526383f200b401e81352175498622e84630be503ee07d807d05b2059292fc0fb0be549760728106a4b707040ec525983fe079a92bc5050a8549562328112a4a703bc089525180fa026a927c08902bd49360dc81e2a49701d488080970d4f43c43535249820a480408e524787061502922c4352487019425f524180f6033405c46619fe2408c330523f8c7648f43b486f90f7e198291ec5c70b9e402683190090591407688f92150926049480e523ba0e219128ffd09723fd48e610481d6a46f04cc91280eb0d521ae408e400da176014c35d870d023a00341bb5235866602d419a518589b64612919c61d094a133424052318c2a126c238522f894a48b62668f5ca457172c164522981863b02913c14b05320b02912c0792201488e06580c51bb548861ce8d4a8553052c154521f848e0cda90ecd3b1a1614446aa521b80da01bc15f521380ce484a90cc06700ca0b0290bcec51eb6139c7a95215a23e125a909c065057d484610e823a8f5b0e8c3d6520f8e921ef2906c2ed06020c0c45c5011a02213b28cac2e7232a0b8a905c14d022d4826826864aa40f1284081843b08b5481606a809ea4070414900c6b10d6d47fe2d48572a3fb040c1454bcb88362f2a8fdc1fb217547e61958223211e179417451f78bee1922351c6a30d6547d61788307140d47ce0328266a3e3168c54051ef8c32198a61ec75d09d5302e8f78c0b094e30f28f7c4a50942308a094c0f5025147b62e4854d098547ae5c9841b171547a630a85f2a3cf16a431483830a3547961da85428c0f07343038502a3c715fc5da51e18b4642828efc6010c9147763078654a3b7186c3c851d988320d541f651d7887a13128eac5af065619da8e9c273224241128e8c2d90be5473e8b684c0a39b448417351cb878a46262d4918882c7055c0b151c98c52148a8e3c143024d30be2d28c2ea38b149428e43118622180c32451c38d32))) (q (q (ReplayFast.packedGroup 6 0x6b2921d22501d64de212ec0692485095612e856904a94e562d685af0b4e29aa974c58b25d14e4e822860f2723158432d51a3a3460fba9c7c4f909ea0dba9c6c0d526bd4afe2fb92bea71702641f55389839a3c1a083c0e5020d4976098925ca70f0dac9b9834b0819340615a8d010235497e07e925ea70701d49c153858a7640362c6900ca5e301ac97853838182025a9c0c58d0a114dfe035806703594df60dc81e0a69f00bc1cb90ba8e1b0e9c038407980f24d3a34fc69f012d0df61be870d00a54dee1f2809a8d5f42ec36581aa820b1abc0824dab82a21302357cdab0d5d48c600d8019002600849185379a02a046a35fc37b0e1a1afc08e537780360262388c71109594dd61d7836ea6e70d241d1836aa6e303241eb8096a6df01dc04b536d8c4e4d12879c13321e604729b5c0cf0369340637886bc820f04c40838d00825305f4094536980ea03048805367874e0e129b2c0f502554d8e03d80cd01352026076812a900f20244038070a6c30ec425f535f80fa0262935c04124d54d76009801900e14d6e0e0827ca6b3004400b8070a6af03cc089535580ca01a425f844509814d4e1a5836c936704e44d95037853240da040c07f010215ca9a8c3fb22014b560ff92d4a69f0fe488046b380561aca92ac0ef24a94d36222849ca69700c406a80708807100c2038572a6930ec421b5347871e0d1c1bb871786ba1b4c38b53458b5a19da995c40f078a103472f85b126551df617683210ef94d0e19781e6a68317dc323533f86460864330424b8482092c2b950e180ca438292bc3af24ad43d60d590f509594cf601f83950a221a4c99dc6d703c547ee0168137007a0e848fd41d183e606e40e85339842208242844107a402041a99bc06500d212f2001c70f2176000c1bb5335810a090405d50478356411c083429d853a0b02814c0df205135a603c80a28de71bcc6b4816b1add4cce23e8cc6a663020c8395237818648da997c04300aa097c133532d8186325a60bc52d182d2ade2888ab69a1f04c4680c0e502352f761d8899e95c31d5c3a84adf8a4e2f7256ec4f509ee2b74570852d15bd31f663e8d0f1a011ace85d86b3020d4cae03d80b6a65301b47224143828603b408953278a4e2dea573c32f0ced2b965738ae485530ae415482be98fb07ec0fb8cf68d9f06e43674911818e032c63e490f922214a4487532581a2091c1335323802e015404d532192aa336a6a9c29b1aa54c7e10682bea63b01ec05d4d039a3e07dc681531b8d76047264fccab08fa327a98cc06d2631255627a84f712a932be099813919824b7c657531980de0b0298bc149022d308660d852718414c5608e874109592586077811492ab25844aa89538a5a14c44a94ae78a4e2b9a989c74509654b7e0a192de8d3f1a7c0d5442787ee109a6a9c4f509f6354a62dcc5b18b214c462e4c5b8a5214b462d4ccf8036026a664cccf19920a146504ce589fe3392988c13302394c3e2f085ed092d256e6a8862b1a51255627a84f712b614a44aa530d8156104a985c4f709f607aa984c4f509ee14ea983cd4509ce3542982c4cd087e1312979c03325e534ae69b8cff09fe3562659cd0119660a14695496189ea13dc4aec95712c2149c4ae530389ee13d429d8d58a48b0ec492253018296045a97fc3ab01b20f9421b52fd8f76401c16552fb990205cc65852f986462bda97bcced190205cc0b48cb1259a335a97ac1eb04ad354e10481d88d6304e40fb86b089bf19745f984de998b34fc6a9847d19894bce077807d20e54bc603381b6a5df0efc26352ed87664bae06f8434a5d3182c32d5103a2060d02973c5950c32418a972c4db09a22e8a5d0cba109aa2ea234bc69709594b8e2ac856104b54b860e2827ca5bf03b408852dd889204aa388c7110e894b6e24784910be54b6610181eaa5af03b40a1812aa5ab06f40ea52d38c1a44a2290c201041e1482919c43f24650b8613c822705c14b4629191650a354b3e286820b0a0d2986210841f14c14b360a6903aa50717e494152cb808a010c0cd52c981b64442963c43f099545ee21e84dd22f549e693c8796a58b13dc31491e8a3bb0c548ee51e9888a47a2961c7970c614b0619e8630a57f45cc32f52bd867618c295dc43f1fff18847ff462389e6188a95cc645209e41a295bc5ad04c9449680f9124a56b19148ad862ca567144c3168373093e124a958c38323ce4aac24e8523186a081401081e6a55f4a7c2d952ad8f621d5c2d952ab870618a42494d8b8c42362a954c5310c59410627b9040a54f43543e19062a01b18448065281a50218b28afc62d22be144a952c5ad08194a8e831854f0591115637587490f220a2c22a8630a54318bc94fc7490f054a76314851a8f1f15f42da476d8aa20b1c3c747258c5611621eec3dd0e4a1db294dc20b03b94a662ca8323247d4a5e84487b30c954a56881833ea5271c943c4529184320b22947c5250b6949ee93d87bea51b0da42c6850d053e11ca945c29f08d94a26139901b0546052c08951b38af246ca3b1c7630f014a1e2988503250218ba942c445097d4a0e2988500a5031d8c3cc50e582a2439293ecff120c51e1e2ca84d10f0e197a370c6e10f1549ee3ab85b4a4f33fc432f5215a0da197a8f9c36908e5474e32091d2a39341b42d94fe58c0219127b0c42f086e034c20b41218042) (ReplayFast.packedGroup 6 0x4846296923a986f0cb435c46e58a5a2c421e1c31f0d7108e6576947b15f1067e0ab82f1064208742cc82cd29021bec37287030f02422411c9211067e0d0426484c503ea030c0cf8547078616dc2da9351073e4702373c599064208642be86f920461b7c37387570e0208c4a0292110b6e16d419f834103f203049c1839f027a30daa49c0f302291bb601180250dd952460ab82cca91f0cec76242cd86420874166548d88ae3bca8fec2af23f9522e1788219289d51d6a3a8da4a9130bc4190821d290f055ca3b86fd059952162ce908a86c700941b193f68f4f17ec3d353ffa7fe1e3aa41c53d022d520683f900728ff13242aa82cca84b17eca12547d8b2e51928fec26d23f951ee1ad9282a8f301f40b2547782ae50e2a3ac09f240a0274032801b00fa044ca1143dd81260f72a39c01b022551c60c081ac8f4f18743d3546f8b960a2aa36c0cb21e51c962fd85071eca0d54392546ba4be0592a34c06d28a701ac2a152878dbe08ca1eed4530a9a0d6c1ee9282851315f40e68531250e140c2e58288a8cf15dc29885b2a8cb10742d94763a5061d8c2d9546384320bbc8ce86f90dee408c36f87330e02501422d817306815186a27843d02ae0eec36c90a30991517e0498daf28623c9a8e2ce9512c2389a3b3c5990dce1d5c3b391c50f1d51763738757047216d48e2c1df2389516e2d386250a395166251845a88ab17ec22a4de78d2a379aa2bc43d077e13221e9c3d30b6d232617882ef119151561e283eea8a70d6ca1954519dd2065aa27c0930b1208ca743ce1d1d0e05b46ce544d9c5636cc0b98ed6a89716243b4544982f23b5a1a5c34b079d511e1df84ca8e9b165c3a654458a5a16d2a21c3071e65510618082af1e3950fe7108e8f02da3692a1ec41928771d5c2db5439887a50d2a1bce951da205a46d752878aee4a1aa1ac3bb099150ce2bb853125061d8c2da543181ae027a9fad3f505cd50be1d6836ea7234e44173542d8b3216d2a15c7990dd20a2aa14c1d30391501e9fb940706d541ee00f907aa84f0ca49f754258c3a128c31854239d8a38840b38e8ea8433a5476881671c4d507e7138e9502da36baa0ec2631e4d503ea078b82a83701241c08026a7130c049c454198afa085c29693f0a82f03649af54159dca095c12f820727f11cee39d877e8117022c03e83ee9ef33e1471384571ef1504e21e84c8a6e74dcc283941187525022a07c2af1539503606f8268986b410c61a849ca817011c8735409a59e15042835407a7ee01bc1d781d50a1150162be8232a8070fac1f7803720f9400628490010a1950062969290a7ff4a7c31653fd857e0a9a9fdc25f27f3034413453f78a1a4b3c0ea50ad8b6242b23cac22306520ba22abc3bb0aae1da486a87510f29458e6c5843f09b6458c3dd53f5a54248e29f9c07d01394fc63c79289a1161dfa91cc273251203bc80d923905494a26139928903ae01ac104811305494a3e2d5928f0a394fbe1119044a7db02ac2074bc78a624afa510c92d178e024c51053eb8c322cea9f4c57f0bfe140a2c1c58304664f9e0b48340a57f166495f53e5806a0184019805f057e0a829f1c2a905454f3e012834f27ad39ae9508e6aa77316542bb92e70a6249ea199c62906654e6e3d4854f279d48d61d4838486670ccc2d5923507064aac2918417089a079484b52a1803a00840af47098b461c248505291a54216d28b9d17320c50bd613682f52521305e2988c16a54f0bc49534c3b876a30ea8ffc4f723fd473632091cca29f18448a7400187260002388c3990e21411e09c90469a0304d4680533d83ee4cf2997c059265d491e1d49246a33313548cc51218c82448299fc39d27714bb61d292eca5cb15e49cd52bf8af216d2946c2ef267d43ce07590f2a38f186495f4ba1a5ca2e82090c05f02411db607691c68aa7154c3b6523d8c264a320d4c3b50351152e2a5923ca1a7133486950598c0a41629ebc5a727ad43b602290ec80f3031403c5351818a4d4214ec14b053932be09f8caea4970304925538181ae4e029c9c315272548c60869230a4ab053492a52578416495a941c5772505188e2ce8622a7c3081c0eb5229818a48a23bdc1310ef54f7e0a49252a66b034499a53dd807637d298ec0cd26391ae631286b8a7b7163c7f7516f874645ba155c3a305553b9601a8ee4a7b316c405a825ea7af1894968529585da4a529d1c27727454f5684484c8a7a71974340529586424a543be53d1a1aa1ed432453cfa0460b229e6c157098d4f2e26e84c6a54f0c8c0ab92a705994f262a2854920114f1e1da84c08ccf0834333451f8b56147a9c0c20704d112be1b5938106dd12ae2558051095d4f1606c809ea787184428553c18b1e196a006c46108d217ca001c189227d0006020847d001a000c000931aa77f008409553bd80de01a413440a787f6029a9ddc55f08254ee627083fb0849001e017870b0d2a001c1ae53b781ae4d7a9dac5690ae2105a976d2ed07063c6a9d9c0dd036d4ec68b5853aa75f071c11553ad81ba44429d5c14d098140a61079028a753022c0448572a74f037421b53a581160f3a9bdc0d926f54e8e13a8026a743083c2a15259837a4962876c14521d91c46388835ca32f19048cb46718b5e0cbc338539f84ea09dc84b539d849603443cd539ba3064e6683785b6a72f0e941c353798292)) (q (ReplayFast.packedGroup 6 0x41607281310209067e2539125087a1a0c30785fb0dce055c0d28253099a067c11a85af0e4a4ffc9a894628e4b4f5c4fa419f82ae10f40cf9463063e0c84524936d1499067e4ed880d1022067a373c4a70bf61b9c44f88b7065e4ffc35c88f28dcf129c892843d0d06163c1e885fb04c6239c3e687d1116e232c2d6821905de4ffc19086e711e60b2431287670b96514c39a879f0c5a1494298872511e120fe253883f0d06163c2fd890b11a635f64bf89ed065e4ffca4d490b834a129c34185fb08a2098c1f3831513da4ffc7628f5b15f605448e748d9865e4d12469c31529a920fe89284a70bf622dc9ff88e311ce23cc31292b7113d0dae119836b16a2234c5b1483b907620fc0cf8a5091a71a0c47781570c1e163c46988d909462d0c573898a91b3055c21e85fb13f2518c9ff831f0d722d82469c2c30c7e294413183211e7e3a3c68d866b0cda22ee9d4946a8e9705e46be46eba42649da1b5c4510d064fd457b42338d06114411988bb094e0dac485874b11b2069446981a505e2129c2fd842109de1d7437591fd1521236616184a708a22364157891385da0c5ca60490b894e11445698945055e040c0d2945e8e9722743a548d3a8c22ab244ec1a5094e114444e48c1a8de18c244ec2b915220abc8e2474b894e17ec481890b11b210841ad857b055e2504305858b21d61e0c45e94d927fe232ca4a894286d7129c228874b118222743a5868306d6244a44ec74b094e114444e88c1834a0ae4a5091c4913b237415782b911a63e3427291c48e97129c228889d252a129c2fd8421077615ec3a592c1099a2304475889f15ce232a44ec4a708a2227494ac8e5034a4a52a30c2af0206517e8e2930122b238da94ac2b9238a0abc54451c59f0a3b4446bd11102a201a4260489da24a10f425385fb08420eec2bd874b099a22740d284ef0ebe1d743ad87230e6641fc1ed845b02da50e244ec451113a234e15c91c4913b233c44e88d729a2234a8e2c2af1f0a3df425c842f11c6534444f47a3a38a17ec49f8ad105e20abc94a91fd14ee1bbc3d1942518562b9c4dc51c585725334477845102ae47140818a929177114445d890d155e0abc08190592602430471050599e4e520c71348bba99a0ae4477945f13f108ce228868327ea08cc45d501f97a6311451a8baf129a260ea3b87510dbe522a45dc68316c62bf45ab8b1306d7416447a948914ad094e89d91d6847314e4277423388a21a0c9fa860f0bf6518425382391176407c9ff82531616260c11942538bf6129c9ff857d087a538425391250b1613f42fd845108420eec3a592c1099a0dac1298ae7065e1ae45a3501f93ee129c4f788c1116d22ee22893f515da2bd425389ed08a210843a584cd11c625fc579809315ce098ca3a4239847222ec80f8b0b0842534a80fc5fb094e4ffc21e901f29c3239458881570d720c7ca31501f894e0d6c47888c1834a230245dc8bb13ee069425389ef11831084a3b901f09dd22ee45d835b118108e647181a504722bb29fac31525d24fd2a30c68307ba4ba4175831515ee2d444fc821911de518458643dd93f223bc5868b5f0afa0f72a6dc2f105de22fa9fac60f062a4e4c139865b065a15849fa54c19f3645647b8545386420cfc3b38706a7af25ac57389daa24b107c267912529950a261578288a72b4a7ca165373a78e0ed4a29451b8b4e146a82cc4a729b6114482c860b0b162644593832f15ce02d45a486b9099a4dcc3a591ff8832103a82cc4a716da264482c8ae7099a2d22573c6272991260e2d78b551312189457345398eae1d7a119c5fb094e4ffc10c82ef084215ec5aa8a4f0b4e189419094d925821d9c3c086f90e6a1b6c16482330ba20f5422c4253a9ae13d42d7863f130e260c3fd898f0c4e4db41c1852303ca094c126902523fe0f2c1e6844d2982501a1b5d395149a294c5248a550c4e182c2c591e7070614e49eb8523004a49641b5850ca583536494f92c0a7ff164c296861b27fd537e2c5850c86b7129c2fd947b0a620d6c35285c90f3e18b2960c63b064208742cc85b70f021e2480382bb0d16171c34e92c109dd53761579294a9b7106c267874b8e961e92a6cc5990b6d535e01b80350a190a261808288a9ab0cac9f754d38af62d4ca3d85310e261e0c2dd54d1865a4db2a67c627092544e64fc830115250d6e2fd835b227251eaa66c2af1525532e2679004a99316bc57350eb8bf61ccc3a486330c6214942e490eb0a0d08e6253842109de1d7c3528238a0b310f482c54c7855e2a1a8acd31922b1516621d9458a50f161c8c18217250e1ec28edc4f323b552d6a5a8458a98b020404e54c3a0461a72a60d3a30be51a762a885cf05911a16342869ca51f079494742e585d20b94139831ca97f523c79354bd8b1a0fb2a5dc39f0d2952e60b68d8ea96f16c420954b58a4a0d5428354b384460ca417254b184e61e52a57c13b08b552b626c9004a95716943b454a98b5e19daa53c15728ad114e316845325054f9e10c919d27ce5012a52d023214610f4a51c15728fd511602380490a451a7e2c9944485670acc34f54a1855e2a5aa4fc3bb07b5523ea478f3ea93b055426445158b2614b430d8514844308840e4549b8d722beaa4cc30b116d525e2bc8fe4a1f343e40d5469f80ee031c0b4869ea92b18948ea5351863e1ae433b8627168d) (ReplayFast.packedGroup 6 0x46de72f83f1075610d28d0c56d0ad21904361862724be493a8bdc4f1238646428bbc1031c75114e22992e6a2eb0ee42d9917707fd44e609193c68b4b08742d2512fa062095a88bc53125024a0a868c315208a15848ee50b58772512a845c52d0a25362e30c87b68ef31de42198d8aa03f183c18a91d2a01316546c54d63a752059236ec4f70a76358a303c5770c0e1b7488b5005864e168c10e90089ef315f42bd8a1288a714c427886190c6e17ec3df87bd0d4a1d2422987909ab742b42b8825a8b4b16941dc908a98d30efca554c59816a0662620cff120464a8a28bc59b0a2d28e626d89b0917f22fc3a74a37a25e4012519d0d10c91260e2988c58929f1a0c86e48bf8c3a128c21d873f0e9212048bb87a68ed315dc3b448418c4e17ca36cd28d0db1204680a910088ab0abc30c84548f4700dc0198f788ecb0a442f9469da00e1a7415d47378d0619ca0bdd1a10cba05ec340873687bb0e0c31485a925a10ace19290ea82f705ec8d0865d05660d0e18a860f066505ee408831d07ba468432e867d02f60d0c51b8765129d0d0e159881104e60f743d185fb226e1ea4851943902aa262c3ca89f905d60d0a408d1a10cba19f47d082c5a39e0b123d1c3dd02f6468432e867d127e28b43b2c0931b9a50c47b3434396ce29444778093250d0cce3408656858b28dc18588be85672bdc16282eb05660ccc1918619068628b445f843d02ae521ca40854f21690d0e191821916a2521c47742c585660b14199832306861e8c8158a3514664b9c3b2947a86870acc162834306660eec10c82ef0b124a645b147a3a7a60aca2a6c0b504a90d0e19193d3205631049dc8c4486670c8c30c817b179a10f44868a1302ae08648ce92a70df615349ea42c585660c8c30c865d0bf619f47d683dd16a20b141758b67107a2104324917b0b0a425489c87af16422d84199874922ea479a162c5fb02f6186432e867d0646356c31b8fa105e60b149738c62858b10f43de87bb0f220b141a143dd82f62c32159c17b05662f5c6258bb312a2260c51c42b395ee0acc3d1436ba9ba298a159c2b306d605ec408901f0b160f72408c60f0ca51e9684487a4856705ec2fd82b305d620445eb8c4b176631a432487a9214651dc4a8481190222bda89cc45109722d0c2518fde85670f0c1594bb1841a46da549c30b05e22ec2159c6831f4105ee8e291392342186415991c5299a0ae40bd8451152623bc081878d14a2262c11183290d0238a408a896101e20ba28e7c309060e253a8e2c2b302f647142c7903ea38b46845a88619131605ec2fd867d16ce45ec59083c513f22d8c2ca92e510761064856503f8d024772159caf7234240fc1598b628ba718dc2e9503f95ee05ec33e903ea34305ec5b4513b89b6462a875c5a320c542d63dd906291b71ea47f892e68e7316542bc91728aa742d44cb445586021e32159c6190646115497387bf0f761f0c36f907f200e1a341598ad1087a236c39c94a28567401c83f817b0d02163c1e885fb0c1e195417590eb087a51fc0ab8553117e50141a082b3067d43ae49f93e71459152e2ee826b0cb60bac16444558646186431b82af04da0bb42a584550dee43aa2e9c54b0ba61e4486a90eb8f7a4a8a2a5c5510a95297e1928a5e95b306640ca808301751c163828ad9060228da85ac323139142964e489b909ba269282cc587061245ca81fc2c329b635f618d8fa0952b0eb42604a85892e1254225838693bb0c84542497984020982489c4f3077e5212485c63f0b5e42c2460c06924cd227677e8e3f02e637320bdc17b10222bdc41fd0b51077098c7b3481182f6262c5b188ef16a210f478c883a901b0cb4339473985da0bc446d4737857253347c7470586160c1446d46ef85b615ca361c62704c90fb61e283ec87872d9c1798af6868710f483f8689287213248d08bd482f708cc0bd836b0d862274253843d06862a5c2fd82af02060c0c22d87390e6e1bbc3d088c086871a0c1e18343094e0694382880d02ae094c4ba84cd15ce2a3a406c5fb1af91c16253880d0b1e18fc2fd822313ba2a2c9ff904115290f0e1a184a7034a20342fd84510e0a27749ff83c3151625d454a8625256e531a1a1c4a70bf60abc0818303068617242e8942b0c611cd60ab82528687069425385fb055e040c181845b0e721a341a147258b5a40fa382c72514791b0e47688f5094e1a0c22888cd055e1b0c38282c312251c1689282b911c616bc157858f0c7e088c6948573078a239a361c263055e1b0a1b5c17b08a20dac25188ef05725334382826320b2040c5648ae712f11c16a6686c385723c9a1b5c36b11dd0f0e8e2921922b249dc779436b88a20ae4a66819f1f0a482c25c8e2715ce040c4bc419fa99a0ae4a0e417b84660dac0bd8b5702f6067c2fd84a711da06944fb93ff16aa0f0c10c82f106821c1c38287030dbe1ccc8039405233a0b240b685d108b5067e0bd868311da067c4698af4833f098c57a89f7062a510a0bdc4a70d06163c2fd819f0e6a23d417881a502ae094c266880d087a2c9c5a483c526da0c7ca5286c30e621d640bd845909de023c8ec4735894e1a0c0cf88f5034a203439a88d315f92036267913b29951cd639a831515f91cd613184a708a21cd457e8991164e0cb49b684b91e611cd618389fe833f067c41f472585e20c84373d4a52149)))) (q (q (q (ReplayFast.packedGroup 6 0x150c21583b51f9e3f04211837c965b165c51b8b2ca1ff28dc5a74bdfa0e21ec43ab8c1f0afe16d2254c4a9295e18ca427ca37109d274e83885f50c3e1ebc3a492950c5918167f28a370c0a164c4e94605a0e217d451b923b16fd069e60f857f20e21ec43ab8605146e2f840d38bdf0b2616d2816c61b2059434e0df822a98d3186c959460598d218127f2ca3716fe434c60f90ff0afe41c451b861f0c2a17d42ed817b252a3f943d892b50eae519c5bc91391659434e51b90d3169d43fe3078a371709434e51b860f170a307c30f90710f4e53843cc50718c3e307c2988ff7946e2dfa58bc0d112f309144bc41a7946e2c6430a8b0713021754a648c1f16162c5c8c887a921463fdc30f861504fe17d42ed817b29962c145768a472272069c5844b178c1e2c5a7fbca3716321ae4196898098e314a48af4a37946e31c4601c60f16b528de6018a371fee187a837c60f169931c630f8c03146e31c47fbc4d102f531c660f861f16ae15fc298919118d716548384c69a1fe403a633c53128c9300e51b8615180613445994a83a2d2148a51bc61f1506307c51b91dd1b1528de51b86151671318629b81f927d128de30f8a83183e15fc30c85f518c2198c0bd8fe50f5e1d2451b4c61983e4774541cc5f0c3e307c307929515062df262fc60f0c2a2cf2627d0a322f9311ea65843388663082601c61516612a0e30c8d8b241e4aa251bc619094e4af48bf49d78c1e26524eac15709a21d823c9c32523c1172e2bf8fe48a9f4284331854f245512ee10e8c68834f1284266821d087a15fc19082f323221e4c86991d30f5e1cf40d381a50b961ccc25d845b139f343c0729202937b176c2ea849c8c3f187c5ac496d8a4e273a30fcb7b12da187c2688b648c3f275460f89bd2322187c3d849bd92da275460f861523221ea47f893eb0f6d187e4b689d5183e1d5c51b89bd083227544b68c1f23221ea48518ff7076e462c30f89d716ee46245a54a3792da27542ca918b0c3e307c2bf85f5146e275c2d9852516522d2c8f38b7693af188489d49d58c1e2e024dec57f21062ca24d3c595214125b64eb896d1506269c30785d512e71a0c73f496d950626f454189d513ae25b44b9866f8b5e183c2ea86830cdd25b660f857f1806085c4b649d59506183c4ea4c23a0de44da4ebc9d715072a0c5c14c038c6a13c463487b123212a0e60f860f0c2a17d42ea8683188e39fc5418c03184631c463084cf087a15fc95c4a838baa19c460f860f0bea04b46338a830b3248ec293918718bd311e3418c4f025a311a60fc61316de18543098b35183e05ec30c8c6aa9eb0ea41058542a9ab1ebc3225139a3ce4aac89c9280989b183c3414c1f989a307c30792b18d06461a908c5a9256131363098b72983f31343098c1f16d6167c2fa921116d931360bd94f5189a186c3098b7318d7307ca6a861316a5313660f861318d61864a6a8c4ca9eb184c30785d514a61cdc197898ca56b186c2bc852d2569440e8ce82ef220530862d084dd0cbd307e307861316e1306660c8c230a52307a60bcc17184145fe30084a70c3245faa79c3a7071153c606d8268a0df41bca6c54ef8776458aa76c2af0bfa18baa75c59522c547fe274837323fd53a62528ff8a9cf1354a72c6210f6d538e1928708a9c31a248c854db8c32197aa6bc573038e09f2a6ac4d12315534e1d8840e9ab702d42d880dd01b6356aa68c6890c95531e2268164847b08040e1823d03cd1b3e0f986ce814701d405154c1875a00dc02180d10ccd52d60a4903aa957027404f93f32862481400d80650222508aa51c0d704d11b0604e93f304520b9a0acc01b00ca0442007c00f0d8205628cdc2232335528621f84d920d14bbe0ab84cf25dd4a2e80683692515526e2d987570df1147e8b7851ea92b039435946dd89ea1b72489c639122551260b9944886c716341b148c985e623229dcc32527714cfe062933e814f031405352bb89a24aea090c0570241145e30f85168ce7189c339500f8c0244da302c605201d522e0338542a217442c77c47918ab21eaa218c3b10861146e312851a8aa31d3c3aa879121aa15441675489875a12f2a43c41907dd52160e181eea907183c8945481848625e2a3dc4cd02ae475a816d02d232151de2c594d6a8eb0194218502d8a5240b28d2c069234951be05a9024a53f14c4954929f28cd4abe2c9852d255d51ae3ad84e8a8cf165c20f85b2a2b7164c2d9502da2b640b2821c63f0c4e17cc24e904328c7051c093c0f9024d51662c5860b094e17ec399874928b151861aa852522854abe957902ca8bf428ca655459a96a40b2924c0e52491514e10e82c88e9b15ec3a6544b8b2e107ca3352818c524a02a21c681205550e61a4836ca857173483a541d883e16da9ebc4210af616da98ac13726294b0630a846b08de0d9c96053d58ace0fc29a8c60f0cad4a0e94192a906aa127c23552a98bf24aa25e0c41f08422f0284ec4d721394b461d68472a583043c03852a786aa11ca60ac17b18294a8e25284e8a34f125c31482aa8213469c084529d89a241d2311c52d0c454a56253817aa50f0b0c18b528187061272933cdad1d9a05a4749524f8c5216ac28e5173a79245ca8fec5ab253947768269190a3b314b44e251d38c9a0b223b1c5310ec5473e09184c0a38b17eca2c51b78ab246da8e1c5790c89) (ReplayFast.packedGroup 6 0xdc27a855b09f613e46a88d3d08f22fbc430907301160db403783af1ab214440f58d0c8d4f0fec1fe8d38812b1a9c04a522b874e3412910c5e10bda01140248498a3f747ec9895219829a4d8262dc4f509ee316a907c0ed20e5243e27a84f7121d480ea398098a3c305249d95185808646124b9c4f709f225ca8eec18326d5120627d84f9006212028edc201048a07a28e9c03f03ee1a428e2c07b224d47062949326a317061c0d64b79a61213dc5bc84f516e635642948b82a20f13dc27d820103d5439e88380470ac615b419490e7220d46268e08d68a20f17bc8835187819e4de28c2c03309f613e404180ef004d45fe16a8318997332e46638511197934266848d38a2d345a4673517d87ea0aaa8bdd17b07420e7c6a1517ba44235528b9c39507263552684cd4b0a2234228b4ccdf0a2233ca8afc4f709f64b6269acd3509fe33e289dccfd08ae328a89cc153057e01bc2605107a17a1e5287fc299057143ae14c9300a17b056c0ae90729a27344c68c50b7830e40ca84dc3b520ef083c3675071876a1b3a130c06100ba09821f2c3e506d9341627b84f909160e2267bccf709fe3412672c46520dd33766728cdc9a27329c22b8d12884713dc27c8422a0df0eb49c7502d89ea13ec9f04fff99fe13fc69b4ff78ad617b427a855b09f217641d583ad07de11bc1b84ff581ea4cc27f9d1a51fcb0ec421a4607842e181a7e7c3b11fe5145e86290770a2d3f0e0bd8b649f83161c9a04fbf9dfa3f542728fe89dcb3bf47ef84e71fa939fe2ac93ba90d305ec4344df3875e4e1a6f8c61909a217ec94a8c4f258531c694a863098df111484c4c6b887e4612633c5850bee14b4956913698c33bf40b981691c7e494c7574c5f9fa237cc1fc8fc298a337c41fe8fbe989b3f5c7e383f91bed30d62d683c5082d3096267841b184a51aa617d0c515f5309683f868920ea170489b4c1fa5a61302606c5a129b5301602b805b097d300e2d3862528892fe61d383b108192f96856897328dd2f1e2fb85790b2a18645e38be506724a425f2c57917bf165493d92e6978f15e46359340834f069ca6c4709860606943844b3d8ede2eaca738bac965b2cb426a84db18892cb661984d1185908ee10b823a96570c242c38325241243aa536c0450092127252dc5e5186928de23c847d1ce11c36024870c943f428c3b049d7a43249da4e9c7bb05eb401c19182f4939f0c549f749bb887e511a4d6c3c5296d25ce1d283888ba710ec31085d2922713dc31483830b524a042f9852301f24b8245fc3cd0162105a3b4c4f10ed1213e2be93f0897718ec32387b10f52530c25d480d8f52192a326c64d059d1b3e27b84f50a7d1a962bc86468ce342243e0875521aa153e191854e8cdf09e411382e88cb3020489346138b4642f430987010b7a49f230fc5ad0c3d18d61b284728c671a04969461f8d0619d2307c43f09b63ffa2e5c3bf2795169619686808a6b1a0432c448180fa009a22dc5d10b9217041798323279245cc9cd864688b30654041819886f310b4986435997e62fe21abc0e900c200d4019805f27f90b1e0e98ee50a4653d428e41a7a4ca0d02074c5f5183e187c16385a50c3a10ec25185350c72069c2bf919122f61ec43d787a90d4a1ccc39f874921460d6422c845b0c6218b4a56835701d204ec2948379099a05ea1bcc481216e0de420a811a834f069c4eb4535983e187c2d282c7180617d42bf81a729aa128c30e8749255226ea0d3c1a70c1e17544b98535058e169430f8c1f04fe05ec2e587af0e6647143a4942502761ecc345873f087618742518633090613ac0d289ce8c6713342698b1e8a6b187c2d2817b0c3e0b1c30e85a50946069c60f860f0bea17543418e7f0ce218d4602853518a218cc26785a7117d18d62bb8531253e4aa49ca8a6c8c673014a658c508a6b31bc2ce8c04858f069c3078c1f0c3e1694163853502f6172c3d88757205a4ac45e38b748c0b0cb439b45358a6a069c30282c70b4a187c60f860f16fa15dc29885990b6a1a0c3c0912b16022cac83f8b5b294e23e2302c605183e46443d88757034e0b1c30f860f0baa1a0c5e3880d132118160d385d5189a20344eb45359692307c30f906f058e166430242c7989a0b1c5a481a7227a295a163c2c7034e183c3418b4d227a296a163c1a7058e183c3418b41227a293a163c60f0d06307c2d291910f52428c3d7843d0c6a187c2bb81a70bea175473f8535299220348c38a4914aa2914a2b8913058e476a29ac1a70cde25ba280c03f0d9d0d661ac85350a011856341812c8b4b169430a8af118be069c30f8c1f0c2a175431994c9130918ce2bf82f3268218cc59c44a989e20df43bf84a88b3b18741ba859d18e118ce29887b10eae4afc5254613a306426c85e45a58b4a18cc30981a7183e18542ea857f0c6a13c44958c0d0616441c3d889ad256e2f941df8c2f143d18ce30a860f184a184e3078615167a169430f8599183e181629885f52475169630a8a4b034e17548ea41a7834e185451b8b3e8b2318747fa44a98b2e319a211c3a9070d0df631d85a4834f3f9451b860f13b2307c8c88ff70c3e274c2e48605034e307c2bf90710bea1ec4352850106b24fa401687af0e921e9c3998fe5146e184c30785d517be16442cb84a90cf205ec94a8633109e318459689d121fe0e0c8f38523040a)) (q (ReplayFast.packedGroup 6 0x3202039d30903f6042c27b84fb00ee019c06f81eb00e501de0508d1a80e73204681808b021631e41b8813f09ea13e469b81fb07560db41e885ed0bb24e3c237803709ee00a4259930f0f5a35a4683869121e2025c9c1807300ee10a483980ef199910a60218c9a81430dc408584f509ee441c2148045009248843f487e70fba32e4050847d0a5614bc63d4429a20e34dc0fd83ab271e13d427c836d021600dc2148c810a5f441c0458371027e13d427c8d3703f60eac1b683d10bda17649c7846f09ee00a406384b3261e1eb46b48d070d2243c404b938300ee326c8c28cd68967022c0638029027e34dc01b8ae500e6025c8788d591a1a0e848e944298bda13d427d81f118fa4b040ec437183f634dc1d5837120ee34621b8c5ed0bb234dc0fd83ab271e11bc27a84f906da0f440858c7f0116031c29790f106e200a46aa84291ad2487468584b323a514be04b938300ee32648c28cd4896731fc27b8caf19f20a646a98d2d19fa08bc461442983f6042c63f83711aaa34ec04584f509f234dc1d5836d07a210a464c91db1a3110a6063802909ee13ec9c186a103d607c41018cf924d50dc627a84f91a6e0eac1b683d109ee0aac5f783f5249632620fdcd510116351469b84f509f2156c085856b07de0db41d1838d06e211441b39307027e10a425687450966032c64080291a7a010485d81fd03f634a46a98cfe896734dc27a84f90ab615ac1f7836d075e3562214cd3709ea13e42ad810b0ad60fbc1b683a3085112064878914885334f423c8d568217022c69b80a7021607a60658d4482173ff46ac89551a6e17b42ec810b08de4e3c034808b26be076e66b81671961042e0858ffd1a6e029c04585630ad6076c8c2925309024bcc228804924424c8c20883d103d2327405089a110c107a60248481198245ec98381e9096614bc38e872f0852350c69c8cbf08fa12b2297c03909ea14dc294852f0f8e014a29bc03909ea13dc44887c90a6e014a259c4f509ee14c4296889083d301242408cc122f64c1c0f4871d0e5e12cc6a18c991a760fe421241e98ad6158c0248411008e00e42408cc122f64c1c27b81e91a06014c3e287c91a4e34220f4c481198213d427d93e121f1076e0ed82b903b6022c14c81e919ae05ac69741e99ffa4c840ed8d531a6e029c7fe808b260e25540f44ae5808a483a0f4cd37014e45ec045803709f613e46aa8ae5027e011407681e9004e01ec64e41db9a6e029c7fe917b01164c1c01b84f509f613e467c81db198e255402280ed19b6009c03d8c9d03d24f8468f41db83b6022c67c8d37014e3ff48bd8cd702d635646948d2f1a3607f414f912719fe01ec131802d193608d401d918883b7042c08b92df08a2076a663ccc72641076e0458cf91a6e029c7fe917b260e13d427d81db22e5331e4aa8ae5811634dc27b8cc715ca43cc23b87ac821734dc0538ffd22f6022c98380370bda13d427d84f90bb201b4035805700ca04bc9c7836d25821144237810b25be45440ec91739ab2256c87ccd5119fe47ec6614ffd9a6e0ebc7fbc6cf041e346a722c0590d9d31e60638c789ad345cc69d83a11a81330609f81331981352e23e86969a4f32441fc8d149a0f010401f8d0699f304fc09e8d2683d300ec0458d3709ee352c0d582350d8a1b2c87b922507ea0aac0f490bb005a33ec03c8cf883d307c40f48c7c9a9743e46b44d3f81964cb2366c3f90d99304e015802d19453046609852918212b060bd8ac095cb336c6a58cc728da02866aa93331a81022e69b8ced01160284571c0cf036d2b7627b8add15ca47042988ae28117022c64d4d3381d64c5262dc5ed0bb211ba5f7c40505552b9627b8ae515b92fb662d8b64971f16643b1c5770ec526866a583f91a811d0e09892488e570fd426b90a489bf0fd426b84de8d4f158c2b58412895704c4a4a43678bda13d427c85d906e20db41d6846e8117022c67640a5818a13dc15583f5084a0294395408b9a6e022c1b343e580ae06da1b3c0a11c8a15ac27a855b09f20db41f780dd222217b49c785d908de156c2b584f509f20db48f083ee814300dc2f684f509f201b4035805700ca05449c7836706d9022e0508d370ac615ac27b80a70116104c155408b81160f921b3d2c10bda17641b3846f02924d7408843e58ad634dc0538563014210441f285e10bda355c4d08ce50926335c35383d11a7a351469b84f509f20db41d7837108a201e435487431aa213d427b847909c22fb45f784ab0a523562353cb8f1a7234ec3538ffd267d2e3e6a280790d5a1c7499f8d50934334dc6ab80a701aa44442ec85ed09ea13e4237837107a2354466b8d3d1a8a4cfc7fe80788d4f031491243e5814e13dc1fa82ab0d4d029e27a84f907560f92045c0a11a6e158c2b584f7011633b469f807d26f6104c15586a70bc234fc24085ed09ee34dc2b1856b014201f49bd84130556127401b80a71aae34f423f8cc2814f158c2b580a1082617844308cb11aae3514661877b13421aec0c090bd0d5619dc6998b8f014e0c9c5bc4d3f9a6e15ac2f684f50ab613e42ec8ff7271e0db423793ad07dd2fa65f484de8d4f1a9c6a483f91a7d3316662926508f211ec65e52659a7611fc6604129828a04a2240c04501ea1202045cd571a6e33b48f0856b0142158c27b841305561a9c67285ed0bc213dc155849301de) (ReplayFast.packedGroup 6 0x28c01980311ba2390c0258b65112a2dec2bb85950d62226c43f87ef09a205b4843404b806a0184031900d0a8600cc72180311ba21ac4051804b110e226444985f70afe191443e87eb0f5213440b68a1e80971ac405186b31116012c44046b3978e028a356c05f006600dc03186ac8d63017c019803700c6183435644df855e4a42051c0a309be2132356c46d250a11ca1fcc3f907e11a8e8518759204d137e3fc84df29911a4686d876e8adb069486d94a08a6f2124297c2af104514ae2f8847289bf00cc01b84bd8baa178c2394411806600dc20844299c2252e473e44119dc6523470843f9878a10d2051c0a3109907a66b78e0d02d2380a0edc0b5276a4f62051c0a303b6004c008816483b7076c0f48f190ffd07a60f48f19100507a602f8063227a12f40198031106e128c7548e391b8e05b43e741db9092211c41a817b106a018403181db0f5e525c1fc81e90a850fe641a81db0f5e525c02f80630982129c0fd85311fb9076e41a874903b614c48c981fa84af214c0da885683f7210c0f4c1b51095076e2fd8591106e2b9c3fc40a3909a16bc195822300be017403080630d7240bc12b805d00c209a204ac0750182025405141b58c1651da0d7c047008615c42b3825e814b0e8ca1c409182b609ec3ca408ba41603a49ab40738c7a190418c404f88be119c2f9404d9f862492025c4d11fd9002e02580bf2222002c02680bf0132006c027804b00a20d542f684f509f61764235930f1ca625cc0db806d00d6075c98586cf03b5013e02580bf24ed0136005805106aa15ac2ad83e926c635140628c9a8097029c676400b990202940da930f12e6002c68a8cbb1a3211f40288347018232440538ce1017e17842b1804b230a052466681af01d6061c03981fb1a39012e0608c91014e338405f805106aa17b42ec8471194e344c491816d012233349a3817f07ea44fa005c1e91902030405380bf0016476c93b8c8c801707a40da808b014a4c3c4b980a70096013c026805107f22ec46758cdf22d2339c1a3847d06f61afc38d800b26750fe60da808b014a4c3c4b984f7197233145a341e9836a022c052930f12e6029c88383f903d2338a1fcd10701164c3c4b9902d23c2076a0f4c4f719d633cc8b4862b16ed076e2f6805106aa176423884f509ee076c89d83f9243a07a46aa41db8bde176415384f509ee2cd459b8a8d03b632ca1fcc05108ae4a5464f8b4a836b029464080c10192029c05f805106aa17b42f785d919d2325c68b8d43082234940da814908e232b481682a708ae33ec1428a8c836b350c65f85e10ac617b42b685ef036a061c1fc44119a8632fc2f085630bda15b42f7814f216e06d41fccd3102fe352424b867705d211ec579832316f1029664080a50192029c67492c91a2d029605f9111190203040538c8d19c20294053808b23b645a46798ce7196e01441aa85e10bda13d427b8cf1093a11fc61c902d19b90d9e2b5855b07e107ee33b84df16f1029e06380a71a36030c63991db18ee24440458c85014a31ec288805109ea13dc8168c7503d313fc5b540a79a36029c8e28d3e80e7012c0278072814f030c64d80a7014b101405240a79a36022c68d91db014e34346ac85111a79076e02883551a6a144467b40a789f6346c27a93e100a20d5469584f509ee2daa052c4f709f24e5a045c3b320ed01ce039811c80ef0d1c1bb40738d761c3c1bb40519a36014469b807319ca0d9c1e8906f08a2022c0fd8c81018e029c69e80a500ee335a053cd3700e60144640855b19ca0d9c2b583ef03b60f4427b82ab17de0fd49258c9a814b022c69b807300a2320406383ad19ca0d9c83b8d5903f604e401581db07a20e540528c9b27061a84878926b23a607f4686915f1a51029669b8073075a014483b8d59190207ec8378451011600dc02191db1fea34343588cc280f3031c03bc9b30d460282028c0510852022a028cd37014e022c0f493b71a6e029c0ed807319ca0d9c1e8808b00ee32b46508411190e01e435690f70e3a1b140d58051084a02941fc8caa80f334dc0398ce509ee01e4912917d1955104627d84f527c234dc0398ce500ee328c0538cad276e304c0ed83ad011600dc2f685ef008601ec8ed94c120e6329465480ff007e07cc09e8d0519560e446f340779a6e076c039906f08a2022c01b8077008601ec83980e3208d01de9db80d709f613d49f08d37014e076c039906f08a20eb404580370a56199c297807701ce32d427d84f527c234dc0398ce501ae00dc1d68667276e33240538cd30bde176415385630ad613dc0a38d0500e2104410782011996334466d83f9156d039e073904680ef022c09c8d3700e641bc22883ad1926322c64b8c8f191207e46828c9500820e4403b452f9a6e01cc83784510a5e022a295c08b027234dc039906f08a201140248d450a5614be07290468a5734dc0398ce506ce0f440458cbd19120e443664429885213946ab44b3872242ea214cd37014e35121b8c395217507ee69b807319ca32c20edcd3700e6339404592fb276e34dc0398ce503b6022a085c69121e202860b4936e80ef059c07386b280e701cc04581a500e617b42ec8d3703f60eac9c7846f08a2022c03b8029018e05a40bb8d5119ae34bc09f9185206e326c694803b014235641d0862b03fa43a2050cd3703f60eac7fb40778216))) (q (q (ReplayFast.packedGroup 6 0x155e1f883ef075614de069843489ff0fd439590a5099e2702027c14d009e022a085c029021512ae6d88dd10c56371a182c305061222d2147c6ab0e1e440400483768297052c14744a98052032434941e38372074429481e288a7101405c441188ca053454a43d58c8209cc962437580d2019c2a043578c3a165c1ba852d0a261c9c1ff42c1816a16c4194915c84c300442d886290706148ca3788bf03ca425c88f81250939028606380a084af0e5c1cf8fb2845f15dc30e84a5253d06d62cb87570e5210748ba40b388421dbc26690a30eb24a8a031c0110bd6437c8584023803e008c0b24061826e047202fc2250166023202ec421083a2e42025c6fb21aa42243da84c9006b151c32540318c02452ca094015805e0f5c1cb86fe8023012c40f8011006220b2008c011002a0bcc19088490bee0d5c13593d128a500cea6887808063164400a40118022212a00ac06100be0b04025805d04ce004429b86831e59004e21f84c8802300440da86430096017c02e806100c64f942a182670582004c40d84ab1016206415785311e55004e0da801127ca00d4025805d00c2099c0098895271220aa009c01100c2018c0da85430096017413393e50026017c160944107a9004e01880351e1636a41178f36802306d402f805d00c6005407481b700221ab4260801300960984019825708a6104441088130642440c0aa942288a7018403185430fc61fbc3f585311d91095e03080630a86012c13081a50b021f8c3f587d90a62129c7af401390d22222008c05f00ba00540db804b04c20c54009801110a21f540d2816508a500de2bb84a8802b018402f82c104ae06d4025801500c600dc32785430d5a13040f3945b0a6e155c3d18c1710d900de02f805d036e012c1308061058214dc75d806100be0b04025826100c606d42c1853f0a6e3e4c0198031006a00dc70c8d991e3e3c140b984ff0fc5160e030804b002a079c12b81b500c6169c31285430a39155e019803708da012c29b87a3104221ac412876b1025114e01980311ce9095e12b888d0fe6069402f805d036e012c1308ec487e70abc76842f78c72155a12bc6b3036a18dc42486190d7e1efc3dd87c30dbe401c346832504ae224c1f982f710aa4f9410e881905d646742c187ea87e7095c42486b30c6e206422a84531051095e42486b3036a18dc1f993b90d8a095c40b845508a6209a362c63710924ee419286190d7e1f0c34687bb200e1efc36f86b3036a537441393e5102e0bac9f387e28d7f0acc31b4453862a4f9217bc6190c6e2154414845305ee1faa359c3f3109514be074901a88a709b480243f38a5e1acc22983f3101d114e2fa86010bfe114c43543f3908e18dc10b86b30af216540188037064a460c18492e520b242543d884190c2e21141f9945c8d6718dc19288470d6620bc42488db201d1ace29788348c6f012c40f452f907a14bc3d48ff1108e20e436688488a5f14bc42391c3232217dc01a885d201a2252297c8470af2190c32e805d006200d403183d1086e20f421086791e1e370c29787b1237a192c117881a8a5f211c41e84210b2a15e4a1d44ab903a06d440b4453806a00dc2c6850c83f716542da41cd8b2a1e3a051c03d0955012e423806100be0afc051804b1092203c2fb91830f52190c32e805d0b2a19ec134928d1e5a20b42c8852e8097203c42581fb0096018402f845304fe0b040e68035055e3c32025c453039a012c019803510de1fbc0818e1688a7212422993e51045114e2298823062a20b2229c04b250e20d4051835704d60c8c22988468b0306943f743d5904e14c4414422d8b2a53ba025c22d009620ba116c3d5045a13f42c086b30c6d1ac601e91488c6f08b427e804b0146197402e806100c6150c21b8681006200dc6e88fbb07ae3f622c8c27306ad160641e80a3045a0f5426885810b2218da2c0c5810b2a14c421091c91b1518de35888988b930abc76945918146134411683d50bf2186427e806100c6421489890670f0e431443285430d7d0f56116804b014619745b283d510ba13f402e8035006e01840318b7b0a8610dc33c842121b23f621eac04b10ba028c5b2860d10fe13441dd8b7b0b2a10848b18879088a1dc43ad875920fe3fc494e85c90f6d08b6362804b0146197431b805d006200d401b806307aa2d9444a885d036a184428686790aea2dec21b822d10350f5636280a307aa220c0da888b178e221a1eac0a30d8a012c32e805d006a00dc03186cf036a184428686790aea10dc1ea885f178e216a1eac637006200d401b871b0b222264116c5950842370c7878fb51a9a16cc1ea822d2511164630c8033006e17dc8de87af0f521d24851862d0b22127c2388439088a4a74438471b903a20648de859508424ab2367c6c50096028c42c88930b2a15ec21085b30efe3fc443d86cd89a2362a362c035006e14949e188428c8b135c606404b81461974358867d0d62212c051804b0c8a00d480686c50d9a00d480686b28d9b028c366857f210620c2366c0a310c6420c2bc88928d8b19142928035201a1acc63586c510e6224c8f3852d111d1b1629285310a521afe43b91e716e91ace43e853110f5191629286b1006a40345b28895113617fc32291c1112e479c43c92bb10fd1916358889b006a403444a88670afe420c43f404b80c2018c01a900d0a86) (ReplayFast.packedGroup 6 0x108420f899a99233c8c19d8f3a991f3b24724839f01453236795833b1e85322e09e81331bf932267b184e51ea5321e23f9346990b075c1534c7fa452488c6f149838a5a260a63ecbad0a622f02609c7e318252a0e06380c31ac9298e70c8e1d067638222ddc3b5097d16e62dd85450b7129861908afe87f30fe421b43af8bc6300c163849a86cb17941d7944510420d241b28a82844b08948918258911729844458a6298f7006c0954c798fc6158c33b434fa2de0e141a7847298ef532405d47eb807a1faa110c0430176088424d437180820dc263ac45d0ec931ce06c843698e3051c095489189aa13344a4488f9122223a61ec4bf098211dc2288c398ef6480492e4c238c7e304e31e867c981b063c3b64bf397e63c4c0fb8f2a97e707d40fe8f1697df07f4a5d4be9848a08040f34bc38c16162ca089142976310f46f846f383d205dc3794bad96f6108420f8bc2919f0d9401348b5a41a233c17788b4974f05bc0b88d6a83d336040f44b8782d2059c6ba4b799aca374c0b68dd6851f0ff41474b359faa37341eb8fb695cb31341fd83f71bd92b6e2688932959318ec10e85992512536255bcd1125112a5613988e294bf0d840134a3984e6238c2f2889f14be28e2535c53b07520aaca044a5f8642296ea6488ca94730c8c47d4a33905e1f12518c57b0eae1c8c1ec94610b65018e2f780628ecb03a43b24a2b888a12d42384a258c7210841dd85b70f0241fca1582ba9063010c418428f81820a3a50fc4451036071c2f94a19837e0752258c0eb073a34cc94a84b093c717742f8846a93bb020c044825a939304fc87a49c181d2467a428c30b189e1ea442849b98042006c115427d803a09f24dbc1c503d526862ad8652912b19744d088949367106c50c49af80da04444244895912a28b24d1c93509b624fa4d0c9a109a2135451249a194621334515497380420442441c421110525565d384cd175922660688070911b497c44c487d90fa22344e445058a0a4a6a4a6cdc91d5605b471d4925a596066c0ca80cf00e109f600d827c89d71d642754911a122070c1ee490f808e081403848db9c82059c78048c3a042269a44dd25f0be622668bc8164912f16642cb859314d5225626d8a269127157c2ac80430092105a448c89109a21354563489195a2136c564488f95b62b542668ace911b28e44dc488b9502107453448898842106c48e4887929a243420e891a9107107450b488180ba47ac5d7405d80ba2e2420f8b8690ff02d4971458985f6162243ec87d138213344db487d89aa13444d7487b8ac21564a05487990f227745d9487994be0c9c528487782ae172a437cbf310dd21ce46a809313c51cae39584d1134521c69ac935d02c921be5f483591895162610c858905ed21b6128911b0ae520de803907f02ae4f342628555106d21ae0748273062a4e42434c5470b82130a433c421202118c61dd857b084218c4263486584ea075a431c5f308d60d54028486189b2107c2b6485f84f6056c171485d81de057a42dc5fb18e10ab62fc87130e92140c31781cb055a0a8a129d29504a521662bd84210b7518263998c3c87a7165410c832305de4a3436c923f0efe0f4a2e9c60904da174a42bc06d235d08461058211054d21562bd842122b5214e2c485b68b0b161494b876e90934b44237434d869a0dba3a0c2a304ea079a258c13709621d04030472d8c32134432f463189da05a4a4f4583819618c431685830e591e9642484d10f49214632586490a8a16f4829484d89a2212433190a1211247b2425c2070545212626887c1134e47bc5bd42cb8ba20b2a36cc2190b2a1b64a0244bb864212ea359c1570d6512ee17984ba8dcf0bc43734847834a39f2422d01526d11f1e0d287c6908718342384841822200840ea483d8b1a19042b9822906c6009a41cc5792412539a3cec2f30646418c3dd90070d1219242e1879c8fab10743ea45278a4e144a41bc5d1059d20d686a87b50c9500460088ae4906300447e7482f8022439a416c01121791c36008870c9057004496048298022407a413c0112835209600890ec904700449cf482180224e8a333c0110ccd207e0089028903b00448c7481b8022407240cc0112399205e008911e90270044890480f80224472405c01120f1200e00890ee8fff004484b47f9802241f224dc01109351fce00890728fdf004481e40278022009a038c01100e11fae09b8d4a8fd336947a983d71e911f9e2f692a700a11f8e31f88408fbb09749a447d980220ec486b411b826a046a384c3250e11181631386048fab161461144b3808212ca045c14d01151f3e2f88a5a8a0300b4280459d8bf216723e4c17b16651f1e19091028f8b19048cd472b8cba1caa1bcc3c506f1114e069845280ef0e3c03b405f879a017a3dbc3091f811e8e0f9937c8f0f03a48d6477181d2465a151c0e905450a9607482a48ed70bec9f3474581d248e2397c61b255d1c9e2b391b68e374e3c6ef46cf8c524842366c5f9222d0a262fe8288800304dc00046c5808e4cba35fc29f25a900561eb80070d42025c0028009002912ce06584b2851f04c4072847f051e4c6a182c30b06091ace17f8a328d5b152416446ab8c12481a349c2eb29c518de6c78eeb0c570f5c7714591862a4ba22c1c13f027a18c229fc3af06d214fa2c0c31b063a0b64153c0e9054d)) (q (ReplayFast.packedGroup 6 0x18fc7b586830b1e0fac3938b0307de0eb41b083c9097e49b402b81471042324c153866b282a2b62152c2f106160c1c50540b981720a94259c14d04ba3ae438685bb0a36002423287dd01d23dac34189cd192e49b4259888718fa2712152c00901d202e40a685bb08ca0a7c285829308be18fc3a5866b05491d2e4e6800901d202e40a685bb08ca0a7c285829904ba444475c870d0a361f746468c7d19be3b02152cbc10be50a8615082a524ae14aa37fccdd1d8902e605c80091d721a0c15ed2e9057902e675c926d1d72002407480b9076a06a41a786250b4e1ae429194c9268649644b640b98d061b2c00483150ca227347b58eb90fba03a431f86ff0cda19ac197874b017222ec4ae9423115d0af69368864817303a464b8c7520bd0026004814d1d720af400492df08be119c0a6811101e240d42dd846524320fac5fd801b04ba02e40d88eb910824f0c81d8cab0c7e329433589c3139a32ba652c007002a3e9419d8f8097f7002496f814d207609747b58195065e2fea379cca70171042e8b7836922d500260048f6b0d0618349ed858f04ba273466486cb062e1bcc22e810b297d31ee4a98970888f0cbc44f400999923dac00487dd139a32ec66341d5802a32d47e940098d9609748888eb90fba18fc34189cd19920c5c306865103aa46ec37f866d0cd60b4c16882d5021615cc930844726ce0f3c004801d27ee479237fc9cd04ba4444a5f41d584ba44443ee89cd0d061944306831719921b2c31f832d0d7206a463d82db05b20574652890b0ae62b6433481d524c21bfc7628c8d19bf322464c4c7b865a42bc0cb81950176051c63d4cdd9b4a05cc710455b8ab615ac1f4486590ca0a9252fc7f914be0d4a649c7e71971219643282a097a33bac7cb81771b812e9e7628f3302ee36924d2c2d5063508de11b8f1481ff17bc2f680fe82df05bc73e499b90420a92143d2d703290a0e142828705063c1200ac99b002a10744d2499782e6221a357c14d24a50e560d583950d5d25b613a82a68e9745b45e8851a8de725b41f5439fa21e38140b48d7283d31bcc0f48ba70e963802084c1a5132d028e77780a3073e324c6478eef1c123b846bb803d0211335666a804e99b718fc27b8625206a335614989c299a71eb425e4cd182ee360a666ced71b1e05c473e4ccb8b5a3d849524cc982a64c6425f48a1914210844554cc7910e12ce2598ec080130fac1e7828f010e0022147d423110d00260048f551c3e378c6d08f4f051e3962084c0e502112f062178d591a8a3ffc5e04cc1a4be0b546b14bfb82224b7c00d80bb03252f46a2d8385004a079a5e0cbc117f62f0420e8bd0997f01f465ec0ef02c927164e28efa9113064c65586c9111225c445548af910e3f4a453c8af0a5a22c204dd38b0135167645788ad114e228c2ce88b08c6b126c31a4cbb997651340bb81751ae532ee70894491b1d2f661968198938b3e7c0bb8dca933b14c42968bd891133bec75681671c790e7e1cf899c910f221c444841f1211257664c8c7d138a254e4a9895c938b06944e28e0e996b32d44c94cb9a4c20faa4e2ce7b02da36324e1c14d229900de12e8fe5222206a482f8cab0d9200da4d8c993136226944e2859d138532de0a384bf25ba212265ac52d131d32ce35c85af225d32be3648d1e806700cc2db4cada6ca0662655c6c91df532a67a0833b1d8d32969d2834b194918d63088635004d0a167838f1d050a386a653c01d010a4bd2467c8cf22893296223847286db117427c836c86a7009c24d8352872b0e6c1ca8fb0827304e465245398a7216da652c13d1c3107560a384bf00de4efc0ea4ca3828e4d92646cc8d1d91328670f8f23050a3c22020c6030d4900fe020803f0076378264fc20727f6098a64ec3b52171325e8a183b50711323e015802f005235c227dc1d524b613ea4cecc971bf604d4705401593362672003c1930d9100166478c93000a002400380151e45322e871940c939b14f44e6403792e200da051cc930146382200acc8f1926322c00a4c9583e207b45f940159e3e00546cc4c8f826604f472a4c8b992600140034aaf876211cc9aa83f8939b097486584be92e325c47e949cb87d61fa4644899c86d70fac3f48c89155e2e241b58b6492e313947f3496d87620fe23f9c40f074e095a385c08308251bfe35c8611278614340d4855923511bb6a668b648d931b244e6852d13951b2e2ec87e68d9314c44b6452b8bba14aa01bcb65133a265c4b889a5006e270a07fc0ff0fe513e627c86ec8d2b033403d8c77248112ce64e8f228147323c05143898a8214ec10594de84af16b4209840f07960e220d5c0cb03561b2436586950966095a350c6b90b5e454a125c24b04c50d7e9b686270d720d7a1cfc13919150d7e155849c821718fc335809785a217ca002c009007a00146bc8e591cba0d7c72b4009873e3252003c13d0fd2042c01780070dfe1b2435080090e16025c6d0470b827a0054385410b9b3e042c74444fb89f617ca1cfc397073e3d2a64ec33d1e5d028e77080a31c991c2e09e80cb035613946e44533808e0804038435f87ae4dc400a86a10a661c2c1af4c7d98fa32664c18b64992f04ec09c81311c9504160828e1e9133010c44c4c959eae0e6c7a34105820a3962649cc93018e032c6d04c939b0e03247604a839506376c0608d869337) (ReplayFast.packedGroup 6 0x64c3e5413b86c2498413c827b05ae002401340bf817e2544448893c817f268c4488ada80774b2488893ad24de02fc74789cb0076489435482911c4205b46d7802b02da04ec5f78dca82eb49bc4a6416f970e05bc708816b1c0905be5c3817502dd2e1e7158ed702ce3a62572ceab1c76059c77c4adf9b923aac0b48ef895b34edc65d4aaf8c9e19e2315c62b1b1d298e5318eea838b011c0e28a5e94c738cc0b98dc0941703749a449dfa42a16da4e6c5770afa27ea4e5cdd51ace05b46ec49c59dfa37340b48eae93632b7c5ed4005939a00124cbcb3512bb3f547378fe91f8a3edc1fb8c86921b333c7294909966a22bc484490787e215c40e487f891930ed4a04853a8fe71fcc7de48bb876a3c6a45cc4bd097122be5728c5118992226774819290db158c930859c90cb091c131480b90da1e6a002c0051ecd16ee7098b870b76381a404c32d062d1fce1fe8dee85bb3abc71f816d1b990a1616e863f11190a0614082848fdf28642b947e99f1e3eb419d8efc869f1bfc1a747e7a79e113a3a5c15d04f2009a38dc71b1b3a3afc0b98a628e370174190888a8e1b370c0b98e348e173bf46e68fd5132e38fa379c465291110a689a84288ddf232445c8309120d1b060e181e685073b2c19d8f2c85030a0c70c82811c2916ee0b98d8480f337447218f0300f23aca2cec55927a915ae906830713bd142e8ec8b64896705342dd445f848e39e20eac1d51df9117677e8fa102d63aba214c6c91fd50ebe2338cd4873f22847ea439584c6423c18d436b873e10a21b2cea51c66059c775434f8fd22432169ce3f1dfa059c75741059942041211bcde5046e3cfa150c2e506350a467198dc102da3a920bcc6cb1971001e1489170800b12e40bc921902f211940028007057a27344e58179029a12fc34180050b7645b42329143036232aa0d4c771138505e6002817902c212e40d48179000e16b431f86cb0d061f741e293db0b1e1bba0d4c4b9000a05e40038683139a097430682a10c4a19ac0d442a18b5a18fc365925f254244240af87ff0e1505e64e6817883531fcc0d485ad0cee17842f186b90c1a18fc25e88490f5a1034995855f0ae24d4c3cd8cb320bd05e600281b12846227a002c4b905a648640024037806e0a846b681771c3500de75e8d8702f23822002c2d30762001c01b80050b5a18fc36586830fba12fc75c83c527b6163c02b815307e215cc9d4836106d20b6c18b81651042008464242d3800e00147b58ca305a60534077903b06921164341939302c90d262d6818d065a104c1e6816485a7001c2d680051ed6328c31f86cb05a6157c1e586831fde18341a4840929e606643128cc08693001c0028eb924da27347b5840f031a52fa169c5ad081a104c0c686b919a619da002c005000e00de77482bd275a036401b42bd9dd216b4209910d079a0272002c005097107a61f58b03078a0eb438d8349081900167b580070b5a18fc341860d000a053440484bf032a2fe4335855f0ad6335432d40058d0618347b580070b5a18fc00287dd27b60f142c787e7196e2abc2b98193032a117416982510cd60cc2002c6830c1a001c65b800501470f142c783ee800b1a0c30687e71d723dac00385ad0c7e064c0ca80b10cd60cb400283b50352150c974858b062e0d3c23983af0a1900160038f6b032a0cb40c980b50d06183475c89cd0b5a001432d81e9057a4ba42af88b5081a3af4052836a800b001c7b58195065a19ac0c980b50d0618343f38eb924da273422885ad0c7e194418b827f069e14ac05182a724b22fcca118004869f064c05a804308ba498441183318326010c05880ff0be64ebc2b94037a6be026400d8036854305cc0ba8d9a849b221c05c4007800e12e2121cc77032508961f5801f0792468a05ccc911d8100261e4808c800f002477480b9029a2024003938d00fa03bc0af8bd902c9001e05c814d000e45b425f40078172053440480091dd249bc0c98007093e08940f5913519561b242ce8f9f02d63ab2003c0b9029a117c404846508ce002477492450c7e127c66d82250ab607ac66a91350cd6066c0d88cab000e25c44d842258012097404f41eb993a4e12085c2730d8102e6004924504ba026400f936704ba027c04c83c900364d7c7749111006e09748888eb92156479428d8eb923ca46ec444403798e2064a004d245006e1d2c08584bd06d2189405c849f0b3a00dc581874b021619ac2f280090c4a19a405c81b103d649fc37f41eb854e40c464f94be821700dc05c80090d9603a431f825d1d721c9c7f2867707d62c0c64983ad06c209d41398683139a042c0f583310b1e4464112882083cb33340eac1e51b6605a474c403783aa00dc25941e582d6334201bc1d508be00240748cdb053e02e4232863f04ba3ae40d48683139a142c18a80370b5e2f0466a866b0de61a820eac1e503aa00242d3862522da03a41a7851b0a460a8490987ee83cb07542d3862522da002407486b9069e0794291824304c507960ea86250b4e45b400480e9069e148c28d80b903621ae4601863f0d06194418a84f7066207941268573113e0d94405942286cb13dc07484730be60d949d49422835706ac1ca8fd283ab02e40d487dd03a902e605c870d0e97119490c83ea8e1b02e4386916d021609747f283ea8e1b02e400481a9226a09747f28eb901d2))))) (q (q (q (ReplayFast.packedGroup 6 0xec9378007007e02940a180cd032500fe07b864f0ca218f401d926f000e1a0431394c9007e4d8c34a83c5254a4adc2d6848b090a0cc201fc6810c4e5324003803b24de03dc32781930246122c9e384c10a36508c03783ad192e32540f6803f02763bec09c89710fbd04eea1189528273508c63f81391df503de01d926f000e0ec46c88c7302760ec48e7803b000e2222052c14d240500ee01d80a501ee11442338465038a2cd46af8d5d19aa1224246895c838b071434141e98ac619a466a41c58c7a119c1a481c19a36335207bcf670d063d9c01d83491a3603da092c5d9134103de31e808a814b00ec00383b1014a4e9c9a4842f00aa034c0c9848d01da122c407814308ce3354070c5650ade105a052c03b01c21194052868308a20f4423b80f70bae10141fa8f4d268e3d4207bc0e1000e00ec0528465275a0d9c2228193091a268c96f40e180760ec49d540a5876218f49d5846708ca4b4c1b3834919a900ee01d8f66810f18348b0865308e64d4c2ac80a5081900ee043800708ee03dc01d83f501c2444406793ed09160e22070c03b000e021c07b808d088a09343408c230d06189c9a294c90b5a4adc32881e9031e1024198408d881e122c0c9403b800e021c07b86cb088a03840e29111049a1a04341806700aa033c3f186270ca20b5c0cd86b90cee04941ba85690ace00ec04688870382254c7ab41c1a002070431a42d7810e0714070800701ee12d425b8185287e221c163ce33187a39a20e2c0e1000e021c07b836b110e3d4a070c007010e03dc365844507d62c0c72f846306c203848888681058e015436187e300120712070c087000e03dc1f5836108c6111447e8b030d960384163c0431cbe1a0434186270cee0cb43f1865107de0a3e1e481c590420c5a070c4b5096e11140cb800901c21a043138193065a1f8c536848b024a20840e2935b00e24ec410940f78d9612d422280f7051e282c21b806700aa034c0c981970916049412686810d0611cc31f832d19961f8c328882326a64d6c4899000851f10b4888813b8276101434081e98c4e4d140c7934c8277064c2458c350d0103de20c86cb096a111417581e90bae10d4871842f06d6065c02a88fd063e150c12686810d0611cc3f1863f0c4e53240c9866d0ca20f7c13580f7091615cc09d851b042a2a5444b8953139a526c16440879ece235c043403b929a00ec121c29107f6272a0f4c3b10357037421a4087800e021c0ca848d035624fc1b585d7051e246c72f8676810f021c34140ff9c661d0c7344087849a06ac0c78043000e0dac3288087016a02c405580ff0d02189c3368265048607a418b82d7069e0fe49b988c90f720b1c1ee43f9a3ce141c63d8ec485af0eb49c342438c7a010c1d8840508060fe4260849d00d6112c40b86c1285e06fc61d905e810f18f40c7804306d6175c34086270cda4694121801d0036021404394030ae6221c6a2428f851e02e20d5c00706d62a0c12686830c7a19440c982d702461234243848b024a203c2f986812992469438d84c1278e3f9403783ad22da26dc64785070c6e325401f8953027304e44b881aa8e4f22742ae8fe88d4b17dc352471b8246122ca6984c087f30ec421b858f07f11abe3e48b64800f001c7b343899b4a396c71081d91bc90a0e6ee8e111ca2363c0ecc8450ef504161418f44800f001c0bf818d0312020c1c48445096a1a0431f8627268a532435c86770d2a0d7c9a685d7017615642b18e5f070e019c1ba80250046451416c877103b2013c37f88870209175e0698fe48713001c041818d0d02189c9a294c9234a02ea003c00703020544126838927be40ec22282930d02189c63c4389800e09340c0817d07121114239835f0d010e2646b800681eb103c3539104800f001c0a6903b0d5e03a4149844501ea053481d86af134a12d4074925510da13dc1c48ce10bae35640d28bec8baf13d427b89531a3d03d64468c790d01001e00380f50d9621b487e840f049a03d4365886d111a111423985d701f6304c93045d781ea1114365886d111a24f400380e118461a04a6486770e4e175c38d8a628baf221c2eb8fa281eb03d41a4c6270d0103d607a824d000e308c4a886a724be0d24340495181ea308c0c582d50d021a0c33686510046330427b85ed093a0e9c1c340f5800e43f4446840f01e92236246819881eb03d4126c64f0d0503d60038199008a048c07a8487124213040b283ad00fa0fac12645d78be628e4446424d8dfe0932003c0070d9621b42eb893fa6da1a02436c6810d0618fc313866d0c9e194466045d7885e0ec46c880070332123449f85d70bba21b433b8aae927f066424690e3000e111421788fd23ca0ec46c886cb127a1a0431f86b90fc6223437f8a3912a63d0a49ec64123a1001e1d880071fe524863208920800f13048d286810d0601ac42b864f0ca230d41bf8485248e001ca0b83f8800f4e3c25780070fc5248616c882d0be5246e49e855d8aba246c49084d11231246e26784d7129115764a8891b09ba24fa0f4d4551cbe15740f449a38ee20c6a2f5c5eb0bde335209dc5eb0276535a484c40f121123f630891f291a323f4a6e88d0933b026403381d6927b32a479442bfa6720afa31bc3eb0c6e3bec4ce89b0912341943e5d06d03f51aa65eb8bcd09b62f2219ecf991efe0cf477642d7808a) (q (ReplayFast.packedGroup 6 0x1e47f68fd91e0622cc272833116c901e620783831f7e142a00ac0030076001c03c88650cfe189c1268015081e121404b4079800e01cc001912b243e000c0038073048e00ec1fa847700f2103c2458df51cde3abc91b8efc80e7000c01d8007259201cc2ee838880e7001c00185dd000e4b24001803b134a023200ac0e90cfe19b431f80cc8007001c001801508be4cd486182a0802b000c341801500e601e616a90390f560cd200ac0030d060054039c673047d0056001800725921a0c01d8015286207aa00ac003000e4b2403c8683096e12d401d847700e6035c89394a304c614cc18e801f041e44f492780e9070e049c457801480e73efc4e288aa8007001c03c8683096e111425a8451007601cc02180d11132199c1038179276e000c16cc31d063616043b884650912265a0bcc00700e64cd443282a080e700ec03c8683000e4b241ca93b702f201cc074870b1abe3efc2328cd5166a12244578bbe80e712dc0398319207645fc16c90fd111a498444e890882f34edc964844502f203a44d2888d127a0c6a0bcc4b700e60c6481d917f05b222340bc4395800e4b24341803b1f7e0e5204bc073012e0c621cac193091622bc5904365844a001a03cc68300f1097e2d7826280f3001c03c825f0c4e0e5212fc67f047d091e0a8906a844b14f48d290cb0981049e24684ff024d01e601d800700f250c41b28ae70cfe119c9648fd51b9a221c3f4815318c103de2a180f7083e2f1203cc03b000e01e40689111044a091c0578ae7224e0faca60867f0fd1089606888c1263a089405d40798d0600ec003846706ca097c339807884bf4edc937819680f3397c1f58b030d8a097c1d68201100601e40cc446786ca0ca418d4365800e1b5446084c084933e0c19d8fa6847f0f4c7f440df8af242ca03cc1430e4d00ee00383b125d6267c1e2803b0b1e01e49b6853d0d020ec460f40798c7a098c11f82490ae500ee2b7800707624bac243936d0cfe01e44cf83c501be0bac1b28405080e119c45d853d09824d342ef939d07c600ea1b2c3b125d64db4872899f078a17ac06f841906c9119e31490910a42091413343658ada19fc24f8467006620141b286671e020cec7c845eb870616a420b456f800e0ec4975848700f215bc2eec0b504c515be9d68198890f001c243867f0cd6098c8ea831a890f001c1d892eb01be52048488419093e121c2b74015a26a1b248d58e731e060054759456fa2560c7c1758466890f001c9d68079134a406413144678ada00cc1b289d91186271a019c579006501e600383b1133e4bac243848d028e122c03c863d057a17cc07c87cf078a122c2ee42bd8c1a130203cc007028e01143ec8207091a122c290881f0762267c1e892eb0ade4db433f93ad0bd6119c2608451057a403493980788bd7001c1d892eb0916267c1e285dda8de098a2b7c48b000e0ec44cf92eb078a098c123902488cf12340a184671abe33522b6c5950b2627422b2c4f509ee254c36e4543884203da283ce8b1b4205b470f44ff87a63582231c0d32691112e0b98db088531c541bd40798d9201e2201cee926be066a1fcc0eb26210e7e1e292a4871343f42074365937e276215ec4b51b2231cc8f3842883d727141cf403b87ea0f442288477226a479c364803a802b48dc6fc40079ece005400384f709ea14ec07ac6c91ab1022e313863f28c50056003838907f21a040458403088a189c31f81b1049a1a0c66a80f50ca20dac1b281eb057a00520f5c63f03d623f42d391e500ce0262201c08b096e111434086270c7e0fe41da80070712093466a84031146049c94081eb058f22841634403915622a420f834f899e3f42045c68107f20ed40038389278e01ac02b85410b4e18fc313808b234a06c412686830ca2100c04c836b25424ea41a74403916222a445588a5046644948e588a287f31a04313863f0806111400381b10712093466a80f5284622ac1fc88a323ce112a1fcc8ab07f222a2201c00703620e24340863f0c4e022c201936d0b5a479c12686830ca23304a1188ab0897229c4b88ec48807001c1c486810c7e189c04591a503620934341865108061ae422586ff26be508a225c8ab1146229c20f8fd2880718fc0d8866d1982508c45488ab11460fe62678f6287130fe4003838908961114340824d0c7e189c66a84030706410a225c3b106ea07ac21b4403a1c610bc47e91e487f3001c1c4844503621a04126863f0c4e1f8c07a8cd50a560fe41aa88b10806479c4538f648807106421788a3226a165c3b188ac809f0b5c02743f988e64bfc1b543d389fe429439589a887130ec426091a51fe6053442b814707ea001c23b86810d0618fc2d6936d0b1e02644058388869f205c07a43318bee48ea16bc5dd0bd50a360ad874a842315f4a16414b8af60f4a078c0f1029507ce0f9924c83c70c943094131826239b20e2c0d5121907062cc945c827707dc0f14139899a15b2092c59318cd03de600841d17ad03d649e8160819b103c07a84130092208a052c0711042084204cc0810131001e00390ff000e029422286cb1ece093434087e3051a0ae2052d139000d00fe31e812519a900ee7e493471f75001e7b386830076001c31e864f007e1a0431381c10c9e194431e8ee90d961a04313844508e64984536926f032e19b41968081062e53141b08820807f) (ReplayFast.packedGroup 6 0x30dc0da419fa726067a0e0cb3325a62c320dacaf716c606d40e08b6516c213cc2c9852d059a2d4402088d90bc617545b2863b02f618d459989f9043216244278b0d076e46d45f242cd8a5a164c17882cd0df21d5c3c789f883832d0c57b81b516a22d945b08b6302ae10fc59084d9077e132c87d8622836b2d0c0208625036a1ae446c831f15ee0bc416686f916c618942d38a510ece27e20dac041002618942d381c1065e2d940da8b5109b22c820e0c6b9008106d60bd81b516a210fc57b82cd03821bec844870a88eb31145fa8a2d15a2165c2be85fd09bd06d617585ef05e22e5c5c893db0d8a2e240da87508383055c190821d292211d437c8547077e07045ff42cb82ae0b2ca3f42cd96a2055c166401396c62d9c2aa8b650082004c196861f091515be5b285250a5a326444288ce891715e42fb82c5091515560208013065a253a009cb670082004c1978a9316c6187c5b2894f0add131632387a92146055c26384c50aaa1744326456f8af217dc245c6470f621dcc245401380822a4c57b8b6316ca17dc2bc86470f621ea43ab90a32046004c5a885d102ae51fc18f86b90d3e2d82245cb431642188c5b0401396a2055c245864d14ea1554009448b843a19340ab8b50882b16642c98a7e808323bc0208b68875b0efc82a94a0808301045a142c7855e17f4a00404180822d8a116c3c51465010635780410c66165458694ef16a101065a186210082318c5968a350b0e0c4c622843f189e2032020c2c7008209cc16283ad0f2a05540ae822d0ade0ca4111886f20ba0f149ec90ad040250321d6c595058a2d9c310865509b6414a020cb430e0a188420a8b630082165438a4041875a2d9c2ca85790916197c826804089171654437888f112a122c1e287b1287a42b220ac70516ce1aa433884db16a108b62ca8621045a027420a8bcd012619fc6e6471596a2105626d905308290b1e16387151f862e5a33cc7810f16401c36d868d0ed506d62bd81b4858f1c5433c8bb3058e2e8c3108baf0b2a197c3dd907f0c661b1238acb6905e22d445a192f902c5154631d85508e1729dc53a8a6902ae26ea299c5e10a6519e65b4867916c918d631a800516c5117e22f8fa08cf32d9c3858b508c6b23bc31a84b90cf209747b5868125a6027c4e246358cf23dac12e84b90d024b4c31a467984ba19e475c870d84d23d9a385cc6b16850b361668a508ddf09ac04346dd9dd63a940b48dc0835319040d446c79c5e3b6c0b38e9c8d8b2e8c5c490cf17511aa62ca91f08ce3188433887bb0d12010456b900b14690106020905315a119c6a728b628ccf0c8c97e90a08cab29dc5958a2c8adf18842ca87790cbe15bc624463789b22ffa31acfe926924944354889d24aa2cd2317c8db1d61184e65681968a8717c42a145ef85e22eba2f5ce911b4e05b471145dfa09602a22eec7ff06a5176630686548b0336b4712816d1d2515be2bc920881830304921456d893642622b2c2af1325150e40e82e88a6717642f785ed10c514ae5ce84a51729148629084a709422b32290cabd094a2b0a285c06b281913fe24d91b5004d122e80586c6882b53bc5ea43e19426220c51a4137826e0f8203bc0d900ee4f121f0c1411c950e5609e81331cc501de8c683e080c339f47798e51072a3b9c77180eb00ee10540304487a5aa28649ec44859ec63d6c2718ec488fb37246e284e31b1d119e482896305fa231222fcefd02ee3732225c44b1f55091e57488dd12c60be4482406980d2522a07bc0f7048d0c3e503830f154d116e56284a1159d112e7d484e31dbd10c609a8e4e875f186493c862e875b18845a1422d946a28b4513822d14250e567288ee708fa3bca1c4c0f718c90a9615286ee86cb3e6c76b84e71f2d0c6e1b2831b09c613947e543659de63be42708eea86c301b4a3a431b9fa2139c7ed42d989ce3e12168cefd1fbe138c7f442c797422eca150c0d308610a3e2728faa84bf39046e781731e0109366778169190509267588dcf02da3902123cbe10836301a11fcbaf064631920f5cc891d8905e676280c71b49049e028839b071e350207fc2af151503d60218049081d03361968672812f192c43486488117066416a8192806b116c19184d1109a19c43dd84c30d1200d2043c32128a501ce84086490f52428c01fcff10f0900ee6278758800f20dc19187bb1099000e003800309ee4b2445d803b04c62b9c27a84f701e900ee27a84f70d021b7467a8c99034a1592001c03b000601cc1b2803f00e6001c964800306ca183425b84b50c7a00ec32886810c4e16b49b68cd50cb221b4a2a836b010e022c163408795ce098a01fd2d30c1a111425a8653010e15642af803f0912103203cc44b1c5101ce0398627000e098ca548079000e50c4001863d06ca01cc31383af25921834046886d06d6221c22287e305a200ec23b8263062e2b9c13f808b01fd02363c8865280f3000c31e836500e6189c1d7860d088a1f8c2958a6d000e00ec1b0858f04be196433b83ef05a20a3a039c0072592000c1b2803b0d024b4c7df943100e6119459a8b0c80e722744438ef11fae1c342ae401584923bc2001c00706ca12dc25a80031132081c02180d10cce1a0c222845100e600ec00a93b724e60b6200ac0070006005413182410541000e00186832256001c03982470076103c1c188bb0ada))) (q (q (ReplayFast.packedGroup 6 0x100a2c4c94d283e14540b145578c7e316c93a8589268a19dc0cd85670d2a155a2e6d2df02922b8c0cd45cb855e2dec0b1847510c22ca22e3ce291d2e05b46d8456f834a0abc0b1856f167516fe0a4914c81bb037499b8f2f09c23cc22c4c1451ded161e70d8d9b02da3a122aad29b041616343f741398272004a20dcbcf08362fda29cc2af1f0d095e1578b3a827304e412b81a5085e155477589d702c63df209cc257034a14e44eb8513055e11d45d68139165114e60d2845a84af069415c825702c6144e7688f6b05ee3e347c284e11ef9095e01f81a504ad11e69388479030a3cd426fc2b9099a11d47b7847b1cc111e623c84cd1e6911e615c84751eda11e47b744d585723b6428a8ecc84af0c4422d8f6b09aa236419780b51ab618940db932910ae095a26ad27109aa06147b182b9099a11d47c2847b1cc9135615c8f63099a11d47bb8f8508f312945308a7a88b70ae477c85151da10c4623c826305723d8c26684751e4d09961b093b283c749c47994163855e2d2a01fc163153a058c5a7803f0082058c0f184cd18ae0c443d787491ff631520f1c041034a058c0f183110f661a2c8c08b8283c7058c01f8b8482c700fc0b181e31536099454841e3951e058e020816309a213545a04163807e0c741818041034a058c26f83110c061ea4851845b168227d43b081e302aa52cc526445b8c1e116a26fc03f169a00fc02081a50c42172c5c041638606058c18887a91fe2408c2a78af504ca2bca0b1cb5b169a058c580445b90722d5a01fc03f00250f9602a83e4876f05b471b435989723b52116c52109723f6a003c2f1000d00fe01f8a9d007e2dfc01f8b4f007e06941168b5d16320bd626684210d2108b601f81a5045a13342b78633167d08b65ae803f807e2a3c1ac803f111e165411682f529de2a24a7387c10d16409c25081a5151a28f434993da85eb539c3df87570b2a0694520832529c60bac9eb8aad27b616fa116d4e70f821a2c2ca803f111e0bd40d28a9110c253bc8c08ab10b1e08b455d430d8b1e08b201fc30d16920c3401f84d1168100fe186803f0b2a0694584857b084214e201fc58f061a0bd40d28709168200fc526822d16390c36186835989aa18840d28b57087e313c3ac918116f50c3631094e70f7a1d24a748359034a0c3458a43598b1e539c3e0868b09aa1c240d2856f05ea13b420f86330b2a2cc48b183b7149620bc3e28b1a85eb0bd45a782f506b22b2c5d28c2d165a0c0c003435985ea16541ac8aa3111e2b1c17888370f7619921acc2f506b22bca01fc41f09da1d6c3ac907f007d0d66181859505ea09b45a084d102ae199a17bc85727650bd60d282f505ee0d645758aab1566223c56a82f1084220dc84f435985ea0bdc0d2851305ea2dfc17a82f706b213345ae4359834a0c0c58c842109da1d6c41b8b5c85ef0bd434081a525a60bdc5558ac508b6223c39a8ad485ef06941ac83c509be161a17ac68105ea0bdc2c442f589aa069496985c70ade0c5c17a8a0520562e6c5cc82891739172ea7491b12301144e4aa8bb9171a144c21090c88a7314e42764359834a0d642b78c0f184e21845f345c7834a18842e38aa5154210fc25084eb989e13aa2e3c1a502c60c8c2dfd199157d16260d2858902c62a9c1868a9e8b132b4c1868aac8b0f25542b78b9e89bf0c0c0d2826d09be1aac250856f0e621ccc26690230eba13bc20c877d215a29f226fcc0f09be288a2b7c6ab0942182217ac30302c60c8c2b789a70ba61eec17a8a1c85ef069426a82f7061a2bf42b7c62102c60c8c51789d30cc50c3626a886729cd0bde26a862105ee28545c5830d179d0bdea7387bf0f761f0c36f90070d1a2bb40b1832305ed15562aa8bbb08422fc22aac41f17951546269841f254514fe2178fd08a2b133423a430d861a086413681570dea0b3a289cff121462cf45c644df8432055c16786fd2609056604e8159013d13667628e8f02d23692265d3b7297d05ce7138ed102e636ba264d4510917065496f836a88f30ca405a905d058214f410094f10c2511d623a8a90886710cc2e54475855e2d6220ad2990b6e023c1db948682c70bc41918162875b19e43c742f78ed628420dac15707760bdc2df81b485c35204107945a859b17dc31642c7864a2912132c62109b610fc42841db8b2614b428a851303be0dcc0ed41b58b9a171c2e785510991067e1789490808323bc009c041002606d41968635033e4adc35c85e50bc6099482e82c1215e14f4100936529e23162132cb6502f6098c1328315208a217c17082e30ac208a40aa8b3327b62d8c5a184150ade3de42da878120fe2d4421f9435161909965b2817b057253347948b4316663c9423d84791caa3c8496b87ad1085067e5b28041002606d4196819f21a2437478c817b04ca4b4c599426584ca30cc6228a8117fe317451a8bd30c72167ca5084f3042e42d43a84265885e098c20a8f7908ea348c6908f590916222c1f0861d042e0eb4163419f96ca05ec5998b6316ca010400981b5033e234c1668091214e20bc328890b0c1a533415c85af0c6a099485785e324ea05742358111069601ac29e83690a7e260c795419f96ca010400981b5065a067a245c4150c7230c45f58a750916289a163ca1717fa2ad42be82c689170efc279941888eb30ac6228c430c3a14b423a42cd8082) (ReplayFast.packedGroup 6 0x11142394311822e0454032937686070d1c1c7871706f50bd614291b885b7503c26b80fe858f11d4a0784d10dd905ae0b582c71b1105ae0b581771afd03de07b838b14b90b1e0b88e76857b111424c42858baa176c24b425784ae2a32141c475281e10cc07f4197832e11d206ec88106460372140cedf02d236da116cea7035337140b48ef2827304e43f9419781fe1374a0740ff81fe2ca20bac2d5062d04e61fb83fb1bd504a60698128826f04fc09b4129880a05d2090c30513d5026e04d868081ef0c8c16340dd81ee0e22055c10304ad026e01f8ae70c4e11dc06e813907ea4db495b809b015604840d481a5032e062c0c6828300fa04a48df90571d89065e131942281571a0c01f813901ba189c31f84450c1a02ac96f8497259a270c0c98ee925ed02ae01f863f0c4e4adc222860d2132212423983170459026e01f862702724adc06e809b062e189c09082b906060bd47b8409b8d0600fc3138139256e4db406e863f088a1834536809b0316226c24b86cb25e64bda04dc60d007e1114313863f032e4b7c9a684970326270c20880ab0162101404d92f6832f111415c909902de508400182af16f504e6140819701ba06a40d282b91da23be409c84cf08e906a65608b64832f0a0401f86270c7e1114341860d032e4b7c9a6849713862b742118d58832f1a0c306803f088a0a04313863f032e0cb4237884908e606a411641978d06183401f8627088a037433b81970ac60c42140c0dd007e189c1428121057a0a04196818b062e32ec03e8129234a4d7a140c2bd007e189c142812101ba0ae414082da857b00fc313828502420ae406e82bc85eb0c0c12b82af02062d940d28e0c850b1a0c06e803f0c4e18fc222860d050a4b7c24b92cd1386064c34a92f6850b1a0c306803f088a037431386cb0fc60bd414283118c4e29b431f86770ab2226c490865a85eb0ae415ecae5057a50820cbc03f0c4e065a16dc4cb02e5090e1ce86968253189ca6384968243045c08a920b0241037601f862701ba4db495b8187030a04a434181e305b6235c24b85db04850b6e0f18445092e3fbc0d4c003152d04a601f80dd26da06040c281870c4e4adc09481a911ae125c2ed81e304870c5c32d41e38b1e0bdc73f41a98572189c31f84450c1a125c9d6926f0d4e39fc2df81e30cb505d61d2843481bb037401f862703520cb40c2868302ea235c24b85db062e196c2c78a9904662a320bac683265200fc0d4818503020cb406e86270c7e1114306934d09f2125c1c3815109ee45342398175045a000c5698ab9099e2b5a116c60d27b64ba41b641a98572037401f86270d724bc4994822d262e235c542817d0306209423c81a8846f0bc42b5422d8d0600fc35c92f115ce07b493886270cee158c2ac80dd0c7e111430685bf045a060c7f79099000608dc521422d8c7e189c33b85630c1a16fc222835f08e506a64a6941f048604e206ec0dd065a0ae40d49317062e08b2140c47504ae0a048bb422d86063dc423a825702060a0471641a981ba0cb40c0818502524ca401f82b90c4e18fc222860d269a125c27c926f070e13dc2df81a903c7000c11641a98606132415e8580825300fc57383190606078a06ec03f0c4e0ae409480dd035205f496f8479129a507c15ec47505030abc5b284cf165108b65bd82af283d06a601f86b925e24ca457392710c4e19dc2b1863f150a054488884c126aa0af4492934d06be06a449e8bc309f60a02094c2b9007e189c33b856315ce18fc06e927125e24ca4116864f0b7e04a40be8479283e11d41578aff02ae3a3a094c6b90c4e2a140948daa845b4ca401f8ae725e249c4313822d02fa4b7c23c920d0b0d08b631386b9150a054426082bd0253189c33b85630c7e11149a68497113605441d3892481bb00fc06dc6270e6d00fe020812901b600fc0968a9681b7037411681290026036c17882db060e0d6418889e485b72aa45518aa5153e02cc553422d807e036c1788129045a0cb4543422d80261a0c09480db05d64f6c2908f6b13ae3ea419c8f8481b7036c06ec0130252069422d8a8e81b7036c0098f6b13ae06940948513151e11d426680dd1fb5036e01f80130d06036c7b586510c9e04a4116848b101217342ab422d9ed6275c290822d1f0a145454740db8026069409484d501b6004c09489d71ed606942898a8f08ea13347ce80dd894a2ac417a8b7a81b71a0c00981a502520b6c9ed8f6b045a137c0a281b701b6037226fc4df151d135626a8a8e89933a6c716816d1b6911e606a8695036e05140cd435993d227944f0886113cd0b6e9ed852106b104e607f8aba825300fc09482b90082069409681390b922dea09cc12d1e322dec93882af1e5904a60948013034a0ae476881a508b6058a094c01308f204e401f863f13ae06040bf83e525e21ae409486830b1e15b416d882d29e21a840f687250b9613247c6456d862e04a2264c23714c9122ea5a81810d724bc41f290a924ea11b4a64867703da0da42b4831702ba07740e4856c825311e4094801313ae3dac09c83030d064f6c98b848b0ade137c0b1448b9ee6389426f8103165d11e615c8303007e004c0d2847909162024264448b9d9a13540b14197832e1a542454479807e162419683170b1200fc196832f1ed60ae4181847902c63dc22c4c2b90b9a162406a81b7028a)) (q (ReplayFast.packedGroup 6 0x1dea24cc4450c1a0dea245c32d007e004c3138828890f16b4361804089030bfc3474207890e4b54103854c84d3509c13444798bee186439c400789a2001a239c43d09a213aa22dc4f10a621dd222cc2f32266130a20dc41b0842107c5de43e3a4b21d021efc00511e90bd60a4814505e909661f183df05ad020e0418258886703a49f1443188725272214c59900650f765248a4d07ba2952211d07b2542501a204c57b0811102e3a992e68813024c4298403a5260f6a198c52d0661023622294ce8017002c04641dd801607721fec00b0aa90f5e00585be80ef002c03b404f8016013a04cc00b0131092e005824a876f002c4e143a580161d921cdc00b1ac50e560058a1e8717002c41e437b80161f8a1b6c00b0cb10d9e005904286c3002c9d4435f8016242a006c00b00190d6600587708103002c040431180164d5a174c00b25b50b8600591e881f3002c07c42db80161e6a079c00b01e50b5e00585728557002c2f9428382aa52c203cc0e904e601e2134c273232a39ac3a2425585fe1312124c7970b0508de19288ca84432ee48418b9283ef186c0f641ef89b623aa0f6c59321150716314928f104e47f204ec09f2862019c04e417b8646238a04ed363013a027c12a801d0bbd058e2ca85a11239054e0b18a8e825f019c170403585e600d2093c237116900e609a80388023166400840e585de1b62053c57b144901ee2f8822080a30e4c3f5404795b205ba01cc1f50569004619090508017004400592c91a350046005805106aa00442ad91e1050500462f38533001601449848d5905060714640801107ae47846a240118bce14cc00593df19ae4c5c028835509ea12040b88d2f21d60a7c4ad8fff17b5002e67680110bce01ec1248533180a11dc0f68049024e01140058047007201440178cc31a1a34f46ac813303ee0d1c28884290d0d01ee008805700b61b2c26081ee80230b5c028802f06aa33b405380e508a21b2c0a682ab1ab20e6c09783d10ab60d9c1d8921901b24bcc23b807119ae07c40088cc3007a04cc8a383f8802311dc028922b0022355c69e807b268e0ff464d412f85ae04bc5ee8d1a825f0b5c155826917da3562072cced014e0b5c25c91a5237e11dc0728071076213dc27a91bf20e23564134817a81cb01448388d59073600bc097814d02a6051c6588d29198603940fe86b085af13dc2f3853309ea4c0c0bd8ced1aa2138c6ab41efa44207b40248047008a13dc6ac8d0d1a7a33140f742aba136346a141c4f709ea14ec2f3853300a235446ac8cb108ae13d427b8c1709ea13dc60c42699aae35142728cec84cb2674153425f807e06b2129c05b00aa10da0bdcb6502f63042124c01900ae044a0f7c51110e907b602d8e4483cf49644b681e683c728a4a0141059d7249b40824131a40204c20eec00d26ad07660b48d968347434c4b6822a834337141db8ea682b305649ed8310833300fc0ba41978bca0b5a0bac56512e905ae52c8a4d094a294209bc16b24cd041675c825d04d20412090c4a1169503fe5bd8c0b1829031609b839508623b3a055c0030009026e0368840811b286483081dc80f3204c174403f857200fa03ac1a30342452201fc079013600fc03a912b07ea11dc046817d296a05fc9c680ab058e116a055ce411bee39c40ec8dce811b01e41f2932925e2026c01f807522560484046931711ae0e2c774934b03c610ca046c03f00ea01e404d912b02424b4c902838b029241247b482c71f1d01e604d803f00ea44ac211807912c20e949db835f0dda3cb203cc423013600fc03a912b02424b4c9f983a5088a18f496f92cd207603bc9408495092e01ac02b837f0bca178403c8459033231640b28027081610240f682270ae607242c581dc80f3019403692d3031a05d42ec84371cfd01d603c819702fa00fc062809b271a05fc0aa8121011a067423b80ab14ce01d2055c6ed08ea095c07f80ab04a62a62062c09b007e01e40cb81810ce64e340bf817d02aa0484046847725a609940f780759f2238a47338de91b623e0c3bd83fb00ea031440841ef8dda503c07f82831fae18645d64197807e026c0908079011a0f9499492f1032e19cc1c580d52696048c201419780f2026c090803f011a065c46b8185050a195c18b80cd071644a49024197a5a6481412480ff0b8d023698b81490c1a4124046837a80f3026c01f80790ce604840f7825f032e4edc082425fa5be0db44b0835908a24b4c15541ef813600fc339819525be07ba03cc09b007e01e457380cd04c60c5c11b8f3880f301e404d82da80f3108c0c58121013600fc228844525a64fcc155825f01fe01e2155c477259a40ec24a849700da04bc1b086291dca0e1c15586ed068a36c47c18f8b1ef60f5c38844238242026c01f847303de16ec066842288e7026c09083591389065e12f819700f110ce091843283df026c0f782c70c5d116e7148db11cce07646f44433850a194a07fc4750dda133c07f40ab9f2202ac72042db8d5e069478082db1da5108e18b823706b21b1a1fbced31d2e05a46d843a584be0b1c03c438b8136092416385c6871313447f44121863a04821bdcf69032e3e3a090c12101363e8203cc0791da507be88a8ed280630efc01841ed83da07bc035897286db176c2f485e30bda1114a49435fa6be505c8d28ee486b3056496983108673) (ReplayFast.packedGroup 6 0x2c544d68c35085610641b987ad0b6e13e43c18b6f20b6149a051d44f0dc24f5a03bc01115ce0cbc46c8625004200140128617014615f40ed8b4711e6129403b809d1622024c6e24077802223643128ae70b5a13fc31f80b5135a0f142c78c3500ee1eb41f840a380222b9c19788d90c4a008427f8617016a27f40ed857b139a27bc61a87ad1785022627f8011065e028c04480a4814723dc0518afe814b22dc4f680a3939e00fa044c0210afa004401084ff15ce001446c86250c2e0cbc05188d303b62bea012c01115ce0102010cb63002202d4573812f09fe234c5bd8b4915fa2d5c2668021162630d44ff837311ea0bbc91988370e79008625284cd0ede1d3c851873f0eb247fc9194011802200fc47a8011007e16b425086c30149004601280210022121c5868a5115ee23bc5a8857b0b320bc410e81b480230094010801114b22c545ac88f70b3210841dd840914010046008802501d200842d6863f0112291c58588e50b32069407f936d0c4e1b0c1708445063e2bb413584dd05e21b9428940ff800a2c2425284cd1eba49c477a4089804a108404480ff077602cc52688eb0b3210244fa40ff884215ec52788ed168253640d284a50471022607a8011004a03a42d683f50c7e11dc9b686270d860b84222831f04d609d413b84dd01fe14b42c9808915ea23b417881a50a2503fe210857b11e60f7457d81a505e2069a044c3bb084215ec29688550f061e0482d872103ee0f641b98355117e1772008c025004213fc008812d09f500469fa86af011203fc210857b02422bfc52c821d0b321444a6c80a709e61dfc2668b770dc600445a541218af6108411980b314962bc4597851129b213cc3bf8b370dc6004207fcb1504662c1a044cb5904662cc2012c02116262dec47a8b57004a2d2402084a50ede133435140258b5a1b0c0b58b62804309f404484b904c6008407f8f5a804313fc0a9808901d200842c785ad06f20f1431f802524ee486c8ab865b01d2163c16b8099062a0a5c14c8b0307e2142420c8355095e0484011836a804b13fc0a9827d011203a401085ad0b1e18fc1e282d706f246340d9831516060fc44dc842b0f5a22fc869822b03460094089836f00d640020d9c4ff0b1e0f9c0a9c089004209f401f82b9025e001447488f3119a23ac47b852d09460abc7928f8911823c6a097c03f11e90226044803f11ea022413e80a5800a028e15c803f008223b446688eb11ee13342528538811313fc2c780f527b60bac2d6863f078a0b5c010948504fa0de418a8041231a098c05183f108320d543d68369117e14ec869822b145205ac0028153063e4d142f1927510560a64109402184fa16b427f858f0c7e0f1416b83790d72300c18f832d004204bc05293db05d608ac00d808900fe500c1f8841906aa0da4020815302d72bf45ab88f502ae11820a9c005139a04840d281a7148a05ac52781571d19048646588f7171e23c2058c15308e9029627f86b9065a1abc13e84b900420c7c31285ad0b1e18fc1e282d7042a0f441fa8263045602c403f910d083202945ab8b4901fe48b2052c6af0972029450d89f5245a27da052c6af097202940b58a4d245a293a052c57d0d5e12e42cc876729b21c1c3c0877f03661b6c371823b249650146d182ef024214aa010c4ff0d720cb4601862504fa16b42c7863f078a0b5c1bc8025003a00840e181bf038e147429180a5072a182c3f382aa88c32bf452b88f50f8e27fa1cacc030b1e4dd48c68906814b0ea41bc83c527b6183480682ab28d20c5c2c780a5013211841f8427d8b5a13fc2c7863f078a0b5c48884ff0b5a0de431f827d054f163c04c427d84fa0a9c357427d89fe03d49b6831f0b5a1b0c313858f0c7e0f1416b821527b6111424c860d07e20da413e800315fa2dec5ba8b6d0a9617e48e084f50b3e295a13ec39521520a4c13e42a7a6da0c7c2d686c3078a0a9c886841708320dcc29088f511e6145447b4521834a14cc57e8b7b16ae148459c4533834a14cc57f8b590dce2cea299c1a50a2a2bec59b8b550a430bc494a94a50eb213ba28ac52d03ee1cec2dc44a19196238c47b94dd11990a9e2d684ff0b1e18fc1e282d701ea1b0c313936d0162063c0c3818d0a2a101424e89bd092a17c440b91bf24da12840df814d20020dac153812711e223d446588f3116e23348e086068a2b028c27f4121a52a04845b244ff8a2a13fc5be84f709fe2bf427f8521064208745ab8b7b0bee1acc47a452189fe295a28ac6831e31144e1a087070e061d5c80386ad0b6904be097826684a703a441082aa81eb010c02480f5186a094a288c42107762b2227fc6150d0613ee89580408663164c19841db83b6416c3c1869e89f31634a04439b81de0e6a214c3130851054e266815289ef0cb430f4011a122077c008441592fa00fc46f40e58b2a15f410c928d05de03943bf8414850b12541428445234e459a27ac6f90dee1dcc3a48c6889d711d480144df82ea50da1d5c1a51315017e040805e80d342448f38069121d02a621783ab086a4bac05484fe89bb244c84891e704ea459226dc041115513561ce89b4899707d435844c988f6047a262c293055512c623d84e10961130e13f803e86e305148ee41fd83fa0dc2182c5a921220b5c84686c086030c1c180830511c10f8e10083e289430ec426041318262)))) (q (q (q (ReplayFast.packedGroup 6 0x18f400885af23f20ae4055865108de11ac031811107ae02a4443853d0171039618a80ad807e23ea038c071062a00fc465821704c615f407280ad08320ae42cc88ed119a23dc4738639055e0efc55b85b681cb00fc00888fa815b06cc18a803f0c1a23bc47d80ab08de173490b4071862a00fc45b4015803221ac01f8071015a0ca49e992d31ece239429e90bf11de43348248421002902b6435803f119622dc466845511ed01c6435812e80332ce405693f511d200fc03889ab01ca0f4400c40e58b16182c01f80ad084642bc13181ba815b02b447482b904ae039401f853d20d6045c0b993b728410396056807101ca23a42c5860b03c606ee01f84232956136498b943e81cb306c4fd81f7124d02b60388b310b2227ec60e80e5077653ac6048c1b0c3215f49c9831f25ce22443df8525182e1d5c8f3874d17c501c659981bb09fa01c46148a230d020a2441d8ac5062a09a2038cb3113e615dc038832b11a600641e881cf015a28841448872839f13f435c8c1680e301c42cc8217003215dc278863907764a249eb407194e214c41448a3f01d20c541398019077602cc42c8a6f0f02189c1bd807120fe10c20ddcb31037608ac59d41bb8b2a15dc5988b3b0c3217e42989433252207ec3c187810efe1c4c3a48ff10a064aa48048399028212b43a386d1046607e42ca857709fa13c431c80e5055e0eec15d81bb039e07dc46a4233862a09cc156422b8aee165439685310f95087e268898a843701044c5421586960f3c1a8846a842700fc4c642118756227a056c3bb0842100c42c40a7a9962b84056400f8af61084a6c878120fe16641dd80a720ea131c10d821f0882110c00741db965a314c2668c3e803300640ed42058156121200ccb0711d203a400c831527810066578948316660694598868102ae081400c81b102c239f2102c41f25de133c86d41f7807e25dc14489aa81cb2c1c0f189f30b1e039457841e38b1e27040edc8e9007e2612070c59501c1073630c832305da09b41578c410e020cfa0e3c3bb084228c2013c383004d070e2b4856101a60b6a0dfc76f22aa3fea00bc01704a502a600b80a8837b005c2454079802e01e20dac01703c506ce00b8542835f005c4cd41a7802e0a320d1c01706a5064e00b8a5e8323005c1c54063802e018a0b5c01704c1059600b882a82bf005c41140f5802e2082051c0172695026600b881e80ef005c40d4071802e206202dc017102d016600b87f880af005c24d4055802e01c2024cfa3051e3b7a022d219117100964c98055130a00944c384a30876187402289951316015c4c0835b08422634a2c875d009213ba02bc98b00ae264c02a8985004a261c2518005008a265431f83c50b1e41044b580590a4a516c11e889f0362069476140598b1e1e9c3cf87990eae41fc108896f06be25fc44f947b1311015e4c98055130a00944c384a30bf6015a012c99300aa26142fd9295004a015e4c793ff12d500968958627070608cc013839f299e00948094055932601144ca860d131601544c3844506ce0dcc1c1898f0b2614b40fb905b0f061e3c4b54055808a26544c485ad0c7e11dc30e84a5016600144c083c50b1e4f6c02a898d0d9a0d541f483f1085a026202ac3c50b5a18fc89a900d25160ff2022c643008901260d2889e808b2654958898f0662264a021c0190d0500ce1908a488033006435c831f065a0cbc2d38625002200cc4f880430e0e2c840d2834080871d9c524403385e20c1c5014019807e0064019801100862b9c0028153163a2ca457784a513e20bc42c9821901464ffc58285fb0bf22c6c591928b27b5010e01980110032164c5948a4915de27c42968321075900ce0088b248033005c01f80e9065a234c18a827309160b8c8228011234200141318b1d163e48bc59440178032010c0248017081e20ca00cc0170092010c03b401780ae015401981ad0066006400b815f02d500ce0c9805700aa00cc0db805700aa010c022805900b621c40c840338fa6064c019803f01ea03fe34090d081eb015402d80f5086900ce02b805500b2016c07f8033100221c40d1403381fe00cc00c801702ca068e0c992ca8067015402d843501fe03d420c87d300ae016440288070ffa165417f803281ff015402d843508321f4c0d180ff09ee200440287f708521fd20d1c05500b219fc386419380ae015402c805b0326068c21a80f510e20b540d3867f0fa601549af845e834f015402c805b086a064c0d380570fa621c444980f5207e00fa0d3d1090325068e0c9805700aa51c20c9c3e502d7010c02281930ff5054e009898a828f16544ef403b807613a209ccfe3146e3f1a07fc32b01fd048609a84ca81ff06bc43d835e81c34a343bf81cc815b165ca0e40a5877e170c2e884cf08b10226267906880ef04e462f4027a3ce0ed484882050c5216a4a2280772502051c0388027081e4fb405686ce804f01dc940814723ce4f1c31485a9288a0ed4848820500e210b441891e51ec2038430883cb079a0aac07c8253004e09e44894077a3ce11149e38445089a176c8f390910c5216a4a228025081a472c6f9855f0ffe06f42869468804b17a42ed91e7212216a4a348857078a163420b82d7049e0c12010c4e11ec5004600888d915ce02d42ea86170c4a0084012808900ee23dc5bb8a0105de164c2be82190146) (ReplayFast.packedGroup 6 0x3ac08d86b5026a00f426a86dd01a625e405794be820307e435f810081e30e7435d86b5217613540658d8e815f02bc01c40ed80720794067814904be03c403d80ed048a0f8a078c03903ca033c03d820301e240cc14e803f05360aa2076cda502e23cca03dc03900f602be0a48ae280f7068401c818303ca0a64a1b824d033e0464047948f028603b4149829f01d21a0c32880d104c6092c9fc80b5015e090403d81c90556016410a848d1d71046608c8194834300e40c181e5053250dc14f810103f205b413f876d011e03ac0d0811b1a020cec35e86d70da207cc0e8813b0a1e13f429d8efa8307060c15c803f09bd060e0c18038834300e46db8169230e3b7a0cfc039138a05240ced0491ecd060e0a480cf04bd05b60ec8eb6829f3b8c0b48dba82033ad40b48d92811f35ec0b48e5080d7178c222831080730dac01c937f011d00e61b58371019e44440d0894d0072125402084e1036e4ca4148943f0daa02d4975403986d60dc4067803900d644440d08dff129a4ca42588291080a4baca1f406b86d60dc401c80cf02da44440d08d7b020201ac01f894d04fe11ec09884571c620e8c2588da5052210149754101807205b41b580cf2222068408c806b129a125402084e1036e0a442858da480d706c41b5403986d6033c6c18e0500d606b40c18e47007244440d0406b80d6023e9fc943e80730404047836b019e05b401f8d0f129a09fc35e847b0de204c40ce814f283e4a5401c8e8f162e3a0a0cec101011e06dc1b5419b88f63aaa0a3c3a7097d049602c94bc819b0d1c1c7835c8167033403680b2819b0da42c691350c224b3c06680f9876610b402a40cd86d216341f68ee9226a02cc1d4840e81670da430884f8812b050c96f846905260ba496b4079888a125c24e84b5070d00c60188ae714a100c65b188ef012a00c416281bd15ed00c6477803f012a02cc021862715ee06f41ac832d16ce111403c8b510af22ccc0aa80308167033457b409591de02cc07c86f90eae087431d8599007e1abc0088b210e9a2d4458683bf012a1da45af40f9833e2d42059cb6709fe23bc2bc82ff106a23bc17f803f0c4e18fc37782e11666180459084bb16a102569ed80ab2515003e473800f009a23e447d9085039d013600792b10166003c0e288e7009a025430a8b64812b23bc22286270c7e15ec092849f028e13cc296861b012a51f41b987830efe12743a482cd0c5a17d42fe837b01f2238454a87cf06fa296a0a3c95f184a250a092c3b90b2e02341b9809512be46f43d8872907fe133c4a140958c360252059c3d1085e003c47383b9038a001405992b1024a066c49a4125824a134c26d412586ae3f34252894a81670f4447381c512762d94269853e812b15ec29681ed0e7651f2026c04d001e259c4738597038a15ec04a9399201d0256496804d801e239c0e2857b012a013439791252562250a04ac92f0bee0ee42cb857b024a44dc49487b10e461ca43ab83db0b66149428d837308024b943ea8094801f239c0e283d103c2051c0fb842f11de003c1ad88e90c1a07dc47381c503c2051c47783d1085e003ca2587830e921c4c2cb876306aa18f41dc857b0166189c24c844522ce0ce494183b70b8a2a5445b821908b502ce0f08147038a07dc47388ef07a210bc007822f0335003e4778217040e02cc00792e9124d003e47784cf0af606743f087e5126e351c44f8ae711961444007419d8c1a23bc2cb81c70ebe23bc26784ed033a162c44f88eb067a2b9c909933904ce3d5210bc8ef224a081e974894083ef051c0f088e70772165c0e283d1085e23bc0fb89570c16162c51887510ebe251c44f84cf01121dbc27484ed087224ec24f819d0c4e125c19e8123057d07de2cb82070eae07da103c8ef0ea213c43f887ed0af6227c103877f042e2b9c465894706fa133c007421792761dbc4a342078b2e07de42988c6828f051c0fb41fb81c2231a0a3c1e12886071447388ef028e239c477944b0efe3fc432288fa828f15ec4ac861909ae051a0fbc1b312d1078647381c507a210bc0fb859703c202ac477831b25e253c47a941e183f61a048b089590ec60d540f041fb8cba1a047ea41f791de0f4421788e7038a0d3c4a341ef862a40ec00a41e382aa00520f0c3d1166a50c47ac41cf917a03844a441cb899a24620e2c41d11cd06ee26888ec836722dc070c8f70afa18640dd80e111220c940d988ca8377071429888f10376149430c857d0b2a417c0e581cf02f6418c3df86df0462086447141cf837614b429885250c32071447888f30b22417c8a1807125aa102c3c6831f113e232c103924f0a3d071617581bb0a624ba447841bb83760a940bd847911f106ee32e867b1ece07140dd8301063a43040388f74838b0c7c47c830908f106ee32e867b1076088c29685250afa165417293ef05d623e447991c70f6e227c3d8809102ba1d5c47681c503dd06ce5e388f911c615f430c8891063e273c2be861903f61e0c3a494ed1199066e49c841f069e24ca08bc6990f2e216a072c1e10dae12a2013c027255502ee96f848d24e902e60cd8195019e02ea054c44904f60aaa038c8f7055e2332031c8ed116e13443bb401580320054031886b007d018e038901700c60c540974063862a00fc0318071865a23ea031c07101ca1e542f280910cde06cc18a803f0c1a)) (q (ReplayFast.packedGroup 6 0x1a2c47881a509da133c5a940cb931a001c5b98b6f002253245738b230c4a2d1400284a509a62dbc5b5853b0a5a3f82003cb5f11e2001c7f8898d007e032c18f8323064a2be452993ef29622d4c18a815509a2037c5b840cb909a2d4a003c595000e1eec5a9872d16dd001e83f87a923662dc43ac871f16a61344003863115f22c3c10980c98b1e2702063c1771e0102f60eb8432816f15c41148227034502d610181ff054502be106884a803b007447a402f81c223d2016c17b11f500ae11b88fa805300ac71f8029005a02bc6ca802f053e3e8440a830711dd00be0168029015e36540178dbd016a141420884ab16c902be0578f67005a3c4407480d7276e0a7c14a918d28623e84173912d078502d601680af05363c42057c8ef007e262a054c03f132502763d28248813304c42618c388127024c5fb84cd17e1024e26984cf1859023e89a83690b1a42ac1f883b31b2101be96a806e810b251407088bc80f7188421f8c4f0f52192c2a2854722c501d6008889e80df148c91a851c80d706cc47d405d8062262a027c04f01d2194c2ba9351062a520c8b0805d066a0c7c03a806b011e0102035c06b05a2000c5bf838916ad01ae5b28b6316be2da42988bde80bb03a4329855929061eac10d8075011d013e07486530abe4d4418a948300de024c027853d04c64334a1890491faa22740358efd166a1044772807b00ba2da40a589f880f708fc6dc8a3480bb0174856810880d7013c29e80932092520ca1889c5113a03bc08984510382520c0428980809f01bc9a883150132024c07486530ac215649a883152906027412d807b015206c4978932906e201ac0208925009e1aba054c9c5113a277465e407ba90601ec16884631f7d026607b8fac81274d44a41807b11ea024c001809880f701ec0d8409985a223ba049c8ef00ea041477290cd1ecd023e16887dd1f7d0216a4180e90ca615642af807b05a23efc3ee8463076243f47b0407b81d2194ca41806f26a20c5497894f105ee3eb47ea80f710fe037203ad2f129e23d9a037c0e90ca6156433a406b82fe06c2030c16701cd017e179854e8037006c23340538bb601aa028c36100bd00960088024809f054417a403180620102022c641015100f62c781b4807301640c8401d801e239200dc01b05fe0bec51d401b940e0c4c5db400d80de12d40b240019dd200e40068d83000200fc0578e7d03ca031c14f82991d023a5409e801b181a391c00e80411d1e11dc0fc827f023e1af435d86d70de21b4493182b5071a00f4741813b03a23ab427e93a0807b0344a40401d801a02bc423401b801a02bc73e8039000200fc0f282991d2a0cec74f40018072461c000800d1d1e034412280b7003a2fa2000c00d0072079400d82991d2a0a7c740827f1b0639f40638cd90eda391c099803d00523a0c0dc80011d4e0534027804507ea014475284051d464cf4756809909b101460288391072e3a8c750848901d901460fc80c70052014c280871d034a024c21240458372391c0fc8e7d026600f42eb8ea5008a0e441cb8ea31d4212248b740019c8e3a0c0fc8d831cfa031c099803d005200040288ea5017a08d43d1869b0d0e0e3429b4051837207e41ce804581ca08d473c8e8e8003360c73e80c71c8e04cc01e802907ea000475184051d4a3aac07884c8803700346c18e7d018e079401c876d1c8e00a4022801f0036454408881151d2a01b40a684511d4e01d4030876d1c8e04cc01e85371d4a139c121805108ee0e14751406187ea01840008ea5080a3a8a03ac1f503f23a0c35f8e80808b00346c18e7d018e00e43b68e47005201148a88111022a3a54032814d08a202dc753807503ea3a0c1228e8e80eb018475284531d563a8c271805080c304cc01e839d09ce066c34b4045801a3aac022800d0072482c2328ea101c61db47238e7d007a360c014806113161394752812924323a8c23b838f00e9018601c800d029a39f40f888311d4a13944c540459d5639f475384e31315003601c80cf03ca43fc05a80cf286e01140d48141007201ec1268c0d011e03ac0f28adf019211ec08e86dd0d761c3c066815308fa138c014812902360e4c006806f07664c94065400d81a6303421b843507ea101c030837704b20d141288085038600fc0748293002e03cc006844e819b303406640b5819e01140d4807b0072303406486dd016a03360948494816b033c03d804515be054c168866b10fa21bc05a811881973bec0bc81fc8193023c2588ade808b033ca1b807b007205342088c0d011e03ac09a814f01920ec426084510252046c1a3838f008a11dc08e86b70d761b4c38780cd06ee0f441fa82a0808b033c01c81e508220934022804e819300e4067824d03ca013c0a680c9023612240a340c9819e00e403d8c0d011e50dc064847f15bd032636e81e50822053c1cb83eb005e04d4075803d0196363c31580c916120484001816d15be040421340cb872e00bc09a80eb007a079406583f902421aec0b68101269d046e77381691b7d046613184d881db053437940cf80f600e40678149231501ee08c8371007203b408c92df0532046c03d411981da01ec01c80af0502050c0d48183286e046419d8d8e8307080c913414380f603b401c81430532080c15b414380f602bc08dcb17297d046601c807b01da02bca1b8101011e) (ReplayFast.packedGroup 6 0x18f4027836b0ca21a042d7836c8003013401b82630b5e003c14c8293277a14f431e802f0eda013c328836d0002089424c84be8003001456f93bd0636031411692eb09c60fd46c78e7d000203047284063a3ea0012026c063009a262a031c005034a3b12026c03100dd00de024800e805f2b9c1978286801f003c15c804c801f098c007802f000a00fc0d88211218200dc34083f700c63c0201bc005001e00bc01f81b1215e0c5c0ba8136801f00bc002803f03620584033805d001e098c29e90c123aa40ec313910b016205ca007c067000a00fc02e81b100e2003c01b820512f500de0338005007e017401781b1006e2584966903b27b6215c90b407181520012033c005007e0252031c681000a00fc0d8821109d6087ca07402f857200ba028c63d054e027a017c02f009b001401f81b1042205d475d402f805e001401f81b1042218f413193812862449ca51858f07920204107805106be16ac82f83d313221b2477f402f800a00fc0d8831702c205640b7402d8c7a0e6a012c005145200fc9f9941700fa4d7c07d9479197e0c6c03380fd24da469491e8264800b22dc012804d003224040178931000a248c477892b0fb61f5c44f801115ce245c01688ca809b013401788fa809b001447588f500c6227c008804d11c90126340804e804b227c038804911de23b4473801111f61f3407087d1004901c602488ed11de449447a404991da23bc5bd857d03f625a405380ac805b0c84038402b8d0220ea002c02b000a23da015c8ef08ee02fc03a809c800b001447784a508ee0f7c7ed4005800a0c7c015802d11ee003c4e788cc800b01240428049014223bc23b8945000a251c25280d08093028447784770176036c7b5825d00920ec403a843481b702ec23b80a101b62dec47784a51f51036e47780051e7e14f4824844a81a33cf4477853d20923b74108801119160c6a05dc681014223bc2668fae815b264c008891e814322dc01788ed11f623bc266844711de11dc13188f5000a3d7425288f6812b08440d882b90d023c041638ed2804300847ad408d860e0bc4506407791020bbc1f080d1141e107c50a407184320bbc31d8597083e431c2be87810f16401c36d869d0d1a4674164940507720ef41e0834104e209bc34280a080df1a047b3403380662bba00ec0db0cf90056091819d1dfa3d9c19d931f1f1d003e07c8015002209fc01f88e7002a03e4018800f055e09fc01f82b900e201bc7fd84d30f3241fc00e801501f200c413f803f055e0ae4038806f1ff61e843458551128901c60188ae700e2133c476407187ea23d420f8f7f24d23ca2037c0f904fe00fc475401d877e532c0f192c6801f007413f80f9007e040c482800f11d63fec3d0868b00de154447f406f81f2004400a400f803a09fc07c803f120a040c00a800f002223fa007cae7148a00fc1fa800f00c6240c8928900803b09fc07c803f003a23ba032d00d06c601ba031c4450932189c31e93db0156023424b8c6f012a278a00ec01d00c603e400a9295055e09b431d827f007e17f4a6e88cb15ce0014475861d0876353c08b406384fe04bc07c401d802a03e400882ed0bfa09b4157827f01f200fc00a94dd11962b9c4758ffb0f321ba414587970e32129430e809d003a10fc076401d820e120a00ac27f01f200fc47780ad037609fc07c803f015a23bc30c801529da1e5c7f8806505860acc465864500e217f41d790c5003a018c4734065805a06ec8f74015815a073413f80f9007e02b400a859b0b46232c00e816300c705ac479401d84fe03e401f88e304fe03e401f80ad0b46232c2d088ef11da23ac47381bf061a239200ac27f01f200fc47780ad0202005425288ea802b09fc07c803f015a23bc08092950a4a007400a8afb0a5a241200ac27f01f200fc05688ef0202127c31e801500320574306844500ca018c155827900ed018e03280f9003209fc01f80ad11de040424f80bb06e61494477861911da23cc26885290a2e23c40ef913505822394465802b00c5040630c8ff90f2e23b47f8872c817702ec24a40658032111430680f9002a056c13f803f00e20ae447780ad0c32157432f87bd0e923fe424f8333135e42640f794b50202019421a8f7c803b09fc07c803f00e202b430c863d23ce18a42ae865f0f7a1d247fc885b093e007400a80190c1a111415584930702069a00ed1e704fe03e401f89010d024b4c00e40ad84fe02b407c410384fe03e401f88ee82030b6476840f984fe0ae410881b107e503ce3408fa081db03cc23a82b9042206c4768400f81da003c46840f7809e0c5c0938fa0810b02144a440f3807e23b2078c2f1060e2822076c00f122903ae4f693b9284e276a073c0eb0206114435780e7034a00fc20a81b1094e3bcc8ac81751da103ae22886af034a039c01f81b11c224c040cc8ed081cf4fd41a140e5854a35f2025c6490c9617042e1854900960b3a071c40f06fe03a4247812305d212440be80170146057c2098569222500060008ddc81bf03a426240dd8b4a00fca13883a81a706c401f9393030221aa068c4211365033e0ab8880819b40ac0eb40cb811e03e4855409d89a6072a028c5b100a100ee74f8db702e23e52012c61909a210f46239295176217ec627847300760cec04e400796da2d7c0038b7301960094591841f14a616644fd90c70f12))) (q (q (ReplayFast.packedGroup 6 0x419c34491910031006e1df84cf05fe055c02493cc80332ed40048aec801b2d5c110801e80172644023803b00822d5c0ed801f001a259461f803f009a1614005857f0bfe464412a87a91772428c9828283005500360208b5703b6007c5a4804d00f5002e0038c2717c2002463640079322001c00f8fc30c02002c0068c53009a0c8c021864914f21ea47f89023213a424c02f8bf716ea05ac0ed400d9f86002c003801f006a2dfa005c011003e3f0c02691df0f52428c00c4007803e0134003801f1f8618040058999175600443248b9328be1ea2005c03b000f002c0aa801f0c0219243d490a31fe200340158fc3000e3fc48518991296200fc4b28091065243145ba801b20ba0b040b582010a7a53c4095819480373f0c00ccb57087a0224593400d9f86007c300899917562ee421e80892576134401e8b93174a05ac52287931771002e5ab8991087a007c7e186010c921ea485191d7011213445bf8011164d002689a8009201a00641b48c9d08d90026005800d003600640048567011d00261b484bd0011002e1e2801b201a44d410580b30b52002a00cc029226a4034105802d0a8216a41e2801b0017007c00586410c7e009400c402d805244d41d991408053003400d900d226a082c1b4861107a211441b19235005200b42a0850f007200847e38fb906064b5c2598138807318942d38008805b403489a820b0036026a012c30f05f20bf44f4401ba01a074c89a820b06d2163400d88fd08da17a42248057076a016485583f101b201fc02a8c9d2082438200dd00d03a644d4105810d021e0164065400da01a44d410583690b1a1844006801b04e6074c1ea80b30a8232745358a2b076648c405b8193053e049403e82e680370034222900d226a082c1b48611003611c496f80250c5215041d48494804b0da42228611003611c496f8641226a453c02282ab057a01b413c84f90a3200e200dc641088a403489a820b0c223274314917105550036006802d0036006600c80f2803744d4806861106d2459c0128c9c801b006c222900d226a082c2a083750019006e030900d088a18a41d2801b004a03ca030c63f0042001202dc04d23ed014e0268fa0807b0134268803d006a1eec61740518eaa1ed404b404f8362084477e404d86125262025c15713aa0126827804a80870bcc2d180430f3a1ea42de8648808f003c0024043843a0c9c2d18660807b41fc34480968077003c41f40298126311431b8c32803b0b4c90282dc802b007423b8fdf002a3eb40c2818b031e3bf475793dd1bea2d9401480c3252a018471f803b073a0e841c98fd51fd63f149768f6680773bf409f89c90d2e11740f882b1244e3e3a00ec1231fbe0b447f484e127663f52000c001003900de0008b6680670004162402d8002091a00dc0010035009600092b0804700043024021800219fa00fc00116f900660008318802f20ec007c0010d0500263088064800b0394000c00f000221ac00080050012039c00c4009804600840078001000a0c5406e83370002003c18a800500460374010801f10fa00840078001000a0c5400b810b00121a047d080c71b9d007e000800f062a001401180dd1cd60b7c01082730c7a0b841a485910a6a007c05e855910ba02bc05a80828047008400780ff00010086000800f062a00148538263002e042c0048ba6803f003c00083150f0e14bc10480cc802f003c06480008013000406980048003003c31e800103624ca40168021003e06040c380370c4e013433680250066008c2c78b0307d60fbc00483c7002e03d4222834d2852016a011c001006e06c4008805d005a4bc4a78802308363d4a019c001006e007c0d886eb00422b9c31392f1001e18f49a181e724b209d40a4805301be10ca011c001006e001400f81b10022060401692f129e23d4c0678e8e803f00f40198021000206c40088ae70ce600ec00f8023017100ee019802100024ca434086270d722a1403c88d68067003c027800500024bc49948145014600840d8802d0c7a0dc400780e302fa53c43408ae7007600cc021850716f20fec2f5404380420004340863d001e46a42ac8627028a03a402980df0cb500ee00280010362008434092f10c4e4ca40a280a30c7a003c0be804300a6037c01d4043800a4bc4a788e86804b03540284021804a00049948a7301ee1a0402180010362010497894f10042000401692f129e23d52021c005000206c402080930086133c2698b40807b0004017d2f129e201ba012c00103620094007402d80024ca40d8800f035600960088048800f2dfc2688b568003003c024805d000e00040b0800f01d218f402780250ca200f4055802f008e07a4016404780220014885809315ce098c0f5402f800200140b0805d000e00940088c8b005e1bfa01ec00102c20174008831b19161212017c16100224384217800f009e1944074863d052600b42ce866903b9001e002800102c200bc003805d0022018c131853d277a322c57384bf008e2f441b280ef007a01da031c005000200bc5d3404d809e003a003c001000a003c3408fa100c640ac0b080f1011a0bc418380eb000d00be011800f197e01f49af9213035d00060268263000200bc2d7806701ae0142033c00103ca0012017c00f01d20014340912d28620752000c001001e01740244001809a0004131800f000a) (ReplayFast.packedGroup 4 0xb5404580010029007e00e801b801a0024001801b0082227490c8fbe802f00140048189031a007c62c8016803f00140048189003a1abc1428012803b003c16840058012001400789c4800b0014a28401b81561a0200cc05d15ee001c5b280370032154c43c8b5116d2010417f86a50f52428c43b8b2102d60cc45b0401985fe1a943d4902321460b2c23c8c4a8023001c023803b00d50036007845e8017003c0964005802e0024007832900090026005800912fd002e01d8681009d00261618046800f002c4c8800715ce295c0058991000e0024175801116ae007c0118afd16c62c9c05284cf010e43540284009801e014c00f4007800e2ce4005899116f6002401f800d12ca00fc00f844500b62d5c3d48ff1184223bc5ab84d1218a2dd40138b268013002447a400d96f618645bf400980162644014802b096e12d40748021088a11dc0038b6300322dd4314800d0012357c15582770036007471f9479013222740be8e6e8037065c8fa80f2801b2d5c00f8069001a0bfc00d8025180d006600c8b7e8053002c014802b87aa2dd400f804d16f62d5c00f91f70f523fc45bf859b0e5a2d8a014c00b11ea11145b18b57003e2dfc185803d25560092006c01f23c60032012cb57003e01cc5ff804b172500665b18b57003e134486287bb0902)) (q (ReplayFast.packedGroup 1 0x240068001002600c4001803301e500060078001000a505c7df400d803a0004004800500621a049db8f6680030024002800d0036005c00f80190026) (ReplayFast.packedGroup 0 0x4400380010076002c00c4001805e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26647 : (runProg 6 (evenMask 217) (s26647,get4 s26647 0) p26647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h24 h27 h32 h46 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26647 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4108 u15 15) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z5099 u27 27) u86 86) u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2000,(R Z5737 u112 112),Z2000,Z2000⟩,⟨(R u57 Z2952 57),Z7053,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4642 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R (R Z5294 u112 112) u120 120),Z1299,Z1299⟩,⟨Z2210,(R (R Z6014 u46 46) u110 110),Z2210,Z2210⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7316 u46 46) u110 110),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z440,(R Z4816 u78 78),Z440,Z440⟩,⟨(R u32 Z1511 32),(R (R Z5429 u27 27) u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,Z6394,Z2581,Z2581⟩,⟨Z3614,(R (R Z7487 u64 64) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z734,(R (R (R Z4954 u15 15) u27 27) u91 91),Z734,Z734⟩,⟨Z1805,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2759 53),Z6769,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3827,Z7721,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z5154 u86 86) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,(R Z5780 u124 124),Z2044,Z2044⟩,⟨(R u57 Z3011 57),(R (R (R Z7114 u24 24) u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z281,(R (R Z4739 u15 15) u78 78),Z281,Z281⟩,⟨Z1335,Z5330,Z1335,Z1335⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨Z3375,(R (R Z7373 u46 46) u110 110),Z3375,Z3375⟩⟩,⟨⟨Z523,(R Z4858 u78 78),Z523,Z523⟩,⟨(R u32 Z1555 32),(R (R (R Z5457 u27 27) u91 91) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2663,(R (R Z6489 u24 24) u64 64),Z2663,Z2663⟩,⟨Z3672,(R Z7636 u24 24),Z3672,Z3672⟩⟩,⟨⟨Z771,(R Z5003 u15 15),Z771,Z771⟩,⟨(R u4 Z1838 4),(R Z5551 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R Z6823 u24 24),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3863,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4344 u27 27) u91 91) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1158,(R Z5200 u109 109),Z1158,Z1158⟩,⟨(R u57 Z2100 57),(R (R Z5817 u109 109) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7171 u64 64) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4762 u78 78) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5375 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6214,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3446,(R Z7428 u24 24),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4877 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R (R Z5473 u27 27) u91 91) u109 109),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6646,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3725,(R (R Z7657 u24 24) u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5035 u15 15) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1887 53),Z5657,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2917 57),(R (R Z6870 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3885,(R Z7826 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4520,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5247,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2171,(R (R (R Z5847 u112 112) u120 120) u124 124),Z2171,Z2171⟩,⟨(R Z3233 u64 64),Z7238,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z384,(R Z4797 u78 78),Z384,Z384⟩,⟨Z1495,(R Z5405 u124 124),Z1495,Z1495⟩,⟨Z2459,(R Z6302 u24 24),Z2459,Z2459⟩,⟨Z3534,Z7462,Z3534,Z3534⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4898 u78 78) u120 120) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1743,(R (R (R Z5489 u27 27) u91 91) u112 112),Z1743,Z1743⟩,⟨(R u117 Z2741 117),(R (R Z6708 u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3762,(R (R Z7681 u24 24) u64 64),Z3762,Z3762⟩⟩,⟨⟨(R Z938 u27 27),(R Z5077 u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1954,(R Z5704 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2936 121),Z6964,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4025 u78 78),(R Z7846 u111 111),(R Z4025 u78 78),(R Z4025 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4120 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z5112 u86 86) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2016,Z5755,Z2016,Z2016⟩,⟨(R u57 Z2956 57),(R Z7070 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4662 u112 112) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,(R (R Z5315 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2223,Z6034,Z2223,Z2223⟩,⟨Z3331,(R Z7335 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z464,(R Z4838 u78 78),Z464,Z464⟩,⟨(R u32 Z1515 32),(R (R Z5445 u27 27) u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2608,Z6426,Z2608,Z2608⟩,⟨Z3619,(R Z7506 u24 24),Z3619,Z3619⟩⟩,⟨⟨Z742,(R (R (R (R Z4958 u15 15) u27 27) u91 91) u109 109),Z742,Z742⟩,⟨Z1815,(R Z5525 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2763 53),Z6782,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3831,Z7725,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4298 u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5162 u86 86) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,(R Z5787 u124 124),Z2056,Z2056⟩,⟨(R u121 Z3039 121),(R Z7127 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z310,(R (R (R Z4743 u15 15) u78 78) u109 109),Z310,Z310⟩,⟨Z1339,(R Z5337 u124 124),Z1339,Z1339⟩,⟨Z2258,Z6126,Z2258,Z2258⟩,⟨Z3385,(R Z7391 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z541,(R Z4863 u78 78),Z541,Z541⟩,⟨Z1593,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1593,Z1593⟩,⟨Z2668,(R (R Z6518 u46 46) u110 110),Z2668,Z2668⟩,⟨Z3684,(R (R Z7640 u24 24) u111 111),Z3684,Z3684⟩⟩,⟨⟨(R u32 Z778 32),(R Z5011 u15 15),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1854 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2844 117),(R Z6827 u24 24),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3873,(R (R Z7787 u46 46) u110 110),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4358 u27 27) u91 91) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,(R (R Z5211 u27 27) u91 91),Z1164,Z1164⟩,⟨(R u121 Z2119 121),(R (R Z5821 u109 109) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7190 u24 24),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4766 u78 78) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,(R Z5383 u112 112),Z1469,Z1469⟩,⟨(R Z2320 u46 46),Z6238,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3471,(R Z7432 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4882 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),(R (R (R Z5477 u27 27) u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2725 53),(R Z6662 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3732,(R (R (R Z7663 u24 24) u46 46) u110 110),Z3732,Z3732⟩⟩,⟨⟨Z859,(R (R Z5041 u15 15) u112 112),Z859,Z859⟩,⟨(R u117 Z1907 117),(R Z5673 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3954,(R Z7832 u64 64),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4562 u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5261 u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2182,(R Z5852 u112 112),Z2182,Z2182⟩,⟨Z3242,(R (R Z7279 u46 46) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1499,(R Z5413 u120 120),Z1499,Z1499⟩,⟨(R (R Z2475 u46 46) u64 64),Z6326,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,(R Z7473 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z654,(R (R Z4902 u78 78) u124 124),Z654,Z654⟩,⟨Z1755,(R (R (R Z5493 u27 27) u91 91) u112 112),Z1755,Z1755⟩,⟨(R u117 Z2745 117),Z6732,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3778,(R (R (R Z7686 u24 24) u64 64) u111 111),Z3778,Z3778⟩⟩,⟨⟨Z966,(R (R Z5084 u86 86) u120 120),Z966,Z966⟩,⟨(R Z1971 u110 110),(R Z5717 u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2940 121),(R Z6991 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4032 u78 78),(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4131 u27 27) u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z5130 u86 86) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2026,(R Z5768 u112 112),Z2026,Z2026⟩,⟨(R u121 Z2980 121),(R (R Z7078 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z243,Z4676,Z243,Z243⟩,⟨Z1319,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1319,Z1319⟩,⟨Z2235,(R Z6054 u24 24),Z2235,Z2235⟩,⟨Z3351,(R (R Z7340 u24 24) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z487 u78 78),(R Z4844 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,(R (R Z5449 u27 27) u91 91),Z1519,Z1519⟩,⟨Z2623,(R Z6449 u24 24),Z2623,Z2623⟩,⟨Z3637,(R (R (R Z7563 u46 46) u64 64) u110 110),Z3637,Z3637⟩⟩,⟨⟨Z752,(R (R (R (R Z4962 u15 15) u27 27) u91 91) u120 120),Z752,Z752⟩,⟨(R u4 Z1825 4),(R Z5535 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2806,(R Z6792 u64 64),Z2806,Z2806⟩,⟨Z3837,(R (R Z7731 u64 64) u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4326 u27 27) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u24 24),(R (R Z5171 u86 86) u109 109),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2078 u112 112),(R Z5797 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3075 u64 64),(R (R Z7148 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z322,(R (R (R Z4748 u15 15) u78 78) u124 124),Z322,Z322⟩,⟨(R u32 Z1412 32),(R Z5360 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2267,(R (R Z6154 u46 46) u110 110),Z2267,Z2267⟩,⟨Z3413,(R (R Z7396 u64 64) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z548 4),(R Z4867 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5465 u27 27) u91 91) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2677,Z6578,Z2677,Z2677⟩,⟨Z3707,(R Z7647 u24 24),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5022 u15 15) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1862 68),(R Z5570 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2848 117),(R Z6838 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3877,Z7797,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4394 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1169,(R (R (R Z5215 u27 27) u91 91) u112 112),Z1169,Z1169⟩,⟨Z2136,(R (R Z5833 u109 109) u120 120),Z2136,Z2136⟩,⟨Z3199,(R (R Z7198 u46 46) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z366 68),(R Z4787 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1474,(R (R Z5390 u109 109) u112 112),Z1474,Z1474⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,⟨Z3495,(R (R Z7440 u46 46) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4888 u78 78) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5481 u27 27) u91 91) u109 109) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R (R Z6674 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3738,(R (R Z7672 u24 24) u64 64),Z3738,Z3738⟩⟩,⟨⟨Z888,(R Z5050 u15 15),Z888,Z888⟩,⟨Z1924,(R Z5687 u112 112),Z1924,Z1924⟩,⟨(R u57 Z2928 57),(R Z6883 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z7837 u46 46) u110 110) u111 111),(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z3991 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4590 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1254 57),(R Z5274 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,(R (R Z5869 u120 120) u124 124),Z2186,Z2186⟩,⟨Z3259,(R (R Z7291 u64 64) u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1503 32),(R (R Z5421 u27 27) u91 91),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6338 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3586,(R Z7478 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z660,(R (R Z4930 u15 15) u112 112),Z660,Z660⟩,⟨Z1763,(R (R Z5497 u27 27) u91 91),Z1763,Z1763⟩,⟨(R u117 Z2751 117),Z6740,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3787,(R (R Z7693 u46 46) u110 110),Z3787,Z3787⟩⟩,⟨⟨Z970,(R (R (R Z5091 u27 27) u86 86) u91 91),Z970,Z970⟩,⟨(R Z1975 u110 110),(R Z5721 u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2944 121),(R Z7026 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4039 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4174 u86 86) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z5144 u86 86) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R Z5775 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3000 57),(R Z7107 u24 24),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4714 u120 120),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1326,(R (R (R Z5324 u27 27) u91 91) u124 124),Z1326,Z1326⟩,⟨Z2239,Z6082,Z2239,Z2239⟩,⟨Z3357,(R (R Z7358 u46 46) u110 110),Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R Z4851 u78 78) u109 109),Z493,Z493⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5453 u27 27) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2645,(R Z6474 u24 24),Z2645,Z2645⟩,⟨Z3647,(R (R Z7577 u24 24) u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4975 u15 15) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1833 4),Z5545,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2810 53),(R Z6818 u24 24),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3859,(R Z7756 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4338 u27 27) u91 91) u109 109),Z88,Z88⟩,⟨(R Z1151 u24 24),(R (R Z5177 u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z329,(R (R Z4754 u78 78) u86 86),Z329,Z329⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5369 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6182,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3425,(R Z7422 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4872 u78 78) u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1607 32),(R (R (R Z5469 u27 27) u91 91) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2695,Z6630,Z2695,Z2695⟩,⟨Z3715,(R (R Z7651 u24 24) u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R Z5583 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z6855 u64 64),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩,⟨Z3881,(R (R Z7816 u64 64) u111 111),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4490,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,(R (R (R Z5219 u27 27) u91 91) u124 124),Z1178,Z1178⟩,⟨(R Z2157 u46 46),(R Z5838 u112 112),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3208 u110 110),(R Z7232 u24 24),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4791 u78 78) u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1479,(R Z5401 u112 112),Z1479,Z1479⟩,⟨Z2412,(R (R Z6280 u46 46) u110 110),Z2412,Z2412⟩,⟨Z3527,(R Z7450 u111 111),Z3527,Z3527⟩⟩,⟨⟨(R Z620 u15 15),(R Z4893 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1726,(R (R (R (R Z5485 u27 27) u91 91) u109 109) u124 124),Z1726,Z1726⟩,⟨(R u117 Z2737 117),(R (R Z6694 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3758,(R (R Z7677 u24 24) u64 64),Z3758,Z3758⟩⟩,⟨⟨Z914,(R Z5056 u15 15),Z914,Z914⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6928 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4010 u78 78),(R Z7842 u64 64),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4610 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R (R Z5288 u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5982 u24 24),Z2194,Z2194⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7297,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1507,(R (R Z5425 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3594,(R (R (R Z7483 u46 46) u110 110) u111 111),Z3594,Z3594⟩⟩,⟨⟨Z669,(R (R Z4945 u15 15) u112 112),Z669,Z669⟩,⟨Z1788,(R (R Z5502 u27 27) u91 91),Z1788,Z1788⟩,⟨(R u53 Z2755 53),(R Z6752 u24 24),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3806,(R (R Z7708 u46 46) u110 110),Z3806,Z3806⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R (R Z5095 u27 27) u86 86) u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,(R Z5731 u109 109),Z1984,Z1984⟩,⟨(R u57 Z2948 57),(R Z7036 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4062 u15 15) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4110 u15 15) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R Z5104 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R (R Z5747 u120 120) u124 124),Z2007,Z2007⟩,⟨(R u57 Z2953 57),Z7058,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4650 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1300,(R (R Z5295 u112 112) u124 124),Z1300,Z1300⟩,⟨Z2212,(R (R Z6016 u46 46) u110 110),Z2212,Z2212⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R Z7328 u46 46) u110 110),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4818 u78 78) u109 109),Z459,Z459⟩,⟨(R u32 Z1512 32),(R (R Z5430 u27 27) u91 91),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2582,(R Z6402 u24 24),Z2582,Z2582⟩,⟨Z3615,(R Z7488 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z736,(R (R (R Z4955 u15 15) u27 27) u91 91),Z736,Z736⟩,⟨Z1808,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1808,Z1808⟩,⟨(R u53 Z2760 53),(R (R Z6775 u46 46) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3828,(R Z7722 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4254 u27 27) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z5156 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2050,(R (R Z5783 u120 120) u124 124),Z2050,Z2050⟩,⟨(R u57 Z3013 57),(R (R Z7115 u24 24) u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4740 u15 15) u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1336,Z5331,Z1336,Z1336⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨Z3376,(R (R Z7379 u46 46) u110 110),Z3376,Z3376⟩⟩,⟨⟨Z526,(R Z4859 u78 78),Z526,Z526⟩,⟨(R u32 Z1557 32),(R (R Z5458 u27 27) u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2665,(R (R Z6491 u24 24) u64 64),Z2665,Z2665⟩,⟨Z3675,(R Z7637 u24 24),Z3675,Z3675⟩⟩,⟨⟨Z773,(R (R Z5004 u15 15) u109 109),Z773,Z773⟩,⟨(R u68 Z1848 68),(R Z5552 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z6824 u24 24),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3864,(R (R Z7783 u46 46) u110 110),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4346 u27 27) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1160,(R Z5204 u120 120),Z1160,Z1160⟩,⟨(R u57 Z2102 57),(R (R Z5818 u109 109) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3158,(R Z7172 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4763 u78 78) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,(R Z5379 u124 124),Z1447,Z1447⟩,⟨(R Z2316 u46 46),(R (R Z6218 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3451,(R Z7429 u24 24),Z3451,Z3451⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4878 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R (R Z5474 u27 27) u91 91) u112 112),(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6654,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3727,(R Z7658 u24 24),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5036 u15 15) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1891 53),(R Z5660 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2918 57),(R Z6873 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3886,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4530,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5251 u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2176,(R (R Z5848 u112 112) u120 120),Z2176,Z2176⟩,⟨(R Z3234 u64 64),Z7243,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4799 u27 27) u78 78) u91 91),Z387,Z387⟩,⟨Z1496,(R Z5408 u120 120),Z1496,Z1496⟩,⟨Z2461,Z6306,Z2461,Z2461⟩,⟨Z3536,(R (R Z7464 u46 46) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4899 u78 78) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1744,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u120 120),Z1744,Z1744⟩,⟨(R u117 Z2742 117),(R Z6710 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3763,(R (R (R (R Z7682 u24 24) u46 46) u110 110) u111 111),Z3763,Z3763⟩⟩,⟨⟨(R Z941 u27 27),(R Z5078 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1962,Z5711,Z1962,Z1962⟩,⟨(R u121 Z2937 121),(R Z6976 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4026 u78 78),(R (R Z7847 u64 64) u111 111),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4126 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R Z5113 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2022,(R Z5757 u120 120),Z2022,Z2022⟩,⟨(R u121 Z2977 121),Z7071,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4666 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1311,(R (R Z5316 u27 27) u91 91),Z1311,Z1311⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨Z3337,(R Z7337 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z470,(R (R Z4841 u78 78) u109 109),Z470,Z470⟩,⟨(R u32 Z1516 32),(R (R (R Z5446 u27 27) u91 91) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2610,Z6430,Z2610,Z2610⟩,⟨Z3620,(R Z7510 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z743,(R (R (R (R Z4959 u15 15) u27 27) u91 91) u112 112),Z743,Z743⟩,⟨Z1816,(R Z5528 u120 120),Z1816,Z1816⟩,⟨(R u117 Z2784 117),Z6783,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3832,(R Z7726 u64 64),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4302 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5164 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2057,(R (R Z5789 u109 109) u112 112),Z2057,Z2057⟩,⟨Z3072,(R (R Z7133 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨Z316,(R (R (R Z4744 u15 15) u78 78) u112 112),Z316,Z316⟩,⟨Z1340,Z5339,Z1340,Z1340⟩,⟨Z2263,Z6142,Z2263,Z2263⟩,⟨Z3386,(R (R (R Z7392 u46 46) u110 110) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4864 u78 78) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1594,(R (R Z5462 u27 27) u91 91),Z1594,Z1594⟩,⟨Z2670,Z6526,Z2670,Z2670⟩,⟨Z3689,(R Z7641 u24 24),Z3689,Z3689⟩⟩,⟨⟨(R Z780 u15 15),(R Z5015 u15 15),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1857 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2845 117),(R (R Z6828 u24 24) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3874,(R (R (R Z7791 u46 46) u110 110) u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4362 u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1165,(R (R Z5212 u27 27) u91 91),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R (R Z5822 u109 109) u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7191,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,(R Z5386 u120 120),Z1470,Z1470⟩,⟨Z2321,Z6242,Z2321,Z2321⟩,⟨Z3472,(R (R Z7433 u24 24) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4884 u78 78) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1692 65),(R (R (R Z5478 u27 27) u91 91) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2726 53),Z6666,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3733,(R Z7665 u24 24),Z3733,Z3733⟩⟩,⟨⟨Z864,(R Z5042 u15 15),Z864,Z864⟩,⟨(R u117 Z1909 117),(R Z5676 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2922 57),(R (R Z6879 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z3976 u15 15) u78 78),(R (R Z7833 u46 46) u110 110),(R (R Z3976 u15 15) u78 78),(R (R Z3976 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4566,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R Z2183 u110 110),Z5856,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3244,(R Z7282 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1500,(R Z5414 u120 120),Z1500,Z1500⟩,⟨(R (R Z2477 u46 46) u64 64),Z6330,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,(R (R Z7475 u46 46) u110 110),Z3566,Z3566⟩⟩,⟨⟨Z655,(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),Z655,Z655⟩,⟨Z1760,(R (R Z5494 u27 27) u91 91),Z1760,Z1760⟩,⟨(R u117 Z2747 117),Z6733,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3780,(R (R Z7687 u24 24) u64 64),Z3780,Z3780⟩⟩,⟨⟨(R Z967 u91 91),(R Z5086 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1972 u110 110),(R Z5718 u112 112),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2941 121),(R (R Z7018 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4034 u78 78) u120 120),(R (R (R Z7851 u46 46) u64 64) u110 110),(R (R Z4034 u78 78) u120 120),(R (R Z4034 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R (R Z5131 u86 86) u112 112),Z1018,Z1018⟩,⟨(R Z2027 u111 111),(R Z5769 u112 112),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2981 121),(R Z7081 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z248,(R Z4678 u120 120),Z248,Z248⟩,⟨Z1320,(R (R (R Z5320 u27 27) u91 91) u112 112),Z1320,Z1320⟩,⟨(R Z2236 u111 111),Z6058,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3352,Z7343,Z3352,Z3352⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4845 u78 78) u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1520,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1520,Z1520⟩,⟨Z2634,(R Z6462 u24 24),Z2634,Z2634⟩,⟨Z3641,(R Z7567 u24 24),Z3641,Z3641⟩⟩,⟨⟨(R Z753 u111 111),(R (R (R (R Z4963 u15 15) u27 27) u91 91) u124 124),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1827 4),(R Z5538 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2807 53),(R (R Z6802 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3841,(R Z7732 u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4328 u27 27) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u24 24),(R (R Z5172 u86 86) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5798 u112 112) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3078 u64 64),(R (R Z7159 u46 46) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z323,(R (R Z4749 u15 15) u78 78),Z323,Z323⟩,⟨(R u32 Z1413 32),Z5362,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2268,Z6162,Z2268,Z2268⟩,⟨Z3417,(R Z7397 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4868 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5466 u27 27) u91 91) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2679,(R (R Z6586 u46 46) u110 110),Z2679,Z2679⟩,⟨Z3710,(R (R (R Z7648 u24 24) u46 46) u110 110),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5024 u15 15),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1863 68),(R Z5571 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2880 u64 64),(R (R Z6844 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3878,Z7801,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4398,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R (R Z5216 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2138,(R (R Z5834 u109 109) u120 120),Z2138,Z2138⟩,⟨(R Z3205 u110 110),(R Z7201 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4788 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1475,(R (R Z5393 u109 109) u120 120),Z1475,Z1475⟩,⟨Z2406,Z6270,Z2406,Z2406⟩,⟨Z3498,(R Z7443 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z592 68),(R Z4889 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1706,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1706,Z1706⟩,⟨(R u53 Z2734 53),(R Z6678 u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3739,(R (R (R Z7674 u24 24) u46 46) u110 110),Z3739,Z3739⟩⟩,⟨⟨Z899,(R (R Z5053 u15 15) u120 120),Z899,Z899⟩,⟨Z1928,(R (R Z5689 u112 112) u120 120),Z1928,Z1928⟩,⟨(R u57 Z2929 57),(R Z6889 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R Z7838 u46 46) u110 110),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R (R Z3992 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨Z175,Z4598,Z175,Z175⟩,⟨(R u121 Z1268 121),(R Z5277 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u110 110),Z5954,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3260 u111 111),(R Z7292 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1504 32),(R (R Z5422 u27 27) u91 91),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6342,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3589,(R (R Z7479 u46 46) u110 110),Z3589,Z3589⟩⟩,⟨⟨Z663,(R (R Z4934 u15 15) u124 124),Z663,Z663⟩,⟨Z1765,(R (R Z5498 u27 27) u91 91),Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R (R Z6744 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3789,(R Z7694 u111 111),Z3789,Z3789⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5092 u27 27) u86 86) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u110 110),Z5724,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2945 121),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4178 u86 86) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),(R Z5148 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2032,(R Z5776 u124 124),Z2032,Z2032⟩,⟨(R u57 Z3001 57),(R Z7108 u24 24),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4722 u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1328,(R (R Z5325 u27 27) u91 91),Z1328,Z1328⟩,⟨(R Z2240 u111 111),(R (R Z6086 u46 46) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3359,(R Z7359 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4852 u78 78) u112 112),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5454 u27 27) u91 91),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2660,(R (R (R Z6478 u24 24) u46 46) u110 110),Z2660,Z2660⟩,⟨Z3649,(R Z7626 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R Z757 u111 111),(R Z4991 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1834 4),(R Z5547 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R Z6819 u24 24),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3860,(R (R Z7759 u46 46) u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4341 u27 27) u91 91) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1153 u24 24),(R (R Z5188 u86 86) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u57 Z2086 57),(R Z5808 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7167 u46 46) u110 110) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z330,(R (R Z4756 u78 78) u86 86),Z330,Z330⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5370 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6186 u24 24),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3427,(R Z7423 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4873 u78 78) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1612 32),(R (R (R Z5470 u27 27) u91 91) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6634,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3716,(R Z7654 u24 24),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1879 53),Z5654,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2885 u24 24) u64 64),(R (R Z6859 u46 46) u110 110),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩,⟨Z3882,(R Z7817 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4498 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,(R (R Z5220 u27 27) u91 91),Z1179,Z1179⟩,⟨(R Z2159 u46 46),(R (R Z5839 u112 112) u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3209 u110 110),(R (R (R Z7234 u24 24) u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4792 u78 78) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1481,(R Z5402 u112 112),Z1481,Z1481⟩,⟨Z2413,Z6286,Z2413,Z2413⟩,⟨Z3528,(R Z7452 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z637,(R (R Z4894 u78 78) u120 120),Z637,Z637⟩,⟨Z1729,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1729,Z1729⟩,⟨(R u117 Z2738 117),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3759,(R (R (R Z7678 u24 24) u46 46) u110 110),Z3759,Z3759⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5058 u27 27) u86 86) u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1948 u46 46),(R Z5695 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6934 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4011 u78 78),(R (R (R Z7843 u46 46) u110 110) u111 111),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4626 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R Z5289 u109 109) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6002,Z2196,Z2196⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7301,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4812 u27 27) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1508,(R (R Z5426 u27 27) u91 91),Z1508,Z1508⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3595,(R (R Z7484 u46 46) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4948 u15 15) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1789,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1789,Z1789⟩,⟨(R u53 Z2756 53),(R (R Z6760 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3809,(R Z7711 u64 64),Z3809,Z3809⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5096 u27 27) u86 86) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,(R Z5732 u112 112),Z1986,Z1986⟩,⟨(R u57 Z2949 57),Z7038,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R (R Z4064 u15 15) u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4116 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R Z5105 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R Z5748 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2954 57),(R (R Z7064 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4656 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R Z5297 u112 112),Z1302,Z1302⟩,⟨Z2217,Z6022,Z2217,Z2217⟩,⟨Z3317,(R Z7333 u24 24),Z3317,Z3317⟩⟩,⟨⟨Z461,(R (R Z4822 u78 78) u120 120),Z461,Z461⟩,⟨(R u32 Z1513 32),(R (R Z5443 u27 27) u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2602,Z6418,Z2602,Z2602⟩,⟨Z3616,(R Z7501 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z737,(R (R (R Z4956 u15 15) u27 27) u91 91),Z737,Z737⟩,⟨Z1813,(R (R Z5508 u27 27) u91 91),Z1813,Z1813⟩,⟨(R u53 Z2761 53),(R Z6778 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3829,(R (R Z7723 u46 46) u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4274,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z5157 u86 86) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,(R Z5784 u120 120),Z2052,Z2052⟩,⟨(R u121 Z3036 121),Z7118,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4741 u15 15) u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1337,(R Z5332 u109 109),Z1337,Z1337⟩,⟨Z2248,Z6118,Z2248,Z2248⟩,⟨Z3382,(R (R Z7384 u46 46) u110 110),Z3382,Z3382⟩⟩,⟨⟨Z532,(R (R Z4861 u78 78) u112 112),Z532,Z532⟩,⟨(R u32 Z1562 32),(R (R Z5459 u27 27) u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2666,Z6510,Z2666,Z2666⟩,⟨Z3677,(R Z7638 u24 24),Z3677,Z3677⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z5005 u15 15) u112 112),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1851 68),(R Z5555 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R (R (R Z6825 u24 24) u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3866,Z7785,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4350 u27 27) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1161,(R (R Z5208 u27 27) u91 91),Z1161,Z1161⟩,⟨(R u121 Z2112 121),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7173,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1453,Z5381,Z1453,Z1453⟩,⟨(R Z2318 u46 46),(R Z6222 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3469,(R (R (R Z7430 u24 24) u46 46) u110 110),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1659,(R (R Z5475 u27 27) u91 91),Z1659,Z1659⟩,⟨(R u53 Z2721 53),(R (R Z6658 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3729,(R (R Z7659 u24 24) u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5037 u15 15) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),Z5662,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2919 57),(R (R Z6874 u46 46) u110 110),(R u57 Z2919 57),(R u57 Z2919 57)⟩,⟨Z3930,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4538 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5259,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2177,(R (R Z5849 u112 112) u120 120),Z2177,Z2177⟩,⟨(R Z3235 u64 64),(R (R Z7244 u46 46) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1497,(R Z5409 u124 124),Z1497,Z1497⟩,⟨Z2463,Z6318,Z2463,Z2463⟩,⟨Z3538,Z7466,Z3538,Z3538⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4900 u78 78) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1746,(R (R (R (R Z5491 u27 27) u91 91) u112 112) u124 124),Z1746,Z1746⟩,⟨(R u117 Z2743 117),(R Z6719 u24 24),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3775,(R (R (R Z7683 u24 24) u46 46) u110 110),Z3775,Z3775⟩⟩,⟨⟨Z956,(R Z5079 u86 86),Z956,Z956⟩,⟨Z1963,(R Z5713 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2938 121),(R (R (R Z6978 u24 24) u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4027 u78 78),(R Z7848 u64 64),(R Z4027 u78 78),(R Z4027 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4129 u27 27) u86 86) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R Z5114 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2024 u111 111),(R (R Z5764 u109 109) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2978 121),Z7072,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z225,(R Z4670 u112 112),Z225,Z225⟩,⟨Z1315,(R (R Z5317 u27 27) u91 91),Z1315,Z1315⟩,⟨Z2225,Z6042,Z2225,Z2225⟩,⟨Z3339,(R Z7338 u24 24),Z3339,Z3339⟩⟩,⟨⟨Z476,(R (R Z4842 u78 78) u112 112),Z476,Z476⟩,⟨Z1517,(R (R (R Z5447 u27 27) u91 91) u112 112),Z1517,Z1517⟩,⟨Z2611,(R (R Z6434 u46 46) u110 110),Z2611,Z2611⟩,⟨Z3633,(R (R Z7518 u46 46) u110 110),Z3633,Z3633⟩⟩,⟨⟨Z745,(R (R (R Z4960 u15 15) u27 27) u91 91),Z745,Z745⟩,⟨Z1818,Z5531,Z1818,Z1818⟩,⟨(R u117 Z2785 117),Z6787,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3833,(R (R (R Z7727 u46 46) u110 110) u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4314 u27 27) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1082,Z1082⟩,⟨Z2060,(R (R Z5792 u109 109) u120 120),Z2060,Z2060⟩,⟨(R Z3073 u64 64),(R Z7134 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z317,(R (R Z4745 u15 15) u78 78),Z317,Z317⟩,⟨Z1394,(R Z5355 u109 109),Z1394,Z1394⟩,⟨Z2264,Z6146,Z2264,Z2264⟩,⟨Z3390,(R (R Z7393 u46 46) u110 110),Z3390,Z3390⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4865 u78 78) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1595,(R (R Z5463 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2671,Z6550,Z2671,Z2671⟩,⟨Z3691,(R (R Z7642 u24 24) u64 64),Z3691,Z3691⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5017 u15 15) u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1859 68),(R Z5565 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2846 117),Z6829,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3875,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4366 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1166,(R (R Z5213 u27 27) u91 91),Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z5823 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3183 u46 46),Z7196,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,(R Z5387 u124 124),Z1471,Z1471⟩,⟨Z2402,(R Z6246 u24 24),Z2402,Z2402⟩,⟨Z3475,Z7434,Z3475,Z3475⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1694 65),(R (R Z5479 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),(R Z6669 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,(R (R Z7666 u24 24) u64 64),Z3735,Z3735⟩⟩,⟨⟨Z882,(R (R Z5044 u15 15) u124 124),Z882,Z882⟩,⟨(R u117 Z1913 117),(R (R Z5680 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2926 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R (R Z3989 u27 27) u78 78) u91 91),(R Z7834 u111 111),(R (R (R Z3989 u27 27) u78 78) u91 91),(R (R (R Z3989 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4574 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2184 u110 110),(R Z5859 u120 120),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3246,(R Z7286 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1501 32),(R (R Z5419 u27 27) u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6334 u46 46) u110 110),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,(R Z7476 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z657,(R (R (R Z4918 u15 15) u86 86) u124 124),Z657,Z657⟩,⟨Z1761,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1761,Z1761⟩,⟨(R u117 Z2748 117),(R Z6736 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3782,Z7688,Z3782,Z3782⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5088 u27 27) u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,Z5719,Z1973,Z1973⟩,⟨(R u121 Z2942 121),(R Z7021 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4037 u78 78) u124 124),(R (R Z7852 u64 64) u111 111),(R (R Z4037 u78 78) u124 124),(R (R Z4037 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4161 u86 86) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5134 u86 86) u120 120),Z1023,Z1023⟩,⟨(R Z2028 u111 111),(R (R Z5770 u112 112) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2982 121),(R Z7083 u24 24),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z249,(R Z4682 u124 124),Z249,Z249⟩,⟨Z1322,(R (R Z5322 u27 27) u91 91),Z1322,Z1322⟩,⟨(R Z2237 u111 111),Z6074,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3353,(R (R Z7349 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4846 u78 78) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1533,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1533,Z1533⟩,⟨Z2635,(R Z6466 u24 24),Z2635,Z2635⟩,⟨Z3642,(R (R (R Z7574 u24 24) u46 46) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R Z4964 u15 15) u27 27) u91 91),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1828 4),Z5542,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2808 53),(R Z6805 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3854,(R (R Z7737 u46 46) u110 110),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4330 u27 27) u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R (R Z5174 u86 86) u112 112) u120 120),Z1129,Z1129⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5800 u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z327,(R (R Z4752 u78 78) u86 86),Z327,Z327⟩,⟨(R Z1418 u27 27),(R Z5366 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2270,Z6170,Z2270,Z2270⟩,⟨Z3422,(R (R Z7407 u46 46) u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4869 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5467 u27 27) u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2680,Z6602,Z2680,Z2680⟩,⟨Z3712,(R (R Z7649 u24 24) u111 111),Z3712,Z3712⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5026 u15 15) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1864 68),(R Z5573 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z6845 u111 111),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩,⟨Z3879,(R Z7807 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4406 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,(R (R Z5217 u27 27) u91 91),Z1176,Z1176⟩,⟨Z2140,(R (R Z5836 u109 109) u124 124),Z2140,Z2140⟩,⟨Z3206,(R Z7227 u24 24),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z371 68),(R Z4789 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1476,(R Z5396 u109 109),Z1476,Z1476⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,⟨Z3501,Z7448,Z3501,Z3501⟩⟩,⟨⟨Z599,(R (R Z4890 u78 78) u120 120),Z599,Z599⟩,⟨Z1712,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3741,(R (R Z7675 u24 24) u111 111),Z3741,Z3741⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5054 u15 15) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1931,(R Z5691 u112 112),Z1931,Z1931⟩,⟨(R u121 Z2930 121),(R (R Z6897 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z3994 u78 78),(R (R (R Z7839 u46 46) u64 64) u110 110),(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4604,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R Z5278 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u110 110),Z5974,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3261 u111 111),(R Z7295 u24 24),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1505,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6346 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3591,(R Z7480 u111 111),Z3591,Z3591⟩⟩,⟨⟨Z664,(R (R (R Z4937 u15 15) u27 27) u91 91),Z664,Z664⟩,⟨Z1782,(R (R (R Z5499 u27 27) u91 91) u120 120),Z1782,Z1782⟩,⟨Z2753,(R Z6747 u64 64),Z2753,Z2753⟩,⟨Z3801,(R Z7696 u64 64),Z3801,Z3801⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,(R (R Z5725 u109 109) u112 112),Z1977,Z1977⟩,⟨Z2946,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2946,Z2946⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4182 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z5149 u86 86) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2033,Z5778,Z2033,Z2033⟩,⟨(R u57 Z3002 57),(R Z7109 u24 24),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4735 u15 15) u78 78),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1330,(R (R Z5326 u27 27) u91 91),Z1330,Z1330⟩,⟨(R Z2241 u111 111),Z6094,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3372,(R Z7361 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4855 u78 78) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5455 u27 27) u91 91),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2661,(R (R Z6482 u24 24) u111 111),Z2661,Z2661⟩,⟨Z3651,(R Z7633 u24 24),Z3651,Z3651⟩⟩,⟨⟨Z758,(R (R Z4995 u15 15) u112 112),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5548 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z6820 u24 24),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,(R Z7760 u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4342 u27 27) u91 91) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1156,(R (R Z5193 u27 27) u91 91),Z1156,Z1156⟩,⟨(R u57 Z2089 57),(R (R Z5811 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7168 u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z332,(R (R (R Z4760 u78 78) u86 86) u109 109),Z332,Z332⟩,⟨(R (R Z1444 u91 91) u124 124),Z5373,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2292 u124 124),Z6206,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3428,(R Z7424 u24 24),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z563 4),(R Z4875 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1618 32),(R (R Z5471 u27 27) u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6638 u46 46) u110 110),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3718,(R Z7655 u24 24),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1883 53),(R Z5655 u109 109),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u57 Z2914 57),(R Z6862 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3883,(R (R Z7819 u46 46) u110 110),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4502 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,(R (R Z5221 u27 27) u91 91),Z1180,Z1180⟩,⟨Z2164,(R (R Z5843 u112 112) u120 120),Z2164,Z2164⟩,⟨Z3211,(R Z7236 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4795 u78 78) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1485,Z5403,Z1485,Z1485⟩,⟨Z2415,Z6294,Z2415,Z2415⟩,⟨Z3530,Z7456,Z3530,Z3530⟩⟩,⟨⟨Z639,(R (R Z4895 u78 78) u124 124),Z639,Z639⟩,⟨Z1734,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1734,Z1734⟩,⟨(R u117 Z2739 117),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3760,(R (R Z7679 u24 24) u111 111),Z3760,Z3760⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5073 u27 27) u86 86) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1949 u46 46),(R Z5699 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2934 121),(R (R Z6942 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z4016 u78 78),(R (R Z7844 u46 46) u110 110),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4634 u109 109) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R Z5291 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,Z6006,Z2198,Z2198⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7303 u46 46) u110 110),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4814 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1509,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1509,Z1509⟩,⟨Z2560,Z6382,Z2560,Z2560⟩,⟨Z3596,(R (R (R Z7485 u46 46) u64 64) u110 110),Z3596,Z3596⟩⟩,⟨⟨Z732,(R (R Z4949 u15 15) u124 124),Z732,Z732⟩,⟨Z1790,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1790,Z1790⟩,⟨(R u53 Z2757 53),Z6764,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3823,(R (R Z7719 u46 46) u110 110),Z3823,Z3823⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,(R Z5733 u112 112),Z1995,Z1995⟩,⟨(R u57 Z2950 57),Z7042,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4068 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4118 u15 15),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z5111 u86 86) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2013,(R Z5749 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2955 57),(R Z7067 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4658 u112 112) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1305,(R (R Z5313 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2219,Z6030,Z2219,Z2219⟩,⟨Z3323,(R Z7334 u24 24),Z3323,Z3323⟩⟩,⟨⟨Z462,(R Z4824 u78 78),Z462,Z462⟩,⟨(R u32 Z1514 32),(R (R Z5444 u27 27) u91 91),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2607,Z6422,Z2607,Z2607⟩,⟨Z3617,(R Z7502 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z739,(R (R (R Z4957 u15 15) u27 27) u91 91),Z739,Z739⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R Z6781 u24 24),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3830,(R Z7724 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4290,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5158 u86 86) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2053,(R Z5785 u120 120),Z2053,Z2053⟩,⟨(R u121 Z3037 121),(R (R Z7124 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4742 u15 15) u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1338,(R Z5336 u120 120),Z1338,Z1338⟩,⟨Z2254,(R Z6122 u24 24),Z2254,Z2254⟩,⟨Z3384,(R (R Z7388 u46 46) u110 110),Z3384,Z3384⟩⟩,⟨⟨(R Z540 u91 91),(R Z4862 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1568,(R (R (R Z5460 u27 27) u91 91) u120 120),Z1568,Z1568⟩,⟨Z2667,Z6514,Z2667,Z2667⟩,⟨Z3683,(R (R (R Z7639 u24 24) u46 46) u110 110),Z3683,Z3683⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z5009 u15 15) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1853 68),Z5558,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),(R (R Z6826 u24 24) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3868,(R Z7786 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4354 u27 27) u91 91) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1163,(R (R Z5210 u27 27) u91 91),Z1163,Z1163⟩,⟨(R u121 Z2117 121),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3180 u64 64),(R (R Z7184 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4765 u78 78) u86 86) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1464,(R Z5382 u109 109),Z1464,Z1464⟩,⟨(R Z2319 u46 46),Z6226,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3470,(R (R Z7431 u24 24) u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R (R Z5476 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2724 53),(R Z6661 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3730,(R Z7661 u24 24),Z3730,Z3730⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5040 u15 15) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),(R Z5669 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),(R Z6877 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3950,(R (R Z7831 u64 64) u111 111),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4542 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5260 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2178,(R (R Z5850 u112 112) u124 124),Z2178,Z2178⟩,⟨Z3237,(R Z7247 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1498,(R (R Z5412 u120 120) u124 124),Z1498,Z1498⟩,⟨Z2472,Z6322,Z2472,Z2472⟩,⟨Z3540,(R (R Z7470 u46 46) u110 110),Z3540,Z3540⟩⟩,⟨⟨Z653,(R (R Z4901 u78 78) u124 124),Z653,Z653⟩,⟨Z1749,(R (R (R Z5492 u27 27) u91 91) u112 112),Z1749,Z1749⟩,⟨(R u117 Z2744 117),(R (R Z6727 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3776,(R (R (R (R Z7684 u24 24) u46 46) u64 64) u110 110),Z3776,Z3776⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5080 u86 86) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,Z5716,Z1966,Z1966⟩,⟨(R u121 Z2939 121),(R (R Z6981 u24 24) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4028 u78 78),(R (R (R Z7849 u46 46) u110 110) u111 111),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4130 u27 27) u86 86) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5127 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2025 u111 111),(R Z5767 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2979 121),Z7076,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z228,Z4674,Z228,Z228⟩,⟨Z1317,(R (R Z5318 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2230,Z6046,Z2230,Z2230⟩,⟨Z3341,(R (R (R Z7339 u24 24) u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨Z482,(R Z4843 u78 78),Z482,Z482⟩,⟨Z1518,(R (R Z5448 u27 27) u91 91),Z1518,Z1518⟩,⟨Z2613,Z6442,Z2613,Z2613⟩,⟨Z3635,(R Z7556 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z748,(R (R (R Z4961 u15 15) u27 27) u91 91),Z748,Z748⟩,⟨(R u4 Z1822 4),Z5533,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),(R (R Z6789 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3835,(R (R (R Z7729 u46 46) u64 64) u110 110),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4322 u27 27) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1093,Z1093⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5795 u109 109),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R Z3074 u64 64),(R Z7136 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z321,(R (R Z4746 u15 15) u78 78),Z321,Z321⟩,⟨(R u32 Z1407 32),(R Z5356 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2265,Z6150,Z2265,Z2265⟩,⟨Z3412,(R (R (R Z7394 u46 46) u64 64) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z546,(R Z4866 u78 78),Z546,Z546⟩,⟨Z1599,(R (R Z5464 u27 27) u91 91),Z1599,Z1599⟩,⟨Z2675,(R (R Z6554 u46 46) u110 110),Z2675,Z2675⟩,⟨Z3696,(R Z7646 u24 24),Z3696,Z3696⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5021 u15 15) u109 109),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1860 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2847 117),(R (R Z6835 u46 46) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3876,(R (R Z7795 u64 64) u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4367 u27 27) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1167,(R (R (R Z5214 u27 27) u91 91) u109 109),Z1167,Z1167⟩,⟨(R Z2131 u109 109),(R (R (R Z5832 u109 109) u120 120) u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3197,Z7197,Z3197,Z3197⟩⟩,⟨⟨(R u68 Z365 68),(R Z4785 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1472,Z5389,Z1472,Z1472⟩,⟨Z2403,Z6250,Z2403,Z2403⟩,⟨Z3489,Z7439,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4887 u78 78) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1700 65),(R (R Z5480 u27 27) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R (R Z6673 u46 46) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R Z7667 u24 24),Z3737,Z3737⟩⟩,⟨⟨Z885,(R (R Z5048 u15 15) u124 124),Z885,Z885⟩,⟨(R Z1919 u109 109),(R (R Z5683 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2927 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R (R Z3990 u27 27) u78 78) u91 91),(R Z7836 u64 64),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4578 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),Z5268,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u110 110),(R Z5864 u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3258 u111 111),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4806 u27 27) u78 78) u91 91) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1502 32),(R (R Z5420 u27 27) u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6336 u46 46) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z7477,Z3570,Z3570⟩⟩,⟨⟨Z658,(R (R (R Z4922 u15 15) u27 27) u91 91),Z658,Z658⟩,⟨Z1762,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1762,Z1762⟩,⟨(R u117 Z2749 117),Z6738,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3784,Z7692,Z3784,Z3784⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5090 u27 27) u86 86) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u110 110),Z5720,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z7023 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1027 53),(R (R Z5141 u86 86) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2029 u111 111),Z5774,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2999,(R (R Z7091 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨Z250,(R Z4698 u124 124),Z250,Z250⟩,⟨Z1325,(R (R (R Z5323 u27 27) u91 91) u120 120),Z1325,Z1325⟩,⟨(R Z2238 u111 111),Z6078,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3355,(R Z7352 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z492 u78 78),(R Z4849 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R Z5452 u27 27) u91 91),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2639,(R Z6470 u24 24),Z2639,Z2639⟩,⟨Z3644,(R Z7576 u24 24),Z3644,Z3644⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4972 u15 15) u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1831 4),(R Z5544 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2809 53),(R (R Z6814 u46 46) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3858,(R (R Z7755 u46 46) u110 110),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4334 u27 27) u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,(R (R Z5176 u86 86) u112 112),Z1146,Z1146⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5801 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7163 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z328,(R (R (R (R Z4753 u27 27) u78 78) u86 86) u91 91),Z328,Z328⟩,⟨(R (R Z1441 u91 91) u96 96),Z5368,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2272,Z6174,Z2272,Z2272⟩,⟨Z3424,(R (R Z7419 u46 46) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z555 4),(R Z4870 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5468 u27 27) u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2681,(R (R Z6614 u46 46) u110 110),Z2681,Z2681⟩,⟨Z3713,(R Z7650 u24 24),Z3713,Z3713⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5028 u15 15),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1871,(R Z5582 u120 120),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z6852 u46 46) u110 110),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩,⟨Z3880,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4414,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,(R (R (R Z5218 u27 27) u91 91) u120 120),Z1177,Z1177⟩,⟨Z2151,(R Z5837 u109 109),Z2151,Z2151⟩,⟨(R Z3207 u110 110),(R Z7230 u24 24),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4790 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1478,(R (R Z5399 u112 112) u120 120),Z1478,Z1478⟩,⟨Z2409,(R (R Z6278 u46 46) u110 110),Z2409,Z2409⟩,⟨Z3505,(R (R Z7449 u46 46) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z609,(R (R Z4891 u78 78) u124 124),Z609,Z609⟩,⟨Z1720,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u120 120),Z1720,Z1720⟩,⟨(R u53 Z2736 53),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3756,(R Z7676 u24 24),Z3756,Z3756⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5055 u15 15) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1937,(R Z5692 u112 112),Z1937,Z1937⟩,⟨(R u121 Z2931 121),(R Z6920 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4009 u78 78),(R (R Z7841 u64 64) u111 111),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4606 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R (R Z5285 u109 109) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R Z3263 u111 111),Z7296,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1506,(R (R (R Z5424 u27 27) u91 91) u112 112),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6350,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3593,(R Z7482 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z666,(R Z4942 u15 15),Z666,Z666⟩,⟨Z1787,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2754 53),Z6749,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3803,(R (R Z7701 u46 46) u110 110),Z3803,Z3803⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z5094 u27 27) u86 86) u91 91) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,(R (R Z5728 u109 109) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2947 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4194 u27 27) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1039 53),(R (R Z5153 u86 86) u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2038,(R Z5779 u120 120),Z2038,Z2038⟩,⟨(R u57 Z3010 57),(R Z7112 u24 24),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R (R Z4736 u15 15) u27 27) u78 78) u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1331,Z5328,Z1331,Z1331⟩,⟨Z2242,Z6102,Z2242,Z2242⟩,⟨Z3373,(R (R Z7366 u46 46) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4856 u78 78) u124 124),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1553,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1553,Z1553⟩,⟨Z2662,(R Z6486 u24 24),Z2662,Z2662⟩,⟨Z3671,(R Z7635 u24 24),Z3671,Z3671⟩⟩,⟨⟨(R u32 Z770 32),(R Z4997 u15 15),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1837 4),Z5550,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z6821 u24 24),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3862,(R (R Z7764 u46 46) u110 110),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4343 u27 27) u91 91) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1157,Z5198,Z1157,Z1157⟩,⟨(R u57 Z2095 57),(R Z5813 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z334,(R (R (R Z4761 u78 78) u86 86) u112 112),Z334,Z334⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5374 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6210,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3430,(R Z7425 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R Z5472 u27 27) u91 91),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z6642 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3719,(R (R (R Z7656 u24 24) u46 46) u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5034 u15 15) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),(R Z5656 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),(R (R Z6865 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3884,(R Z7822 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4506,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,(R Z5228 u112 112),Z1181,Z1181⟩,⟨Z2166,(R (R Z5844 u112 112) u124 124),Z2166,Z2166⟩,⟨(R Z3232 u64 64),(R (R Z7237 u24 24) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4796 u78 78) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1487,(R Z5404 u120 120),Z1487,Z1487⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨Z3531,(R (R Z7457 u46 46) u110 110),Z3531,Z3531⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4896 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1738,(R (R (R Z5488 u27 27) u91 91) u112 112),Z1738,Z1738⟩,⟨(R u117 Z2740 117),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3761,(R Z7680 u24 24),Z3761,Z3761⟩⟩,⟨⟨Z917,(R Z5074 u86 86),Z917,Z917⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u121 Z2935 121),(R Z6945 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4021 u78 78) u112 112),(R (R (R Z7845 u46 46) u64 64) u110 110),(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4638 u109 109) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,(R Z5293 u112 112),Z1288,Z1288⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7306 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z436,(R Z4815 u78 78),Z436,Z436⟩,⟨Z1510,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1510,Z1510⟩,⟨Z2576,(R (R Z6386 u46 46) u110 110),Z2576,Z2576⟩,⟨Z3613,(R Z7486 u111 111),Z3613,Z3613⟩⟩,⟨⟨Z733,(R (R (R Z4952 u15 15) u27 27) u91 91),Z733,Z733⟩,⟨Z1802,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1802,Z1802⟩,⟨(R u53 Z2758 53),Z6768,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3826,(R Z7720 u111 111),Z3826,Z3826⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z5098 u27 27) u86 86) u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,(R (R Z5734 u112 112) u120 120),Z1998,Z1998⟩,⟨(R u57 Z2951 57),(R (R Z7049 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4082 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26647 ok26647)
