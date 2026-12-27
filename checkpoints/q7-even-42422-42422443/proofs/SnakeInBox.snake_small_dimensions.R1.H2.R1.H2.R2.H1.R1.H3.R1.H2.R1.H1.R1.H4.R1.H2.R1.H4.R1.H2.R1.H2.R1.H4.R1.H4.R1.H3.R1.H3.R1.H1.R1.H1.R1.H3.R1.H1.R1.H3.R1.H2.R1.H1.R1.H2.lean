import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 120960239009872) (lf 90117)) (node (lf 12013854883) (lf 113257751363612) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 126451891093558) (lf 1646665) (lf 1646665)) (node (lf 1859755) (lf 140753059471464) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 116553869918215) (lf 8560136023695180660784) (lf 1646737)) (node (lf 33538393350181) (lf 86867861782558) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 1026938369496318038) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007253) (lf 972865489972428814) (lf 2007253) (lf 2007253))) (node (node (lf 14026940557) (lf 112159112134710) (lf 8560262142076933308496) (lf 14026940557)) (node (lf 93091568025198314593222676) (lf 139646433181740) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 124809334915092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 999902481301864468) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 1026907583170199580) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 1144013269854765108) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 828759095103651888) (lf 827491) (lf 827491)) (node (lf 3522869) (lf 1153025968546758682) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3391851) (lf 8560081973902582349860) (lf 1597575)) (node (lf 1026919682362613892) (lf 125351037190172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270277) (lf 112156629221452) (lf 14564270277) (lf 14564270277)) (node (lf 1958063) (lf 972865489838211084) (lf 1958063) (lf 1958063))) (node (node (lf 13624270987) (lf 810734803405406238) (lf 140752253747248) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 918833285130780716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 126451891093600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 6936804512115580141582) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161207443) (lf 112159112495180) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 810743598491795502) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976631447) (lf 124809469149206) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 972865490509299734) (lf 3178773) (lf 3178773))) (node (node (lf 1279055281468424204) (lf 139646432804892) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 175926021652528) (lf 963869282344288308) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705543946405) (lf 1022424879901212728) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195205) (lf 122056932065318) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3506553) (lf 8560081975002093977638) (lf 1105927)) (node (lf 1384489) (lf 1026907583170314270) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 963883575995449422) (lf 13893197963) (lf 13893197963)) (node (lf 130857454665904) (lf 7231952416195958210572) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1171471) (lf 116553870049287) (lf 1153029269094957112) (lf 1171471)) (node (lf 7010555477762724118670) (lf 8053506092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916739) (lf 1022421578413490188) (lf 14295916739) (lf 14295916739)) (node (lf 17181868252) (lf 720658413683654676) (lf 17181868252) (lf 17181868252))) (node (node (lf 954846693886673028) (lf 117655797940229) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416614552) (lf 918829989548884014) (lf 12416614552) (lf 12416614552)) (node (lf 53332287332425) (lf 124807724400708) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 990893083158052886) (lf 3375389) (lf 3375389))) (node (node (lf 105014166282391) (lf 954862082686615580) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342723) (lf 112156629106742) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 120958896332860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457359) (lf 882806692772347960) (lf 3457359) (lf 3457359)))) (node (node (node (lf 335889) (lf 86870478536732) (lf 1044957170481561638) (lf 335889)) (node (lf 12416524453) (lf 1026907583170396190) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 963886876543598676) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 140752387670028) (lf 2007219) (lf 2007219))) (node (node (lf 7600842263877932630150) (lf 95666438078510) (lf 999907981544439868) (lf 7600842263877932630150)) (node (lf 3691405347) (lf 1144027563506122796) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785941) (lf 1022421578547707918) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310257855) (lf 6789140490831622602772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1253401) (lf 126452763656294) (lf 1253401) (lf 1253401)) (node (lf 104466222497946) (lf 1026916379263713326) (lf 104466222497946) (lf 104466222497946)) (node (lf 1558312547387064346) (lf 124809335046180) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260711) (lf 120957017735194) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 8053506076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98530627489893313900199942) (lf 117654187327542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 124809469542470) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3277145) (lf 140750106132540) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 122060287508568) (lf 286731)) (node (lf 55528357437477) (lf 116554675683356) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028807) (lf 8412643151291691417676) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 6789068428839538032652) (lf 7315693613) (lf 7315693613))) (node (node (lf 7379454317793767374980) (lf 9060483100) (lf 1153025970023153712) (lf 7379454317793767374980)) (node (lf 59926403915789) (lf 86869472444446) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 8486529212276024311894) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443416757) (lf 990882087504740366) (lf 16443416757) (lf 16443416757))) (node (node (lf 7674638256168252850316) (lf 9060483126) (lf 122060556402776) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 139646433230892) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 124805308399638) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260681) (lf 990906277163565076) (lf 3260681) (lf 3260681))) (node (node (lf 50029725442067) (lf 95660598984732) (lf 50029725442067) (lf 50029725442067)) (node (lf 17114325167) (lf 9371864822732938641460) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 1022421580829409328) (lf 1876195) (lf 1876195)) (node (lf 3522871) (lf 140752387784730) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7231952429390097743908) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 126450683084828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1026932871938179148) (lf 15638143177) (lf 15638143177)) (node (lf 17114718415) (lf 140748226920460) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 86870479028254) (lf 7010609525898806263864) (lf 1155085)) (node (lf 105015240155307) (lf 98962489376812) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 1144040757646000230) (lf 14027448521) (lf 14027448521)) (node (lf 66527500640313) (lf 999902480899211278) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 113258623926350) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 963865983540707374) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068439) (lf 1022413882771505178) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293461) (lf 6936723451720333836310) (lf 3293461) (lf 3293461))) (node (node (lf 17044242358287) (lf 927837185984806940) (lf 17044242358287) (lf 17044242358287)) (node (lf 13356277955) (lf 98962489688116) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 972878682836893752) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 846773497706807344) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3416479) (lf 990893084231794726) (lf 581639)) (node (lf 7046766631) (lf 7527055295275178770462) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 963883578008715342) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 7010609501709550452748) (lf 958547) (lf 958547))) (node (node (lf 43433863667727) (lf 125353251864620) (lf 999917876880801848) (lf 43433863667727)) (node (lf 8781505959783715618958) (lf 112156226453548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 124809334849548) (lf 1744981) (lf 1744981)) (node (lf 16376365244) (lf 792721505279934484) (lf 16376365244) (lf 16376365244))) (node (node (lf 47832447049751) (lf 126450683084805) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819341491) (lf 927837187193028654) (lf 12819341491) (lf 12819341491)) (node (lf 66526963769369) (lf 15235514528) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 999903580947726358) (lf 3522845) (lf 3522845))) (node (node (lf 122608365609119) (lf 1026919677798285340) (lf 122608365609119) (lf 122608365609119)) (node (lf 117111747322053) (lf 1144026463994478646) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 1044959920737026108) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 120958628397112) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598057) (lf 9060057116) (lf 7674674293757002055728) (lf 598057)) (node (lf 15637881001) (lf 918821191845249054) (lf 15637881001) (lf 15637881001)) (node (lf 990904631520952460) (lf 116556286345300) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 6124994650483552600078) (lf 1859795) (lf 1859795))) (node (node (lf 1140973581) (lf 98964972421172) (lf 7969930296323065118788) (lf 1140973581)) (node (lf 12148170899) (lf 1026937269984591916) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 124809469083662) (lf 121510599237781) (lf 121510599237781)) (node (lf 1153061708313116862) (lf 1153011674492731412) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3825410069) (lf 139646433427461) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 1035923578652721198) (lf 4094074925) (lf 4094074925)) (node (lf 14832795852) (lf 1022413883576811558) (lf 14832795852) (lf 14832795852)) (node (lf 3391789) (lf 990883187821690906) (lf 3391789) (lf 3391789))) (node (node (lf 88521290481808) (lf 112156226453532) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768159698950) (lf 6443188278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893003) (lf 124809469624400) (lf 893003) (lf 893003)) (node (lf 3391835) (lf 140750240350270) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 17181671584) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1144030862041055260) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 954875277631717452) (lf 5973352521) (lf 5973352521)) (node (lf 7449927759) (lf 747685508469276684) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812062219) (lf 126452897726492) (lf 999907980739133488) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 810743593928343596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131406606491791) (lf 126450683084890) (lf 131406606491791) (lf 131406606491791)) (node (lf 8121147479) (lf 999890386271125518) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 8926462006) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 126451891093548) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1022418280549646358) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195149) (lf 140752387735572) (lf 3195149) (lf 3195149))) (node (node (lf 10671579283) (lf 113254932512796) (lf 10671579283) (lf 10671579283)) (node (lf 4228358201) (lf 927840487338524724) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 1022435874480783408) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 855774099891798052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 106501) (lf 3506547) (lf 7010609514903689986084) (lf 106501)) (node (lf 96218610196643) (lf 1144039658134208540) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107537483) (lf 1026932873280389196) (lf 6107537483) (lf 6107537483)) (node (lf 17248936145) (lf 990882087370522636) (lf 17248936145) (lf 17248936145))) (node (node (lf 80999653353768227677749252) (lf 95666437472300) (lf 999902483717783608) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 1144013269854748716) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 1022401787203895308) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543862660726840) (lf 1153029266276384782) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 83418980732527781374738436) (lf 116557293027412) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 1035923578652377134) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 124805576917028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927))) (node (node (lf 1288063580369010710) (lf 95663954444316) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 14161600707) (lf 98964100350004) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260743) (lf 936845490254381104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3441023) (lf 7010609516003201613862) (lf 1630343)) (node (lf 3825606697) (lf 9371729702649489375262) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 1144027563506270286) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 990896381021896716) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590043142) (lf 139646903238700) (lf 140752253812792) (lf 81605370723245044590043142)) (node (lf 3288719401) (lf 112158239719468) (lf 3288719401) (lf 3288719401)) (node (lf 48933972254741) (lf 1022398488803180558) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884832141374) (lf 882793497827508244) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118207768879251) (lf 9060679776) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685041819) (lf 954858784957300782) (lf 12685041819) (lf 12685041819)) (node (lf 119311441764505) (lf 1022408385884373028) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195173) (lf 1044957169407819798) (lf 3195173) (lf 3195173))) (node (node (lf 122606218076303) (lf 112155286749212) (lf 122606218076303) (lf 122606218076303)) (node (lf 7822338331541218279556) (lf 113257751363638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 1022425980218163268) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539285) (lf 855787294031331388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1384583) (lf 98964972404764) (lf 1153022671488221232) (lf 1384583)) (node (lf 3154468899) (lf 7896161313535881281566) (lf 3154468899) (lf 3154468899)) (node (lf 12322920481182758551622) (lf 116556286394452) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2007157) (lf 720660612304289806) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 98964972765236) (lf 8560262135479863541828) (lf 5435957261)) (node (lf 33538930286629) (lf 117653784674348) (lf 33538930286629) (lf 33538930286629)) (node (lf 134705007206597) (lf 124805308383252) (lf 134705007206597) (lf 134705007206597)) (node (lf 3195139) (lf 999895884231999508) (lf 3195139) (lf 3195139))) (node (node (lf 10805780631) (lf 810734797835190300) (lf 10805780631) (lf 10805780631)) (node (lf 1548469) (lf 1035923579860729902) (lf 1548469) (lf 1548469)) (node (lf 140202699514015) (lf 1022421580158320678) (lf 140202699514015) (lf 140202699514015)) (node (lf 3359023) (lf 1153018271965249562) (lf 3359023) (lf 3359023))) (node (node (lf 88521290481808) (lf 112158239719452) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486173379) (lf 139646433181750) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 1044959922616074328) (lf 909355) (lf 909355)) (node (lf 3539291) (lf 122058945331268) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 6936768495413189017636) (lf 1597573)) (node (lf 810740302977712260) (lf 1035945568885194780) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14027399367) (lf 9371900864724097204300) (lf 14027399367) (lf 14027399367)) (node (lf 7449731119) (lf 855771899526365196) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 9060679708) (lf 990910677089189936) (lf 11476770955)) (node (lf 34637904994343) (lf 1035923578652311596) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125265038) (lf 1144040757645852762) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523800631) (lf 7969786151448175050766) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 139647037456438) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7822230230848925761582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1022425977131155478) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 792721505414152214) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025429) (lf 6442811420) (lf 33537051025429) (lf 33537051025429)) (node (lf 1441185969646010416) (lf 954862083492184116) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076771388835266596) (lf 140752723509296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 846768000148668454) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3408249) (lf 6789194543922755797030) (lf 1155205)) (node (lf 8486285992611741450374) (lf 810734797835304990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 954876377143345230) (lf 13893214411) (lf 13893214411)) (node (lf 15638077617) (lf 990888684440387596) (lf 15638077617) (lf 15638077617))) (node (node (lf 79174300680324) (lf 112159112134700) (lf 999903583229427768) (lf 79174300680324)) (node (lf 96218744414351) (lf 6040240172) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022413881831981068) (lf 6107619411) (lf 6107619411)) (node (lf 17248985309) (lf 122060555796494) (lf 17248985309) (lf 17248985309))) (node (node (lf 117108257235091) (lf 116557159006292) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639529) (lf 7896125293534955274286) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 124806919094328) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 8560081966206000955414) (lf 3162395) (lf 3162395))) (node (node (lf 88521357615247) (lf 1144009971319816220) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926090784102505085681668) (lf 9371981916323250487348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 882808887701962812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440973) (lf 1044931881311469616) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598023) (lf 113258623778823) (lf 1153025969352065062) (lf 598023)) (node (lf 11879653543) (lf 810734802398773278) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 963886874530332756) (lf 121509793849485) (lf 121509793849485)) (node (lf 111830139851395718072385586) (lf 990906276626694156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 113810124955787) (lf 95666571755566) (lf 999903583497863228) (lf 113810124955787)) (node (lf 11879702673) (lf 113256140750892) (lf 11879702673) (lf 11879702673)) (node (lf 121510599237843) (lf 1022408384407977998) (lf 121510599237843) (lf 121510599237843)) (node (lf 141304358953151) (lf 122056529313812) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7895918115861830975622) (lf 125353252028516) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819194011) (lf 963865984212058158) (lf 12819194011) (lf 12819194011)) (node (lf 977398781112287384) (lf 1022420480512458788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326245) (lf 846764701211131930) (lf 3326245) (lf 3326245))) (node (node (lf 122608365592727) (lf 6040240156) (lf 122608365592727) (lf 122608365592727)) (node (lf 8412670172896167501956) (lf 1035944469373550646) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 1044959921273897028) (lf 15638257865) (lf 15638257865)) (node (lf 3490135) (lf 972880884343177276) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384581) (lf 9060139036) (lf 7674692308155511570480) (lf 1384581)) (node (lf 11745452171) (lf 954849990474891294) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300615) (lf 1144030862041350228) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852564565) (lf 828750301896310798) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879456911) (lf 98964972961844) (lf 990910678565584966) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1144031961552699436) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 846758100450377748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 990893083023835156) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 954849988058529820) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 963869282075590708) (lf 8523341879) (lf 8523341879)) (node (lf 139652943691934) (lf 1022435873809694758) (lf 139652943691934) (lf 139652943691934)) (node (lf 3309873) (lf 1153022670011826202) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 113255738097692) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 139646433230902) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 17181728988) (lf 1958115) (lf 1958115)) (node (lf 3440993) (lf 120959567921222) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3391845) (lf 122059750637648) (lf 90119)) (node (lf 12013887651) (lf 1144027563506122780) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 1144040757645852726) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 720654015100207116) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 117656804573212) (lf 1153024870511509552) (lf 1384601)) (node (lf 26941055082509) (lf 1144001175227154462) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 1035945568885276758) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007221) (lf 120957017636878) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 116557158711350) (lf 122060556337232) (lf 11879587985)) (node (lf 101716973740197) (lf 125351037239340) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 124809469132820) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 990896381558767636) (lf 3178761) (lf 3178761))) (node (node (lf 7969822190145161576596) (lf 1035914782559158300) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 7896125296833490157620) (lf 69823216672799) (lf 69823216672799)) (node (lf 843875) (lf 1022418282294476848) (lf 843875) (lf 843875)) (node (lf 3408183) (lf 990899680496353306) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1153018272636338212) (lf 1204363)) (node (lf 1368103) (lf 126450683035676) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1035940071327088716) (lf 15638012101) (lf 15638012101)) (node (lf 17114718439) (lf 120957017620492) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476885643) (lf 918821194462494750) (lf 1044957171152650288) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 954862082686615596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396576851988690042896) (lf 139646433427552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783959) (lf 990893082621181966) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 9371756733043346669614) (lf 34638441930775) (lf 34638441930775)) (node (lf 118211661586583) (lf 1044959918186889238) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 120957017702422) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 810743593928343580) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175925887434800) (lf 963869282746941492) (lf 175925887434800) (lf 175925887434800)) (node (lf 1099005867797004484) (lf 1022431476971077688) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3227973) (lf 1044926383753330726) (lf 3227973) (lf 3227973)))) (node (node (node (lf 122887) (lf 3539321) (lf 1153018272770555942) (lf 122887)) (node (lf 2751782949) (lf 86869472018462) (lf 2751782949) (lf 2751782949)) (node (lf 927853687049044106) (lf 963883576398102606) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753461969072) (lf 990893082486964236) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 25840603766799) (lf 117656670355500) (lf 990900782021263416) (lf 25840603766799)) (node (lf 8781505959783715651750) (lf 139646432886828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1022425976460066828) (lf 14295916691) (lf 14295916691)) (node (lf 17181868220) (lf 720660612706942996) (lf 17181868220) (lf 17181868220))) (node (node (lf 954862087049461892) (lf 117655797940231) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716906541208) (lf 9371864819434403758126) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769429) (lf 124807858618438) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391773) (lf 1153022669743390742) (lf 3391773) (lf 3391773))) (node (node (lf 122606352326807) (lf 963869282075574300) (lf 122606352326807) (lf 122606352326807)) (node (lf 117111747289283) (lf 1026932871938015286) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 124809335242812) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490127) (lf 891813892027105336) (lf 3490127) (lf 3490127)))) (node (node (node (lf 598033) (lf 2953019397) (lf 140752387883046) (lf 598033)) (node (lf 15637749925) (lf 86869472100382) (lf 15637749925) (lf 15637749925)) (node (lf 990906280989769924) (lf 9371909876321398472788) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023651) (lf 7305577264003856629774) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581174406) (lf 1144009971790233646) (lf 8560181067388035842110) (lf 7600842271574581174406)) (node (lf 3691405331) (lf 963886874261880876) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 1022425976594284558) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153061708850118878) (lf 6936714443421567451156) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1677910037) (lf 1144040757645852677) (lf 1677910037) (lf 1677910037)) (node (lf 103366039781530) (lf 95665565417518) (lf 103366039781530) (lf 103366039781530)) (node (lf 1558312547386998810) (lf 124809469263908) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309863) (lf 122056529362970) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104910) (lf 139646432886812) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 1026938369496236086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909421) (lf 1044959921408114758) (lf 909421) (lf 909421)) (node (lf 3293529) (lf 972881983854805054) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 140751985180760) (lf 548875)) (node (lf 55528894341157) (lf 1026937269984591900) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 8486430127586663841868) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 720658413146783756) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 125353251864604) (lf 7305793455477668479024) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 1144001175227203614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439694991) (lf 1026938370838528086) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023543) (lf 1153011674090078222) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 125353251864630) (lf 1044956074325377112) (lf 1204243)) (node (lf 101716973625493) (lf 1035953265466703916) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022407285433204758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3293449) (lf 990910675210141716) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442059) (lf 98959536521244) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325151) (lf 7896134304032744914996) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 1022424879364341808) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 792723705108496420) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597587) (lf 3359091) (lf 990893084097576996) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 8053850140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 1035940071327137868) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 6789140486433576091660) (lf 17114718383) (lf 17114718383))) (node (node (lf 24740957921293) (lf 86870479077406) (lf 7231970454783723536440) (lf 24740957921293)) (node (lf 97318524510351) (lf 1026919677798285356) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 1022395190134030348) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466164312) (lf 990896381156114446) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190542357) (lf 1035941170838618117) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 95663551856686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1022418280818081818) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326229) (lf 7305658333195195957270) (lf 3326229) (lf 3326229))) (node (node (lf 34636696870935) (lf 954858784151683100) (lf 34636696870935) (lf 34636696870935)) (node (lf 13624713411) (lf 98964100300852) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 120958627897400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 855780696961564720) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171591) (lf 3359103) (lf 999900283486535718) (lf 1171591)) (node (lf 3288670245) (lf 7822203200455068467230) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 113256140849230) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 7969840193544191967244) (lf 958515) (lf 958515))) (node (node (lf 81604190059559036492267526) (lf 126450682658821) (lf 1153040264211398712) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 112156629106732) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 124809469067276) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 828750302298963988) (lf 2089087) (lf 2089087))) (node (node (lf 84022336846697872777953286) (lf 126452763508832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819341483) (lf 8486430111093989425198) (lf 12819341483) (lf 12819341483)) (node (lf 103971162662587912732344344) (lf 15235530912) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3490079) (lf 1153025968278323222) (lf 3490079) (lf 3490079))) (node (node (lf 105014032031895) (lf 1035926877187244060) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840344261) (lf 954876376337989686) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 140750105632828) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391829) (lf 122058140024888) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605869320014184452) (lf 95666437472284) (lf 990893084902883376) (lf 79791760605869320014184452)) (node (lf 8560118009301034123428) (lf 9371864810638310735902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 990906280989720716) (lf 1144030862041104468) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859763) (lf 7305586271203111387150) (lf 1859763) (lf 1859763))) (node (node (lf 3288473615) (lf 918833288956182580) (lf 990906280384790596) (lf 3288473615)) (node (lf 1466531) (lf 1035944469373550636) (lf 1466531) (lf 1466531)) (node (lf 134704738771141) (lf 1044959917650018318) (lf 134704738771141) (lf 134704738771141)) (node (lf 1148553160883421374) (lf 6789194534027151147028) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 5972893717) (lf 139646903238776) (lf 5972893717) (lf 5972893717)) (node (lf 4094074909) (lf 95665565466670) (lf 4094074909) (lf 4094074909)) (node (lf 140202699579599) (lf 1022418281623388198) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440941) (lf 6936768489915630878746) (lf 3440941) (lf 3440941))) (node (node (lf 88521290481808) (lf 112156629106716) (lf 88521290481808) (lf 88521290481808)) (node (lf 118211393167559) (lf 125351037190198) (lf 118211393167559) (lf 118211393167559)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971)) (node (lf 3440987) (lf 891820489096872004) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 127558248300648) (lf 1138821)) (node (lf 99517145063587) (lf 117653784674332) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047094345) (lf 8412670172889455689804) (lf 7047094345) (lf 7047094345)) (node (lf 7449927727) (lf 792721504743063564) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885902347) (lf 8053293061) (lf 8560181059691454447664) (lf 2885902347)) (node (lf 90673421238059478307602444) (lf 954858784151683116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 8053850202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147447) (lf 1153012773601722382) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 8053506055) (lf 5570256915) (lf 5570256915)) (node (lf 134702322458773) (lf 1144040757645852716) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 846759199962005526) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 720660612841160726) (lf 3244301) (lf 3244301))) (node (node (lf 10671579275) (lf 116553870049308) (lf 10671579275) (lf 10671579275)) (node (lf 4228358193) (lf 9371873829932193398836) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 124809335144496) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 120957286219812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 3539315) (lf 7969840206738331500580) (lf 172037)) (node (lf 127005338443943) (lf 126451891093532) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 9371972922318135263308) (lf 6107553867) (lf 6107553867)) (node (lf 17248936113) (lf 990883186882166796) (lf 17248936113) (lf 17248936113))) (node (node (lf 81000833945388945089052676) (lf 98959536521221) (lf 8560136028093227171896) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 113254932594732) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 124805308317708) (lf 1728595) (lf 1728595)) (node (lf 13872496542763149099064) (lf 990900779202691086) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 83418980840614172431630340) (lf 1026937272199315540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 95665565122606) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 124805711134758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 6936768487716607623190) (lf 3277079) (lf 3277079))) (node (node (lf 1288063580369010702) (lf 1026916379263352860) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8338874188302428700867) (lf 1144013269855109172) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 140749837197368) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 972874287273410608) (lf 3293511) (lf 3293511)))) (node (node (node (lf 139271) (lf 3473791) (lf 8560136018197622521894) (lf 139271)) (node (lf 7046832169) (lf 810734797969588254) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1026933972792016974) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1153025967607234572) (lf 974899) (lf 974899))) (node (node (lf 113810124972175) (lf 139647037456428) (lf 1044957171689521208) (lf 113810124972175)) (node (lf 3288719377) (lf 1144026463994478636) (lf 3288719377) (lf 3288719377)) (node (lf 12544308436063486623812) (lf 1022399588314824718) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884832075838) (lf 936836693356052500) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 118208171548823) (lf 139646433230855) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684976283) (lf 954858786567913518) (lf 12684976283) (lf 12684976283)) (node (lf 119311374647496) (lf 1022413883442593828) (lf 119311374647496) (lf 119311374647496)) (node (lf 3227941) (lf 140752387751958) (lf 3227941) (lf 3227941))) (node (node (lf 122608365592731) (lf 113254932594716) (lf 122608365592731) (lf 122608365592731)) (node (lf 8412634141899923931268) (lf 116554273030198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196222757367775272) (lf 1022431477776384068) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3408215) (lf 882808891795603516) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646727) (lf 98959536390151) (lf 7010609521500759752752) (lf 1646727)) (node (lf 3154468875) (lf 954849988461625374) (lf 3154468875) (lf 3154468875)) (node (lf 12322785372643846045710) (lf 1144030862041153620) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8121131109) (lf 990876589946519566) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219409) (lf 1026919680013271092) (lf 1153040265016705092) (lf 5436219409)) (node (lf 33538930286613) (lf 117654187327532) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 1022407285298987028) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 1153018271562596372) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 86865042718748) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 1144009971320422446) (lf 1564735) (lf 1564735)) (node (lf 139652943757518) (lf 1022424878693253158) (lf 139652943757518) (lf 139652943757518)) (node (lf 3408175) (lf 6936804518712649908250) (lf 3408175) (lf 3408175))) (node (node (lf 10805772432) (lf 1144026463994478620) (lf 10805772432) (lf 10805772432)) (node (lf 127008023044291) (lf 125351037239350) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 140752723837016) (lf 811083) (lf 811083)) (node (lf 3318163) (lf 1044942876427747396) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 7010555471708161441828) (lf 1138823)) (node (lf 1026913085091496068) (lf 117655797940252) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270279) (lf 963882476886474828) (lf 14564270279) (lf 14564270279)) (node (lf 1958119) (lf 882793497290637324) (lf 1958119) (lf 1958119))) (node (node (lf 13624254603) (lf 139646903238684) (lf 999917876343930928) (lf 13624254603)) (node (lf 26941189316623) (lf 95665565057068) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 139646433427546) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798679) (lf 990888684574605326) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1026932874152804428) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7896017207143898185774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022431474689376278) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 828750302433181718) (lf 3244303) (lf 3244303))) (node (node (lf 33537051025421) (lf 125351036813340) (lf 33537051025421) (lf 33537051025421)) (node (lf 1441185969646010416) (lf 8412670159695316156468) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 134705812644037) (lf 846777891659677752) (lf 134705812644037) (lf 134705812644037)) (node (lf 3547567) (lf 855775199403425830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3424633) (lf 6936768496512700645414) (lf 1220741)) (node (lf 1035920284480454790) (lf 954849988058644510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 8486457150283939741774) (lf 13758980291) (lf 13758980291)) (node (lf 17248690353) (lf 999895883695128588) (lf 17248690353) (lf 17248690353))) (node (node (lf 918813498284261508) (lf 113258623778860) (lf 1153025970560024632) (lf 918813498284261508)) (node (lf 105015105904783) (lf 6442893356) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586627) (lf 1022418279878557708) (lf 6107586627) (lf 6107586627)) (node (lf 17248985277) (lf 1044957168870948878) (lf 17248985277) (lf 17248985277))) (node (node (lf 117110136283283) (lf 116556286296071) (lf 117110136283283) (lf 117110136283283)) (node (lf 94300641405253634983526424) (lf 918829987535618094) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287348821) (lf 103364831240252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 1153018271696814102) (lf 3195163) (lf 3195163))) (node (node (lf 105014166282395) (lf 98959670804508) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681079912863791333380) (lf 1144013269855305780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 891816086956720188) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 140749300826160) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204805) (lf 126452897726469) (lf 7969930279830390702118) (lf 204805)) (node (lf 12416524455) (lf 9371756724247253647390) (lf 12416524455) (lf 12416524455)) (node (lf 121510062301381) (lf 963886874932985940) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 990910674673270796) (lf 2023669) (lf 2023669))) (node (node (lf 113811198828687) (lf 954858787440328750) (lf 7969876248729490063420) (lf 113811198828687)) (node (lf 97318457376912) (lf 1026933971449659436) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311307530437) (lf 1022413881966198798) (lf 119311307530437) (lf 119311307530437)) (node (lf 141304358887647) (lf 1044923084413141012) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 963853893275631750) (lf 125352379449351) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12013887643) (lf 963865985822670894) (lf 12013887643) (lf 12013887643)) (node (lf 119311374549144) (lf 1022425978070679588) (lf 119311374549144) (lf 119311374549144)) (node (lf 3162407) (lf 855771900465889306) (lf 3162407) (lf 3162407))) (node (node (lf 122608365592719) (lf 6442893340) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 116556286296118) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 140752723673156) (lf 15638257833) (lf 15638257833)) (node (lf 3178841) (lf 120958896832572) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646725) (lf 112159246352412) (lf 7969840213335401267248) (lf 1646725)) (node (lf 1400995) (lf 9371900839435329765406) (lf 1400995) (lf 1400995)) (node (lf 122609573945547) (lf 117654187360342) (lf 122609573945547) (lf 122609573945547)) (node (lf 7852564533) (lf 846764700405825550) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940559) (lf 98964099989511) (lf 8560262136579375169606) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 6443188268) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1022420479438716948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3449251) (lf 999900282278576148) (lf 3449251) (lf 3449251))) (node (node (lf 14563877013) (lf 963857187447488540) (lf 14563877013) (lf 14563877013)) (node (lf 4228243487) (lf 98962086740020) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 124809469280294) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375413) (lf 7010609509406131847194) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 113256140750876) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1035953265466703926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958091) (lf 17181671547) (lf 1958091) (lf 1958091)) (node (lf 3473761) (lf 1044943975939375174) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548871) (lf 3424613) (lf 140751448309840) (lf 548871)) (node (lf 8338730055520019054755) (lf 963886874261880860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 139646433427510) (lf 5436416071) (lf 5436416071)) (node (lf 130857051963562) (lf 720657313635139596) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1646745) (lf 8926216220) (lf 990896383437815856) (lf 1646745)) (node (lf 33538393350157) (lf 1026907583170740254) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 117655798022230) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 122056529264654) (lf 16443547861) (lf 16443547861))) (node (node (lf 14027071633) (lf 8926216246) (lf 1044956073788506192) (lf 14027071633)) (node (lf 101716973740181) (lf 126450683084844) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1044959918052671508) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1153025968144105492) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 86869471903772) (lf 1269787) (lf 1269787)) (node (lf 69823216607263) (lf 918833286473154612) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 846773493613166640) (lf 811075) (lf 811075)) (node (lf 3424567) (lf 990906277566218266) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539307) (lf 6936804524210208047140) (lf 1335435)) (node (lf 30239724216359) (lf 8053800988) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564335817) (lf 112158239834188) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 122056529248268) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624369291) (lf 927828393583034398) (lf 140752387964976) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 963869282075574316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396644407632502259728) (lf 9371981942711529554020) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 1153022669206519822) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 963883578881130574) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 918829986595913774) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 140752723296278) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 122056529330198) (lf 3227925) (lf 3227925))) (node (node (lf 1279055281468375052) (lf 95661135872028) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4765294659) (lf 963869284357554228) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004452) (lf 972878681226281016) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260741) (lf 140748629737510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3187075) (lf 6936804525309719674918) (lf 188423)) (node (lf 3288670247) (lf 1144001175226777630) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 8412679181188222074958) (lf 1679437) (lf 1679437)) (node (lf 140753059315888) (lf 999900281741705228) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 43432789811215) (lf 8926216236) (lf 1153030368606601272) (lf 43432789811215)) (node (lf 8781442908838841073806) (lf 927853678659469356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022431474018287628) (lf 14430134467) (lf 14430134467)) (node (lf 140753864720572) (lf 738678309751390228) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 954862087250813060) (lf 126450683035653) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12416516248) (lf 7822347324439237607470) (lf 12416516248) (lf 12416516248)) (node (lf 53332287332377) (lf 124808529707088) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440925) (lf 7010609507207108591638) (lf 3440925) (lf 3440925))) (node (node (lf 105014166282383) (lf 98962086723612) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840311491) (lf 1035940071326974006) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 122058407960636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 936849888300892216) (lf 3211601) (lf 3211601)))) (node (node (node (lf 335897) (lf 8925839388) (lf 6936804530807277813808) (lf 335897)) (node (lf 12416589993) (lf 1144001175226859550) (lf 12416589993) (lf 12416589993)) (node (lf 936861435992506508) (lf 116554675732564) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 1153002877996924942) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574514024582) (lf 1144009971924451374) (lf 1153040264614051902) (lf 7600842271574514024582)) (node (lf 1482931) (lf 116554273030188) (lf 1482931) (lf 1482931)) (node (lf 121510599237829) (lf 1022431474152505358) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153061708850118846) (lf 7010501419716539875348) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3825410071) (lf 1144040758115811430) (lf 3825410071) (lf 3825410071)) (node (lf 104465551409306) (lf 1144009971320176686) (lf 104465551409306) (lf 104465551409306)) (node (lf 12765696388194831515674) (lf 1044959919126413348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326247) (lf 1044923084815794202) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843072142) (lf 954875276826345500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 98531217821732469624815622) (lf 1035945568885194806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893027) (lf 1022435876628267088) (lf 893027) (lf 893027)) (node (lf 3342681) (lf 120959031050302) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 14899970208) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1035944469373550620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 927853681478058060) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 720660612170072076) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 126450682527749) (lf 8560172052492199690288) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 9371972897029367824414) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439662223) (lf 1144031961552978006) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523817079) (lf 6936723447322287325198) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 126450682740741) (lf 140752254074968) (lf 1543675923)) (node (lf 134702591025317) (lf 125352379449388) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 1022408384944848918) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 122060555845652) (lf 3326217) (lf 3326217))) (node (node (lf 10404098780955983101962) (lf 3624239132) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551768223) (lf 927840485325258804) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 1022425978875985968) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 828752502127525924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3391859) (lf 8560118002699601379364) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 139646433230876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302231115) (lf 112158239883340) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 7231862344203410636812) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 1035914782559158277) (lf 7969840217733447778360) (lf 42333143965709)) (node (lf 105015240155303) (lf 1035926877187244076) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 1022398488668962828) (lf 14027432137) (lf 14027432137)) (node (lf 13872496543863466164280) (lf 999903580410855438) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801187861) (lf 1144027563506122759) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 95663954509870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 846761398985261082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 990883187553255446) (lf 3162391) (lf 3162391))) (node (node (lf 34636696870927) (lf 963865983540641820) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161584323) (lf 1144013269855060020) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 124809335210040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 882802294725836848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3383707) (lf 8560118003799113007142) (lf 1237127)) (node (lf 3825541157) (lf 783713203023888414) (lf 3825541157) (lf 3825541157)) (node (lf 12249124496039062568972) (lf 1035941170838716494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007735) (lf 999902480764993548) (lf 1007735) (lf 1007735))) (node (node (lf 81605370651179753903570950) (lf 8053424133) (lf 122060556140600) (lf 81605370651179753903570950)) (node (lf 1450033) (lf 1026932871938015276) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 1044959917515800588) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884832141422) (lf 846764700808478740) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 84023517438318590189256710) (lf 8926462048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819341467) (lf 7896161322331974303790) (lf 12819341467) (lf 12819341467)) (node (lf 103972048106303450790821912) (lf 127558583844968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3522847) (lf 999907978994302998) (lf 3522847) (lf 3522847))) (node (node (lf 122606218076311) (lf 98964099989532) (lf 122606218076311) (lf 122606218076311)) (node (lf 125908377215173) (lf 113255738097718) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500754985) (lf 124809335259198) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 1044936279357980728) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187975) (lf 95666571690012) (lf 999900284157624368) (lf 1187975)) (node (lf 1400875) (lf 927828391100006430) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1026937269984690260) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 999881590177972238) (lf 1728691) (lf 1728691))) (node (node (lf 5435957263) (lf 927840488210939956) (lf 8560226106682844512324) (lf 5435957263)) (node (lf 1466515) (lf 116556286296108) (lf 1466515) (lf 1466515)) (node (lf 119311307415701) (lf 140752723230734) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105599) (lf 6936768486617095995412) (lf 2105599) (lf 2105599))) (node (node (lf 5973155865) (lf 86864371630108) (lf 5973155865) (lf 5973155865)) (node (lf 4094009373) (lf 1144009971320225838) (lf 4094009373) (lf 4094009373)) (node (lf 122609976598687) (lf 846767996055027750) (lf 122609976598687) (lf 122609976598687)) (node (lf 3457325) (lf 990888685379911706) (lf 3457325) (lf 3457325))) (node (node (lf 10805821592) (lf 1026932871938015260) (lf 10805821592) (lf 10805821592)) (node (lf 127008023060679) (lf 126450683035702) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 124809335472216) (lf 909411) (lf 909411)) (node (lf 3473755) (lf 936856485370658884) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 17181687968) (lf 1204357)) (node (lf 125906229436579) (lf 117654187327516) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 8486457149184428113996) (lf 7047159881) (lf 7047159881)) (node (lf 8523735119) (lf 828750301762093068) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 8926461980) (lf 1153030368069730352) (lf 9597722763)) (node (lf 1433647) (lf 95663954444332) (lf 1433647) (lf 1433647)) (node (lf 8781587041621250719886) (lf 139646433230938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 6936768483318561112078) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 9060679734) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 139646433427500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 1022420479572934678) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260685) (lf 990876590483390486) (lf 3260685) (lf 3260685))) (node (node (lf 86871821664394) (lf 117653515894812) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228325425) (lf 7896161325630509187124) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 124809469362224) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 140748495519780) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3252619) (lf 990900780679086116) (lf 303109)) (node (lf 127005338427555) (lf 1144040757645852700) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107521091) (lf 1144026463994839116) (lf 6107521091) (lf 6107521091)) (node (lf 17248886993) (lf 6936768482219049484300) (lf 17248886993) (lf 17248886993))) (node (node (lf 81000834017446539126980612) (lf 98964972404780) (lf 1153024871048380472) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 116553870131244) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 1022407284762116108) (lf 5839167571) (lf 5839167571)) (node (lf 1040507) (lf 1153030365788028942) (lf 1040507) (lf 1040507))) (node (node (lf 83418980840616371656237060) (lf 1026937269984591879) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639543) (lf 1144009971319881774) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 124806382223408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 7969786155846221561878) (lf 3293463) (lf 3293463))) (node (node (lf 1288063580368977934) (lf 1035923578652311580) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 140752723574840) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 120958091526192) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204807) (lf 3506559) (lf 990896382766727206) (lf 204807)) (node (lf 7046897705) (lf 810734800385507358) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 1035941172046774350) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 990899679556829196) (lf 811091) (lf 811091))) (node (node (lf 113811198713999) (lf 810743593928343557) (lf 140752388030520) (lf 113811198713999)) (node (lf 11215841098488869093392) (lf 963883575726948396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623764) (lf 1022401787338113038) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544902529086) (lf 972865490375082004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171532435) (lf 139647037456480) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819259563) (lf 9371900848231422787630) (lf 12819259563) (lf 12819259563)) (node (lf 977398781112287384) (lf 1022418281489170468) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3260709) (lf 792721505682587674) (lf 3260709) (lf 3260709))) (node (node (lf 105014031999119) (lf 116553870131228) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 116554675683382) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757233557544) (lf 124809335308356) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424599) (lf 891816091050360892) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1187973) (lf 98965106622492) (lf 7231970450385677025328) (lf 1187973)) (node (lf 11745452195) (lf 954849988864278558) (lf 11745452195) (lf 11745452195)) (node (lf 12322920481182758551566) (lf 9371972926716181774420) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8121131093) (lf 747685508603494414) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731956877) (lf 1026919677798285319) (lf 122060556238916) (lf 9731956877)) (node (lf 31339638464533) (lf 1026938369496236076) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 1022413882368851988) (lf 134705007206549) (lf 134705007206549)) (node (lf 3293443) (lf 6936804515414115024916) (lf 3293443) (lf 3293443))) (node (node (lf 14563877015) (lf 918821190502694940) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 927840484519755828) (lf 4228309039) (lf 4228309039)) (node (lf 122609909481630) (lf 1022425978204897318) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440943) (lf 990893083426488346) (lf 3440943) (lf 3440943))) (node (node (lf 1335331) (lf 954876376337989660) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 126450683084854) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 15235530972) (lf 614443) (lf 614443)) (node (lf 3375457) (lf 936857584882286662) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 7969786163542802956324) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1144031961552699420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 963882478497087564) (lf 15638012103) (lf 15638012103)) (node (lf 2089199) (lf 891800696545394700) (lf 2089199) (lf 2089199))) (node (node (lf 10403045515) (lf 139647037456412) (lf 1153040263674527792) (lf 10403045515)) (node (lf 34637904994319) (lf 1144009971319816236) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 1035953265466703968) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 999895883829346318) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1035940071326973957) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 810743596478529582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1022435872735952918) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260687) (lf 846764700942696470) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 126450682658844) (lf 33537050976269) (lf 33537050976269)) (node (lf 175926021685304) (lf 954862085102796852) (lf 175926021685304) (lf 175926021685304)) (node (lf 134705812644005) (lf 1022420481854636088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3424579) (lf 972868789715271718) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1351813) (lf 3449251) (lf 990888686185218086) (lf 1351813)) (node (lf 1035923583082487942) (lf 86867458752542) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980235) (lf 954876378753957966) (lf 13758980235) (lf 13758980235)) (node (lf 140753462165712) (lf 1153018271025725452) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 112159649513604) (lf 116553870049285) (lf 7969876246530466807864) (lf 112159649513604)) (node (lf 105015105872015) (lf 125351036895276) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586579) (lf 846753702403866636) (lf 6107586579) (lf 6107586579)) (node (lf 17248788669) (lf 140752387686414) (lf 17248788669) (lf 17248788669))) (node (node (lf 117110136316053) (lf 1144030862511161428) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716906541208) (lf 918829987938271278) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882133) (lf 124807187529788) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 6936804516513626652694) (lf 3244315) (lf 3244315))) (node (node (lf 122606352326811) (lf 918833285130780700) (lf 122606352326811) (lf 122606352326811)) (node (lf 97926681115941660810297348) (lf 963882476215304246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 936852083230507068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539277) (lf 846777895753318456) (lf 3539277) (lf 3539277)))) (node (node (node (lf 598021) (lf 8926461959) (lf 8560262118987189125158) (lf 598021)) (node (lf 15637749927) (lf 918821190502891550) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 8412679184486756958292) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 122060555780108) (lf 2007267) (lf 2007267))) (node (node (lf 6420178585566483398790) (lf 1026916381478387758) (lf 990899682778054716) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1035941170838618156) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 1022418280012775438) (lf 119311307530389) (lf 119311307530389)) (node (lf 141304358887615) (lf 140748226986004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963857191877664902) (lf 1144039658604183652) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 104466222563498) (lf 9371909855430677545006) (lf 104466222563498) (lf 104466222563498)) (node (lf 119311240331416) (lf 1022431475628900388) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211559) (lf 936836693758705690) (lf 3211559) (lf 3211559))) (node (node (lf 7010483411371519295630) (lf 125351036895260) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 47834058006599) (lf 1144030862041055286) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241481) (lf 1022435875957178438) (lf 15638241481) (lf 15638241481)) (node (lf 3211609) (lf 122058408460348) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253521) (lf 113258757996572) (lf 990895283926171696) (lf 1253521)) (node (lf 1400971) (lf 963857188119035934) (lf 1400971) (lf 1400971)) (node (lf 114912858300559) (lf 117655797973078) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852433461) (lf 855771899660582926) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805715085) (lf 1144013270325116980) (lf 140752388145222) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 125351037190188) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834406036) (lf 1022425976996937748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 1153022669609173012) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 86867458637852) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 98962489393204) (lf 8523341871) (lf 8523341871)) (node (lf 23623114840) (lf 1044959919260631078) (lf 23623114840) (lf 23623114840)) (node (lf 3424565) (lf 999902481704517658) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 1026933971449659420) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 125352379449398) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958059) (lf 127558584352872) (lf 1958059) (lf 1958059)) (node (lf 3490145) (lf 140750777221190) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155659) (lf 3457381) (lf 120960775880792) (lf 155659)) (node (lf 1351717) (lf 116554273030172) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 927853679867445324) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646761) (lf 9060433948) (lf 999903582692556848) (lf 1646761)) (node (lf 33538124849165) (lf 1035914782559698974) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 1144031961552781398) (lf 122609439695047) (lf 122609439695047)) (node (lf 16443547829) (lf 140748226936846) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027202705) (lf 8926265398) (lf 140752388227152) (lf 14027202705)) (node (lf 103915996995733) (lf 8053850156) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 140752723279892) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 990899680093700116) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 1144001175226662940) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819226783) (lf 918833288083767348) (lf 12819226783) (lf 12819226783)) (node (lf 811043) (lf 1022420481317765168) (lf 811043) (lf 811043)) (node (lf 3473719) (lf 122060555894810) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7010591500505180471332) (lf 1597579)) (node (lf 56628540203047) (lf 139646433181724) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 1144026463994593356) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 1044923083876270092) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 954849991481524254) (lf 1153049059767681072) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 98962086723628) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 1144039658134372452) (lf 14027448525) (lf 14027448525)) (node (lf 139654554501334) (lf 7010609502809062080526) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 954858784151748654) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 124805308432410) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 140748227002390) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 918829986595848220) (lf 1302559) (lf 1302559)) (node (lf 97322144410151951708749891) (lf 9371909858729212428340) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 1022435875017654328) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293509) (lf 828759099197292592) (lf 3293509) (lf 3293509)))) (node (node (node (lf 319495) (lf 3219847) (lf 7010591501604692099110) (lf 319495)) (node (lf 3825541159) (lf 6641611579735509680158) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 8486466157483194499150) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 1153022669072302092) (lf 974965) (lf 974965))) (node (node (lf 43433863553039) (lf 8926265388) (lf 990910677626060856) (lf 43433863553039)) (node (lf 8781505959783715651726) (lf 963882476215304236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1022435872064864268) (lf 14430134419) (lf 14430134419)) (node (lf 17181671612) (lf 747685509006147604) (lf 17181671612) (lf 17181671612))) (node (node (lf 1237015) (lf 8053800965) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 927837186790375470) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 124809066578008) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 990896381692985366) (lf 3473693) (lf 3473693))) (node (node (lf 122606352326799) (lf 98962489376796) (lf 122606352326799) (lf 122606352326799)) (node (lf 125908377182403) (lf 112158239719478) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1044938474623098940) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 972878685319921720) (lf 3244369) (lf 3244369)))) (node (node (node (lf 598041) (lf 2953019399) (lf 7010591507102250238000) (lf 598041)) (node (lf 15637815465) (lf 7896125284738862252062) (lf 15637815465) (lf 15637815465)) (node (lf 990906280989769868) (lf 1035944469373599828) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023603) (lf 720658413281001486) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 98959670804485) (lf 140752388079678) (lf 1187857)) (node (lf 12148170915) (lf 116554675683372) (lf 12148170915) (lf 12148170915)) (node (lf 134705007239381) (lf 124809334865934) (lf 134705007239381) (lf 134705007239381)) (node (lf 1153061708849987774) (lf 990882087907393556) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 5972893719) (lf 1144040758250029158) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 1026916379263762478) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 140752723410980) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 140748227035162) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140077751713934) (lf 963882476215304220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821735768226848774) (lf 117655797940278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007725) (lf 124809335406672) (lf 1007725) (lf 1007725)) (node (lf 3359067) (lf 122058542678078) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 127558114082920) (lf 548899)) (node (lf 88255274378863047984037892) (lf 116556286296092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 8523735143) (lf 738678309214519308) (lf 8523735143) (lf 8523735143))) (node (node (lf 1812045835) (lf 126450682527751) (lf 1153029268558086192) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1144001175227400222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405532684431) (lf 125351037239386) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147495) (lf 990883187016384526) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 8053506053) (lf 140752388292696) (lf 1812111379)) (node (lf 134702591025301) (lf 1144039658134208556) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1022413882503069718) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 140752253517844) (lf 3178765) (lf 3178765))) (node (node (lf 10404368996933625331722) (lf 112155286667292) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 139650795946142) (lf 927840485727911988) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859747) (lf 1022431476434206768) (lf 1859747) (lf 1859747)) (node (lf 3375425) (lf 846766900637040676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 1153022670682914852) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 125352379449372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5167996995) (lf 1144026463994642508) (lf 5167996995) (lf 5167996995)) (node (lf 17248936169) (lf 7969732107153134878732) (lf 17248936169) (lf 17248936169))) (node (node (lf 42334217805837) (lf 86870479274014) (lf 990895284463042616) (lf 42334217805837)) (node (lf 97318524477583) (lf 98964099989548) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1022399588180606988) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466033208) (lf 1153025967741452302) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83417800140907063963435012) (lf 116557158809684) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 1026916379263418414) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 124809334964250) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 999890386807996438) (lf 3211543) (lf 3211543))) (node (node (lf 34636696838159) (lf 95663551791132) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624729795) (lf 1026919677798645812) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 120958628094008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 891809493980594224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1153022670817132582) (lf 1368199)) (node (lf 7046766629) (lf 783713204634501150) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 113257751511118) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 8560136003903971360780) (lf 974947) (lf 974947))) (node (node (lf 81605370723237347941498886) (lf 8926461996) (lf 1044956072177893432) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 1035940071326973996) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 140752723214348) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529086) (lf 855771900063236116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546404981246148614) (lf 8053850119) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685041835) (lf 954858784554647598) (lf 12685041835) (lf 12685041835)) (node (lf 119311441764553) (lf 17181728928) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178789) (lf 122060555862038) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 1144013269854748700) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377247941) (lf 113256140750902) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 1044959920871243838) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490133) (lf 140749837697080) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253511) (lf 98959536390149) (lf 8560118009296671146032) (lf 1253511)) (node (lf 3154485291) (lf 9371873817837565493278) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1035944469373648980) (lf 44535523106831) (lf 44535523106831)) (node (lf 1108019663920054450) (lf 1153003977508569102) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473613) (lf 954862085975212084) (lf 990910678431367236) (lf 3288473613)) (node (lf 1482805) (lf 1144030862041055276) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1022399588717477908) (lf 134704738771093) (lf 134704738771093)) (node (lf 3162371) (lf 990888684977258516) (lf 3162371) (lf 3162371))) (node (node (lf 10268893333) (lf 783713199668314140) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 9371972905825460846638) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699579551) (lf 1022420480646676518) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522861) (lf 999895884634652698) (lf 3522861) (lf 3522861))) (node (node (lf 10805821584) (lf 1035940071326973980) (lf 10805821584) (lf 10805821584)) (node (lf 118211393151171) (lf 8053801014) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 124809469689944) (lf 909387) (lf 909387)) (node (lf 3490139) (lf 972885282389688388) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 6789194542823244169252) (lf 1335429)) (node (lf 125906229469349) (lf 1026938369496236060) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 954875279242330188) (lf 13490512069) (lf 13490512069)) (node (lf 8523735087) (lf 846764700271607820) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 8053293063) (lf 1153035865627951152) (lf 10403029131)) (node (lf 26941189349415) (lf 1026916379263352876) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 1144039658134208602) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 7674638246268285353998) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 139646903238710) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 810743594062610478) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 1022421579084578838) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 747685509140365334) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 6040158236) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094107697) (lf 954862083089530932) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 1044959919931719728) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 828753601639153702) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3375481) (lf 1044956070835716132) (lf 565253)) (node (lf 783718705347707014) (lf 139646433427484) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521035) (lf 7896161339924160348238) (lf 6107521035) (lf 6107521035)) (node (lf 17248886961) (lf 7969786150348663422988) (lf 17248886961) (lf 17248886961))) (node (node (lf 112709673787531) (lf 8925921324) (lf 990896383974686776) (lf 112709673787531)) (node (lf 105015105904807) (lf 117653515976748) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107603027) (lf 1022408384273760268) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1153040261392826382) (lf 1007707) (lf 1007707))) (node (node (lf 99516071190675) (lf 1035944469373550597) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 7600977388355065577518) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 101165807984696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326231) (lf 999895884366217238) (lf 3326231) (lf 3326231))) (node (node (lf 88521357615255) (lf 95665565057052) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042086981) (lf 1035926878395613236) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 855787289937690684) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375437) (lf 122057603153968) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335879) (lf 3539327) (lf 999903582021468198) (lf 335879)) (node (lf 11342766245) (lf 810734800788160542) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 1144027563506466894) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 990900779068473356) (lf 679987) (lf 679987))) (node (node (lf 96217938911371) (lf 810743599364210734) (lf 1153049060304551992) (lf 96217938911371)) (node (lf 11879702697) (lf 113255738097708) (lf 11879702697) (lf 11879702697)) (node (lf 12544308434414017740820) (lf 124805308334094) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358953183) (lf 120957017686036) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 711652314142883974) (lf 1035953265466703877) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819259547) (lf 963865983809404974) (lf 12819259547) (lf 12819259547)) (node (lf 119311374647448) (lf 846766896543399972) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309861) (lf 828750302701617178) (lf 3309861) (lf 3309861))) (node (node (lf 122606218043535) (lf 117653515976732) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 1026937269984591926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 124809469526084) (lf 15638257893) (lf 15638257893)) (node (lf 3473751) (lf 936852087324147772) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1253509) (lf 8925921308) (lf 7305757426680649449520) (lf 1253509)) (node (lf 1433771) (lf 8412670147600688250910) (lf 1433771) (lf 1433771)) (node (lf 12322920480632667160590) (lf 9371981933915436531796) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8121131061) (lf 792721504877281294) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805715087) (lf 1035926877187244037) (lf 140752253911108) (lf 10805715087)) (node (lf 33538661720085) (lf 117655797940268) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 1022418280415428628) (lf 134704470204565) (lf 134704470204565)) (node (lf 3326211) (lf 7010591491709087449108) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 927828389891653660) (lf 10805780629) (lf 10805780629)) (node (lf 4228309023) (lf 954862082686631988) (lf 4228309023) (lf 4228309023)) (node (lf 139652943757470) (lf 1022431475763118118) (lf 139652943757470) (lf 139652943757470)) (node (lf 3457327) (lf 999900282681229338) (lf 3457327) (lf 3457327))) (node (node (lf 2617548835) (lf 963883575726948380) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 8053850166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 127558584336488) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408225) (lf 972886381901316166) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3359083) (lf 990888686051000356) (lf 1335431)) (node (lf 1026919682161262724) (lf 6443188252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399365) (lf 9371909871923351961676) (lf 14027399365) (lf 14027399365)) (node (lf 1958095) (lf 936836692819181580) (lf 1958095) (lf 1958095))) (node (node (lf 11476787339) (lf 86870344433694) (lf 122060556075056) (lf 11476787339)) (node (lf 34637770711055) (lf 98959670804524) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 1144039658134208608) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1153018271159943182) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 112158239719429) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 810743596881182766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 124809334931478) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 855771900197453846) (lf 3326223) (lf 3326223))) (node (node (lf 1279055281468424212) (lf 8053424156) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 175926021685296) (lf 9371900851529957670964) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108474179749) (lf 1022421581366280248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178821) (lf 120957420437542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1613957) (lf 3473785) (lf 999895885439959078) (lf 1613957)) (node (lf 1035923583015338118) (lf 86867861405726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 9371900865823608832078) (lf 13893198019) (lf 13893198019)) (node (lf 140753462165680) (lf 6936804511016068513804) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 112159850864772) (lf 116557158711340) (lf 990899682509619256) (lf 112159850864772)) (node (lf 131403384938639) (lf 126450682740780) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1022420478901846028) (lf 14430150867) (lf 14430150867)) (node (lf 16443482301) (lf 1153049057485979662) (lf 16443482301) (lf 16443482301))) (node (node (lf 810731505810817156) (lf 1035945568885194757) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614568) (lf 8486421103894734667822) (lf 12416614568) (lf 12416614568)) (node (lf 66526963769431) (lf 124807321747518) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 7969822184643240591382) (lf 3277083) (lf 3277083))) (node (node (lf 88521357582479) (lf 927840484519739420) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943860034904068) (lf 112156226453558) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 972880880249536572) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440975) (lf 855785095008075832) (lf 3440975) (lf 3440975)))) (node (node (node (lf 204817) (lf 139646903238663) (lf 122060555993126) (lf 204817)) (node (lf 11879653541) (lf 86867861487646) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 8486466160781729382484) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 1044956069225103372) (lf 2007251) (lf 2007251))) (node (node (lf 7600770206283894702214) (lf 1035923578652311557) (lf 999906882032795708) (lf 7600770206283894702214)) (node (lf 3691421747) (lf 113257751363628) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 846754801915494414) (lf 121510330785989) (lf 121510330785989)) (node (lf 141304358756543) (lf 6493992585651732906004) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 963857191810515078) (lf 126451891093509) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 104466222563482) (lf 95663954804782) (lf 104466222563482) (lf 104466222563482)) (node (lf 1558312547387064394) (lf 1022435873675477028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3227943) (lf 972865490777735194) (lf 3227943) (lf 3227943))) (node (node (lf 8191075032088930599054) (lf 126450682740764) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 56630687948871) (lf 117653784674358) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241449) (lf 124809335324742) (lf 15638241449) (lf 15638241449)) (node (lf 3227993) (lf 1044938478381236284) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384593) (lf 116553869918213) (lf 999902483180912688) (lf 1384593)) (node (lf 33538393350187) (lf 963857189729648670) (lf 33538393350187) (lf 33538393350187)) (node (lf 122609573945543) (lf 1144031961552732246) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007269) (lf 936836692953399310) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 1144013270459334708) (lf 990910679236673616) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 8053801004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 1022431474555158548) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 7010609506107596963860) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 86867861291036) (lf 14563942553) (lf 14563942553)) (node (lf 8523341855) (lf 98964100005940) (lf 8523341855) (lf 8523341855)) (node (lf 23623114832) (lf 140752723427366) (lf 23623114832) (lf 23623114832)) (node (lf 3473717) (lf 990896381961420826) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 1035941170838618140) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1144039658134208566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859787) (lf 17181728990) (lf 1859787) (lf 1859787)) (node (lf 3514795) (lf 972891879459455056) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d625f84fea4e705fc0f9527183020cf224cc61f093149be30f8439092d49b67b08f2303523a0a935c01b003a0652934c61f094e190a933c5830c261a7411385aea4cb0be414692638efe1db6414876ca4c30de445b525f8866447a92eccf1196648060cb8d268ee348043b8525ba2360e72823c227208d496676e8e29032e3d9a92bc61b0c7d495625c85608f8320a43e052539c2e065c7ac450f8a1e19ba927c20b249d20161058804a4a34854926524f8c12160433d836905be0cc42cb82f9100f201c414877e900b19ec2c08609059e09bc1b48597051a201441e876aa49b0b7c1988328a49717f4321524984163562923c2431af948de91b806aa48b187437252438c361702920c56f23d91f9e3f3884d0fea15ea91fc829100d48f602180cd070a033a2d6c60f0b591c1e41a870700d512962529225a44a01aa913c06b244e083291dc17301110ab615682388fb71f6c396c8450e5948e640887ec905b21244168658924f11bc28389268fbb1f74391c8470e4548de3888704a46b04340a6523382ea055a918c32b10a21e1641e8784a45f19ec417c83d105e19623efc8350fbd1c5e42287168faf1a6c28487d70b591f163e28711908e1c42916c17f2457040c0445229820a0222913c7510e091c2603587090fc1489638388350f8d488e02582ca8ea720d43a95221a2360e6a90fc1810111140e31082c689f713ec32f8502a43b0bb417591a8a36318ac8d8521b8d42188c37252198afe44fe89f87e6a42f040c0f851f1a3e21b923eac83d0fa948563c3881190522042909c4b90abd48463358604a41f06f40f6520d8cd60d72905c6bd06c1464e2c19192a4131a5430786cca40f03e406f520587be16b2901c265068d4806426878ea3ff129c24a51fd859e0e7a8fdc43908c547e621180888e73211439c51f78e1201aa3c5c7f30f15142e25c850aa3eb0e2437451f38b7217828f8c66706b947be31086429047208c2fb51ed8c3a1b8a8f5c621058547a635186e2a3cf09dc30251e584ee0e2431586eb23c7199c1b251e181b6125a8efc3cf08c54776330866d09f9476e13b83890c560d7433386eaa3b321343f351d78d7a40528eac2271f411b4e35a86d2a3a7020404281eaa3a3185436951cf83da40528e6c61d0dd11ff634c86d08dfb1bf43fe51cb83da40328e4c11d02bd471e1cf82cd0c8612742bf51c5844e415a8e1c68109f9470635e90e68aaf0df432a45538aa602142ab51bf8982130c01751bd87161baa29ac26705b514be29a86650a5d1b3e30b86b50d320e0436751bb8c3e126a8dcc441087e00ba8dbc6b50d2a183c36745b18b0616c28dac58b0c4a0fd435285c4a3671bb437251b187121b928d7c25d04ae169240fc58b0b1e08e2380c701103e17da410c5f7054220844248772a35b1624330912522a209742d247ef8dfa1fba8d5c4330c2a1ad432386490d9a1be42af47e990921fa28d4c43d087600ba37cc6f90fd1469e0158194a34b203c42851a38b1a163c01751a18d2e1b323ddc8290f75467e35a86cea33b162433f85a4a337036c13b8387058d466613b82c6a32f2c841c08b7ea3231ad41379190a32b1dd4407c83d101d0d061a085f6a3270f7c2d847d7902220a43eb519186fa0b3c8c7c6d523160a82366c6b50d99463635a86d523160a923bbc8290eed462e3bb882910a5462611b86270475461e02782370c4e4542384c8270e1146161d483f8863f00f412b81f904390c5618a8661063d460e08181f2a303013c12c82ad046d45fe08d81190cdd45f6172835ca2f7199c336852c8a1b143428a866e9fef3fd47fb84051ffd3fd620384111fe945e601d8179011145de2dc841d22b945d62c585bb0c0945ce3438318a2e30c6418a868704c617828b7c3190d12166c1ea516d80a20ebc21c83f69fe7350c2028d449fd73fac7fd84031fe53fae204840f1fd54446888916b07fa0fec23f83a908c545ae20b841908c544462439110a2d318948b3c4390c09459612282531f454576027915ca2c7013c12d8088a2c3045c09f515f822e05e409f515d847600b41fd451f8a4a147c337515b8dbe0e3c1ac862705894566028841d0111455e08b830b027d455607e81e8817300e405c4751908e1d428a6c04f2299454612b9150a2a705f40f85151809e07e411d514f855a452a8a6c23b002e02228a5c04f04b208f2000c00b0006000403583e10e061eae42287aa8df7082c1b786faa29319fc3615147884e02228a2c11502851bee1db8679015e16042cc88050df61dac3dc82910bea11328a1c4b50a7614228a0c62d093544fe42687f48df31be4427513d87de00ba89dc1b9058d44e624f857ea22b0b3c88a42918c160a42894c5810cf61824894513785ca0c722d1c5890b4544d61af86610d9144ce39888350e351e6642b839f0dff1bfc3cc513190961fd2897c149036144b61e2802ea25716241e785a6852302bc148512984161662893c49f0af5195635a86d1109e1be43f484310c16449c32a855ea24f1ad430b826f0d9e17dc42783419092208219fc34101060cfa892c2eb0475448e29f8691224319dc19b86aea23f1adc25b855ea23b0b3c30b837d07361b3c88dc78f1097213442551198ace445e34086c8a22b0db41cf51138dfa21520f7c36d015e385a0d0c36d015e06820f6c1ed00fa07ba888c3af07fd) (ReplayFast.packedGroup 6 0x186493b450b82921a7c285534582ea05729a1c74d0fe14d063c08658a67f096c11e533d80fe020c0f5533b8cb6198437285fd06b947c6315827723e14ce604083d2a66f02040f85335859e0e6a999c4bf09f94cc60be8344a65f0cdc866532d878613e2995c6fd10814ca61728318a64f3f747f3834d1ec54c960b88156a64701f42ae53218c5a181298fc6d1263b44c42be531b85ca19ba98cc277071d489691284a2a62f1fbc42a86d0a62b027c072531384f64c4613e91bea61f026405c530d8d1a4c0a985c3f509254c261d683d0a60f1a8431186e2a60b19f4417530386fe1b42980c53f0af94bfe2f186cca5fb212c2af85ef0d994bee2e383db0b7d4be63f78560a5ef43142838f42a5e346bc9788236a5eb14e435552f383fa0862978c1f90b494bbe1d483f6a5db20bc3f5855ea5d712fc27c5005a00a3ff42378e86a5d3097411b52e7840208da972c7e90abd4b8e1dc878d00d54b8642787e924bd4b7e33f86c0a5bb20d424a480d901a20da96dd00b1ffa141c79343cb8796168a96cc27705951c363f7870ca5af0edc95f52d5813a0372969c26106894b4608e817302ad4b3e01583f8a59b19cc2e486aca5971f343f552c9858e0b2413a823aa58f14243ea87eaa58b05e409f52c384ee0d72960d17f027d45be303916ea57f48d442452bd909e1fa442452bb8de21c6295cc72d0ded4ade34285a2a56b19fc2d152b3813a037a958c62b0dd144fe89f857c8b2b165426987cf10114abe2b486c0a55b1a14955c3cf0b454aa631491e8a54f159c36052a5820a07aa951c7e90ac14a86289855aa53f12e494ec4310abd4a6e2b383d4a527097c11052558866157a91ac4d324271ea43f55205823a055a8d6c6750a861aaa8c7c187231b10c42b1516f876e16528adc25f04311efe3df87d50a11455e07c80e2a23f09bc40d511d87520fea888c6ef0ded213629e86aa909310c488f484783a6456a422c1d3032920f635a918e907700fc8b7483580964a4a3ebc5830fad20ce30b918c90631ad488e482b8d364812414c05122211b5622886d4904f011491a45ad8b0616b2156c04f0559209635a925490471adc909481d809e46b240cc17306791ff635a87fc902f05e48ab45958b021652097c033025d083e01a820e842300d4108420d806a08321ddc03707750ee601b83b8877b00dc1de40b5806202d2058c031016102ce01880b2829f01140a7414d808a05320a5c045029504ce01981328197010c06540cf8086033a066c0430199034602180d08457011c115422d808e08b2114c047045104d60198134877f00dc1df422f808e08ba098c03302610f8e02483e287cb01241f243e180920f821f4c04907d10f9e02483e68da31ad436845af8b0616ba3b4c8490ed11d0e42487428f9721243e548039092200a385c84d0e152036426880c8de7209c37947a5904e1e923b0c8270ec11d5641387548e2b209c38a47ff904e206238ec8270e391ec641387b08f5f20d440b47a3906a1e8a3afc8350ebd1cc641a87308e4b20d4392479b906a1eba3c0c79b0f011dbe3cd876e8e9b1e6c3a647498f361d223ecc7ff0fb11f3e3ff87ce8e971ffc3a5481b9052208a1d3c83d074d1f3641e883a8efb20f43be47a9907a1f323c6c78d0f511fce3c6881c8fcb1e343f247b58f1a1ed23d0c7f310351de63f987788ec71fcc3b147578fe61d5a378c8470de11e7642387a08e77211c39d46ef908a1bba3adc8450eb5196641986588e1b20c432c470b905619622fbc8250bed0e9e3ce83a680d71c3403547058e1601aa381c70500d51bde381806a80231bdc00846f38de6004237ac6f500211bc63788010a3a31ad48e845638d6e158a2afc6b70abd158635b85608acb1adc2b245978b02165a2ccc5810b311bee30586faa4ff014493f528180a24a0293ec04b24f948ce0269232a40f012c90352438b16490a937c4a724dd47d631591f4a30f095c8c35189809e462294cc0ff017146be2c491aea30b01448c2519b8c5a466a8e4c04d23914a5e30a91a0a2bf00ec8af517784ba45da8b0c03b22c14a5604b80b8846f013c11b4239809e08e211dc04f047508fe027823e87f701441fd43ff80a20ffa1fcc05107f10fde02883f687fb01441fe423d809e08f210dc03d043544960279124817b00e405e42058b1e08121d9c58d0765050e01d8142828300ec0a0413f807604fa070c04b01c1039602580e48b8b162c2e25145807645120acc04d02b1056e026815a82bf01340af415d809a0572071c04b01c5037602580dc81bf012c06f40bb807202ea05fc039017d055e0268156828b00ec0a245a58b1216922e1c58b0b8517062c585c08b7f162c2df4219807a0862110c03d0441087601e821c843f00f410f43d3807e0f4a1e8c03f07a10f5e01f83d687ab00fc1ea43d9807e0f622d3c5890b4d4a0e0259282903f013c40f46ef8dde0042949c0dd013e4a460508604a51f01ac09787230e094a361fd858d076219ba945c66f024e4a12944c60104fa09ec3379287898a131c01752858c0217fc05391a2a22740ec83283251e651f0e015802308851b5623d84b088eb1ad430a84750daa444c3e1528381f611f493e528188f249fe1d783f8a4fb028406f527b8c12082c146527980a214ba93bc42d093e11d23c4c6990c2e1ad41be8227249a1e243cd88570da9)) (q (ReplayFast.packedGroup 6 0x882a56c42307b152ae16f870aa9530b7c4d254a3a94626daa53c6ed0d81528e33b89a306e219cc4d994a3137252963769148a94726dc32386490ce219dc33a89a313560dc43648567135e269c218855f0fde215436894a186f22692a4fc53f0d5e527619a89a4a93709a41a253118cda51f49888362a9330f3c2d383110a01525e1729137062e05e40a054958cce0d8a9fdd3fb10a1524e25f855a9007200c41c549182fe4a92a47c699134944c689886cca91b0f3c280548b8052008c0a893eaa913048408f866ea90f025407a80b88e3f1ed438f548581da02cc389879b08de0f82a3ad4750ded520e2689481821a04caa3fc4590c0951f6175827b06c5514e20183a50262514c1dc547b82ee0502a3cc5ab045551de0b9825b06851d962d5822b07ce1ed43b254758e5a1d6c0a58229034e0a5406e5473806203c437b547188fa1812a37c5b50a320feaa36c60308cd51ae0be80f723f151a62d385e0a8cf1ed439b546589a20e941dc4b9b82520bd426884ff06362e6a7a6c049008a3d323bcc6230dd50b56382877905a950fea1f874ea8c7021c041855aa8c3052c0068228a8bf05f40f9545d8cb6199427e545b82fe5144a2cc08103e5515e315838d0dd151562fd846695c751542a1853f15c55156576853b15ed514e3c6872aa8a305fc2ad544f810a07caa26c1810689512e07e9272a89313a42ae544788121c1a229c4530c0951161268035008a05948fb544382d60434283814e89d7136c275866ea8830ba41a1543f8eb608aaa1ec59f07a950ee091866ea873043409854378a36156a189c263005245fc18994358b3a0872a19c257046d50c628d815aa85f01fc2f0542d8b6a1782a15c5050aa950a608b8140a84f043c0cb8130a84b025c05d542381460652a10c32503ee08b2a0fc08d019a02cc3888718a83b0234067541b89d20502a0cc07d0ab5505e2cd84eb07a9505604a80f501bd504e08080baa27b4a1c9f5852d02aa44f2a08c25f04394efe8dc93bea81f098410d53f985be0cc417c53e18e361cc40a651f9807e47e29ecc59f07b14f5630f84a708724f6424993e10c8209a420e93f927aa17829ffc4d30f9620e29fdc7cd0d594fe630f84a708724f6424b93fb0c0a027c24993e10c82107413483f10bae4ffc9fc540d8d2214fc284540b8d1246fc27f54018d6e1ad464d53b9a7720e6a9fcc4652536119a9f0c61f27c14f66253861f27b219049f0c26527f610e41a2807d27c14f6621c84a70c3e09a49fc8495083a4f6425384390c3e4fe424a841d27f60fc42eb93db0c0a50041a586c8a81303ac7d8540782f20c241a3540581220332a01c0ed1ced500621c861f27f618142538495083a09a42b383d508ca02649ffc34500fa02e29fcd3fb0872187c9fc53fb8872129c30f858b0b1219a433193ff04d2178420e84950926076c9fd53ff8c3e129c32082650b1e162410d866b0cba0cfc1a2837127fb05e418e4ddd9bba35e42d58df0a7f71b7c13493ef0a6615da9fcc1db0dbe181415d838ea7ef03e41588834a7eb1c142eac7a10ba94fce042808706894f669ec85e0a7cf01fc9f353f180fe01f41a353ef82e60d123b8c2cf05461dc41cd53eda7da2eec33e8c78a7db19d433b8b9ea7d74a1c29853e98d2a46dc8d285aca7ab10e49ec84970b1201449ea833f068a1a1c03e817302f24fa41f793eb0cce19b429853eba7d61994302809f057620d40e7827b024e00ba9f5d2890c094fa688e83fb08ca009c05c53d98b1210e436f867f0c0a0cfc9f4911d0d4e169c18193d8a7d30d5428f53e780fa0d129f2c0850689447620b911ca7c71f3442853e18c0a0aa416d53df83ee08329eecd0505ee35929edc6b90d0219fc1ea8462a7b30144946911d0d72118a9ebc2b101f20b6a9eac03f007211929e9c6d3226215fa908c2770c5a48441b153d186d60e729e7c2e526330d8c98c835ea79b06943a487d0a79705ec0a253c985da0d8a9e3c53b025a12d426a53c581fa02fa9e1c17102b94f06391872ea77f189430253bd812e06529ddc09d032939f60d48e7ca71f1a0c9c753b98ed21e429dbc33105be4ed609682faa7671bf42be53b1849e47da8f1c38904ee478c8d853af8a7615f29bbc60726ed4eb62438532a75709dc1b253a9886211329d3c31d063207e419782c5059a0e829cfd1f7273d4e968ec8740a7471a3436853a1830a0d8a8f8c38923e14e7e3f0854ca73b1fe42be539b867e3efa9ccd28906b94e5e34b86d08f8b1f1405a5395823a05629c9c6510bde157a9c8c33105be0caa9a6c37b04de4d329c7c3710d854e36344866e907b185c41e538b815e11329c4c18504da0d8a9c3c6250d4a0fd42df5385841619ec2cb538385be20ba9c0c6170da54cee99d86c2a6ff082c17c537d830e4dee25b8560a6f318ac1c486eaa6ef0edc2cc537585ca4a248be5373866a1aba9b8c3510cdd4dbe37c8562a6db46e4302536ba5120d8a9b4c58b26cf1a94337536588724c2e312930aa6c71a1c2d153618be6157a3e9c7cb0fa54d7e04a802ea6bb05bc0ab535b844e0a829acd1a524cd4d5e35285c0a42b48541945355882648929a9c2e506bd447e30c911ea6a309f41b053438b8e17020d8c1b1268615829a7c7cd0d5d4d36064861905454d2e0af91c9023e0d7a9a4c1850ac54d1e1d484fea0b3089c82c52778192) (ReplayFast.packedGroup 6 0x23ee42e80471d2651dc7528ced00923ad410085bd11ea52242dc8ebf063e3a2c49a8eb70d5223ec9d082f5027e399249ac0471d2633b40248eb5040216f447a9489245523d60248eb5008e3a4c10085b91d7e16f442e893519da19843429477063e3a9474589431d6e13ac2778eb111ea3992100c0471d26012475a8ced23e608ec01482012862148c8ae815aa863012475a80471d2647cc11d802924563adc8a88e8b10ba24d434294771d4a250c75f841d0bc1250e34289430d523ac447d84f705ea3992915c175286147ce0238e9322a23a2c0248eb5010e020c8f98eb70a360fec015815aa3e7011c749825b1d4a097475f808310ba1aa447d82f51cca45de08a813e90bb24d40248eb519da1a2442e82e50a452176757885d126a1a240238e9300923ad4676949e9d5f05c4743495b926a13240248eb500aa0164282851b0a9a3ada42ec85d00923ad420d8417010a24d434484ff097e130c0ad485d810a24d434480491d6a33b408a885d1d4a0c14915485d926a012475a841b010e0214040868910b9253e12e91f292871aa42c9895a92770ea41ea493580923ad449a85271d7924d60238e9300923ad48bb8ebf29463adc49a8085010e105c0ad8eb1022a3994268893b0d520d147524935a9463adc0248eb5008e3a4c8bb8ebf126a056c0b98ea50d5224ec4a1853b129d24d6757802b022a3994a5e868707aa3ac4268893b126a1aa42c98ea5061a3a2aa5eceaf008e3a4ca3b8ea50d5224ec47d84d105ea3ac474585a107a9528e0248eb502ea106c2ac48f585ea164c47a4eaf808e3a4c0248eb519da3abc0ba851b0836527e0ad802b291216f41fd485d808e3a4c0248eb519da217411d8029040248ae291815a90bb3adc0238e9300923ad40268ced0b7216f475f94890d52056c42e83ed01113abe74381711d6e011c74980491d6a013467694a30b7216f475f948902b6055c1f681c11d5e527c9988ea5072a1aa474f885d2455528e0238e9300923ad467694a3005600a408f823b0a46021c1fd54a382e2011c74980491d6a33b40ad81570a4607041008eaf0476527e12c825b1d3e0e5475245238a4614ac337515d810a020c8ae549d84b608eaa06c11502de056a9d0c16f02e6399417a8ea4a71307e410c52a78d024a9a9a7c29f20754c2e25c940ca5d30bac13d835ca26305dc09f49b98b8a4ba42df49b78b4e098c2d149b582f645824d9c4af135b03f423343c1895a0f0423249a58a861a34898857c8eff03dc96a44cb936e1dfc4dc89b1099626b434b94a30a7e25bc4d249af820649ca4d5c185097215924b7c3790ffa0cd49a788508eff132c3bf896f07161bb48e6496f936e07b44d8896f135a14fc80489a5066a05247e594db030205724d3c269134705f41a349898872129c98544cb8efe132c4dc886d8dda52e2265c9b70d1a21b44d189a706ce0cdc4c4867f0d761a0435f84cb1355262643689a3134e0cdc4c483670d1a528c4d789b5241221443be87cd0d5a171ca5e94c0935f1b2ca6349a790da268c3bf8989066e0da419f90b090db1a344d883710d0626244d389ab0a864e24435886d24124e8c4da83730d4a4dd24d3c37105ca1ad4a479119136a269c4d785830c1e4824218860b10a6213c40d87e904da4e842b1477fa9c226e4a4f89ad136626aca4e89a3136e1a344d88543066e1dfc41b884b27461b341bf861512de15b44d4549d85ca26cc4d594e1293e26b4435886d06e21a0c4d889b70d92150ca4e89b50d4a4a249ba936b0ad245a4a74c1d30af15276a7089b9136e1a34904938990a21f34a4e877e936753844dc86b5293e26b44d982e5291e26d42c1860f2412214c42787e906e244644c489a7135e182c21885632712206aa73c36303a60e3aa47c58b0d4a4e32955c4ff08c213f24d9c9a329c226dc4d9838f255526cea4f89ad0ada26cc4d452ab934626dc19b94e1137225bc0f6837f273526ce4d8833729c226e4346949f135a12fca518615291e214442a877d0f9a1bf4356877f0b8e14e489c89a722320d9c34094a30ace4aac27e89b3131204a41058300a9c31bb4a4f89ad0ade07b44d289b7066a53767e7938f067d4e3625f938ca93f53744b7949f137215c44d889af29c226a2a72c8370d5d538625c925523b21fd498089b6a93f1a5ca7086cd10a21f344d886972946527c4db54e18bde26bc4d894e1136d538e10594b2a9c312e42af91d929bf1fd4980482b8b0620aaa6ec1a70a0a15dc0d381ed034e141437689a502923c9c0ae938f02e6268c1988fcea9b707b479254d98c5215c48de54d78fce4952a6ac3f5270e532c29b85c524660974a69c029046d53460a48f24a99f3d4c86a94cd82e60572a65c3f50d4a14b2a47d48f0d9910b62168470a993025c1b054c7934a26e41bc89b7066a26dc4dc86990d4a162c4d894a30da221443c287cd0efe1ab42a185c71356490c25f8681044619bc16e8328a2d3162c8b4512b8d0a44aaa62c6ed0d85530e1bc919ea9531a7419a92cc9bf7097c16d477fa9461aba265c9b31312082c30494a32952160417c877f0ef61e0491f88430b321abc2658dfb0e1513363be87cd105e0bec26686aea9834fe44d254bf8d4a16faa5ec207041616944d954bb8bae186c31e54b98c3a47a2a5bc7010ecd52d69f1919ea9674fe416f9340a96348fc3f654af84c6))) (q (q (ReplayFast.packedGroup 6 0x1c8439387ab0e5a47dc062c3e10bd6039c23680c51077069cabe430dab62528c7768163008a00cc18980291b0e10a441d9075074a56e437b942b0f56087493882e9061a45c42d495a707c950ae2c883a502c601140a38033062600a437b806b0f561e341de84c92b7650ac11d8345222550ae21485a928560f92addc1470302444c2eb823aab63101c201907b107641d2a51ceed02c601140198313294641ec214883b20ea0e94add95b900d61e34ad88591077a13242a955b1805256c410e55b9803a0054adc55bb88520114189810b003a0054282814f0e6647dcadcc0e7011256de0bf8fa8ab630ba477694a320f620ec83a83a50852058c0858d8724e20c348b885a92b3e569e2828552ab3f053c9b3d46707c90c3617484290046007400a80290ab20c342f0928726cd49c617484290d120c64ac9948f0bc120ee2148029005650f42cf821d05d249c441d54a382c6042c014802b28861cbc39194a320ea50f42cf84c9043a0bbc09954a3a8861cbc39181632946520c2c882ef043954b60b180450626008c213842320f241d4a39952d1c690c4eacf906504aa42041269019048e40ec12080291b0e56c4ad38312ab6b44cc0a554a389a20e94a2194a3077956c6ad8959f20ca093480c802904820862ad9c17f0f8956c6acf82e92b5f1a0c18c45b38b66188411c544185de0cfa938c42300560604ac9941724e2510418e948f2b5b167c2f055ab8b5208eaad4d03b2b4f16dc11d55a582fa3ea2ad1c023017156862dc823aab3f0904aced3311f51566e11b903aab33547c74a556d832e55b2acbc42307a9565620e83faab270604ac8c4290ab5563e0cb8e352b1b03f4ac5c46101755626ac28e348ab306042148558ab0f007400a841f24515616222958381fa02eaac0c1711f5155fe07e80b8aafb037c74a557b888a1124abcc0bb1c6950d6090802929125554a1a5577847640eaabac4c909a20f4483a55738752105c1e8557188ba12c22aac4210aa955be0788449016555b604780b2aad710141f0556984d20222a8ec44920fa139483a54fd82c65474a7e5395836e4e52ab3c08d01d20332ab2c11d02b5558e04a80f50175558613191588c5318a4374555f884a156aaaec1172835511e0249446aab7005400e8088aab3004c00d8088aaaf45fc0a05555861a0c0c337555380fa02042ad84bf0ab955469f89272aa9f0eac1e9554d884a11fc28983f6aa9701241d292e2aa93026404d8604aa8f167c1e9543d884650f2aa2c29f0195550e12b9388aa8311bc066553f83520a6c065553d80fe021c05d802707a154ee0d49404aa1f00cca875539806605ac208950eaa6f0e942d583e2aa6b073c96a5533897e14da3e2c03901fa0222251c40b01da112404687c50945121623e84850c0954c620183a507c20ee4a97c79d0f594aa62b592a889131a641bc83312442467a15ac489091e1812155c2ab056a1812a96c40101021e7ca328445017517ae283814c8527043c17a812e85170a2c2f58292aa5710742dc927e863f167418f552983ee1d8c3ab820d059e08a2a93c76304594ec601a8167008a10549d8527d891649f2a0dc17b2835549624683f6aa47090c0fb8210aa4309a413085a4aa3f1234959551da78204c2a8dc07d01021562a8cc09f05560382a8bc417091a4bba8a3c107228d545601b840d23ed544e04880caa9af02748d14cfb896e535a67bccfb1aaa367417b8cf6aa23058ca7ec10d0295374e6e98dd9081637aa923d4fd248e3592a87d1f70e4e04c2a86c0f5012a0372a08c5890b1e5042a24c17b2891542e0429458aa1303cc0758ce4a5374a6c1e9550782de04540a055058206540e0bb81f299f7540c67d82f119e5540e17982f51ab1540669c8d3d072e34d29f2c58b0b1209a49f285e0a9ff117c05d53fd867e4ff41a254fd849e09246a84dd38826103c6e9522783ee489a09ac7030e4604d24f6c9ef0b9227b2a7dc4f308c20f5a62ecc5d18c153e600d806d0175256e185895aa9ef05e4a7ac26506893366023804319b153ce04a80e09d6b106c75a4cfd99fa141c67754f1810a021c1a34c1582e207040f44c1382ee05123edcc17182a1724609454b829a1f6c2a554ef822e050aa76c0e923ed45de0b79176a9d70cd45be54e18d7a36b2a6dc5890b1609a42f08085068d256e2c4858f12b5531e35e8df6a983008c05d54bd8b263502a51c7a50e65527e35e8d4e98bf008c09f4c5d8b12162c62f85c918b951de33186690b161634299853108fe0fe2a18cded0d5236b29d0c4290bc149460698496a427162c2c7823aa3e71af46a451eda42613522cac607076e16526f9cddb09a237ca8aec4b90ac13afe2c4858d09ca0f5275bc7a10e093ad62c5858d0a260fea758c69d06ea499c113925090eb21c443a80889d5f116c749c41f07a53a2e1928d089cdf2eac1988bee9ccb359468282f51b6136860bc814499db35542c98da092b7098410e494f9a7234c417a8cf0928737846f785071a4124d6134833c91f701fc0f948f589d24f2a42ec4330ac51ffe37691ec8e1319fc3644201883a253a02bc04500ae39ba02cc7090a95015e67680471d26012475a82010b7a23d4a44805724563ada02bc8fb0b2221740238e9328ee3a9467680491d6a08042de88f5291216e475f85a900b2015c35485d10ffe1f844ad8eaf02b5) (ReplayFast.packedGroup 6 0x13242ae40ab816256640558eed0626042c00a802b024604c439087270eb61e940a8818f088a268c83a840d28ca0efc1dc90770b22003c20e91590402178481d85a9045a3ea4144c17102fa444a0c7ceed01565664058802b024653040a8c3130216039c080953920f1048e26484d120ea41f4211846107a102c677680ab2b3238d441d80b1051241ec0b583a7021604c4393865b062600ac18681510246543ca9c9515080e41e483a90770b360fdc25383d28247556c83d816b01e203a47d490791d2a05c40be8123031e41da1d3c31302161004213942b2a1d05462828e35107602ac0858eed01620a2483d816b02621c84396865f0cb60c34aad81511e66053c29980292b425694889430d821605ac09887272b320c4c01580e72a72545483c90750b3612bc1e94289ab320c4c085801d002a00ac214941720ea0a2479981632b6e022407394a32a1d0a2621495990626042c00e801502ea022407382892a1e100ca1b9076851304747b5808f002a10a400e81750112019c0b48fa920ca45cc8b880f72b2641e474a85050a3641dc1d2948481633bb46c380b102c605ac0b48f3320f64194ad39488816338d441d80ab1dda042c00e8015005604c405880e701e203a47d490791d2a109c8b9808920f605c40be818f20ee12049ef8122831f3ccc390872d0216008c0148d870bd6510c0d3911301be03742d982b928e1048e011801d002a00ac24083f701be071ca4540b19c6a20ec055810b1dda04c439387150e421ce4acc830d203200cc1898023003a0054014802b1b0a361ca878401285a1114a969539081a101c83a907707a246fcaa3866f02463dacad0808f207602c40fb82890de610bc22587b9074e12ec0c755479b0e199c2da83fb0a3e41faa96ceed015638d441d942d088a566408583132a1e1004015907b2a5a41d41e884e520f954b620094a38816528aa16d59902160c4ca87840102621c9c38a802b1b0e02cc005808f011a3dac74a811d024a048c799866f285a41eca379077080a528aa16c10b0626543c2008131006600aca9c956b20f241dc24093df8b6a0fe241dd59901560c3480c8eed00660c4c085801d0056132441d907b02d6134483a907d08460f44222845b20f203c420891f70e061c9c388812f01660bd404690651d2a51ac7d4483b899210a4a8e8fa88257060449a40ab861a406477680ab099204ac0968fa927be38d40cb8f6b20fa047409281231e6620eca16907b2a3b05fc2ae542d907601142648033062600a40158d8709a255d483a845b07aa41e42c8859b01e2104433787030ea2548cad453df8046007407e80bb09ce41ec26890751347118483e44e7885256ca055cfa91dda50b4a1a8f3302c60c3480c80330626361ca968f6b024a048caa38e3520fa02acaad80e7020a41e44d1907b0aba156c273951d09ca19bc83a85190816552c83b49a3820a41e40738163008a00cc189810b082247dc3938133041b0bbc17a89a320c902ae776830d285a50d479995471c6a41f40b18045203200cc189810b005205fc0be907b20ca0c5417a81330e4e1d54055820d27be003c81d956b2b4241daab5c40724e102ae18980ab015e47dca8a841120ea41e422d8b850a8e2e1aaa3c0232afd54b601181972afe38d2a1ac01d023a3dac0cb8fa91c6a05c43e2542d8102100420e84270852108c83b907920f641d40b5883b285a3cca41dc42920f605ac2119075083a41dc1d2842720f21004040810b0046141ca9687ab0e5a55ac2f5846d08de20eaa16c0330626008c08e8f6b032e38d4a4380bb1d2a1114adc430d9dda00cc1898023003a0c34799811d1ed6551c7d48171286a56c4a1681971c6a41f43e280fd290e02ec22f958f083a3a54222907920ea41dcadcc0ed2a9556c60b8802b099250f483a84d120f6514e214855ca85b3bb41868f33286a56647d481712a8e0c4c0858023003a0054a16950f20ea039c0449159084e41dc83c945301e21114abc54359b0e05ac0b4907b20ca50d4ad3c51d2b2556660149598a85b0c347998fa902e2551c7768313021600746c3942d23f241dc07380492a1d5666024804720ee568481d5547861a3ccc6c384012b6241dca169075081a41ec2cec175286d0c366c3830d20ee1074a1690750b3a1034205907b294741e47d4917382fe0414aad459d861a41dc20e802900561674a3794a300fa551c10c821b05d245caaa3c023003a00540148d872b264a1caaa8342a9470054adb91588b3b00a483d859d043145c603e87c5020a38d422490788b3b45c42ce8eed1b0e0c3483b942d20ea058c02280330626005417782e929060c6439394a323ed45c66c3830d20ee50b483a841d1dda058c022814700660c4c0858029043a0bbc17494830e421c9c396875b23ee039caa39171063216a42dc865f2076444c093814b045e069c061959920fd551e00a94a381ce56948ac540b8046007400a8029281550b620e8023003a0054014802b287a167c8df821d05d21a24a16866e861b3bb40b1804500660c4c0858023003a0054014802b2b620c3483d80c520ea108ca1e859f2a8e13248df821d05de1a2409984fd25561c9c22d8e3523ee50ae0789078818b141c0b1804500660c4c085802300520e94268927129060bbc10e8591077a1e7c3ce87ab0e5a031438152718a0e0114189810b0046)) (q (ReplayFast.packedGroup 6 0x5c4058907b1dda000c2689075025e012402190771d2a105c07b955a825f3bb40858023018a04747b58fa9016241ec00184d120ea41f4ac781210156420420a8313031e00cc8fb8727025e0bbc014821920320bd440c9064800b06b4aa040039f52063c062811d1ed602ac84080b120f610540908eed00660c4c08580230052000ca1a8197010238d483e9583290e562c2228e9520ea010c8fb87030e4e1e741df8132800703147d48171031e02ac84080b120f610540908eed0626042c011801d002a543c09880490086000c002872720ee3a5438a87a501ee022420b90752ade56241dc418f81ce031400e8015031e0214144430d8b660f92144c0c501ce41fc7d4820d838607aa0c7d581011103160559081016241ec20a81211dda0c4c085802b1e660114062818f20ea1344a87820d0a0a141c83f9077061a106483c80f101da3ea471a8e95091a071ca0a420d882a0a24354959d20c9063e0628f3301564204058907b082a0484776820d031e3ea2106c04500660c4c085802b0a0a141c83f9077082e0fdc186846d08fe1c1ca8790790f8e14ecaba84450941063e011818f1c6a03f42cd418f841a41dc20b80c51e6601140559081016241ec20a81211dda00cc189810b00560cf4832817d2ab6039c07b87032a1e3a54388818e867b41dc20b841500660c4c085802b0d520a24264957507aa164419e907908b641f219ec04501e24fd2144c1310fba1532106c0c51e6601140559081016241ec20a81211dda0c4c08580230056083414494430e5e1cb4391813120fa562c71a947320f2107c22d957485133bb40559081024202c483d8f33008a0314106841500660c4c01485b3074e38d41448e95067a41e423780ed07ce13ae3da806a867b008c2754289805202ac84085b3018a3ccc058907b082a0484776810b0baa40ec8898289064e41cc19e81c505de5054097846d0e421eac1f345d59e6600a411b82bd20e60c8c9989064874f00a405590810b66031479980b120f6048477685d5046e0e9c07880e920f23a54ac382bd02fa41cc1919064874f0114106841500660c4c0858023288e1bdca8787130f561cb426483e7104e41f423681a7074e55f22eac0c51e6601140559081016241ec20a81211dda00cc189810b22260a24ac3833d20f20bbc078928e8b6716a42d59576874f023405984450ad1083620a80330626042c015808101ce03f407b94472a1e38d474a8713031f55d4046844501650316799804501564204058907b082a04847768033062600a40c790770a0e3ea40629075074e039c07e80f7020a511c37b8e351d2a41e438d87ab08de50741f382950b56566a062c0b120f602ac840841502423bb401983a5018a49c480c820d29050e9e0559081016241ec20a81211dda0c4c01583a720f2561c20f817d20ca1aa483e845b2aea0f4c2a685910baa1f8a275c45d01750e9e0559081016241ec0908eed00460e9c2758e350b37562c83e44eb81564204058907b02fa41943548085008a10540908eed00660c4c08580290056361c078947323ee41f439687e1029e153414483232aea462411b907308aa0adc30243a7808a1054189802320fa562c71a84eb28e5063e7998023031e020420c841720f241d4abd83a7016241ec77684d1008a02ac8408415024200cc189802923ee1c0c393879d29060efe1df82ef0b22164c10e901889d71cb441381a703d50e9e07880ed1c6a521c74a418f9f5241fc0c785051e6601140559081016241ec20a81211dda00cc189810b0046007400a84e7029a1ccc39b91f70fca039c044817d20ca1aa42a684d120ea41f4ac783a689cf069c0f6418f9e66139c0c781a703da3ea2273c02b008a02ac84080b120f610540908eed00660c4c39991f720fe0c361fb847f2a4a41e40768e94831f00ac1fd83f708da3ccc02280ab210202c483d841502423bb40198313021600a40a5907f08fe549483c8e9501da1bdc38b953b01a23dac14a823720760c9c8398847210502c60588fa882a30404a7f40b1824202ac8408eed00660c4c00e801502fe10bc83c841301623ccc022815120ee41fc0c7830d0f8a022471a80e701ee51cc74a871708de54ec1d3d20f1ed50c360bf9336831f069c0de81c71ed63a54076809108de511c38d80cc82a341fc20d817f254102c60bf80b1074e41da058c11d1ed602ac840842f20f2104c0bf81211dda00cc189810b003a00540158049016241d421094350f8a022471a80e7011e511ca878713099202cc22283d08163012408e8f6b082600cc18980b11c6a065c04780f1246e55ba058c11d1ed605fc0198313004603f405881eb290e069c74a80ed288e1c6ca02412181564204776802902c2019c0b1816b02d23ea4799907b20ca04740908f6b02a238d40cb808f061a41d41d39077074a063c83c842f884a45ca1d3c41b286d0c3608f802b1b0e1084186948909d60f543438342861b14742ad418f9b0e1124ab787130f460eec1dc85910b26132480c821d2aaa14742a941519dda058c799816b20f63ea4033816101564204011801d005203f43e2841b0842109483b907520f20e94058958502a21eb43ce83bb0b22164c10d901882a30e94a9b83e32b5640ea058c46d08de41fc74a81d701bd02ae776801d016202ac0b58150815702c400e80ab02a341ec2738fa88247) (q (ReplayFast.packedGroup 6 0x56fe9fc89e2a7b31c5c9ec55bda9621662addc0ff017d56e62fd8462ab6f1bfc42155b5ab520db41b58ab0a25b168c89685a4a34f009c8d343d187560f42ad8c3872a5956b67aa819b1c2556a64e783691341569e348853d0d5d56962e382070b49568677c8f75032e390aac3d58717760cc4602559d80a20fcc017559b82024a52accc49d08d54b762fe86010c064b72ac7cfc7072a3eca6d7cdaf1b561c2aac4c1431df142fe8638ef909a242faac3c337066a2e02ac2c04d00960792ac1c07d01c1481e161920705955606aa185b70b4955f601593deaaf71adc25b882caaf30d1418d512d842a44b2abbc5a7136e0862abac68d0d2e3182ab7c61f087249bc2499487127611928f0c62d23c155ae13b838706c9552e21c926f290e119aaa3c37f0da54b968d084b925ca213aaa0c097017954fe172953f022e44dca078318aa7f0b94a4b821b010609840a08318aa6f02940ca478786520a843bb878682b305cc0ac552d84ee45f2a94c0d30931549608a8158aa3f283c60b80af15d95466346869917b5179e34985e6aa2b00f403c803b00ee0d1418a550fa7fa0c5aa7fd48528f953f61b482cf04de49eaa79c36b06d2264aa64c33106ea42a2a51c227242a52662e49266a91710741fb5485804a00a40ca4c67817a0264a644c3b98ce10cc61d548386661a4c35653bf8b164efa89ec56d227951e61269528a8e7100caa5496f8d1a25ba946c051251941fe20a907e8c9b06a4326400581da0012a38c0912a7d51be03b948aa8d704549ae54658d0e526295fc4b7257d4b5e33c92d6829f059c0a747a3809a1e8a149c169052502ae07680aaa893103ca9b45eb82ce17aaa21c1bd03d5507e074941ea87709a4a355439849251e2966c68f259913de13184f6a2cf10748b3421d84c60872a1bc3710b6550d60bf955ea81704eca05543384ba56821e0c43b078150b60e8951e90571844415541d81d25072a04c25f0435500e0769408a5df03cca01482782c6209a2d6c6950b5949063519240855b096415651b38c3a46ca40bc03b102d4a060bb9428a30f03e4a8c40578086015a49dc417127503d607a94f29d7f108475f47798d421de28c2c41725dd3ac620c9280925f07e48c347e1882e46123c4c62d01b60b2a2f4c2e90fc1179e19a86ac879717741e545e595ce17943768c7118e61a34504836d0bce2d44418833517a9179e6328ae70c4217943768c7318e21a343048c6d0b12182c60885e3126224bc13b8605243a1b3442787e90bce06140c38365070e29d22f3c5e90ac51796573860918da19fc3058c1125be4524632942b18de1e2463985e708b617942d145e78f1231cc30e8ae70c1630443048c6d0cfe4b7ca158c6f2292162431e85c70bce1154302827716a20dc45cc8eb117a9179e573860b1822182463692df0cfe31948a4942b18de1e24639861d0c7a17962e38c710b4e081c34783670bce17941b88b9917aa19dc75894b316a212e41c4876518b51e26573860b18221824636867f25be50ac63791490b12178c1b88b990d2a1e245a8862104ee1814228863d0b8e31c433b833727f74fec366542b8bae52ec22d85a28f131824636914906e22e643c48bd4a8331be48cf541788be190a90fc265243d4fd6416878306510c3e0bc8145061e555a9efc5a507a94f6620880f30ded4d8e08080bea543106423f83fc89ef108cad644e389c613dc337414f8a0e04440a75291808a059c383528f84324d8c10d5271810e020431082daa46f09242c981f7041d48a607c80e12a324a428b9c56d0a5d45c613c82bf2521459e2dc83f8a2b309742db85e0a28f074495950838c3e1902840c42327b108762cf821ca0ff095483ec16d0e0d41e607f9294a0ef03e496a5075820a07ca81dc10108be5092799c02107a5268e082927291f703ec070484784ce451a051c0a50146181241dc45b09ca55ca40cc0a508851f8e8d7823a8fc30b9c01747dd805a086a3e3c1f928651ee607d84b08f4b187c8b347a382e248a23b2c6a324891ce6315838d0dc90aae155873781f220d238ac41907f1193e0bb81e88c9b54ec08895b485930204a0c42c1859217f416045f78c9e19342fb45d594da15bc62145b38d061b222cdc58d0b120f52250c0f7256510be07e9294877f186c2df43b98c3619021d3c84b252d0cf61ef85c90fad0c4e08694fc861b058ca1c428987a255cc1d58492831f1aa417a8ba48263037c06e846d052a1d92097c1252875046e046811a80073ea40018121810623ea08dc0e9016503160fb82288007000c7d440b188360222055c0912a81000e001811b023200740158d8702ee02ac83c80b12ab61f1471a80c50826102c2088405210241d483d9077282e51bc33740c5822e3dac08a8f3301ee3a540d4808f0062039c0228313018a41dcaa0871b20fa1c1c0b3944920f5031608b8f6b022a3ccc0d48031008a0c4c085802b018a41ec0b386f70e2e1cb4a02814d08da14141fb40c5a89241f2058c0812a06000a055c00302ee0454799810b003a0054014842f020a561c83d808920ea059c20084270832420483b8507074a07ac0d385eb0e661ec418640038626042c011801d002a3bb401980ab21020484058907b082a031408e8f6b031e3ea40b8800320f20414ac3808920ea106426890770092552ca878445032e55e2001c0c51f52) (ReplayFast.packedGroup 6 0xb94a8a867529fe4c644558a4d2c4e54b413b92a90f4a46a422a94e9022e437c4b784d11e0159ee1b8868d15f60b944188b5f2a5a56c413b81ed29fe4c64b1387a529d23f72b30d64d066a1e441bc868d0cea59842658617233e214c42887770f9a179cad385c7142a2664167826f0542088c11395db1451598650f85d506e21e4417295b112fe4c640c29660ac9b1e443468be913b6599c52f83712b622cb455d836d2bc30df49b0c617233e215c37f91fc8f2317545fc8a2d06e22c241b693610baa0dc464a84b717f20cd433a84c9161257843c895b1190e2db429e82cf2c991e462ea938f06e2325425b8bf9066a0b9433a84c916125784ad88b6d266a1e4c3c887cd0fd24dcc29c937b24be0614628835f0ada4f5485855e1945a32541728a8b03da53fc98c81872c4e0e747e88791071e1fa4af092a8a6c30dcc1ba952d16d920be41787e926c159e630f84a70c812e3e25b83350d1a1ad433a957b27ea20e41118b8f0bcd59c634689c7066e59c2b3bd317104959d606d926eace7185c8cf5629894e58a49ff55c98c2e57229e8c33727a13ba64e38aa9163e596c4184ee79dd21af477356618d1a59849815671899659b44cc566f94ae599c4e3566d86d220c29dcc36929fa0b3c9dc566b8df24952af5d1b72bd6213ab34c36d1061599e98181872cc31be49bd55fd8d7a3d62aebc1e503c2027407055c98c2a2d22954c62123cd47a6210855ca1a314c429784c507f136a612c82da9b4b14c42978669098e131402895fc94fb18ac8f34a6d825a43446d08f0e8dcf15bc373477194ae4e0c52f45d58dda187433a84c90ee23cfc19f94eb1b521adc25b8a6d0aa629f49548a1517462f841b593b707161dec37491d90ba929f6264855329d60cfc33a8a7d14ae25fc52f853d06d64edc6d294ab0ef529b630e850523d249045368a5712fe297c1b593b70ef6476492f4da9a9d60cfc33a84c92cc2287c5d48be90aa631ec1b593b7096a14f43bd8da51b5252aa954c53d21953cfe376938e971f171c92147718dda18740d38b8f2b924e3c19f94eb2bae1dc4253843924d218f479f92a9234e41dc24a966724365652b33c359069a1e9432e86c29e7f13242a981a7030e28544ed95d90a7a05240ae8f3e8ee34e3c0d385750dc61ba432d83730d860d3495481870ee227eaaebc6ed034e2e3c8d891f504ee198c3d28574ab93069c0f684c90aa631ec9c7853d067e53ac7e352a9834e07b419f94eb1ead2e3e0d386ed09924aa43b286a306e607b4b33938f23620cfca7595c913f62e3c0c3812d1eae53bc76555c9a9d60cfc25b86b7034e07b433a87712b921fac3f8874d2bae34dc58f938316591dc6a7581870996271c4cc83690ee1599e0d381ed0992312c50f838917d22d7c19a80c9271e2ea419f812d1cf23b2c071807d02891dc630c80c904de1dc2b32c33f29d64342b31c3530c095986b2e8a80aa97129caa5565f8bae1902b2ec6a30ade46f22ead25f0ba957f6afe8604a7ff129caf34a6d8baa29b42b58a7c8bab069c2b885d48fa319d49ff93728f9f129c21c84648ca713543e887cf0f022104329565b86da0dac554513fa27e497ab2cd2b9029958e61b896389c1b06747065657a7ce517ab2ad59d1371194e32986aeaca749cc0bf80810ab94d0634982df26824eda9dac67515762aa4a5582df06d61dec9da56518e122ebc857564fa27e4deab26c33526e656deadb83a2ac971dbc3f85647ac8e4dcab24c17f03e1591e41b94ab8d2652aab22c6230b7d57deafb814cac671a8c3159632ac8719fc2d356418ae21de2b1fc50d0aa558ce2b79632ac7b00fc01e85a6ac770ddc1d05639871254b2b1bc36929912ebe5818369175d58d61bb839ca9d70cdca755633871a1baa9b9c69326e54b5e25b92d6ac633f2c1bb86df1f7d58be036802eabff04b4aff562d82520beab08d61109a54cd61ba9334ac5718841c75629a90e1252b13c65d0b1254fab12c051250e148c093562384de0b3c1475621aa9202f2b0fd5730b452d0e56982cf1685587619a85e70736586e2e382cd0c8158662c983baac2f2fc41ba8b64ac2b065c7115613869a3f6ab08c5c7076a168ab07c277070e0d82b06c2e52ad50a96023804305494ed619893b4851b081c146560b809e01442e2476184521d843995609840e0812b03c08704711cee39d818c899b1a4c16f84ccac0b061c0cf5599876a5662b01c3951fc95806019803709ad57feac3833f1df2304c7e4517fa2fe050aafad5f527f157f613c8275005d57ee09484d4abf346a423155f78de61ccaafac8070b3157ce6d584ccabe300b41e29576909b19d442655a78cea569aaf5c6752bd5396e87f84491cb557be1cb8fde909b1a4442646538ca60beaaf6d0652b7638fa8cacf7529de3be22d7c2a1232a16baaf5c5830d1e55ea266c675099957a611185c0abcf10e423355e587263f92af1c2352bb557862158564abbf36bc3bd55ddabb2480a9c1c6932705576e3529242851f02bc305828eabb3020c03e82daabaf03240d955d584ca574e9f382daaba3099416d55cf833a3f6a1d5c3ab088557360bc9428ab9706647ab55c9896e10cc2b255c7a2a601fc998512d871209dc1b046878d0e44b2777ceef1eda065c71c55c588ae18129d5c389275556f633c83b72b7a570e25b95c18862159205dd5490175))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc5cd4131849204c2966c5c92cc24b32b4fc5d72559200e30485c9270a200c966569d884a12c2b4dc65b0dc559163509644ad33129c249569783fe08fa63fc4b7096a31fab4ac0f124495a4e03e84b0a6470204991569181b64502406c80d23595a3ea448156ac2319fc2a186750f521f349d9d611235921069d98840ac3b1a94b0e568d882a152ab30c8032cc15a2eb4184ccad13319429f8c58ad0f0ea41e956858e4a0c32b41c6750a864dcab40c6210c7d59fe0698108acfb187c24a56678c924a72216c49f0859597e30d965ea5eb1a1495683cf0b8e4bd427c536d8c3e4db22a5c1670a951a2634484f909fa0f24b33567b895a0f24320842909f5504eaa49412a90719dca4156718c2a2692b37c4210a0159ae2409172acd359acaff535b8c364d6ab33c13d011159961da8500acc319cc3038596acb70cd485d432b866a0caab28c5ef0ac9593635287e0a87f07dca1f8210a71710c4305938aac3f150c266561d87ea14daaffc615233d57ce35286270b8157ae0cd8e28abd3186c2e145bf8bb21a9430d83ed87da16faadec66d0409430621c90c0a97f189ca5f55898d4a175c92155818c461a84af445098c361422abdd59d0b8950be040942ea77707449dd549785ca0c7408b9496aadf03ec41a552587de0ecaa55c04d009607729fac65b2b014d6e2eb935aa76b196c8d95375896e12d463d535bac3e170a9a0c2c104ba4b22981d4ef02860bb41af52fb84ba08f295ec617232b209437c91a0a2931a0c1b89374905f1adc3668851105e213a87bc4a72add430630f84a72c5224ec23143418b02181c1a050bf81820b2a857c3c50765213630785b08a131a4429e84b50faa1f3428492fb10993ba607b80de9b574d8cadd8642971f1a8c3374b7d866e1a34b364771807e00ec85f46c584de0b3c9ad45d590961d9a0b7c16f2a4913362ea868d099a1324860833f29d61dc42b48b7d171e1b140c2834d232a42dc096837913b52e3e2ea868d21820cfca75877116fa133426485691b560d9c87b84b70d6a19d4b3893b52cd24d0459646c5899209dc362837306f20d944ed82ed025a5622362d5a7070e1b125becb7d06f23ba23b8d0c129d60cfc87b84b70baa1a3435a84cd0cea13249819149171e0614ae187eb0ee2064c05e85692ca2465472190af0c0e56f40ce82f7138d1dc6a75833f147e295c1b48d9b0ee12e3e98190f70baa1a345c7934325794ede1fa86a50c4a26e29a1c37906fa2cb25c7c5d50d1a43dc9819149218253ac19f827706c60d8416e866706e60e1caf58a5f147e295c5438369171d4c0e86094eb067e43dc2ea868d099a19d45658b8517824d0c1b4837905be366c854957b070e213c9818a68a69b0df4b3953438d1a2b2c5c28b3d066e59b295ed2bd0da1452695e9302a1ef175434684cd09922bec8608ba9066e59b45af856917522bec6108a1f015e1bec647858921bb188419f96211c85430626684c91b5f0dc487b45d5899a13242ea8daf06e215a451695ff176536be2ea84cd09920dc437685692cc92ebe167934c8d8b07b47e445d5a76e1b1426684c90ad22ecc19b84cd0baa4372362d3b70d8a1bb48a4833f29d642d4a75833f099a132430e8daf21820edc5d752e18d4a4daa410c5830c26089c4104a6d8c3a5972362c6c5099a30bc2648371170a0cdc376856914da27aa362c4cd185e1b141b991f18dda4cea362c4cd184212dc35b8c2f0cea1b145c283370dda47c48a48b3d18522f0419f85810d260b7ca5592e127ea528c41b8c1b0c3a088c61585e70d464d0a362c4cd185e132437686830d8952b62eb9386a1bb30bc2648709215e327ca7883b707b243729dbc4cd099243de34185690d913c3e2b492de9b5f52b41ec841f0c791b162b486c49213099499847919e1e443426890f6899b13343c8836906d626623c8c791099a596c4e345d586d628b2266c79129d60cfc6d786b50d1a24241bc85d51dd257cc6d984cd276d57ce4848791067e53ac6d7868d06f2175477482df0d6a1af4af993b790a21ff2774cba92cde3ba41c395a68bab36bc48483790d1a1ad43c894eb067e17546cd93b7099a1e4c1ce53b7a1524edc58f883115514ede6ce8277070e1e942bc90b0921336bc346879129d60cfc2648b7d17d2241c48493b713b62aec09688312cce2cb452f8277070e587477e814329de04641b2561d84ee1af43108dad1df21814a77921d06c9569e85d86bd216d4ede3c88b7d29d60cfc26489db025a3bd46098fbc9b5f175464a84b70d6e17545fc86930f222ecc16f94eb067e19d4ad38a2d276e1deca558daf0d7a36caad3c5d517f21e445d994eb067e19d46cd94ab0ef64edc5164b8f86f2366c5c752e18992141429e90df8aa6432a3c8c7910d1a59341bc83352cc2437c1b6961d2cce4b8451f868d152a185c8cf885310a2213c40887cd0fd2569c92f8af315b210e430f84a70ada26242498b0507b6589e11385b0ac3b598486f836d15f5437eb3085d52c9a0cd43c8868d099259ecb3390df25c20de43468675152a185c8cf884f0fd2497c56c861f094e5872970c3712b6228fa86fc4c90baa1e44b268379066a59ec1b8868d0cea20c486f95b125c2129c3fe861f2c3b214442b87cd0dfe5872970cb492b924b848cf50df8f221a34b2683351062598434183710d9213242ea967b2cce) (ReplayFast.packedGroup 6 0xea424a50bf844642fa901d3f128bd464e21988232472126a833c36b025a5812651c7e10a5d32861b8952c9927175c8ce4c2d88320fea24dc69b2325110625b930481b3110406c849a97ef1bb49534bb18b1616242f04b6b8b8a17041d7948a960f1a0c3e3823704b60c5a544c263043528ae30d858b2ade597a4a6c2eb04f60d92001c94d000628ac1c38c2d2ad60b9419f8bf717620cc413b95a706c128ae5838b6b059e28ac5448ca11946185c5fb83711925411eaa4929899432a241b88bb1067e2fdc001838b160e2dac167894d0662419c8d986a11942452c8234a8996d628ac58382cf000630b44a68bf715120e2c1af907305ca576490194c917612a265fb8a2b160e0b3c65186171512324e2448bb0951330b4172835f1946000c5158b07059e25343cc96ec800728ac6169331192644b49d28a89065e2fdc1988bb10d060c5c3e39329160e2dac167947d0006097ca52821a8007000c9ae91129513324c6168b07266244b45b582cf03da2a249f395d11f5228ae583836d14554e965838c9303da2fdc1728bb1067e0da41988fbca6634cc4649cc9306e22ec2649cbf705de0cfc1988a8983da2a246168a2b1eae061c649533197ee30b4583931905ca2ec419f836906625c4283bc431274930b66168c9298e3096c9fe4c4f8d060c7418c8261266130b66388ca3160e28ac1b693ab06b20d341c58389151207b45b58d3d059e3ea483c90771c2e39ec05780c9185a1e9462753ab98e2328c4a68bf70dda47c49c78bb11b9b0cfc19895a6904309bc167882098e306144a693ab109e1fa4638885d189d31c64a693ab109e1fa40c2856326f610c4638970d185a44641a683531b9a1e929d5c7fd17ed4e962b18c85a74a06824a8c84b23b212e4b2891a0929b2fdc1bc8ca32e2a2dac4a69639176125365fb837715120de4651971516d60bbc19f894d0dda515a4a6c94d12a20ddc544837919465c545b58a2b2e2e4eac0c98191234606141989633190a1a7c64984b90c5609dc1b98b070ae2074462782c7059610cc94c82230aca1fb44089719015e30b453e91a9046a32848c9c61123255c663768e46ae2f0de465183730cce46cab8ac37517ed5c4e1e38568a793050ca7793c8addb0e1cb76571183da3ef2b87c097005d4c5e98b8562ae1b4dec2b18c710862159c616570b805a021c1ea5709ac3e328c29d8c8cae0f1a0c01e803b063555e63418079007a00ec03b9578861f1a0c18b830f0639436e35e90daa5e3175c97885c0ad333a040d78f20867b184419e549988725a62406c6930b922034a4c57058c3a18f28d6c61b137145be20e83f88b2b45bc91f883f0a8646b43288594a82f17f404c9299282d5aa63d292692d5209dcb775703a3b2157ab80c63d0c7e041c25856ff8c06118a6d4c0f9055e36a2250c1b909412c961c18b24adfb17242d656fb86f20df459356f98b924fa297ed1d925f95bde92f86f98df23adab7ac37f06f225cab79c385070225cab78c3ef09255bbe07f8534a7030df49c056ed96d61b3c5fb4a4f86f21ff22e9c37d06fe293a25ac3b5096a174ab75c2cf0515174e29d84d289af10c425b8607076e1ad42c0937710924b5c3f687eb247e1eec40d87a922de1134225860f09ae093c20980f102d6174ab74c7ef10aa1b4aa6ac62529a95b9e02480471099596e2a1857ca8330de4b2d4eb78c2a1b32412d4191049174e75b85d2a9630dfc98f5377909252c49bb510f8aa6443ab72c41b07f55b8e19b96deadc31fdc3fa87e910964a7432886d0adbf0dfc92d93a2adbb061c7b15569884e55a2b6dc43125c95b6619b86770d595b5e29f9120adab1fd42be56d38aa64432b68c61525c95b3e34686cca3db497c09684b723d95b3642a86fd22715b2e16f867d1059530e34c94c2ad930d9c88c56c78ac61be43fe42a784b207fc1538236a44f090c91354618e621d7ca3056c5811a032ab61c421007e012c07c921ead83427477984d1211d569633b877d0f9a4fe4ad29482a2770ddc52d4bb582ee458247fc8ff17120cfc19a89cf176a2ac4057913b1c8e4f147e7513b939e2e2455880af227557b6add93c51f6944ee35e8fc9278a5b025dac8ff067e0cd45da89cf17122ac41b680af059e367471f8b23017a1884aa44bb591fe0cfc19a89cf17122ac41b680af2bd923fe4208b9f067e0cd455885670d0223fc47e96c3255a433c5da85c91772186c7e481ed2d8a44ec83556c5976626bc08190c703e614fc0bb9333174d5b0e55892a70ace23fc47e86370c5e3f2483581ed22770b3c5918277070e44ecb5656c19c8e1af472156bfa05e1af4815568b8f9a5a2ab5ec36929c55aee21c84a708c52106266854310825a0ab5cc2e504ee56c41b180a303295ade05e954104fa0d8ab5ac0232d6701f409f470d8d6e4a7c25c870cad6318ccaa456af871e45f239fc3f10d4d1bce379873f03195ab6ab5866b243a4aa2b55c27722d15aa6253861f0c794c8613b9320abf312e492a54658ace446495392ad22560f3ca328635042a130cafc56a79f9e5a967de96a38d7a3f22b50ca352bb62872b30d19d2a861702a1fc243287d588e1b69622ac33103cb0c400581220012a38c0eb28e151be037946ea6ef19e49bb484d8d2a2132373c6a30dcd45be33c916ea70b18249c2543b809650ea9d3c275274d51d602394749737)) (q (ReplayFast.packedGroup 6 0x44ea469c58f0b12087c300866b06320dcc1b282c306120ddc4b38d7111a62914468974a92cf16244ae8b6f1519246618c83730c024832161c2c3123218dc32e82c32e3e2b0c2c48bff061219ac6b38d4f04162e04a82831a9233246418c83091b620e44ba98e009233162c60185891a562ffa161c58b180616245ff831906120b0c6958db1072a365a161c31906e617e43008d1705862cd448b891906320dcc300866b06f60d94ba58a64863316242c789670cba1b046aa8a89063235846a78ac30bf2190c6cc8d6f88be4f126b0c9671aaa5d04042973c9aab259c18c858b180616245ff971b1809259e4b385890b1e2a2418c8ac31aaa1af45ff8d6104160dc45c04d5592ce0c642c48bff061219ac2c7865d15862a2418b8b812b6a49224b3c58b0632300c2c48bff12ce34ae2e48c0492cf531c1848db10cd619746e495b5072e259c18b4d198b16163c12c823a96df2dbc02785f90c020e1c9118b6f8cd63762591d70711f923fe68481a919ad239601d858f0b1a027408b802e8eff2a742c48b6f0612163c10f8d7116450c6618c837106321dfc18485f90c0216242c7821f11ca367c6aa88ff1a3234ac6bd8d6f1a2e0b14a708d4f038a07b26bdc3091b6a35be184972b1b6134ae2c483090b1e087c4728d550efe23fc68c8d9f063235c46b78d7b056233741c38d2a9af70c242fc94e10c7d35be2c4858f043e0c242fc86011a2e35bcb9397329adf0c246da4d2b86121624546834d1a5606a469c8d6f1a2134665b7820b153923fe47f8bba91cb0cc44724d178b16163c68ac25d04750c6668b83091b3a0cc418483191b3a239619a8bba863319ac30083631b3a34542c5865d2e0e0c5c18c974b22a2239268ac04d009e345268bcd172b6934366868d230b56346268bc65d061219ac18b85890b1e345c038821a9a2f19ac3008363061219acb8386011a2e0d74ba5838e9a2f0c2433597070cba0c6408b91a3013a162c18b91510bf21804b8f82c4977334e47458d3291cb51ac68a477f91ca1dfc335860106c65c7c68b82270b1616246528309162635c41b88bb89ae30cc41058d549a2f1dfc14a858b0b1e08fc6998965abb2460a472c58b0b1e0a5411f88e51ae20e3c0dd8d3291cb1dfc14a83090b16239411389652e960e3c6cf83251a7e345c6b7c171242d1dfe14a858b1ade239411389651af65d2c1c78d3f1b121dfc14d8ce09af70a5418486010cd60d941c78d7b1b060c9468781c11a6935ee2c58227059e2c4a6b7c58b0b1e0a5411f8d71071e162c2c78295047e34cc0e48d7a9a2b34541928d6e92cf5c7c6cb430992ce4f9419f85891276163420b83d322324a6c2c587e10cd2197418484fd1d6a552a9f2c9671ba24f9433485890b1a19749f9859b07a64a6c88c95f527fa480ca2f830900fe513427e55f592ce166c2c4858d07a644641b383b50b16300c6528b130c125ca45dc867b041657d2b94c9670b3616242c683d3293b0dc488c53fda7fa350a757c5890b1a3aba9fecd330b5635324b3c96706e20cfa6e8c58b0b1e52726adcdd10b26356a6e7c59319e7357c2688cf292cf259cb9593e70b12162cb86836d28be34f24b3d3e50cd61974700896703020cfc1a2808704c215746e7831d09d21b226e7c6bd2ea1259e6e789669bb35d2cab54dcfa7ca17e4300858b00fe0984132825b1aca365c6be8dd91b920a045618b130726089c6a68dcf153a5d0c1624dd9a7ca096c6be82651b2e09846b28dd91be238042fc86010b164ff4ba78d0509a22bbcba282832e522d529fec6690cba1af427c4967a7ca380433585890b1e197410d94c727f9239648c8967044e2392ba9d4c71b915d46334865d0a020c2419f574f861236826edce011bb6164c6b3574da97a3532ba5c1910326468aba4c2c5071d362e6c58d90a9cf180433594e6ae8f074c1b1574598ee089c5ee5743838a454a528cb3506ee294233cc10528bd165633c8594ae83099c5d8572b8b12162cb958b0eae7f17fc2c4858d2536119c1e9573da306353a6f9c5890b1609a46f9573ba5560f4a6f9c4230bc1341e6f98d06ae7332cc69a82831a6158be2c7858d00ea58ba6dac6371b6948069008cf0ae6f01e403a82daae6b020403f8bb0ae67360c6aa828319755cc61da84feae5f11741e94d738b16163428d83fa9aa335442c98d72ae5b13b4b90572b962a172458954bda97a34c2b94cccd2e4f521c1624d8b99ea13446c54d999ace36641418cceae4b097440f57238cc619a4335865d038206ec945516f8b1616348b757218842166ab8fc5890b1e50226eacd610b263752b8ec5ff0cd216242c6865d083e108423384fd07ad535e08e94d6ae37172470057199932000a1f6c5d907d95c5e2138bb0ae2b28dc5dd812d18f15a0616c9680ae1b28dc51885c9146932662668c72992f2c0464c8803192d5bb608195d0a34b10942ae484da412469442656519f2a38a41418fbaac13133400147738ed21dcab02c03d1f290a262118288a9cb1a3433a961f25fa5392ab7d61f0d5d558625f91c2a99309f407081dca1c311bc87051ff8c3e0144025843923fd529630a96cea91701bc039855aa757188c350960aa74b10cc97250f38c3e11ec31e50dba1b643ca9aec03d2ac1493634c837924994cc602680510a6d4c161119608a5774aec06640b180a202c291cc43908ba) (q (ReplayFast.packedGroup 6 0x4142cd83d3088a249ca0f81a7182a592427e4c1582ee249c2c4858d083e0f4c222941f034e4a92493cc451d5e33223cdc105035a06a46608c15195d02ce1ed80b301d203ac3cd8c450c7232e2059c5890b1a108c1e9844507b602cc389871b02361e6c7578105188a18e465c892701a231260d38d54924f0a5414d9725196d1e6e2c4858d08460f4c06085f90bfe249a059c5890b1a108c1e9844507b603042fc85ff0166069ca0f879b124f125466284610d1221f43e2826704ba249c6c7829b1aed1e6e6228635199d02ce1ed80c10f363124059808d124e3abc0828d54816703041ed8c490f3616242c6842307a611142c580cf0e321c440598927020a07c404185e09aab1a240f549278b12163421183d30bf217fc3008495198a118443e86891352249c3e24c4988465d023cdc423052a5c943cd8d7705365d046c7479b852a5c9462286390f3600c465b829b19711e6e6248105052a5c940218d691aaa35ac128879b2c9235e26aac10522a531260828043053618e462491531b053126123879b2c9236423cdc40720f91c3e2c4858d1a8a107c7578c450b360f4c65984450062023407480b3283e1c4c38781a70e2e033c14a879b2e4a34cc14d86391a691e6e392879b0992010c6a684091892351cb968cf1061a34246aa8d3902d209543834d559ba2353420483db27fa0f9c28294cc9893102402186690cba14e483f84fd1a72256c698824f252251ac684420987b6172c06085f90bfe127424a82091a8235241ed85890b1a49242c589ff0bf24ff468c86408413350462482088a7b1184a8583d2841335042e585ff07b617e4060849d092a082429e8ebf241e198c334852d247a250c4fb4d0389e64a0229ec5890bfe1634233868907a60204a218df4841317fc1ed85f90182127424a8d4110fa00fc9428dfd0412119c6f442099a820f6c2ff85f90182127424a887d007e4a146fe853d0cc619a432e866b2516264408580ed00863afc1048cc71bde05c42c4858f0386083499e8103043636441418d5e841313246aa89910b1227f42c78d032a720904104821b1ac514f633180c10cd2197443e866b007e4a2c0b8859b2e4227d4040820d0a5a27dc6f7853d140137f61ed86630cd216242c6972d022a14cc4fb8dfd09e6166c1eb89f513f6474c222853b034e507c6634dfd9bda141c68f4de98cd216242c6865d07ae0f4c21084fc9bc317245004d718dbe15e2493c25d0589172e6a089271ae2172c6a485890b1a11841e98081017d172e6938043018217e42ff85890b1a32cc018920101d2066cb968d491a7a351c7578de909e65d3c7fa8d45092a350c1eb95971a7211bc2228d4d02da1aa42e54d71924e35046b88de11bfa13cc2cd80812a0537f66a080c10bfe1804053803f0cc619a4335865d1bfa049c945962f227701bc0f94dfd818200fc0268de11bfa180433593c32e460d926fecde91d7e198c334852d1aaa14ca6f4ceaf007e17e42ff86690cd616242c580510fc2447449d9285092e13cc29381269bc31a24a2c85ff0b1216341e98467020a49cc334859b0cba13f42ff85890b1a0f4c6c484668d1300fc33485890b1a0214041806f00fa05fc2cd868907a535c66a08c4981fa16242c68c4908c2513c1e94c4981fa49cc07e93c503e600fc3348085010601bc2cd86898d1219a432e83c909fa05dcaad813e988b16242c6841f2e5d249e89d8927244631146a08d711be931166a085ff0cd216242c6865d188a5c742cd83d309fa268c2334c45818235042fc85ff0b163abc24b87e1188a311e6f4846f1bc131166a08ebf0b161f8433486630a5a48f44a18589188a311c6248d410b1216346fe924988464a6a91ec1712729488e4938d4a9ae316242c6809708c24ce4ac54c559d5e3522493d13b1a8219a432e8927083e3abc2cd84fd1a9206f4a484927a41e35044938ebf1a91249e6a280ed227633c40608d410bf217fc33485890b16163432e8d4702d6249c2368495082e447449d83d30a0a149c2b592ab1a120b0c659810d033a023469e834d1a7e48f40d793e0924f35146a3913b124e350433186690b12162c3f08d4308de31546b8811d0a6634242838c45188e48346a68c498b923122906c6690b12163432e84232e76565a62ad13b19e232cc0ce8d3d18a7527c6a445cb8b12162c62a8c530b96489289dcd41022e4834279922324924cdc6a449279a8a351c06085f90bfe0134028913b1a1212544938d42a66f045c90684f30bfe16242c68177037a4cdc1e9915508cd4cde0bb81bd266d4d7ea358532a493045c90684f31be9488e08b920d09e637d46a4921782ee06f4952520d8b3602140a051a3836e07aa89dc6630cd23a2e02680510a65236619388d89c03012c9af4dd782f6557a4f6c5890b1627b26a0cd411bae18043358dd9a41e07b46dac1c906c9075e0eb85329b3b117c9b14d8982ee41d2472c04b11c930b62c5858d185935ee57980af183535c62c7858d00725c3a40fc259055e207a6b3c5170ab535861589534801f50e42d5800f07c935560e181ec9a5705cca7a4b81808e09243814b2383860572532c2f516fd259e0f481c506c924660e2921691a7025494c4229848e0c94114477f8596346416343198f3246da184c3271a210b0e48c837106120b0c18c83750efd0c261618319061219ac4698b2316de) (ReplayFast.packedGroup 6 0x2cc268961f19fa2f9a388c3ff031e03bc07480f101ce02cc1da86690cd619746a28d1b19ca363c6f2881f1aee1c446d183250f3605dc27f8cff2e3e0c6c2688d5d05ea2dda3cdc6010cd61e6c0f847118c0219ac0be97430e2207c21ffc18f07fe03c46a280ef135e363a4f6c59317f50ffe073927307fd26b605983b50b26354467683251a150ffe0c780ef1a6a18ec6a7418f831e330c65983ff19963ad40e38cab01da33146168967883251da3cdc1c50e2306e41b243ff831e330c2c5858d19961e6c616871107fd1e6e0c78cc319963ad4659858b0b1a474c1fc94770e23123466280ed1955063e6658cb3031e32ac0e381ec831f1c446578cb301ce03b40758cc519721e6c0f98639199a32b4335865d010a05f40bf94772e3e32ec18d8cc7031e32d23cdc0eb197232cc28389af198d1c4665787110a0a141c6658cc70f3632ac0768dd719891c463888cc5199603b4655879b9966039c4b34711996602cc1d28caf00be018c4d68cab01d632e431c8ccd1996485c65881110f36053439987b107ca16ac38849ad9966039c665896782ee071c0f5494fa6ce209a116c1f700c601843b187570f4208b4a9183330ba11d8605983b51ab616ac6a847158b16163438a4729874a0f82392c76102951c4668c8cb68e1f03e46b0470381f2451a2cdc6351bf1152e13491f88a7b27b44f84309940a28341ef89f4823713345cc41159ad60c246cf40b39a820454059811b0d120f5e07b81f2823704546a085890b1a542c94d40b39a8202cc08a811b07ae339c2c4858d03da14f40598d41022a152c6688cab032e33540de8ce887af339c7578ebf0a96334401f86690b12163432e950b0b360f4c26492ab07ae33840f681a70e0605c40be8cd319ba0c8c18947038bf207cc08186408a9705dc67384f303e602042cd411b822a35042c4858d0846565c1e9811b09e61c3ca8142098222152a08dcd410166046c10484230b121634acb86690cba4a6c27e43d783da07040dd97230e4a44ea104cebf19cd046e6a084230b1216341e98115007e17fc07b811b04120f5c75f817f08ce172c0f843d79a82045408d820908464834b9f420981ee1804335817711ca259a08dc6350235045608d80b31a82335c08a86371be631546a080b319ae0f5c08a8423176234e469a82511a8a03cc6788169006616342c495970992108c1e9804b007e17fc2c7825d04c634cc698894f008e08246a38ebf08ce0254017810b02661c9c39491f728f23fcc1928d731a1108260238d3501e633c4019853908224834104922687af16342c481150e22565a08acc5513fa1c0c6a285890b1a04540788cb329f6352208acc151a62207c69981f701f21c0cb968d471a9a3514209824f006a012c01f858f0b1a0f5c6598095005e042c08a8d0902ce51d419294f71a710f5e69980471a9a35142098d31049e00d42c4858d135a1c143b18c471a720f5c0548d331a9a093c2ff858908ce13cc49d950727fa50846844c479a9a104c698824f1a66011c01a89ad0e0a1d8c0fb826522f2105c6a19439052a0b6a4d6d72d1a8e05b40b38d391a1209948bc89ad0792541a4d6c5890b1a0f5e1eb871189e63522381cd4d1a8a104c67889ad196603c44fe870302d205ac69c96c31a8d1c0e60a8d31103e34cc0fb80471a9a093c01a803f0b12163438187110e463124693956d188e509a624c81f1a6603e4025858f0b1a0274a6b802f1a12042ca3a83271ac234fa623c4c9088a0f5a622c6690cd641e409349ad935a558a60acc552e3e27f62fc86408fbf09a48bc42098b12163c5449738823735043ef820902351f7e6a08eaf1bf11c3e2ff89b28b97163c2c6804b012a00bc334866b037e06e40934209884617e43ef411b8bf218f2059cd410b9602cc08d8d410412542c2cd42099a82082438749278bf218f43efd7410c851c3e38781ec8e4b198c334866b0cba01b407e928a8e1f1804335858b08da1f8462381bd1b6908266a08d891d5e0414334865d24e613f208dc58b08da1f8401f86630cd216242c68d4308de35146a5841f1d5e31142cd83d319661324222803101d2046c38987250fbe0824b968d47080e1c3c68485330a0e4a440b38a19048215342e68bb11a991c3e060804d022a4a140e6946a84131324334865d19e213f41868d0902ea359a059c5cb1a8202cc1048d430e1e16242c6841707a624ec2c5911d0fc203042fc85ff092e149c6848927135b11846a44927888a13242ff8cb308ce046c27987132d0a33c2387cd430b161f8423f8d4a841335042c4858d0412107c7578105188a0f4c222870f19863124a0f470f8b12163420f83d30b16129c3f042098182350401f86630bf217fc334866b0b16197449389ad00a21f8488e8209092e3ad4293920d0e1d26b62ff85f9018212542c48d41124e108c2c585e1018217e4300826704ba36346ba82c5053626a2493c0c10bf217fc2c4858b124e082424a89fd1bc5249e06085f90bfe249c24a8de30b12162c4fe4927807e198c2fc85ff0cd219ac2c4858b0b1a197402887e1082e447449d849707a63ad429392ab0e1f483c94542098bf217fc2c587e1092e44742b685890b1a105c1e9893b09e626b46aa40b38b9603046a085f90bfe16242c583db04121c3c0598927092a37ac4fec9ff1bc227f2493c6690b12163432e841f1d5e)))) (q (q (ReplayFast.packedGroup 6 0x6442f8443002a207c469868d0d02216401e803f00f201ec43b92a90cd62ec46ed86bd258521de00a8373070e5b8489394b11149217e00a88d30d1a00ec01f885f06e61b44b70884f0fd24a74259868109fe219629c857c90bf0054469868d10ca217c368486584ee0054218881f11a619cc346803b007e214442787cd0fd24a742b184b3030a0d9433082e509fe14e438a86ae90bf219400a837900ee01d401c868110b207cc42f887690cb0054469868d10ca1fbc42a86d124c20052432c86508624a742b184b3030a061c44f838701b601dc01d803f00f655ac8cd866109fe460c2ad856d03c5234e23989210d02216444a807700ea00e446988ce903f207c239891b00ee01d401c88c90d02216444588d383e6217e057836d1c521af470b44dd86f20cd41cd447380ee00ec01f807b0d02217a00ac4dd0d02137400a847311a6248a42cc077007600fc03d885891a701dc01d803f00f6217e2b3885989f6524c280447389ba0054468896b00ee01e448b848f11fa0d0c1998472903f00f401f86850b4d1fee2c0922e8f6b0ddc8974015802a1a0403b803b007e01ecb19838d0ab613fc33291b28f374864afc477983523c923b0cf8d05ee3ef23a9c71511f20cc44884715866a0cdc47447138cda140200ac077007600fc03d801526f2196c33286a30ab613fa00ac389007600fc00a86610e2619b427f47138cce46c41c482770c5601dc03a801300f201ec2ad856b0a26037c90382c7224a18dcb22401584ee0054009819506c91c467ad8e7d1e3d1c0676b96151ec116ee01c803f1cb643ba26ec4dd0b761bb48f145bb871209dc37685ba8b7b587c7e345bb8c5601dc03a807900f6486c374914d059600549dd44dd927a245c420896a891f0b94abc4473807200f415f895d1136082c0578e2a87ff1604380876724f50fde1db9128857f19fcb1e42bd809e012c30185fb059502d60778283246e1d643a9878d0e26586400580b4856b105cb434041808639b40238f2f1e9a348402080f901f60ad415c82bf01aa1814a958640856b010c736804101f603e403f80471e5e3d3411e85bb0b721902020c0431cda011c7978f4d1a42010415e82b503fe08dc7a680471e5e0fdc2dc80431cda010415e848f0902096432043f79e9a011c7978041008639b415e8d212d2e0ad215ec0e1004e009404f80a122ea581c1fc4041808639b40238f2f1e9a01040248d2105720abc15e82bf22e20ad430280df085654ac1d78641093a106475883f70b7a08d43bc83ff125a217c23993eb0f8214e43fd857b12a50ffe7a683ff10b20ac4ace43ff8086012423986150f82214c36694a50d32244a158c19105da55aa0c7c031008653b20a8c1ad2a25045603f808318be02e2063d3cb0d06555a031c083010e05140a086832af9014e26e84ef0cdd0046b048a08801b004400680531a3603b4a438cd280a70044684800d1ade347c008c01101ce49cc006806326c6117ca4380c701ce02e40118053002202cc1da86690b12163c32e84f912ce51ec61681f3010a020c10d921317621d84673879b01d6360a063c00d00c64d8c22f80e70172008c029801101660ed433485890b1e1974a0486391a3249cc27c896728f630b43b0879b1b5902b66c980eb19cd018e00880e703e6018c0068011007207b45b795d880c70034a43950919b603b46c740538022039ca2f4011801a02b40a88d2702220454693800d0072039c05983b50b12163c0318cd711fe03ac0488d35281218e4698974d1a3200440288c2d0e2a106423f896703be487c5dc8a60802302cc6a183a51a9a014c03080371a664ff40fb80110de21ed43ae9449018e08aa0a8c00d031e05446a2418f801a03b40798cd71a6a018c4728c4482a340ec6a44115801a008c0a88d48815b351407680f319ae234c69a40638072163c2c68e00801b063c07783ff0e22259c616800d1b1a343c0778d910a0e03a466d8d3501ce018c0bb81eb038e3652031c0ef01d2336c69a80e701660ed4334865d09fe33d46c58a05032e02b46949531037211b4959400d8e220ffc4b38c2d031e03a407380b3076a16242c58639022a003468c89091a12335c6a38d4d1a664ff46a183270a0e34fc64482b1297a54d44ad92011431003608a818f01d2039c006881f28be335a006c1150e2218e41ff8967185a017c0318061016624644848d471a664ff46a183a50a0e0f94acf87b3001a549a48cc1150e2218e41ff8967185a063c07480e70b1634246698d0d22a6071c4a18be4822b1c4431c83ff12ce30b40c780e91a3204544d689191a7126b668c863912ce30b4b8f8d890ec124662c58d471a9a4ff43548c00822b34645dc89ad022a18ec69283251afd1e6e4f6879a822b346466e8919022927b605983b50b120c946ba8d7d1aa2141c3548c8a92cf198c33489670a6526b668c86390cba02cc1da8669010a05dca3b84ff2e3e30b43b089ad0f3629dc4f68ceb19c6141c62e49ad81660ed4334866b0b12197468e8d2319de342c68889ad173529de33480b3076a197427f879b13da29dc6be83251b6129de2c48c5d135a250c0a481c714ed27b6059858919e61344b0f8d0519fa164c645479b9b4e0c946bc47618cd202cc1da865d09fe16242c5876119e61e6c6ee89ed1be11d86335865d063616242c58bd717b22ddc3b08e648f37) (ReplayFast.packedGroup 6 0x233e30d92f091930de4b6344418d6e1102463cdcf0165209634b882486571a4c19548af8c3e22ba29bc56d0a6d23160b891a2841b05c410648c38bf62daa3fdc0fb0ff51ca62018728807f1a0c01f40c584860312303c6ed0c0d0fb630d83ec898b1314a9248bf81d25b1245dc683265122e6341931a862f1a0c18b431d8d060c72020c045008122de34193a6916b19dcb2348b18d0654fa098c409026121160518844915f10e4b1448a98d3a528a453c6a529a9228eb0f968891431a0ca4b489f8cee4e0a44dd6031f69225601b9472910b004c214826724590c7e341831e90ef19f49e341eb90ee221445788a9114601bc03981eb114e1574b0f867529f2396c95f41eb80da01bc0f58071222e0dc44508347066e3f22445c6a52c1521de8ff8876910b01bc036804b009a07ac935926c90ef15e443b41f180de01b40f8487780de01b40f8900c90e3108c1e785e090d71244245860486371a0c18d485f8a2e4d1242cc8592c3e000c29d8a7e90b329d4538853f14f11ec60b9815702ba14a4a444737a2ae124439b43e18bb6495a04fd28301c6037c04f86210c09031e009956880a705ec02980c680171c743d880cd00160f8240fc03101e21c12402c03101d21bda3fdc48101bd1e46276817b23d11dc6172948e8c5b036c316838725b114de009862d0d4a0fd42e2969101b208d48dc928702aa14da288c1750a22156a3a9c0330062381238ac7cd0f0a1a4c19994830652171cac04623853a0a6c82a45c19d363a3c14c8eaa88e7130c0ca43b7802648748f342bf85be0ccc355407b9fd20e547e7407982ce059486340778d060ba418e407582ce053201fc371226d00f673c8f9705363e9a01dc013009a48ea01cc0ed08de034200cc1970525005e3018464802b06bc78c4013802e004c00a83b700ee01d4a8a91f1071607c47f0836d06d221c200bc013002a01dc03c9515119e0d1c45a833708e642d200ac6ed076d004e1b883b70dda01dc03a81f300265cdc03c8347057e00e401e803f00f6005c2f0875321ae3e9c7c68e151f820a0c2c98014802f01e40098017046e5cdc03b8347076e0afc03a801900f6162c31186a1260e486c4dc85c10696171c32186052a9a1b5401d803f09f6004c3a9877111b624cc4778805117d1aae33d937e876f0edc44d807700ea07cc355801311c62344b9b82cf06da3ea435e8fb48d570edc468801300ee01d401c803d2e6e07ccb2846078c3a18fa1ffc60907fd16ee0cb8f70899f1a0c89b4473807600f481782f71df90ede2dd84cf00ee01d403c807b076e0d9c1b6951510e90ede239837d099e0edc3469360876f16ec23984cf06fa0edc9a688570dfe23e4a8a836723f916ee26780132e6e11cc167837d04de185c35a803d06d22df42dd8695057e25644b086090416162c30d83ff2032406c215834b0c0916ee23984cf16fa4d34429876d29fa0afc4ac44cf899e11cca8a803b007e22d4467868d269a21443e691210a72231cb0f853f117e21dc46144cf919e11cc1be8371116a0d9c3468337091f496c9a6447388e654541b884738026235c239886b00260dbc458447388e6004c46b807700ea01e40f988e1068e0cdc7de44738026235c15f88dd00ee01d401e88b1041607ccb0286bd1f250ede34c891086870b7c3fd4015857e2322009c3b7119e0d0c1db80150d1a22e41db8013117e005401c803f118a1f3cb7b88ba876f0d0c23983b700f201dc24782ef068e082c01e84cf066e0da481244cf807a0cdcb5f43b7891e082c009803b007a24e41b483b7112a04b4773448f899e123c47c44cf8026133ca8a88ef0b7623aa267c4cf06e223aa267c013099e0dc42ddc0150d1a00e401f88e906f21f3c4768615233e5a2c42844cf86e223ba239c2bf0686246c239848f11e511ce15f8959002a004c49986750d6a01dc01d803f00f20bbc19b8369068e11cc6cd90ab1dea13442679647121511ce15f803b007200f401f888b025a38247708efd05061af4775863b08d50ede49c803b007a16ec771434386860afc03b8079068a0edc4ac890b066a123c47988c9111600ec01c80af025a38221dbc473119e11cc1a183b700f201dc1a2803d007e123c3a988f9041640a2239c343076e01e403b8345002600fc03d8473116e0cd42ae961f217911ce1a18013091e0edc03c8077068a00e401e803f00f6181c47483352052390414182870aba587c86d84728c0f00f401f820b0e2a40a21a1c2bf002601dc01e8079127224cc481848f11de0d0c19988bf06d2082cb5f90248b7704b444a459789a243d2239c03b007e16ec3c8863b2131004e469801308e6240424788eb066601e403b8343103e01dc03a803d117207cc1058f8c8027234c03b8075007201e40098885118a0d140f98905015e0cd470a4013903e181c4698673002a1a342c084730d6a004c00c843110b2217c29c8597088624a430a94a510a62144310881b0f9a09b435586050b92162c4a5459780ee01ec40f88d310b2217c2ad84bf0a72181c33980150d1a227c355883f106e48fc42585970d0223f44a5858b0d4a231c105931b11e123f69048014913f171c2e493871295217e00a803b007e10c4346868109fe12cc2af87ef10aa1b441bc890690b3234c00a885f10b214e429f889f114b5b34a52489f807600fc49288778d0249d242cc01308e6)) (q (ReplayFast.packedGroup 6 0x2a2418b40c981922c0a1cec36b0911032657e899b073a0dcc0648b0f07a61bf42be8a7914fe2bd254bc67d23d929c681890a905ea3bfa520c2e704351f5e8e48f4a8f7f11043f5439d95fa2af43df8aab13360dac19880c9161e0de41ce8b028f7f0b940648b0f06e24ba41af88b1030a446457e88c91599032637680c88363159c2a940c983621a8c06491b1152d06c657a8afd160612e45748a71161606c4520857115b62c3430883df0a7e1efc3eb849d0b8e5c120d8c0c9152e2af41bb81b1030a478a538c0c9152e1a848d840c9961a2af41ba8295066a29c4064838b243642ec585933f20b1032656d8295148203245b58ea501c603dc7e74b6ba7ce038c8a98e8694e32af457e8a7116052ba655e8b0d066a52e48e68af5071629040a494ce94ff14fc5864a7994f2213c3f48a7f16d629040f6818726fa158c5748431159a159c88c8fe5069a3d825b5ca7f14f2213c3f488510f9a1e1455e869916d60d9c1b58aab2b622a5c5869683066a2ba43b8911916162b34113929d0cae0ca25b5ca7f073a0cd45864a7f86f22af253cca4f157929de97e87c894e30a541ba833514e229041c585712c8242e4585933f238929c653b84b715d22fdc566843114e229fc2b14a7794ee2b3453c856114ff061c4cd4a79a3b21fd42be961f17ee2ba253bd29d14e31fb48ec87c10fea49dc9808adb15ea21b62b5886c93db19bc27c882d876a02ca0d8c149097206c23c1c37705be1adc25c8149105a1e0c9c849ad85da06441af496b8c26589a4b1c6752add2586b0f964e92bf067470a4959a35e08da4abc7a92739232621888c892a7175c2d14949acde13f24a2c47f0ae524fe30e86ed0c79053e022814f126f101c95c492b81ee50b21cec39d1227446c392490f86f2496c527480986c651f433582ed127117b62f785ed25d91ff697c83d28f2f09bc21896230c161dbc2fb472587a61b4436987ef2725002688d9114800f0914a30871b0196001c00487248aab05ec276855482df145c0e1816e8be7097c18b44d78d320f4c3f786b5096e157c2f785f3233e5b2c4274481883212043dc43ed8a2615ca1e9c3d310aa4e8c8db87fd0f2e300488b86d30be21b4434b86470ffa47441f68277121e135ca8c479790aa1ff49d191b71802215436886510da617bc2af91d90fea0d9c30687fd27461e5c404857f073e1274166965f0c82171c1b88bfd15824e145bf43d3922621541e995190da10f4e42a83d327461b4c3fe83ed8c2e2cca1e9c855274646dc4958855274624dc49f86210ace1e5c8e886d10da61ff4328868b0bde157c8ec87f507a61af48e343d38c42582c2c5868104ee4aa45f38bd1087e0fb425f94ad0a6e15f41e9866f29fe14e427f8119120d24fe3fe89e117ce1dc41b58b7e926f21549cb4913896e215436886470da617bc2af87eb0f52580434b87fd23a24e8c48993a3126d244e30b85f1166609dc26bcbd117ce244c8b494ad178e135c5fe4937a36e24ae3fe8c008e771cec38c491dabfa3d8247bc5432765237e30d8604919712ac92848ada266559a446c26704b2490a42dc68109fd16de2db91508f7b0f1c09d802e8f6f10ec1d94747827e00a410c45e38c0a09f4af8802e8b33395c71985ab1cbd0a4630791a0834b0de4b3441a3928a22340d1836d1195068e0d185e3006200cc14886ed12c6257c34681a50d990a460d188cb0c16247414888f7006200cc9538937096e19f49e696008523068c9c788cb0bc6216c3058609123a255c376893312c624dc4a489a512bd068e0d18291126e19d44af42918346192401880370b322474218844d0f6e1ef48ec876f0aca061414888f70cee257a148c03506e20b94465836304da0a422ccc6712232159c2cc89570ce6257a2ccc031006e00cc1e7912b1caa3c1c1889577004a00a4b5980b8834700c401a8037006622b40d187470e8a48fc3dd87a90b324ea44ab891d11be24dc88c8567079e44ac72a8f071f060c44486d16100fa4a5246fc4b72c0122b60c28187115a24fc495895912c653641c58953121a199c46f835f12be0dd41b8833512bb0cfcad34959806200cc4868a4f034b213c3a181a4927f24fc4b1890d0d3200c401a803706f259a4aff84b710a6214449b87bb0efa4ea49fc891d293a23da49fc187115a061442d838b12a6237c4ac95f9127e1a8cb2e89230bfa243447b836106ea37324acc03100661fc43a481a492a700d4019956b2c7244b48f19633121a0b7447b86bd127e1a7c17f8331067e12e4aef494b847a08fc043802d07f11efe34d83df0c2210cc25c87bf08e1004e0098b6e9287004cba545cb8026172a058c013016124f600996ac9273004c9b6493380265192496c0132ca924a6009957a924b004c970492380264522490c0132c49246e0098da49233004cace468780261a1a3d1c0130f4517a600985e8922f004c90f48478026211a488c0132625242e0099310920f004c9df4905802644f2481c01326d5240600993ea91ff004c9cc48fd80264a1a47cc013251123ce009928a91e3004c91648ef80264872476c013237123ae00991a891d3004c8df48e38026458a017c013005d02260098088904b185c41248e189960b3c4c748dd8c3a58aa46dc6692cca02ca46bce87035e3c9a469c1650295234622e953c80c7018c041808702820514015821707a9) (q (ReplayFast.packedGroup 6 0x3f4703477f8bf21dfa45bc58b11bd10ee21d90ae898b187ca4c443f887e1312173c2e7116d2486014892090430dd4410492d8d4a24b2494c6a5125100567d580151ced3996aa480b89cbf01240218eb29cb71974360451783ba145c0f14e599d063b5c7918e23115b22b4413407b80f63eea6aac5b9129535466aa8d509caf15b424c4e5586a2250c3374dfd9f763a1c0758dfc9c830c8c1908f2c9c67180c10288ec860f19ac1834e2d8d0a5232715d1031cba112487a4e219f960e5c7ee4e1f809a077c4304ced9dae33b47ed4e139bb60c1a707c281050a383a18ac7c7047e0b9c18b4221862a0882706c0250171382607d92d49c0f5304a3d4e059c263e2c7d68fa915d23ee26bfc0ed01e63a7a53cca791069348669081812b5d3486ad792d3063920be41789d299fb33f469042f385e635fa700cc490c09354e3708d529bfb3eec7438df31e4e001c7d24df583260bac0174df39f9e3c9c1928fa48e23486c3884def83fe08da179c2f31dd60bc476f4db5848e414a685cd0b1f7506ae7b38f2703563fa2311c4ef060d170631185c11b6a42126f5cf091cb2065c7c24de991721aca6f2cf23035e3a0a6f1c43923bd37867d48e13033a3b226d3c1651b4d029e21e80a69bbb0b94b5b4ddb8bfe118a6e8c3951f51373e2ff8468862b0c54ad74caf91d632bc6bb4b25a5d226b45924dcd84fa00ba520c35f11de119218aca4106291dfe300877e9b6b0a7c81e4ced83323d825f2c66b19d917a62f495ae85ef1a44349868f17c90bce6bf82f705e6405a6d6ce171c260e5c70a4da7864a001a6d2cfb51fb60e5c7e44da382f650a267fc04519fd357e173831a9aa335446af9017049e41ba662ced3033a387a661ccc3198a3834761430780a60c1c3594d9f9fb6388c0cd8f609b2f3c8c7f281ab1ec1188e31185c09b2b0604a78855a9b23387c0cd8f5c9b1f02248de926a9b1b3b5cae78e229b173f7c76d819d1c4d1ace0bd92c08d630cc45e846478d62191c3594ca58b02160c6524d8783f6087a6c1c8ed092935fe80c906505ea3bb26bccf3d21520c9c8224d77805e23a41d947618ec23b1476582f11d9935d60ba95649ae7504412f92f30cdd33fe0248cfe99cb339476081651d9535be7e08fbd1f9a3e345748e149aa3357c6a84d6b808e011478b40f181e203cc0778e1e9ad300cc01a80311c0d354e1ab866e997302cc65c8d871b2e2ba46a94d67a9d6000a6a0c439092934fe69f8d4091b7197446d4d6386460c9c82447138cc21c4a6b0c251048a3e5a6a1c0451a8535167d88fc5072e3f5a68dc0451a891c4631592c8835b1c440d68e71035e3c4a684cd1b01e634226afc253049609446aa902c9abb35748468403212535762078409211535466aa8d509ab72c3410f858f0cdd3556120938919cd354612682552041351e40287172839351602480471e55350e02380431cd13506815824f219d34fe1268255206d34d6027825901111d863b082f305ea3e3a46bc8d71fd1336e66d853284eb09d49474135806604d2672c16902c63c6a671cce519c534ce0278088845307dc1144d298a022524799808886770c9419d4d2784be099418a40f19c2603c47d84d2591da4502690ce7701d2384a68fcd1f01e203b47014d1f9c3e03a473f400f8812003a68ecf671d0e06a47934d1ba8064bbc74b4d1184be099418d4d0f8b3e2a22685cd0b1fc1343630183b29a170e5c7e74d0981d639fa682c40521f533fe0218e6a95b70a0c56d4cfd81d603bc70143b18762140267ac16b02c63c821d4c3a9005d33ce41393c10619167620d859c99df05d42ad4ced8c020d8a394c5ff08c91c7e23780ab0e3e1ca2675c1cb28d516867ec84f19c42066c7af43d98b4213c41ec4ce999d241ac125902a99d30934128901e99cf339c6748253048a4132674cce7207209248374ce7848e0954128904099cb092412a8f9699c73e8c1238fcc99c33e7c1238fc899bb0bcc17b902699b7073429643e78a0e17aca3383e699af096411b4b25a6a200ba52ec4b729c929265928a5d07022922592c3851649335625b87fc99a71a942994cd1a6de5b3a667c22714fd332e42781872545331e73d8f5903523c72662c19903363812661d2531d9906b638881ad0356399a003c29b000d330615d93148ef33d8c3bc8e8499771b8c0e486e4996f3a7c23790948b7716ec71e4cb1893e15ec3fc87f70f9a1fa4b3386ae8fcf14fc3f395f893530fc48d6482f93fe499c4d445ed896e17b44174caf878600ba656c3a922f5056e0ad81dc995712e496395f899171a848d948b58a7e22d2644c0132641031e0be8105018d0ede33583b698bf4d643674c5d897e153c27f4c55822e4ef2624c1fb0431001623780050e3e0f8a623c051083a1f7a007c75b0f56003a622c101083e55c2157c2af2451056608e815886870d0c06448f7896e19d447b4c2d8d3e278a60ac085027e25225ecc029027d2ee634c86950d2e2f925cdc1dd03c2036c2b94b6f9cba3e1c0cb8f0c96d710e43128494961f013c12e8088961b07f410f4b0b833a3b62581ce191fa206747674afd8702132a57ac69f0e19201e355880722512ba61438adb8b260322566c2831c95291e5238b17070a294a523c3810706291a55ec037006a00c47164aaba296081253fc699065129e615d92830c09266e30792e48913) (ReplayFast.packedGroup 6 0x445cb078d948f130dc44e386770f11375e1d88a15145a000c23e85530a72061450f8951106e44844e38371286e56c46cad0cf0c2e26c23c4c96f13b50ec62a982c928b60ec43c48f7320ae445a3c4c3b10aa60b24a45946328b61e24416903f05b6004c771956a905b56ec94c8567254e026c31d9027105a118a3c4c3b10aa60b24a2d84d9207e187c78b855b02ea05ec380925d216a190c3c4834b0c0a121436a81de89b3154c164948b09b135d685a92588f13077424181e089b302fc05c930f0ace00940118dd711b624e47cb447d8d1a414a1d8c5530592522ca31945b0762250c0c8847d222e41e42748f65094a24e426c92e8894b09dc16d447d83260644a4589430762154ca2d847d0d02445c27284e91eca187c78b84a509b3074c58544a5a5d200bc49c909907e20d6c353928c88fb154c164911928490ec62a982c92916518ca2d8681128606441b88353069a4a546ca89b508fa0b6c26c86c11f2e18ec31b846d127218b406d87891a3e400480782351ad2104c6ba83b119ca33fc69f84a489b3522c4a1946305920b6c1a981910aa61a0426c86bd26e2435c49c862d046a1a9a23ec3711b2a0d341a9948b1286516c44d85530592159c35e8f070ab605d486d861f0c86181423e86d503c9436e2b9969d23de575a7a4c4511e55375e6eb85551e9140fe2b9903e9e9305ec7a48462a1af15cc80a4f658ae62c2a76dcf6503323b6a82bc4e90d7a415c66150cf8ace287cb6d89eaa1830e1c4d850bd9a923d6a85ac7010d7a330a857cc1b2c462d623cbc7970aad175663d869718422bec5af934d0baa588a843c5672bcd415e2b380bea07f40342748f4a9ef7403435e8b0b9fba2c2c71247178cda1c5a7a4d591019d3ab675690b9210e3d2482b8da781d6369a7b7c29d053e40fa71dcf6f1c76065c7784eff8bf618f2655c3df195539267bd8eff032e392284cc8ed1aed3dce34086c28c9b38fc77a81971ee50ec6b72911d076103a6074864c9dab33d476a4eaf8cba19a4b9880b294c719743348eaf09fd1ca605983b50e511c8619b833114c51c5e488836486270c4c18683750e2e1c8261ec65d0cd619a44f64c37987a14fc61b4c17975614fc5d04c0f982e303c2a18c1c972b2e542a1853b17492e565ca853f1739424eaf28fb4a11b177c2ee8088a117107c9844279a8fa0d5413e8127005d033e2fd8640814f09e405340019a8e033c0008e1ca0fb108c587507b882a1044882506f880e1054871449189220aaa82cd58f1fc53fee2038ffa9f4717f432045ab806216ac0d14c178a7e14ec60b4dd19f463f446e88fbc91a70c8c4695031aa9e40c26f2cde51fc9414e3488c86a09b150c29d8a1aa0834104507503382ce40ca7fdc4151ff541262a190418a7e281281bc101206d40f64cf853f132940ce0b68f1a9c5f40b47d98e811f8e3c846d38f9c959b38bc8198acd20f540de9b1930f08a5389e283800a8f13550c62487888b5738442d58e26a0630ad48dd501d95aa22945634ff59fea132a71bc6970d32275a5dccbb90d9938be7178e37050e4072717c285050238ba816cfb301d63a022ccc0310b32068a2d5c5ab1c3940ae0b28f20a05340a42a1853b16b540a65a9853f1699409eb589298a043107c20c83b2a03f096c6f7501b8cee386634693fa98db31b432e86c898db386488b8c6ca03312e49ba8c5aa02f1a5c34c8be098db1c2436497192c1255d4a1b86710d6a319462d8b9918da2b9c25c83690b02538c5ea4f9386d65b8a70cd00d222e50dc3648f910cc21c242b990c10c3e58848038fcd15c63864a3e821f1fb6388c1438f929c33074ca7792c31b1a132c1be8e189f2315dc8064e219f6e0cfc7104e19a5d238647e8821f050e3e427fac37d06f6261a7f9c4b7066e53927e6d70918c614fc29d8c7880f301e47914fb99c423eda7d8c4af095a02227d5c0852d253e8e7d1839307223e9a7d1cfbf072e3eaa7cbc57320193e3604894050e77044439d4f8b81f65a72782c61f094e3c149344f89a90e02f49b1809b092d3e1e19a890e9f0b4c74a524f8381f6114495480e09f0315b447688ca9eff3e2473081971e213d86346883c9e07114c3214e519e063dfc0cb8e50813f505404f846a9eb7188c9e5448f86fa123a7a6cc2f015e2c227a5ced91c4a065c7b1489b91363f22799c6312b7111a6301827d2dfe11a425780b89e5f049c4a68dcd06c93cb62338f2b8c62181204fc0fb013d3c7e15a965f0fc13c6631093410c7d3c5e21484250c8103be7da80ef1c4508c6310823504624b22783c429084a19125bac335066e2dd2782c2ab09293bae025805109313b9e1bf8fe69dc70bac770c2ed069e24e276fc2d705b20222766c07100da0b6a0d2c699034907960f2834d03bd3b16a2a86409d8712dc91a925e9d7f0cc44874eb5a5fa1fd2759c57d0dfa0f4a26bc37909ad3a6e1f7802e9d2f0cdc52b4e8f8a9e1544aac42b385520acc3024e7f8e62209a73ed133117d001620280049ca73c1472981971f0116ee2dd8ef296d70fd45b54e71923254ca101c203005d399e733829b1e2d1c5e38b88be9cdb521c94a81e69cd713948f4400b904e002c3994e698006133453a4dfbad1e06b2029c053060f19841834315a67e0c526fac1911be9232e30f88ca900b040c6fd404380862012121c2432841381e0b1948091bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255a3dfc7bf24bd2dee2198cd08fa70f7c43b87d322851da63b4883896935c5478544d9894e421c5a4882d289613620c5c189031657da0add541278a056a5afd0a520c6435475e8da71ea52a5654a8b0096b30614b074b57859a226a59ec0bd2d6a02fa29ac5350c792cb619f807a9657078458fd17721692bcea778d8c95e310c42f2c60b0b0609bc30985e489bb0db426e4aa98c3e521c9378f88952b02bc613476b8ed62dec19a8baa8bab1a5c2ea4a7d8d361a44654495586fa0de45954907844e0dd416f83310f0d227e5ab8c7d17422df4578477386ea184c36246f98df2217224dc61109351dbe5ae8c1f2c462be224dc3df0f82204423b90bf09351dae19b8e6e8c33186494e47678bce5a3419547418046560a0adc0bd017e521c011807d02b5189e31382c68e2b4a5c5e64629867e433230cd64b2c451796a5b96228bab1a3434c8be6886f189c11a85c4851f0a3c21b847d8ae20e2c3768628886f0ec450a828f13f6287c35b84b9000611f451485830dda4e3c4ed8437138d11f61c58c8a87630a3c1c5861d0dda46cc64586e9271e000c3318571099a0ec413b91e314fa06140e88f1905960b5c11d802d10321114953847d18ca40646378b990d6e15842c185d4876313341d88445254e11f46328c3918de2d442f28ae70d6e10cc41043b18762320c6218be116b22bcc30c8c1b0c221dca1d8d4eb099a0ec435b84b921ae1fb43f5876d0e2a160c3a0889f170a2c7cb118aa88e832cb455d962308f91c565b48c2b2c462c121d8cc4b19222fa45af83b1175118665f0837516b117c61ba86130ee50ec616f83b08bab227c3f544fb875e206223ecbd5254e2f0221bc89f0fd657e21ffc2df0e290ec634f822706ea485424d428f851e28b450a83b1138e0dc4a1b95b11362004430b90ce87630a3c50a8a2d07620ffc0084435886e10d437943ff943e222400183370cee26641b48b7d1362004c13b82b1255210ac1ff860f0c2a28a44fd862d046a241a1ffc4b90d2e1b348678851109e1df43f48565030a55ac16e962d23b90a3e14785d507fe0dc488c971887ff0a3c2ea895507622ecc1b5847d127a2db4b8c8b09059e09bc64a86b717664a9c2b38b490ae6314400184330c320cdc1ff8c9f1bae0f3c956802909f618dc962906c88fb0a3c5d981852e320a3c5848c87192a12e41b585d507622d246288003086611f42b287eb0efa1f34b6c85c7255a327c15f8bf88bab0a3c1d88b091e9a0db42ea938f06e23774ad88e4b16da000c1678e352bb218dc72786a929ea38fa2eac28f16120db46178c871766175464a86b7097217c4b07800316da2fe4ac3833f2c46366c44f876a8be30a3c6438b091e9a2ecc2ea82c312aa17c400183370e8209dc15883870c4225346d5833f127215cc7224741985e32542188c8709722c245b696232e061d9a2f8cbb31e9a0b0c35e8003066e43745d98003066e3d345848b6d059e57b471c95dd1c8517566178185192a12e464295c08aaf004c1c392a9057a24f21cdc94d12710a3e147839b06e256c488c80032c12316c5a88ee30f1e2b9c5ea836d059e13721cec4c126590e6e147901705ca0dc4ad885d507362bcc60d855716b10e6e2ea8ee309721d041cd818506be0dcc368884f0fd24a7459e8acb06da1dba1cdd1950c2e2a540d08b3c851f0a3c1cd801304ee0e1c9548f070f4a10ac15e8367127a06141ce85f115e6310c30a80032c12529462d8851109e1df43f485650cae2e8c33b83371c32171c95686ab190117c625c85650fde215494b8a4f179d0e7663d8ba915f6312c34b929710a21df43e680032c125b6463285c7255a323c15f8be887370a3c1d885f1073a000cb04839b16922e645be8b50969347fc2538681254e44642b38c3d210e552c45787a5204e20a4488834f2cf216d44f6439b95e62aa454a869706d60df49a6885110ae1f3437f83372db20e6c2fbc5c7059a59e21ced5c90bee0e741b68b4917450e76ae4836b16922d64167839d17c12d26ae492e51dc610cc3c78b49180f0df48fe45f795e64e9456c45f197522d7c6ca8afa851f17dc00986212c420e1c00992a9057a0ac413b8c21051e2e8c6bd836b21b615cc8cd862d12720b3411a9052851f004c954842b0d2e12e497292fd0abe17c430a87670fde21545278abb06da301c8cd82cd051e2f02603c573180e02bc86d4c21870e004c95482bd056209dc5d48afb18420dac05790db0ae6466c3168939059a08d485750db9cc2397435e8e4ca0a72f848298c82a15f2fa464890538c1e0e723b7c61706fa1b4c429884f10ae1db43f486ff20a612e494e91fd159517de2ea90db15e6306c5ac90af04de182c218861706fa1dbc2fb8654a1b71a5c25c90db109e1fa494e8b8515962cf4b3683311781436e527934d1659435e25c95f9253a301a82bc6172db5414e8578af2a07f0cc4b364f0780260ac41c392a925d20af44754dd7879e375a771c69710961b3430b8b5f09724bf26ebc6852aed322621c8c889b2b2df40014773ac461dcc3624c3d8cc630f23c4c685078e0ecc2d183db0b8e16b21d8c3b10aa60b24a31868107161874a5386ed2366322c9c784e50ace473433386630ae25a7449f864308521784252957706ca1814016881888c702fc05c903728fe571404d84628763154c0018539076228b450a8dd70f12) (ReplayFast.packedGroup 6 0xe8e00983a3074e0e7a303cd8902ee460c32143d7a2ee05dc1eb81e68747004c2b883b10c0e1e541d181d3067e1f4c90d92450d163f3c19b86288fa70cfc3ca860707620dac3e996a48747004c1c588230f2a181c0098571074645140a2814303ba01f401191e301c10e8e009860710460e8c3fc925890470cfc3ca860700260ec41d1836b0dae1b6c36f88230fa634e47de86bb22fd208e41190b50d7a3524823889a90470dac69e8dd10ec2330c676825f189251fa303c01307620e8c0de81c90f2a1bb430387f98c3a46cc32d86630d82505ca3f46079826480c3e987f68783049c90d8121073625944a68f2f0c0e23ac2f183c10bc11fde77e8f79032e391a344c6891bb51f4e1988337033e21dc5ed479587460e9c953478f9dde56841ca8e50800f3a8479e800720891dbeaa4957e8e8705dc96046539dda38d40cb8f6a87470e8c1d846298662067c5e88bdb0fa6300230ccbc7093e2f422eac3372191137e198833717b512d680686bd1fb90e8e1d384b50746004c30e833f033e3f3c1a186432b76460c723817721aa3bf40de81971ef1136680086bd1fad12d61d383a30026187419f84b51f9e32eca2d86a1219643540e192f725420ff420e893e896b0cc419b876b17a218a45e343a78dda004a1d1c47d00250e7e1c591cc86873eac83a419f86620cdc5f3415b919606e49399131268e46ea009c3b10026056c5d38bad17764c043fc87f70f521f543f4930b253e208cafc83db171210ac5c984a72cfa521c26c87cf173e4fb425a415b80260dac0cf8c8d066e2be41a1839f0ace307c057815b16ba1dbc167876d0f2a0e8a0adc2b1070e227c0ad86bd1c8e480c714439f8026067c646833715f20b0c1cf8c1f015e0e9c9e296210c3e3e5a1d3ce432406388a1cfc01306d6067c646833706862be43c784d916ba15cc167900d219a5bb484f4343991a19dc6318fcd025a31fc32943198d3a1d0a0cfc36b00260d0c0cf839f0ace0c621cfc0131f9a15f443b87f918f21f34891419f86860dac009819f06330e7c1d384b9253e47643fa930116e6186458a419f80260c6426c8573033d0e9e64d8b6516020cdc34896d7059e56da18cc0131f9a154c8038c1306322d221cdc06d22750d0e1b5801305860ac41c3862104ee4aa421582bd0f1e0e6c2b48681113e1af41d3862d1272550c11a894d2b0e29f4353818526e2137c2d38ca50baa0d0c64b8c9a874f15a41c3815b074d227e16192a9057a09dc9749587067e24e42b990b08737004c1cd86c10d023f34b69439b80261e3c1c3815b05864aa415e842b04ee0ac41cf839b233618b449c86372a8608d44a6919d2b0e0cfc53e818506862a54721439b873e15cc1cd8e5d093e1e6c54a478f80263c1c64485730f1e159c35e8fcd221d1e3e64485730026067a3a1c613120d18a624f879a868712e435b855f20ee1fac1a18ac28bab309c5698bc918661adc25c867b29c50e9e2b98387056240548988f7f032620640dc83ab098246644d784fe873f0c6461a439b98ae0c663488b84833f561c3144013833e1754009831917062c6c30b837d0da6214c3b6962315490c66009819f0baa1a5c1cd837d269a0c64427836d0fd22a9c94f8aa087371a5c58e878f16410c6634b86d110aa215c37e86ff26020e7c59082cf155d004e0cf85d500260ac41c382772552056c15e831917422e0c552836d07350c661c3801325520af42ea82770562067c1d3919b0c5a24e416692e9046a0d9c3a183791f0e0c645db43a78d2e227c1d3878f89723ad4980471586fa0de458b45d5833e175438a8b1b174a185c1be96cf10ae1bfc88a8aa48e2b1e3c26c87148f1f1a5c5ca857d0fea212c527934d162d1c5634b889f09724bf43c787f526022c8438a8aae913f305c5d58f85171917560cf801325520e1c644842b057a24f40c285d5174a2e845c5861519a117562ea853f26023e143fa8951171917565d596d117210e9e5c383a71721067e0cf836b1d7e227c48985d517ce2e8c594491380260ac41c3862104ee4aa415e8bbd2c42244c49c894d030a2f7c83b8ab6922715cc86d80af15aa229457b439b815e41dc86d8185073615ca44fc36b1d7e067c34b889f170a2f1c5f790571665227e34b836b1d7e067c00982b1070e09dc954842b057a2e1444f862d127208d43a1489f913e0e9c5e8489f984a5b446064743870e004c95482bd085609dc1588939129a061444f87430c1e2fb483b8abe8e872ee4972884f15721d0c0d0489f977e266c5e2448f866e1a34247471586fa44521d3d6cd252d067e1b5819f074e227c48983370e2a13642b385730c51244e5ad8af706fa244c6034715866e1a347f9848f16990e9e0cf836b1d7e1a5c38a84d9074e12e497e878f0fea4c045608c0716650e9e34b8b63066e5b5c2478837074e2d1a5b1cb632bc22bfa38ac87706d61c545a78ae516fa31a238ac69709724bf43c787f526022d4c6038aec833f0dac75f801325520e1c644842b0ae60af449e81850e2a067c2b3833f265e2f9a0cfc36b1752158c3f887ef23b21d2442a87f5033e15f40968c37294a31825d4cc4118b259c463e471580264aa41c382bd127a06142158c8906d63afc38a92e512a218543fa930117a11c5634b8bef2dae20dc425871497470cdc2474b85adae4cac9804957a5fa5b5243bc8770a76)) (q (ReplayFast.packedGroup 6 0x7045c38a40814f02d411c839b0242542c22880130d7a1ae42b3951d044218d431780a70a5e16e4a1992fb005a59d48b340a78e52004c0e381c91482115430281ff1bde3454a1980a711fa334a110cc13134e18d400985210a5e088449d965f0fc249bc0e2845e844314bc23287cf002e10f493f86a50bae14c448082212b79148631a862f0026071c0e482c11482117c35288cf1276171222fc5e1078a2c92228c0b50472542c090862f17621dba11cc0b50c6a004c11c8729216a45dc22886b90ace050c8bf80290d4a3452228c2390d7a159c85a930304722d8c19f86bd034e076c15cc2b907833ea47cc8f1d16ee5a9215cd5ad1b5a0e5c15bc19b1ead08e605a862f0f36004c22c84610782097411c81551a2e1ae430295491bde0adc15c820303c508e623084590c5e345c35e86b90c0a08e415b82b903b90f0622c80b50c5e004c35e86b9078201340aa8be50c0a5524a3e892928fa4c3c2f1942e8407013429085290a4e1edc101866e87831af478386b90d7a118422c80b50c5e1e6c11c801286ab3124a3442398472521c0ef42398ada03d40ee94e728fa1814aa480b92aee0d54040807f00da24942f040b5802602d41e0812108be483c0dd81b9036e08e4329863108a2268c4b38f2b1bde4b24352891a8ca706dc90780cf1f4622dc3f2445f8782542c09080b50026117c22889a30f46259c79581ff0242013c49e823688bf1904310861b047908e609080fd08be1904310861b1c1a08e21e0c0b50ca60f042b3874108a21af40098f070d72013c40686a5116e0d6e1ad88f8901b5a5c11f858f1e551d060678fa30c822e4445b86212a86467411f970b04790f0622f86410c42186c1e092948ca7194c58f8653016a1d0400943b9acf2116c1dc87e08e831ae42b390b511ea050c0a280290106534c310864112ce45fc352823a8ca7117c32086bd0c4202d430d811ba8fa08fa05ac013016a01340a9811b024206dc0e08fb1164112b67d18360823702d435e8e21067e07646e840b5816a1af478340b58026576cb3c84450f361d04257845f08b612b4329880d0242268c6c4945f0a5e2e1486883f90b461af4345802d0ace0864548818516ea046c71f90ab2166411483280b520492a4608d8822901b194c3a09679173a12bcaeb84510d7a0cfc1ac95011e55194e3a0845b08be12bc00995db15aa3624a2f81c9037a1af42b392b50ca6046e1b5836d02362a7c5488aaf01922a8c4068aac95ab2b545cec74108b6117c22286bd0ace4ad485a8143028a3684014808304322e745c98fa8973b56b41cb8d6e8e83004caed96791f461d045ce87e501fa4a545d047e5acf22e443f0852f02fe1f925d0d50b2896434435e9494973b1d040e481bd16433e8c905495f92be3ef23a0c741067e1af47dc47418e822b560e98ab78d7a2a9619f8dd08e8359e455281dd01ea2e4485a84f302861d040a24aa59f462a945c890b509e61af49e44aa583b6350c68483730c8218347d196790f36118435e856727922adc19f8ce5154a3ef43b5958709be1ac4b74925e954b0cfc6738edb08260db45908aa5072e00f416a47e58c822e4430d87e495730a6455c47e59cd6328a396d0a915aa41ca2a6c54d02da059c798454d80d61bdc3f2872d0a9a053479c86a91e612e4e7e98b931fbd2e567cc8b771e392e4e7cc8f8f016a385a5c8c0cf08c923fe6fa88fe971b39ec78e8fa91f32369c7de4627aad609dc16086272249049e26382ed024d2e2e7758e9b09312e1e1af8cad16492e1632d865f0a61165e786859722112cce87f8f0909a243aa58bd07b0826442a483cf151ce63db46d38f6889bf137c4838b9c8e2b0de459987148b830cfc3fc85c11c822c5c599c33716652de634a8c0096eb1dacac386f90d611fe68428eab216e3d1c6d3905483af075c29640399fca401c76b816b201a069c0ee85272002397c741829d1ff23b5c803803900664f6228cc411080a43e2287c5190a1d1ac63fc8b750d612dde6d38e7a96cb3a0c7cf8f231f92369c7da4b63896a2d767b1819b1c492d6e7928fb71f963e846d38e84963b33d476a81671d812c6e58e8b1b2202103c8744aa5954a3d524a8c9511fad2d365a68fff081a3fb25a6c41108163fba58ec41116392d2600b846506ba23bc333866d26612d1e3528e7096530d846868b24964300cc01b8ed0963b102c20990f0925f1f1c49791989637103420a90ec961b0de434c92312985136666284d892bf257c76542f199ba3b941788ef695ab3a9c7a28da720a12ae614e8e8c83fb2c340fe9576956f254426c4aa583323b22550cd9109b12a567ac8e7b1fa61c7c7ea4a7d97aa0de4639499b84c608624b2c25b231125467ae81991da5244eb0794c906c120ae63390b48f3729b40094607825a137a1e0c07f0479046e08d8002874f45dc47a8530874712fc42d87e122f50e7e0a28143279651ba009c3b1073e0e9c80a839f074e0e8c009857107160cfc90d8fcf10ee1dac3fc95f90f361fb48ec849d10221fd449f93010b8e20ac5db439f80260e9c1cf8013074e15c40de81c3039218748d986070cb6199c332866323c60d944b2827d0c8655fc1e08342920f0cd45bb489fa69e3a5243bcb79066a2e92411cf7d1e02065c72647f996ea2e423e9c4f50e851e5607f930f28fd194e3268653072a3922314c33f1f79) (q (ReplayFast.packedGroup 6 0x101c204823f20b90ade0b28045288a47dc17f81a311aa239c3b988b28473367c88b8af28073001c0098039047203f40f981531cda03f40f9815328962e14364852f2a160d2c554809baafe009c04d88b707f108e601c80fd03e605dc00981532896542c1cd856d037a0724093894d2afe4f1498788eb004e0d9445b86670cda0fe42994039800e403401c81e383a600f600382388073078c009856d056e1aec19f80070f363ed47e482510ed6561c3589487073e145c6a4803d00710e7e1b9834923a2213c3f4925f09be0d6e46d850d2665078e4868013056e001c0f19177290e07720f1d1770d760cfc0d381db167a04541c3834b0692050c1ad810103c63a3c05c4143828a050c03e95a286b745dc1ad84ed0a2a384a1adc4bf13da1a9411e8b6485ab145435942b7800e0cfc6d24239867e226a110cb852665075631881d4840314c45c2866d1205078e318896703ab114c9b1415b920e3dd2069c43d04fa3cb2053d46d08ce23bc1b2403d8c6240da003c1d5007a029c00986bd0d7215a425f81e3000e55040c881931ef60e6c0dd92e9005e23b40ad400783c6004c0538569097e1ae435e81d5007a080458581b7000e162c352861b025e19bc05182eb168d001e3cd81d503c61af41008b0b0026029c1a18569007a06dca8580d324e6039c0dc81bb02420cfc0c281a7016a4ba411d800704423912003cf3d1dea058c0034221833a3bea100c0a72a8200f20f1c33f0d7a075401e8bb51f71075601e86bd047102d6ac38b7500b31a3434c8b78807b016431a862f014e00f405a8eeb03aa15a435e81e3092e180c40441e3802612fc07b81c524e60f5c5c3885a83ab078c01e8b628237033c7de40b5807a016431a81e3014e004c05a839b0ad212fc35e811b22ee07040ea84e50b3a2ca20eac22106bd046e05381e300b200f405a8569002618d4a8580d311ea1af44d383a281a712fc29785311e3e1a941ad885a816b18bc0098f4b22ee23d40ef81e10a5e10748b780b50a62032e25f839e816b1a9493f83f90c0a009c01582bb2d66038201ec059014e1e6c009856d0ad21af4340803d07360484a8581c9176202d427283ed0a1a51f41b082ed0c0609f46bb40b5802600f4a858059014e04845d881c30ad21a042b68635019614943a180b4819700f40e181c90026029c2b484bf0d7a032c299403d814e004c2b486810d7a15b402c81e3216a45dc01e81db01a614948b792c100fa244a069c11b0079033e15b8e14807b029c2b4801303c642d427988f522ee016431a86bd067e1a042b681a701a614948b7851f2582020c97985a70402350c067803d0781033e85a9177067e033c1e040d383c6016405386bd002642d48bb856909e623d431a8aa1067e12fc28281a719a633fca3e8d151336034c54a803d957a03c4ad684f11ac22d34707803d20660b52069c0a70ad2004c0f190b509e6016435e8635154214140d38a95019f0e5cad6405980b2078c053801303aa15a435e80cf0c3e0ea40698641037e49ccb3543a9a70e187c34084bf2a16048484189a30f463624531885b0a5e40c47588e010b49033e901950b0686033c7d188b706b60e8e1d1864d1c8a066c7bb43a390460e5c71d435ba2ee23d489892cf0a5d07561d1805903c6029c00986bd165642d42b481d511ea12fc298852f0cce12041ad43a380b2078c58f81de80b3029c00986bd0ada01640e483430959016605386bd00b2076c1d1848109590e8e02c811b83b6029c009856903c61af466188f5097e075c065c66706bd01660f180a70d7a330c47a9177002615a4340856d00b214940658fab12ce4b02065c01300b214940f180a70ad21a0419f86bd198613cc95b84bf1ab635bc053856903c61af466184f311ea2c6c00992b700b2149425f86811ab62af48bb856d0c8218847d180cf116e252c6a18cfd067e35442fc92c102c247dc39987070e3618341ed81dd06e613243cd8505034e1dacac386b10da610cc429884f0f821fa423b925510ba024406581131c5e153403a8e6680b3078c05386bd198645dc009856909e64adc47a833f097e15b429986670cc60d6c7d5813f0f863cac6c38d6f0f36078c05386bd198645dc47a80130ad212fc66981dd034e0cfc2798d5119fe15b4299866706b6198c7d5813f0f863cac95b8d87157a583c08d849d0d160dcc67e84c90a0a1dacac386b10da210cc30a88530f8211c47179033080e4f4c02c435b9f460d8a0f1c6bd03c5088625f866122f63c7c27f41e3814e078c3178be52c41078e05393c506b6004c05385692ac61e6c0ef81e317ca0884318941284430dcc8bb833f019e3e8c4a89083116e0d8c1d185390b3a08847de86b121c23aa21adc0a7278a029c1ad917703b220aa1adc0130ada029c1ad863102025a744b380ba86b7029cab181dd06e6004c2b685690f3614140d38fa306c6199c59e8951016a14e427283ed152a088619f83550442359a1aad5cb1d9508863b58eb32b0d02d625f885b1e3e14ca053c0a7016a072c0db8ab6816b1af405a863504421ca4053862f0026159c05194ef047206447bd839b2a1606eca8e8b4925d20ea42974239837a074c5524221814e02d431780130d724a540ffc461010201fc0368bb128fe0d54352835a800f41946bc8006814f02d431a801304720e6ca8584510d7a159ca8e80a70386) (ReplayFast.packedGroup 6 0xdf41bc868b0d1a162c28f871526e2245421b88fc845307440e9856d03c653bc8b092a70d020214041807d1f5657643618927094a4aa4310937110323bfc16586a5005a34520f2c007002615bc2b68057074e0b3428281a724b23f3c0c5917703ca1ac43b595871ece3c9c805818900ea1cd43b183bf06e60df44a681dd22b636a47ca82291f490efe3cc91d0874f4a64add803d004a4a9c7e7915b09be1ac43b59587096e5bdc0d2868d1f2a299476e42ff856e3dcca77418babd63d9a02bc3a705fe004c0038d4f00f6076c0e9834900ae33f480892590d7e147c0c58fba875f2dd47e743a9870e09dc28143a7800e521c01e90111f9e367400381a70c8a190c30d862125f601ec76e81d902d237f21d1c6450c86107430d83f8873f5d1c1ae4323800e3dfa190c00720290c1e22e957285ff001c685418f831e35e47a2832520a10b560cc8f66856f3f84714819d1db90ad625f8419083e14b432d8c5c847b12fc5c293470a5d044e08990968443162c3528742840308f411f808317b107969e584ef11ea396c16a418ba2ee001c0d38f671ffa3c9c7e78e290316059408882510062402c49b85ea83c7197c3328669097e45fa0c5c00711ea40420c1c6170545028605080e0829f5a74258841f10b5044e84a8e9f211e1c7c7b840ef846e0f8411f40a7953a2b0c1138b12807b2cf49538142800f0cfc009800701de26bc01e80a7036e2ed40a782210c6e2e142978051037606e4081863b0c66044c0c181910326250c1a99663075e00bca8581f32bb2058416595e32a860fe49ef846d163635a469f90cd09be2ccc0208e5d1c565a520c1c013000e03bc4d7803d014e06dc5c286c9029f004c00380ef135e00f405381b70a5e06ec0dc81030c7618cc35e950b024201440c8819312864ba42528b8b123249fc30240ef807a03bc80640ff84aa36d2077c0ef007a3dec01e80130d7a029c00391610196020c03e8667094a0d741c395d8814f053c00380ff014e00f4a828b6e829f001c05380ff020618ec319818a81ff029c01e900c814f004c003803d014e040c4d781210736542c04481530d7a1294a4a8200814f029c85a80070c6600e435e8be4807303fc01c40cb81960e9a053c03d22ee077ca438b62807b0cfc009803d241e078c7e481850ada001c31b879b014e14541f683bf0169029e08980a7002600f490781e31f9236340e681850ada001c3cd81830c6e18cc35d80b50b161a942df888d2c160efc9ab8edf25ce147a053c113002600f4907856d030a078c3cd915f29de458425f868100de08e472a86a5029d00f60f18113007a004c2b680070c761e6c0f28701135e0e6c48495a12ac2029cac3876b0d62137c6f586152c125bdc4d281f58d3218620f2c1e3022600f4009856d000e18ec8bb95051b3e52ac0ee80a7230e45dc31b86bb129a0d948ad86670cd619b4183919d22fe14cc15a84f883c70cfc089803d002615b400386370c661e6c35e86b903c6061490781e512be02d4352960b077e0fcc47f41e58ada1c0c35e88f529de458408b84bf010601bc03e82db0efe064c97492c3255200bc33383af19b5078e00386bd0226078c85a81030242583c16d41e3800e54148bb8013000e1af401e856d03ba03e4489418f9af20c8c1908f288227001c07f863b0c6603bc089818b83e656ec3449046829f02d47e4411381de001c3198d49208d03be00386330d7a56ec3ca80cfa0f22f9202ece0b03363c4a01ec33f000e18ec0e481db007a347c0ec81d306e6004c2b686370f3614140d3805d1f92367c38086bb0ed6561c35884331e4640048e88165109e1fa492a85630966044c0a68733019e102c58b80b30a2a3d6a067cfc902ca0114a2280cf1ae634fc718818f1d11033e3528525229e166467091f680bb1af401e81d3000e07243cd8cc30d720174b0794e72bb24b0202ec03d03a60724003863b0026330c55081db0a0a069c35285252c1e57640a284f3152a00f40ed81d30392004c2b6879b0a0a069c06780b50336380c70e871f1c3500f6003863b0c6600f482395bb01660ed46ed403d8d7a001c07f81d30c661e6cb0794e700731e5405d4007800e004c01c805d029e062c01e81b701de1aec0db80ef03722ed419f8505034e078cad38ef91d463d048358e43104e0a7473e41e3837206dc07783530a062ed4a8581210736069c2e0892f046e08f401686a51926395425f965309be0f542cb403d807a062e0a7805d0072001c0dd81cf0396079411c414f80ba00e4003900d16de0f5c003803900ba053c5b7415b897e27b427c964d0a5d053e003805d201a07040e28121067e069c0bb813f070e534c8668eb9213e3d3c6d3905e81df445c36496531709017601c833f000e01740de81c90f1e01740bb81f301ce04fc08c8013034e001c01c8121037a071c0e491350d76070c19f862706ca1d1ca69860119d2056c2e087f90a1a147c8638f411c86430c0b38d630062053a02ec1e300720cfc0038fb51f921dac0778b57067e3f24009856d0d621e6cac382390d760d9c1b991d1109e1fa492f84df070e0d2402e8d490a19017638091771e4605940d380130a0a474442787e910ba06240a6873324aa12ec32b8651096621443be88530f821ddc022843323561854128812913da1a9429282b700ba14640c5900108ea11c40fa86351b4e)))) (q (q (ReplayFast.packedGroup 6 0xed42fc85792d7656ec05f93632e6a190204dc0b3076a5504acd8dda807b004c33185f90cba00343608d9d007a46c449f96ef0c8500f600680130cba1b046ce8007290e17e42c786430c7a249c94c8073083a008c6c185788027003400394870136075401e81ed067e0394676801301c603a436d86df0d720d7c6338361035a5524176846104064d2a01ec1d501360034003803d01ca07b467686b926320cfc0098d672b0e038c0a1911908c211640fe876b09be4aa43b0818719aa593cb0f91968287319c46e962081cb2cf488c8142807b001c01e80e483ab075400381ed01360034a4380e90d761af436d86d70dbe552405c807d27e23f246fd80e281d3001c0f6809b067e3f3c07480e283ab003400381e30d761af40ea8579115e1e941a7851f0aed078e006800703aa5aa42bc41d586aa58820c4c62f2a91026e003800d01364ef481d83550072190c32086ed0d7215e42bb812f045207fcaa0409b801a41e40c4800703da026c8498fda8137078c0c486c70dda001c006835903aa026c46e95c483c755040064189801a0d4c83c9541031218743768f02831300341a995410f4a001c2bc409ba3f615e2006c00d0136001c0f6866b0c020d8c8f9809b000e07b46a74145828a13d496040d1ab5a3ea204dc0d10dda001c0f6833f01363f3c071c72114a60cd452c409b8136003406891e3000e062407187370906492c4354189813645dc006800703da347204dc00703da026a074c00703da08ea068c00d000e0344a3e81ed1986367c98c86610cce0bb4960917f00de13cc2bc8577087e373440440d1801a001c07481ed0d7a42d4068894d067e3f24ac3818904ee4aa41b282bd1dc215e20c4c33f1f92001c0c48721148e3f920c4d177001a365a068c0e9000e07b400690b522ee1aec35e837306920d2c2bb850503c60c84337833f11ba0e3c3458fc90c0a561c2158579001a0cfc7e4829508da21ac228876b24da3a0c68f80791e464c5c068818927c10a9e1df86a681d3001c2bc800703da003492c9177202223d416182ad0c3e15dc0f182d524b2404447a9177067e402c23680070c060a9c24880e885ab0d94302866727590b0e156800703da2cb2156c0070af20ab400381ed001a404492c917711ea0d2c236861f10d61814879857704ce078ca038323229e0e52156c007069608e42bc423b8ed6061c7b342398c3e181423d864283533d5c73c81a91e35026e92c800d800e07b404d8d49016600dc1da86630bf219a4300866b0b12162c2c7865d030a356c11c86c306ba1bb41b982c30af215dc3e78569099208ec8bb916122be26d4472800d010a020c0b08d3912ce2ec46e98641055a359c3b58cd9248e0f4c3fe87ef0976158c21892e2847732cc69e819d19e108e600381ed18a6026e11c809b000e07b41aa91f1014606541768117067e4b0c581895f2b0e174c19b8a46847308e411d86b90136001ca42926b03da06141b983590dbe15e41aa89390c0a045c097842b0d160cfc4af9587262e1daa11dc09b000e07b417f409b84721afc35e834d06a20d4c003948524d607b41aa83a72cc621ac49c848721e611ec68f811d022e190c133809b191615ac11d82cb2bb2564446b82d48137001c0f68d1f0aee141428688d7013508e6229800703da08e222fc4a50c09114e1a6845308ab4ed4a534453869a0d4c00381ed24d652141aa85790aee598c236886b11da141408e81171bca3962228c47b1e5503960f680e485ab4b6c04d40e59fc20b5476e40e381ca5ad4071443d84ba37ba1adc68106b510de20984111a090f86819902b1f8d0f5e02e8f1c87ab098c2d1821e878318d423f95e8877f3e8c2da967c875f040c32743a78aea1d942bc43a38f9e10e488e8f04872b402c074d0331c523d9c7438df301d23c9a0c5c18b1fc10d5630e861f0af10d0e8b583f886470fd466943218a2a42f215dc2bb10d508a630f8525290e350405f4221964a064c01741f59572227a0f2c68d296a1aba0e2c29d053239d205acec7033a384204dcff71dba3a1c793900500163ff202bc0850bc1001e19f8006804f2f741ba8b5480270d547de400780ae001c009809b08da009c28281a7016a06dc5da81b9085e3c4475e8f53115a398205ac0570136009c05a8c1315520c8a05ac01300ae04840038027034e4a9c34093c5064645dc0bb81c503c9026e01380570136004c0fa800703761b9c0c2822121ce43546b3876b2b0e137c1bc80b512c22dfa0fac0070026015c04d81bb0dce061401392a7068643546b3958716ea441c34681f48137004c003802700ae08841cd950b0242026c19180fd0f8a054c736409b80ae001c0138013044208a4b29950b03822e1429786c30696026c1914229a54e4f147bf42218242069c8bb8c1302ee079434081c5827e460c0e28221005208ec5af41e5976a0f5a05ad0d50c0e3c4202bc321004f08a400980070ada015c90781c7038607240f28c132ca602d407e80b9261e009c1b286610cce19b436085331b3a0e8a114c013000e15b402b920f038e070c0e481e5254e0d0c9e280b502ee04fc08c924b06c907964a6839b2a16048408189af05b61294310956b127a0b2cb8086670cda50cc29940b58b761fdc1ca8e5280af015c009856d0ade001c1d381e5030a074c0c982291f9e0adc8088fe9075e561c05a83510d7e) (ReplayFast.packedGroup 6 0x37e4009c05d0026541401e405d802600f46c4812513f9004e01e805d01ca5c7c3358909055a0c6c0098cf701d2033a072c6010cd6367483c836323061af4114405d807a162400980e5024a0172072c5f91b3a039202ec23b1972062c0e2866b04760c74074805c8027004c35e8dfe824b0ab401e40e5855a1902067c5890b1627244e589cd131607442e480ce80bb1624064858b1316267c4ce85c927b900f66a5801380260174081820d12123464092803d0b12162c072800d282204cc4e689c9139626ec2e48db10406348a099c9092a0a33da072c01300ba2424092866b2e3e0c5a067cd65050e333202bc10700ad01760098125007a5c7c067805c80af109448b403d80265d0404291830c6e353a009c013007a3624072403d802600f402b80e51b3a54044ad805c81cb00f44fe40578bf21af431f403d8026049432e86c30b161624154813301ca00f402b9160855304945f2413382f2526a092c6010cd61af46ec8d4e80270494099944b002504cea4f85f90552190411d8132854f268c320423b8cd616242c782a7043d04ce6ce805c8027483c009412585560494757866b0b12163c09995af001a087c67b89c1139a2724b0f88c71be104ce092866b055604cc11d42ab85560ab6a85812117610aae09282a985525402092c6bd0bf218fc0f185f90c8636742fc86432e2e098c7578124855319ac2c4858f15120c74a6d42a7826656ba140d4f5062d08ee18e833e845302144934203864a35f20e8c0b31ab2164c6e441c585020a1465a403d8cd6020c01e405d8166162402e418b8166162465f8d5915b637220aec575071615ca0a1c52702b904ce05983b50b1e0984947412f86f22752092c0b3076a341c6cc899281d3001c0f640e58cd616242c786bd091101766988d3d19662ba46a6403d84c60c5c8b040138cc619a4335865d03da070c101400f83b20d7a004c00103c6003400481d9039a4d4a004c00103c60034341946b0f6222ea000c001001a1a0c0f194c4800300040f1800d0d06002400781a705ca51f41b1960d290e5adc58385fd01324c3c81b929900fa4f9c7d188bb062e2a24b2f859f2232555c35385050a3e2e340098f571f8a39e47e1871f1f81004e6a283971cee3eb47aa871f1f5d003e004800103c6003434182e506c6521c2fe8603206e15dc2bc851f2cf9002600081e3001a025c172800903a606441cf8c670bfa4c3cacd90790c8201b403e800f28524f9c45d400f83c64ba400682e50d0623a465788b90a3e16d4353400980023154a43800d05ca1a0c004800f207615dc2bc85690a3e1164b3e400983c60034267907911760b9404b868308e6002481d857706aa004c3b8812e801313f44a48181028500060f1800d0d06531401e81e30002367c661800d0d06062c31d863715420b94a3e836301ca0d7c15485a106e6576420893cf034e076c8c094f51a3e350c18b903304be1294947806d09e603a40a0868b0216002428289250a3e338c2d591f70e6605341eb400987623f34571902900121b4201ec1e300020034172835f007a1b7c9c7403d8002078c00682e506be1a0c6cf8cc301ca16841b1827728fa03440c59319160e069c0ed8cfd1a8600f42b48445024a141428f813302f20c2c1a28141048209a4031810b157a3fec5c9805d02ce5962099c2b9031504be27b8640824b078c0068573024a1f3cb3c8d0f061d00f600081e3001a0b941af8d9f01a20d8c3418cc303164c640ed947d04ee2c1c13e8603027604f427984e11172049428f8d7700e20d14583803d0235049630181330ae500f61cb82288003078c00091f103c6000400792e9001a049408b80b5007a54b40c995d9285213cc27088b929ea45f430182e50d060c5ca04825f12a61294353806d0a3e35da01ec00d03c600040078125022e02d4974868305ca45f40c98603025e05e4ae6834509e601c41348d77007a3e8a097c1e300023742092c00103c600340928d27117645f49f384a4824b003434181e3056e0004007812503a24ba417288bb22fa06441d484cf0326180c80f826104360d14037802f025e147c47e83b308765c4a097c60303c600347b2812f117204ce35383c1054d04be48883ad0f9e15a2092c1e3160606140068683016a15dc2bc82e900ee049409788bb22fa54b4286851f0f8e1a2c9f392d52ba24b746f0849d094e07142b48a5110b6255452483b50862158c3f687ef0f76215497f844a816b508c8be40018002045c0e983551089003e0f185b3001900060e981e3001a1a0c1778d8d06aa53fc17288bb06b2133c130823b0e1e46046a188450c0a042c09786e1068a4f9c9f9944d071e15dca7481610daa0a54282851f08da1e943618d1f0ad2136431b84c9086e362c3a982ab016a09245c087070dee1c8c38d800f0266000473142ab9f3239ec70b82491a8d08ee0e98359001a1a0c4228605025e1b849f393f3071e49f436a82c50b6e1902114ccc71729080e0f6839b038e23ca0ffc7c71abe08da0fec48b0c3e120c155864283c70dc400641d5a782381a0a1c50d0ab503a6271955681cb13a4b1f40bf89d2154a04dc18128c60d1201ec51f1289004e2869274801b0034009858b0b1219ac30085f9007a0d8c83c92952b36020403f85e10c8100f600986010cd6003401e86bd01360d9436f803d0d7a004c00680070166)) (q (ReplayFast.packedGroup 6 0x44c8478449254e04ca089c5130b9a155438d8e7f1de5002e85281c7212e35fc2f28f3b037a3a7c0d39095022617dc202800b0b8117e621284210836044a2ddcd330112410c160829f11b10a4e2f28f3b022201d43978723020a061429c81f328be362483885bb1de60c3414990a109925b04811845b21023eac30f863e8bef32dc0e390a48beb04847dd45c18f223bca2ddc5c10b7517ae17780068bcb07b40e190a48bc72554b0b45d3884e2c3a08ec11d036e4c922e6d517230a3a7c6bf846d2a75172e23f91848b83367485045b9856a39a2291c6831246240c1b985228b5f089c167826f0f0d16aeb09926c8b3b187c1e092688b373d2c1a68b0a82970444193814a8b2f045c2c9c0a30329163e30982270b5d133618d9232856b000c26682b483ab0754413458d809a49e22c5c31b02bd0ffe25f868107a90e66b04837a870b4904147437b9262039463982b514ea28241c580070b1a0ec215ac0e518e6069c50481ed056a0dec1b88b9886f72f540728c7314122b9c1b6858f16a20b3c137837b06620c641cc8c6f00060ffc3c942b5a98a1bb430e80092d3508361b494fd24c61aaa072c20d14ea162c1728683041a29d42c78b510c2e24c41478bd506e21a641c0919f18ca213c3f480e5124a1a940c288a106761f1c25991b50aca10cc61c40e58b1e2d445ea83810c2e1a648cf88530eee31bc0728ae6841b0834504428d851a0c5a106c2b5173231942c78b51070a069c0f6836b001a083215ad437056a2b9c5cc858f1b2a2d4215ac58f16a20e146328187104a316c2b481a70c2e0dc4a7f86d3109e1fa415a885d0ac6194461c85f517aa4edc637822718be17dc41e458f8b1e2f542c98c7306ce3e1c001458f8b1e28240038b9917aa07b4198836b0c51164e2c7858b14ea07b41c4858f17322f5419883772735163eb1c8c7317aa1a641b882e504ee0d8c0c28a7d18ca4c5c21583968b1b1a8c491458b800e28222a6c5d72486550c2d2452787121f5c8f14509a74614244284523830a33521ffc37707fd14862b990e6826730744f381330a4207b460f8a6706fe4c3442b86ff27a22e0c1b885770a463f72290c133183e1a344f3800706e256c459c837d269a215c37f9115158d04ce2a6813314ce07b4290413393ce1bb40998b390a4e515a290c52102662ce45de837707123fa2290c1330d7a2ce41c485208a9b15342c4c681294d153660d8553181e1bb4886453d896e255a099c53d0dda4e3c5de8133067e0dd485d838b03d914f660e8bbd066a1bb4a6e452783c6145a290c52113ce148e1b68ac68a43307429081a71fa22ef419a95c7215114861bb8bbc8a3f186c2eb96608a330db457145178012001c287c1c9037a4d4a286ce37185a2872281c61f092d13fe341950e85035764a04828089fb061498b44f591da5bc401744d9939a26ec1bc93a28343061cae187f10e92068426c44f1830a4c62277ca110317062c51b44e3a85222ea26cd06715610aee8d388188027004c15d41fd802607f2228c01308a100e600980388313004c0c443a380260e8a0a2c013028900060098000895b004c7a4445f8026117a004c013001108e600982388923004c287448b80261f4a069c01301a512260098de888c7004c231448580264fda240c013204d11ee0098f2a88ef004c81b40538026014a23ac0131f0511ce0098ee0813f004c04f42b380260aca238c0131e59119e009862288a7004c732444b80264dc205dc013017510ee0098a78886f004cb1042af80260aba1f3c01310d50f5e009932087ab004c5c743c18026411a1d6c0132d710e9e0098938872f004c954439580262482051c01301450d4600992288687004c3d2433b802622e219cc0132a910cae0098484864b004caaa43238026148a190c01327190c6e00994888623004ca3f430f802620d217fc0130a3d0ba6009884485ab004c30242c3802619ba15ccb730bca2c5215bc22702490ad60c38560855b0e941f242ab86fa5282154c68d0d322782143c0130c3e180c14342a7878e086a143c1fd092908ee0098d5284434ba411042298d1e0ce42e686ac84130cac1049372841b061c993420386ee0caa0e8c2230b85032e3308667019649d20e2c1172775067e00988b9258106768d884ca833728440c5c84113c504de1ea82188267067c43b40ef99ae03ba092c617232103a60368f8081cb0dd436240cf884a0ad201ec165007902ce34f8782815b012c70f405d880e0f9a01ec2470675004e07480130bf200f44d782a6807b004c074973524e5004e00980e901660ed402e8ddb019e36240098df701660ed46e78ddb088a37b407485ff0b16163468084d102d65aec1a18ddf007a18ec07280ad0b96025477440cf81660ed400980ce80bb004c61e80e9016604dc6fb805d11be332409284491b12379a02ec0131bee02cc6f68c3d01d23404268805d026633242248de7020a517ca18951e826f004c61e80e92e6a062c680947b182604dc0f9418b802604cc66480b3031611242cd8de68317004c6f680b309a204cc6649735187a03a4331866918222794607819d032e370c69781e3118a14c2099d3c501d104960098c3d01d24a046978c1301660ed42c4853d0336370cba783112862375461840e980263522072c0130166225431d82531b25033e2cd8dda80bb16242c587da807b) (q (ReplayFast.packedGroup 6 0x2742163c2cf06310af66118ac90ee62efa15ac93b050d09d613a89cd0527001c00691ce84eb2abc13a89cd000e0db400681ed1fb909d64e686bd04e90a3629c92ea84eb001c00691ca847313cc23088de8413296c4c38a45151a1bec535809f09922a3c006854321ee29bc54b8a8283fb0cfc0f5c1ed1f9d06ae4c2833712e1067e0f680088027004c34094a700261a04a62801301570ffc35e83490ec9004e2bc80ab00260bb4175819f0d7a0d240d583d7057a23b20d5c34f05d611cc7668238833f004c17582ed05ca15e400681ab033e18949db888b04ee0e9a0d5c33f03da22744c3958713c623b41bb8fbf034b0e5c1c7419f8156004c172800d03da0bac17686670af25bd4154819f099606ac36881a510a2272c4e689bb13921f34a5441a5867e12fc34081ab1ab612fc3408397090e06943b041ab897e1a04abb921109ca3a2c476419f85525bd419f81ed0ace0a541c780e3033e267cb1b89e0833f5bd419f819f12e626341b496e2833f0ccc7df40e39316271432a89bc802702ac2bc84bf0d020b0c29493190d7a0dc40f6833f1f9e038c0d5838f00263472055c4bf0d0250dc05582c30a521b241b3819f06ca07b4006857907ce16ac4b989711d7e261a0cfc1ed286e00341a582771fea3f92055d1170156006c0f540ab8af202ac88c834f068502ae33394370af212fc055819f222e07ae17582ed0af20d3c1d341a589124d7a0cfc68100e201b4037819f1a5102ae17582ed0d024b7c3849577078e0d3c017845103d5004613a8a2d04120a3c50a80ab034a276c1bb81490a4e276c008868100060cd414689eb04120a3c0d289990c16287c2188275145a1adc0f680ab09962084514930724361a842ba858b298a4e3c0fe834d067e06a2146c2090156069495382b484eb082414786cb0aee0694104828f239d08260d2820303da000c9c7833f29d63f3a101c1a5248206945168999271e000c4ed833506f2271c19f8b7d218242ea0d2c011034a1bb45168203051e0a3426589db0d9e213c3f488510f9a1e14429877704ea44644f58a1f08620e0426486170a0a069c0018335041206142b286490cae12f43b381e48413276ca3e8999276e1dcc51441a58dda28b4101828f051a132c4ed86cf109e1fa442887cd0f0a09d488c89eb143e10c41c08699099214140d389fb00060cd40d2856323561ab43578657082a0822146c2030dda28b413a829314521a54163828d13f50b1e101828f04ea2224160c0db0ada0e1c15892e904420fbc692429384060a3c3768a2d04ea222429b89fb00061a34146ca1f1d6e213c3f48b5910b909d6101828f04ea29b4516427586e2271c10189db066226641bc86992cda26c41c3895c84071bb404f82b5111209d450f828d121644644f58a2d00064c340f68851109e1e143e687e9253a192432b84b9142a276c98c833504064dcc33382e5028e14e419f85310a6606a4246857884eb1bb404f82b50d02000c0c28a1f145a1a3413a86c9051b000c516836706e25b8c4e342758ace27ac21893170706276a127c371279d08c63bc946b1db108be34083712989052e19f81ed1f950316266851d2689027e04f8a8b018a16e451f897f0dda4a9c98391f5150229a45438a4d019b1adc57840c583da00244bf409f8b72000c51f897f03da002406280cd149a09dc310814b045e29a49538567255a0f3c8958343013e18dcaa182c4845f000c74b8a3f12fe0db422280af086e08bc0018e9703da0cfcb518e46845f0cfc71f414b8c4225fc0f686cb11560b941b8893326323774089c59716150336346897f11562df49a68a5710a624cc3b6962314d1031651f897f06da1a345428609018a29341378b7d059e4d344188a5710a60cbc17283710eda0a32062ca85147e1b2c31080c505ca0dc498c83ad29fe165c03b940f117503164bf836d14ae297c15f83790ef6212c9d140b18d0a00bc1e3957681570a3c4bf40618616550a002cfbb03da00147dd400b88b615a2002c1a70bca3cec85281bd038e07247b88e9f21120444002904305820a7c193800b0e361cc43af88d32a2203148388ef320460c2c00384ca8017069c2f28f3b214a071c0de8f710392422400580052086018484e817f1d3e0a7c28295131afe557c84b4061864e3a7c14f850502ce141c0a590950e6a1ccc3b1871d2a2601846bf822f212e16a49504005a14a07240e380ab0462002c28280050162514484e40b18016179479d8507212a17d48c494330c7d001605582950016179479d90a5037a3dc40e38e9f039201142fa81a70802001484e8507212a106420e8417212e429c8478d7f006e544c38d907f252241c41278965204609d41634005a14a07240e385f5037a3dc474f9089084a108420d9097211e42541d295ab000902ae2fa8237214a06f40e4894c801742940de8f71038e3a7c04885e51e7604440e49089034e002c84e80750e661c7405890971afe02acaa29513019a4254821829508da355485281bd1ee2069c2f28f3b0222002c84e80750e661c740e38e9f0162425c6bf81c921120244aa290432a260a5485393b10f8e408a058d0a5034e06f47b8800b05264272005c5e51e7642940de81c92112071c74f85f5034e05fc2fc800b020a16ea005c1a7214a06f40e385f902fe3dc42f28f3b0bea425c00580510162144cad9951b1c7a) (ReplayFast.packedGroup 6 0x283c097845901c904be3468677066e069c282812f13aa4e8c16f88510efa1e149c88cf329e60bea22cc677209225bc4ea41fd83fa283c26f89c103560cdca7996de83fb137c0fe800d03da40342b48459001a07b42d7837d0b770e3c7f34459801a07b48068277072e116414986bd27923dea2dcc6170f2d16be58c8b531f26292a26fc1fd173e31e419b8a11000e0dac26f971127e2454c2d5c00d1fb9137e508800703da0034149833d8d7a4032184c37515de16bc63b41fd891e1bb419e867f25be15a40fe83cb285657c423e833f09be29b400383f90612431219ec1fd071629b423e80072436281400f89f51416283c50684b9067907f626f81fc8b2b40348eb8fdc8b1b123c508800714f607b40c3891d1ecd162e1b9952d2df515d621c83d68ad7064c1a388b08acb02140a2885a8aab590c279803e8a97141429f900b268a3c9a242c48501f6190a0cfc6a30ffe15bc0cf45378d1a14f225ecccb2a8d06660cc8fdc803f007c826904084e7123c94f8c6284e309c413984bb097a1bca21ac4350abd14ce67d95991d8510ee34693a327c6258a049c09304e21bca07dc0fb0875123e5038c69091e14cc635448f8a6e1a0c24794c48a6f123c5cb800706d631a419b81ed0c51123e2a58b4f06ce14dc6358371172e123c63445378a6e1a8c50381e30ffd14de5e98c690aa614dc19a88a306e207b419f8fc68a97281c2aa8c6b0aca15ac2a58a730c560e240f681e30dd647943518bd318b24724a68456b801a476a2b2c5552c7231aa2a5c5550a9631aa2aaca0718d214ce299836d15c914de1c586ed0c3a47c429b86e88a971bb41c6945723e214de0f18a0681b3187c2b6917301b2054c0aa84f501d212a402545339f0e2f4a1c0c8110eee187c307826f0702089c933961b054108ce30d85db04664d5a06ac3f501a90e8e2fe80fb061d06ae4b682b512e206ac4c383690746260433d820b12e64fe43bd884b149d0e8e4c2867f056a25c41b481ab130e25ccad28851149d0ad60d5898712e60ad44ba824f030a23244be42b585ca06ac4c383712232027c4bc897d056a0dccb7992c309950ad60d5898709e233520d5c1ab0d42260c2c189730d4625ec4c2809f0dda25f435b84b9116a0e8a0d5c09f0dda187437286e303560ad47b992a7069a25d44be801312f64a7c3f587cd130a448c1d1d38f12e106ae30e86ed0dca0dcca5392df0d0626044b881ab12da4ee40ce42b58ad225e41d189810c3a1bb4371897d0d6e0ad44bb843324be1fb42c086ed12da182488f819c856b0d0c253859d056a005a1d1c9790c3a1bb4371809f0cfe26142b4942b12fa260c25b868f2c221fac92f89770b3a15ac1d14523a53e4b2c89140018002148a160c001058102c600080b089eb000427a42218002088202bc00100ad031e00080c68a53000484c4279800209e2293c0010e2d144e000908c899b00047d84473800211ca246c0011c65122600085e8890f00046fa446180022c92228c0011aed111e0008cae886f00043de441b8002152a1dbc001076d10660008536880b0004442440180021f7a1d3c001074d0ffe000893287370004492434780021a1a144c001108d07a600089108283000448540b980022412044c00111f901c600088f880df00044784051800223aa027c00111d101360009178805f0004017404b80020222010d3e7261d007e14785b8803b078c8e6401b8762027a000c01f00de014400e802100960134038801b000e1a0c1b89437271e53141cd800103be56141ac834511760504a0d911909c2163419d86a7116e013c036c4991031006e03683710d06531400e801b032a093a036d26b00de007400f813f00da07a400d80b91ae909fe009857683ff024439d9470835b1a5cb3b404f80a2013c31a95e8815b09fc40d40738862334200fc06f00da07cc0378071068a007c43c8899066a3f3a00fc86910f207fc037806d00e201cc44c8345066a007c43a83691f79007e038806f03fe0d14056889d0d6a01b400d80b910d221e400e801f05ca22ec0d684ff028218d43178637043644641d68d451b5a175c43d84cb1122182c2238820835b1a0c037801d003e01c445d83170282086c38484f30b4502b643c81ad00de01b4038807311320d1419a82890dbe1b7436c96311b1e02b2144c07100de0d140ff81ad00da342c1c482da83ff07fc0d6806f00da01c4039838b070e0dc444e84cb10d221d45be889883ff06b41a6889910c20dc4037806d00960134038807310ea0d1c19b81a8835b01bc03681f3035a2184ac294ab030a221c44c81ff113a1a3414486f910f90a26027862d0ada132c95e888284bb18545bd41ffa75615bc2b888911112220c43e869b03e314fc65541ad809601340d381f103fe06b2101cff51fcd07fe0d3926a83031a744b540d5a70e10a48da825d0d4a1894b0581812c3a05d404481ff093254a406a88a683ff0604b0e8175270e1a94312960b085246d412e84ab011106069c384bf28a612fc263865f270e171c8da825d0d4a1894b05807d030205ec1ff849309324d9414488ed046a0c3c0ff847d09320c3c00381f90b4e088c26584ef04060aa409280c9131e264c2ca899e87ff12fc32f9387131218d495743e7866a0cc413a43a581364f521a7d46305920b6a199c33f000e0a3c4dd89d713c214fc2ea432786ea))))) (q (q (q (ReplayFast.packedGroup 6 0x51f40a09119000e145c172833b0aaa0d8c34582170bfa180c13e8273256e254c14085c70c6a1a9cad7813b08a213d41ed93e904e259cc42a88570dfa1bfc16781b3160909c65b48b71167e22945a540e981b2021c0668373222e3dcc34094c52c1e51f40a0911901d2001c28b82e5067615541b1868b042e17f4301827d04e64adc4a982810b8e18dc31a86a72b5e04ec22884f507b64fa41388b3116e20cd48364271ace6215442b86fd0dfe06cc0018b0509ba2fd20d9c1b3222a2b3a0d9d139189a16e456e40e981b21a04a3e960f010e03341b99117298a050488c84cb00220aa430b967310a61f0440881b305ca0cec2aa8363042e180c13e8273256e254c14085c70d4e56bc09e813b0a2600bc22880e90f120f6c417842d13dd06ce1b980d91ee61a04a3e81b30c6e456c2d241b381b2445ca3e91190d0206ca114c33f137627844e98337093e41a20d9c33f055255dc07184f305e6086409081b3023627420d9c3e71f4d046e4ec86551319021e066960f034e046c04380070451021e0d9808684530dcc2658617055259cc4298777054a4464068c0e301a207f64e880e5131d0346b3988530eda213c06894fd01ca2772068c7e90c2e1ad44cb8863131a034494e82711191046e06686b506e6583c88c82cd010e001c26582a90c2e59cc428884f0f0a238407182cf131a034414b924c81a3265c06484310681021e88b8681298a51f40a0911905ca0cec173836304fa00fc7d1821b010e01fc13084b12b5e13cc09d852903fa00ba066d1170d025314b07947d0282446406682cd04520c24068800705ca0cec6ee8363168600fc10d8261024256bc08d81ef09d257bc58a86a90b410c261668681298a583c173800701a10b9ea3e814105ca0cec1b18a89007d08a60668681298a445cb07947d028244644ac82290bae177c06880070a2e37742aa827316860a04169836d015e3932169cac3162a029c19a904a84531a04b0794c5222e169495b80d1000e085c13940d189960b3c4d040cd8d025314b07947d223203444ac8229019a001c4e7833f2b0e132c5138a3713c627cc16f8d81207219dc349870d044e2874ac48a34819b1a04a3e8959298a0dcc88b814122320b9419d855506c61a2c10b826d0c0609f413992b712a6171c35382812b5e04ec228852b056a0b4c5f88b3515862f240668c0285a7444c1b68b130b1e2a7215ac4cb13c6163c51a42818616513442d427385ca0d8c13e8141078e13cc24493ef04f108a6340960f222e3dcc31b85a5256e097c27982292ba622ea114d47d22b503461b98681298a583ca3e8f732232034431b91810366001c4e795870996289c51b89e313e628c416f867b0b0222a457a96a0836751f4172828081a31a04a6291172c1e51f40a0911903660b9419d8ddd06c6180c13e803f040e2a2410d8fa3010e01fc1308121096256bc06884f3027628dc4f189f3146211440178335259a0fc451a403f84fa180c17291170d02531488c8317007e4f9c9f9840109e604ec7d18451005e12c40fec43f0e7d06ce00389cf2b0e132c4f18a3105be08344d041258e26119c27c40e58d3240fa06cc02701ca0dc407995b12df6039434183710d9203cc06c8569030a0dec01395b1091e0f4c3f7885d024a0d640d98343168904961bd8371032256c48be92e9116215ac2eb8124836703640c2848f01ca1a0c1b886c90ac610ac42e80f30ad22284ad883590376074c3e38343116e2f2c8ea8c3a81b3123c01380e506f61a0c1b886c901e656c4172935306c60dcc06c839b0ad2049609284cb15262c9c5a9836d1f0d0496222872510ae1bfc429877704da54640d981fd0ee6049457641fd93aa445455a4125844e04920d9ca0d222a2baa092c3350e4a21443c283d30dfa1fbc0928f61065222f446082d305a2195c2be92550afe151c2a4922481b30dec1e986fd03660364571857c836740a42be40d986f61c9442b86ff07a61bf488a8a052602283a013c0e50d060dc4a6280d90fe21bfc0798a1106e256c45aa8027222a2bba06cc48f01ca03cc1b895b10d0653143648c7917ba009c0d980d9030a06440c9856910ba30fc30f856d0686129c13d84f481b31a4c19a95b116aa0b94341947d06c60e6c577826d18ee0b3c30987730b1e0c243ba85c70b92195c325880f0f9a31d492a896b26e6169410b8c3f07b614e406c41b381ca0dc434194c518f2123c5ee833506f64e3c2a98fcd18c609cc8ae95f91832061461f9353074a2844577836d215903ce072848f01e606cc1b88683298a29ec1278bdd030a0ddc2b1842b072e28440f6838f00123f9a0d9c0e506f60dc434194c501e629ec63c87f123b21d3437f87f50afa15fc7e6849d049e2f740c2833506ee58ec0d982cd018208a413b81fd16a908a61b88683298a093c8be838f11ba0b1405185970c8200fc45d82e70b6e022419241fd859e2bba079c0e506f60dc424780f30fde162c1e940f381ca0dc407982b503da00247ee836d147503ce24780e50d060dc4a6280f3030e07b42b1800908560e5cb7d85ba81e7123c07283710d0653141bd86c90ad20dfc39288570dfe21443e683d30dfa07f4259833b097219443248445110221fc5078a0529621a942bf8549049e27545068185066a58ec2f3822910ba03cc9aa41fd8ac204be0c2824e81cb137c0fe80071382) (ReplayFast.packedGroup 6 0x273c05484ef05be0da451886810ace201c35583b50f02210c8919121051a2872010ca3713c628b4172943706e2159c5138a11096e19d4b0f96830fa220e41da87e90f96497c26a8a0302520d0c3e780212b5d02a64e78a37066e02dc05484a70686579c0668de3261e07b450893f1264616f2054ca03016e1c241b389cf146e0cdc4d080d30bf6186c31086310c5e515451a84cb23be4674054868f059e2844103828b0ed2258a069c0b70e12034c4d083670cfe273c51b867705aa289c06b95772c864ad44a981f9040e171c31a8637146a11ac34780a9290e5b64162883f09961db4b7540d7945a0f3c22b8a112c3e14ca069c0b70e120d9c4e78a370cee11a41a983b5079e1634513961f1d85033630f84a72bce5aec55483c1290e48e4457856d2cbe565432040b7946e159c0cd40a1894e187c29a9268804f009c0c580a10b2202dc00690f6816f001c01385910412061c003937b23b21fd42bc81ed2e323d8ca778ed92cb65c52050c0a10cf602dc50889f31342082c1fb880b0f020da4adf40b7800e028405b80f3000e1bec0d08a44816f19ec60c8ad314d604b41b7820b20ce1d143be8301066e30d2050cb9f01424b5c5c440a1973e587c13a409393160cdc4cf4079a3961a04a53827e80a703640438371000e033406b84cb00a61a2c068812501421a9404980790ada552a049c617024a1b3442787e910a21e1407481450cae03bc1b98655023626741f38cce80f30dc4071833f0d4a1a2c33286670d0202dc28a835b05fe13e41ce80790c0609ec13e834b005e04e404981dd01ea23eca364093936607ca03cc37104020f3c19f800709961a0436081a706ca0dcc0ed81c916ca0b3431b882d0c764a4caec8471027e10ac0858d1f201e346c30b86cd109e1fa4429877700f216647418d3f262e157c04884bb031a1bcc049873d0542511c0fb9034816f0dc407186a50d021b0433380e10696056c2a880b7027e1e441008029004604dc0ae846b0c6a18ec13584cc816f153c1b880e30d4a1a0436086651c5a140409383c3029e009406980b71d1e08fc10f882d031209aa0a7c667005e053c0ae815525262aaa0aed4872afe077a0aac471089e3b120a7c667295e456410240e3a2ee1474a2e40e1929a0d9413e846901c21f840aa844681430dc40038011019a1b2c068805301ae132c071815d0d4e1b2c2b9800709960d9c30d81d728c6516c16482db1e2e053c677834b03be028416a415daa964ffc457882d105216d4b3c40e38c2e0494074843125ca286c4ca8b7d138503462b380530d1603341b8800701ae132c30b8367034e1a0409280e90d9a2144077837301c6195408d8867133e569406840e183ce078407b80e080a70dc400380d709960334340805305860d24077414f8ae6516c1648cef2bad014e34080cd06e2001c06b84cb0c2e00441b384b3097e149c0f48e3706e6467c42787e9029e1b040a2834302ba075c02984db2aa6516ca318f3305b6118cb3d80d30a2203840ef41d7800e0cfc71b833307ce4324418903c829f12cc2b38145824a4a74074414189860bb41614125938a265c5be8a2481df0cfc1be81b32b4d035e1b8868104ee18841c382b12ad6253433380d70162147c3f1814081af55ac33383870a4e155c1588397019a1b2c1b8868101ae1af460a954f0249035eab58667070e253413b82b1074e149c2ab83970c421a0436080d72e023bfcb408085028a053a06bc6810d8209dc1cb83870aae149c4a682b1074e55ac333862101de1764aa781d7041a171416588c324560fb406b8b46841b155c1c38621041a0ea416c8d35080a15440ba8b9a841b3e2c157864283af216c8bb848b173607740eb80d7123103be3108d1523d60b2c16b80d70bc24e841d58564819b0dc400380110d0203342658277072e0e1c158956b0aae149c4a683a70cce46cc501800713e6127c4e789e30662289c4d082b1070e188413b8a37067e1a4c3f38cb1143a14e40778a35100628c4058881d0283035c16540ef939e268433382330a9a16fc10d8a312a9e082c27c86bd205d03361b8800706ce03341c589a1139e278c167826f06620b7c18c820d146a28c4649969f146e081c4f986770c164992066c371000e0d9c4a680cd254e375c3768a311342273c51b867304160b3c1378609066e499416f89e2819b253414a8371000e0044066861d0dda11f48d980ef067e199c1b2827d0366050419395a683fb267c4f082c7146506ce1f381b313c1050619f82952b4e413c0a0837505320d4447d822883670f9c19b89ba8283569c827829f1d4903361b88007139e28dc19b89e3067e0dd4ad3408781b2069c340911928fa583ca62808726a60d844d6846106be001c2fe827d05ba199c2658011016203344d089cf2b0e083451840cd8552185c066934d06fa214c06888112dce223a074c1fd1379033615489a9125a26e41ed86cd10a6214442787c10f9a1fa406689bd13e2448c09940cd885a27e494f89f6810f0364340960f28fa0dcc066808712b203a4166814109960044154967310aa1bf40d985d72cbe576c24e857b059e40f20d9c0d9019a03a40a0960f223206cc1b982a9099659cc42787e910a21e1416788e1132e26344cf929d066a089c32b8a7e8367036407481412c1e132c167899c8283021c0668373222e3dcc34094c52c1e)) (q (ReplayFast.packedGroup 6 0x11742c181a3083e0064689830711a2422c8408dbb009a334c6e385071b361aa44a0405b8202107c0bd84ed11a2012a027cd3b009e36fc0148db900b613946e0405b805236e40278dbf02fe47a2027cd3b09ce34ec6de80291b720064689804500aa161c2c2805b19f2370468184f3047251ec6968cbd021600c404786f100ca1cbc66f814d009e3712032c0ed005236e400c8d13008a01542c385850de2019c397846d08de05346dd85052309016e0148db90032344c0228033021a371402d85050a0e013c6dd8cdf230a03b42368067011a02440328cbc80cf161c2c292ba80b7371400c8d13021a00cc20880291b7201142c385850b06209c4a7872f1b761bc40458dc12b1a32f4046808f19be24ac696404f805236e400c8d130a0a141ca8b8dba809300a402f8db8805300a40248dbf0b021614206805a809300a42c2858100ce36f42128d3b02fe012409183bc8093019c6de84251a7605fc082804b0482013c67c840f080601246e38dbb0eba031c9ae87511b3603846ab40678b0a1604014840b0776112465e8061a89634ea027c5810b0a00a40278dc7081e016e1de84c9077611142b48dc0809f05ec027805b1b7a16042c28029012a0ef202dc5810b0a00a402783bd09920eec2228449197a237c69d404f885205ec2c3858100d2102c2018dbd1b760a246c28d3b009204143ae804b26ba1d446ab8211041e0bbc1418115197900a60148d3a808f094412282530496366c6b68dc71aae04ac0fc831f0ab216dc181804f058500a63d38763006e012401484c9008e36fc2688cf902ee50a40338d2c808f1e9c3b180490f1a1e7c01b80191a26011402a85870b0a011c073810301ee03f40358d8519be32f402d8251049602346b68d9b1aae1bbc030810d19f1011e3cf80371b8a011cb24409589924692024c0191a26160c206840b081e100c6df8dbd1b8e36ec0bf81050ba6031c9ae8d6d1b36090c6ab40298f1a1cac3cf87ab006e006468980450b0e16142c1802919f2043418686ef009234b404a8cbd011a337c25080f708da0f8c6dd942d1b890256014878d0e5600646898cf9061a161401b879f008a161c08686ef009201962178d2c809333e40cb8091009100a63cf80370032344c02285870b0a00a408581170dde019469640678f3e006468980450b0e161408886ef00cb0244047804999be521c65e4029806e05dc3c6879f027e371401480478032344c02285870b0a06f40e38d2d19be044403240298032344c02280550c9e0ebc0738d8500d609441258d9b0616355a00ccdc51a7605c400c8db90b06070c0a1946b2786217c6dd8cf90a0a36fc20382ad2a5e019a00ccd3b018a34b404a946b19f201246c2817127864c9401580290046011c6e380dd01c6366c2448755043a1c9c6ab801922aa32f2023c095278614140b880491b0a011c6de85850b06160412984130b9e204c3d58dc507ca050c6dd40e3804600a40158cf901ba366c244825101c208746ab40dd898e24d403b83250d4a13da062c11d1a7502566e281c31a75011e0238dbf02ea39ac6e0406f90763702023c0471a75019604886ee808f107c0248d8500aa161c2c281710f46047408282411a5a01949e1932528d61414011810b023e33e4019806f1b36106c4718dc71ada1054023809519be03ac0489110812b161c3fd81311b7501be67c80230482160c2c0806f1b8e098c2e98d571ada0bd4a1f82950536037466f406f99f2008c282841f0b0a160c20a80c5102620543d5875107ca03846dd8dc11aae0e5422d83d880cb0474696824102e201246c285870b0607040df8db719be03ac14e81510e361d7c3d7822b1ada096c83e8d9b018a371a024c0490c76372a024c0491a75017e2798dc0809334ac6cd85830b0202546df8421080a01bc0328dc701fe097c6b68d5700924d14a0681c1037e33e46db8cdf05ea0a7ca1f4049806a160c2c0805f009208b43d94095820605c46958d9b1b7a01542c385830822038c69a804b1ada0904133825f008e371c6ab80c5006a204c3f987a100d61d6c40f80ed045632f466f8295012a06fc06e40e3882205c42c285830846105c6e38dbb018a204c3d583e50a0a2c8c6e240e18b0e160417a8210818b160c2c086a904aa10542e840678b0a160426883bc80cb096403740498a3636ec024805500be1024275405f8b0a160c282851b1b7610241f2405b848a09246c284051b8d015669d806700ca16142c08055023a344c0b1816519f2366c94080e309921d643c680e880ab01546cd816d02d205946df8cf91a2605bc6e240559a5a038467c833f02c6344c0b58dbf021e017c02d805500ca161c2c2858105de1a0c06281a7038206fc6db8cdf01221bc437a87190eae0544aa28211052a35b43e38d5681c3019c2c2858301de1eb40708d13281a45dc2828683060a0f941918dba81c3016c02a806700ca05842c385850b02059c0888dbf2aa203843a787590dde1e34048808f19be32f407b9563088a0eec6dc84ed084250ec031804a81df019c03285850b021d443ce80e122ee368468984c901d3059c1de8dbf09da36e2070c5870b020bbc18580e081c7161c2c08bb5102e0bbc070c2111aad035e34185a3042a10da000c2e50001034e1bc89e0819b26b411040b786e256c2054c38f1dcd008651b8a2d13c61a4c19a89a10042) (q (ReplayFast.packedGroup 6 0x5c344d082cf0569013e9c7807d012a0b9434186310c7618d4063817902e60c74027806f22fa0d8c23d80a3019e56c406f82c503f245440449368819f1f1c1c79357073e033a037c08304f64a3c7d5845b0d91013e34180c70d920b940bc831d0c6a4e1c8a884a702e605f431d863102c2020c04a847701aa132493a84bf00523a4c10a80db024e0644027917d06565d22027c09505ca1a0c1778277009e0e8c6a18cfd01ba002417f84cb03563fd403780151d9e41bc168813481bb2c2c10140db874e09f401740d5894e15a2063c08305ca22ec18b813d018e36ba067ceb10a5d031e31a86830d9212b422d827b251d0096016802503f6110c23d40c580520eca054c60304fa09ec228409984b6095c18b409585ca348404a955d0b65025621282e50d060d8ca3e860304fa34840bd855d027613b422884910ab5024e13285f28123132c155837513c5023e006800703da0a4c1b584b4811b12fc1ea408b83aa17ac6794079a1a6428c7a890611b4e3aea03ad5b10f8d01be7f181ab25a25a62035d15f258a04641af4069834e3d8c0cc823080cf1de40d5406180c22fdc4d0406180c20324956969f133e171c4ce860f07fe004c049901a80c3159c03089912d760f241e188af27fe187c21c859105aa019c19c845304f607a4240807f005e59e417685e10b6a1a04161406180d2159c264806080d3061430a8057086633444cf40678b3a4ffa02bcbf7144e015c2b39437024a01962ba84ca80af27e45fb8a272232004451294a510a21df43e680571426448c1b8801280af1a3488c8371097e0d9c4cb8567002619dc97a89d9057e2882021c6170c1e18542658a232d5627e2013c18504b9004e13a89c500aa273c3468013137e3adc42787e9004e497c4e0911906ce3e1c4dd402780aa273c13a8013137a26fc45280108027271402a89cf0022004c4e1869709724bf43fa8027275e2702013c9c50026270c25c8055139e009c2b389bd253a1fa442784d88027015c021856d004e271402a89cf0ace004c4de8185119226ea02bc0430ada06ac0088055139e27144e0837f1d66150c13a404380aa273c01380650356010c2b4843907ae07b4054404380aa273c00884bf00ae272c90488550dfa09d44328055139e12fc02b89cb2412214c4088065008614c429683db0b5a5bf42e389c90d0a1694191831b05d6055c0418218808701940d58055139e26ec1c18011097e015c4e5920910aa1d2c37e857f093a010c1ed852f0932051c06081b48087009c02a89cf2412196c42988110b5a5bf42e389c90b46169430f864109e6456c31e804329fd0196032802700ce272c8da938700ae106421e84bf22d215a2033c055139e26ec03483db00cd01a602a89cf138a0044904884f0fd221443c289bb02a645dc0a381a7004e21bc43980692d22036c8cd862d087212640838569019e34d2034c69909962bf4113832d0cae0b8c17084350ff901960088055139e01944e586952412215437e89bb00ce0f6c8b985390af6127424c80c101b6132c57e8c5f044e171c41982cd2105019e9048853102221340c082230c5a132a032c3f501aa45ca013c01100aa273c26c884f0fd221444e28027137a10c4424856313820614030c05300f1009e02a89cf04ea1a343e687a9138a009c253843927fe5aecaa588af00c2167441483ef07d624ec4e093db11ed01563768055138601944dd869f002211f44df806709961ce43508275139607c44e2406780aa270c032847d137e26ec03389cb044e464c4e2406780ca0e2c90d4065937600440d58055138605240f6854b04e9015643689bf0dda52e49208765138a015434084bf0476004a02ac011138209d4b0f913e804f09d431280651382587c33a9169094e009c37689cf0d1a019ca43809908a6120402a8b6b2afe4fc499189c32b1e1422033c017076a271425b8a7709a5009e13a80651382587c0089169094e1674a5d8017139243dc49d89c5050e14dc2b8802680cb45a425385670d02421c41696bb290e02641e1805504f6050401740618ace187c9ff96bb105a59e4229807f10e1017e0dc81ec80bb0dfc9e9404f8696013a02dc4a708e9011e342804680af0354a6540558c060efa028c4c10f11013e1ac8278809b06bc18940498d6e17b2011c0230729011e1e685130b4501161788a7080871af4ab0403580a21192019c19103a60882018c2630b3e1f74a1e4029805a0a9a00ccd3b03da069c00c8d13006a33e408680431b7e00cc03a872f009e160c014846d00ba36ec23f8dc4805316142c380191a2600d467c810d0062011437880291b72013c20f8c45197a02346e08cdf08b61ee2021c04f008e010c66f80291b723e2c22d8dc0808f013c0218cdf09063712021c5850b0e0064689803519f20434018804500c232f404686f10e5e1c6437780491b76013c02a804d00b6209ca8888bf0a0a0f7414a8043048208946b682370f8e00946ab8047049a361402b8d9a80b7013c0d394911a7501362c285870032344c01a8cf9021a00c40228061197a023437887ad009236ec027858307d21414a1a8d3a809300a46dc806f009d00d602780291b7201240058dc08067141402780291b72006401a8d12806300a46dc803319f2017c01840358a0e37142e58dba806300a46dc804f006633e401a8d57006232f402d8dbf0202) (ReplayFast.packedGroup 6 0x1460f6800705ca0484974808903da001c8be82e501ba4d4c30185fd135a10bc97480cd006a07a419d911900be125c0db81852b6204846f781a70aaa0f1c94780c50b6a595c62795050dda0144169836d031e1cb40fa8b3480a33ab42f1807100e646343f690771022014454c40739682097459b4035916215a41e280348093587c33a868d009212dc52e82dd25fa0cbcad787c92bf50186030899280df2d747ee406784164dda02dc1a703da0024b6e401d93ba019c5ff801d14c22ff43468beb03da013c0048ee70856069200ec9dd000e019c5ff801d17c62fcc5fe8beb00b62f5ca1b80530ee2159c0c28bfb1786183c039406793ba00740cf8be280b71a34b0f853c803b007402d8bff0dda27740f680092029007602d8bff0dda2ff45f989dd05264c0434188010d86032437f801d06e60e3488a8b2e80b72ff45f9853f0d222fac25c8956809f061c1bf931680973f2c71786a900f100f631782d4806f13cc09d800b05ca02a401b917c80670094185943709e604ec172938f0016374401983db01520d8c01bcceb0a5e07141cf8d712a6e0d5424a4033a2320c2c012943709e604ec01b803d087e00cca3e80da8067002c0128ddd0d060b94046830b1ba204f4a4791510066187c1c78641039e59fc9ae8e5680670d6409d95b10066065201ecddd181a280456f80af1b5900de00580251bba03c4172830b286e00dc6e8837309e604f409d948f22a211b40258ceb0079012e1b18fa301524d74084803f198100f634182e5011a35aca478321099200f405483590a4a3f9a01ec46d00064e3c00582e505de45f401e852f073e35c201ec46d0a0a14947e5803d0c5e107493f82d4807b0f843088b1b19ce012c4b48c35273e00f424f905a809746dc429884d0f8200f4216891e806f0b94a478a330012013c7ee4025861650dc279813b05ca523c8a883210d161a0c046850509924e3c00582ef0c6e18cc01c80250b462c6c16a917d06c610ac1b9870f030a33ac17483ad1a86347c1f0852f22320f6c27d8fcb1fba012c01b8a33009f0db45884037a80200dc51b82b9186900de9f4860f236e095442987bb102216c401e8037123e224c466938b128d00f69cf87050f1600f4790404b8096016c064804f0c1e46dc668885317d60e045b0405badf2013e19a8abf178a07bc4ef404b866a2f2456181ef13c5011e0648bf3193a17c4614404196da2da4b7c8b66806702740c980a511ba0e3c15982c48053085c023804a804b09f413d8fa301ae502200ac31704d213fa007c2e5012603e49eb84a522f9002e9c7806f012a037c027800b18da00241728015006600a4007802480670b941cf827b04fa01040c88033003e15cc23f852909e60f1cad7940f0639010600f803f8992021a012c0150016037c004863b012a0094790402985ca002c00a839f04f609f4037809501be013c636863b0d0606440208359006615a42b99059098211fc1618529005200fa012c2e5073e09ecad881a71f663f641c98fe303b6074c5838e811ebe07fc7ce401580de013c2bb800b801618ec06f8fb8801718c403782e500160054012813b075a0e3c05a9352804b05e4a149318802b01bc005809501be013c63682e5002a0d8c029827d099250340ef805b0ad10056005830b00de025406f804f18da18ec1728683022e228402084e10586005413d803e802b0b94341847b27ce4fcc638848d0961002e037809501be013c63686350c7618c417282ef063a098423b8015034e002c0518191008215a426480d5005a07ec9748025042a07e4749847b0656072c236847916162c746a18cfd019e424479b8d5d21363a747138ef080830644037809501be013c6368635018e12b2005d47d00a64a3c264800a802b18c4172831d08ee098406f801506be42d407d93ef00cd0056318847700de025406f804f0c6a18ec177815901c2038c073847b06b2010400a81ab10b22c0c6f083931fb1010667e84c91ef6010404c40e78c065aba071c63108ee037c31d806f01c233f404a804f18da18d417782772a5a0e5c25682bb08f215a42cd8cff09920262070d283072e382206fc2e501b9035606a802e805309840144015802a3f741c98fe681bb362462740cf99fa45947f581351db1026658e8ed920263edc8048253082a04d2044c21b09fd01be34194c4809f1a0ca6282e500de0d8c8be804f012a022425584af271e11eca7484fb0a5e072c9024089a71e0b94037836322fa0254318863508f60224ad8839f039614bc0678eb10ee22282044c06f05ca0d8c027847b0d061b2425682bb0952012c04c8077091a084c1d3406f811201bc13b838f00de013c172935301ba01dc05a40dda54a0d146e84077822e01dc13095ae80e33dbc74882991d3901be03789ad019a01c49a9408985ca041c04984a480e309f413d80890c064084172868300e24e3c364863b0c6a031c2b4803f01aa01fc13084b1117613cc21f40d580524a3a063c6830d9209ec2b3856a80df0b9434180710d4a1a2c13b827d04da013c24e837306b2031c45d83171b121b2402984c92a0e0e642b484cd00b6085c0ef8009099601bc30b93d2818f19e4341804f29ea0d141728261063a5484197835906e601c4352868b04ee09ec13e826d0d9200fc06c85692a0e016c0ef8009099601bc21d899f13c20adc519406f8996)))) (q (q (ReplayFast.packedGroup 6 0x8402e86ed067e490423e800707164cec645845506ce0bdc35f8db31432275c4ca89f714260b7c40184330f7e285c02995a5030a1fac2b1402b8dda490419f90de80430bbc02e800700421a3401796d9106e212c9a684cb294a06cc33b8e192412293c022802b13a500be2e382ef00ba001c0d980210d1a00bc30786170c2a132c02282b1005627fc4fc8397007a3fcc052805280571064160919b13be0d9c166837900550116177805d000e008430b84cb0c2a06cc19f80110cee01144ec89d713a6148c64489d0808b185c26582b104ee0e1c307801106f225bc85c853f0ae628641d382350c5900be177805d000e06cc00880210d1a069c33b806d2c3e00bc29f801f1426275c366805305be21440c28b0d0efa232404581332d920bea017c02100da587c02f805d004201b429c805301b2064c34084bf008a00bc16182eb017100be022805d00a606440c980d90a0a0bbc003802100da14e40d981a70cee199c03583db07de00bc13d807105be530c586885101161df43c282fd260a4932038c5c70d1a277c2e4884d13ba088c956862d13a2132c048811a80db1a34890883710965b3a035c56d000e06cc19f8070808b036425f868100ba014c0c882ef000e06cc19f80210d1a1b34428884f0f9a1fa4890853900d6199c03680450d92470c1b38bb52d4d0116177805d000e014c0c281b3067e008403894e9008a50644ec885d13a5011602e80530322064c06c82ef067e001c35e92e9073e4b0c05880a91b0e0244279804480e314bc0db8fca80db1a0429287e124ea44c47e5406b81b212fc34080530586112c66d83570d9244643f084fb019649d40de91611ba23dcc041807d0c66117a02fc2ef00ba001c0d980210d1a1a9436688510f9a44844b1853900a6036434084bf0586336c1f9848680430bbc02e800703360bbc02e8007144e132401089f30862017c2e389e3290620e402987e92691008601092a680bf1a0426482ef00ba001c51386b7066e19dc19f89e305be1a4c029806b233a28c42c0806d146a26841b4820b00be5af48128a1d09661a94225406d85de0174003919d14620cdc40189a080d70bbc02e800713c61324029818505be0cdc5138677040e01ac51a89a106d2200c17c8a310ef64ab48ec918d13e501ae02e82ef000e004410382df066e19dc17789a12a860da417c877d0f021e4c42193352246132caf98a1c80bf1adc19b86770d2212e432c870b0f0220dc3559123193d017602e82ef00be0042031c1132db90176a20805d0dda0cdc0f5405f867e07b419b836b2d4d017602e81ed05de0cdc1b5805e80bb017417795a905de07b419b805f867e5a9a02ec33700ba0bbc02f96df00c50176031868d05de3fcc06c81ed066e01742f7860d00d6052c13f81852dea4c5a035c00d202a5b748068fcb22be159c9f880bb1ef5017603196cf066e19dc70c85c710ae1bfc0f682ef06fe0174b6f83a1093a0d9c166833f1ba22374320406383560bbc047405f80962a9c1b5899680970db41b48012808f576416d8513136e018c6884041896e12f201ed5f3297e08d448c402ba4421b42011c379066a0792007c2e5201a405435c86bd06c651f42fe860304ee4c54007830f2a1a124c040807f00fa00f40158041099e008c10d8a2b07f5010609d8569068a119418b8031077100f6172900d202a1af41b186030bfa124c13e947d0d7200bc27a83f1251a1b6412740338bfa403480a86bd1fba23741b08fe722fa0d741c882ed1f9606540358097161500b62cb9318804b001c005868305ca124488c81cf00a2000caa08029005a01fc084802509fd00b602881cb00064464aa08029000e04f40e795b105ca523c18a86830922069c0168317006600949ae804a805b014400191192a8200a427980072b620c2c62395d10aaa3812014c0072b6222ecaea8de0803700540e5800705ca006c036852e8037001c00581cf0932005488c954106b20e2cad882e50d0601440398b0b067613cc35389530c3622dc40c802d160e02242ed85c2802b001c0e582e500a20e6401e8fdd0082001c450807500be006c2b481cf03960d640c98191002a22dc8b695db0c6e00a2001c00700be073c0e5835905ca01441668003114201d400d803d1fba00a41cc80418a5e1464804403d9b463482014c569000e064c0c881a700a2005430d8311161657345ad4015868600541fc802d1161006e04293f309c500561a1868307960d1c93f803c80070b34003800b039e072c0c9819107160dccad882e5034e014488c954102120054001801b291e01b429783db008215540148215027a08f4017404180820b3c0238b092df22c12036c4e91a41005688c9541059a001c00581cf06b20e2c172805100e201cc19d86a70c3622dcb2f8641002a2a242da802d00d901ce2708b0a80e34464aa0800700be073c1ac838b06e656c41728051291e0c8418a868b16163f7403c807100e501e61b680a71f4101ce00395b12a82073c1b984f31fba1b4442988550eee1bf4039836d1c4a3a147f8857f2272128a039c2bd167501c617283210d16523c005818507a61fbc5859317231a2174aae84f3006e10ac1ed803d0a064adc6048c0d2df2302a02fd38f000d01460f68007286e4e3c0f6800705ca0374ad8812100a206ec1b1803f0c0609f42b4957f08ca13fc01888051f45) (ReplayFast.packedGroup 6 0x1450d80170d02162405594c4802f00640098021002e28da00cd49d045e005c0028a1d13c6289c35b89f30862182c172948f146e28d419a882109960dc431080b72a5a0eb401681ab049e01b403b88bb0ac651343f687f128161eec37f83b5089a58d4142963a802f005c0098021009606cc48789e0802f005c00880050032284c1b89119026600744eb40198032005c17286cb0072523c35a802b00ae289451189e9066a160c30791b70c16214c42b87770dfe1dcc26580b7072e06ac2158f87015a58ea015c02b002e0b94365803905521b4442987770032523c1b8911913de1dcc26580b7072e093c21584fc80570064008801d9192061402986cb049d006600b82e505521b2c01c89d906e244644e886550862132c98b80b709e1005e06c8011800a006400e8021002600449c7837100921bb450e4011803a008400980190022005c015812f12c100ae011801c802f00740108013271e007401080131e7e0074b0f8675005600f401080130d06005c26482e5007610e4253954b098a478487b8aa911961af424880470f9e2b340189678807b15b42b7803b93a625bc501402b803a004400c925f0fd61fbc3e68855294a008cb4189e28047008479f8012803b00640028a1b003a497c3f6877700461a8c376924103562ebc0ce4023946e0aa4b7b401d800a286c00c801714020d0c136886d146e00741678064803b280400e856d2cea49bc26580c106fa4e048c58182803b00445008893112e11140d5837f1d660f4c39285410a8a15d437e885310ae132c2bf87770dfe185c15082a30742091c06192248033289401080131e7e289433a961f002e289c021802313b1005e00b8a250042006200bc01705de006200bc011002e12dc264803b253a1fbc42a80130042019c26b801d241200ac600403b8026005c033867d0042182c21884b70d6e132401d8a2f0dda1324787403b86d200846538c050cfe00ac65485830d3a2084a598b73040e01141cb4017802e00662648daf0025005e01089f0800b00f4002801900be005c1b9803b0242015495881c70e2100ee002805f00320dcc90d807b202a141430e86430c7e4a84213959304d24f9c01d92da802f06ac1bb801680bf1bb401ec03900090066002801900730dcc048803900423284009403981a628da00cc6ed000a141400c86210c36187c30e9271099615cc1fe837d007a43f200cc00506e6141400c863d00be486c8e692a1000a0dcc90d938f0026005c0d9833f00420ddc8628a3303560f7c01c405f800a4e3c0098021002e0de451b4019800a006402ac4cb06ea005e00b89e0803318e42e3800506e64e3c009839704ee00842158a2509720064a5d8a330abe1fb43f887ef23b2126c3a688550fea28041488a3723c611f40c2806a80334e3c0098021133e28bc92789e0800b00140088019144e289429f8697263d001600c80050022141437691f1144a14fc4ec90e5066a026cad3403988fa280200cc011000a00e400980210032115451b83d30fde4a7c4f88055099618841cb8277076e10ac4d5836480ab004c010899f08aa28dc07289e08033004c010801900aa12e400881850ac247643fa87f10e9a1fb43fe8353000a017c3108397085628dc645806b146611f424d8a0080bf1ddc2658a371916267c519877313c1015600c86bd002600840028505129a01541b2826d04ee132c8e0805f191607f202fc6bd000a004428285730aee034402985690a76028416490e480ab199c23991b30a4100660098021000a14148f8850d146e267c0d686d100960614428801921b20d7c2bb82dd0882014a01cc4b900220014172938f06e24b0c1af86ed099606142b092bd23b2537c51b401f80c2263a002c0550022001425c81ad003e1a5c4ab8185002214ec029401f800a004402a83d30fde4a7c3ec86fd0d9614140f68577202a00e402f80710d7a57e42bf8fdd1402127400f89f11552421a038c1ed1f21017e01c81ab0a16278202ac0050d2e1b4442a86fd144a00e69808010800b00145138039071607b437690148073001451386df144a005e010938f0025001600885050972017c02a8071146e008429f801300e615cc2bb81c903b2076c2368017286e268426582cf000a069c0c286bd007200fc2a94039a05a01d200bc577039228dc0108013069e401c9c785730c3e00e4010801305ca15dc0c2863b0d7a014c01f836313c61f442b483b5002d01ce4d084cb059e01ccaec834f23064022039c18500e6426c2a984c900a501d674c8f8d1e6901ce0f685771f6d01c602f8055146e01b60c2802100260e1c1274055830a14141c581ed03561bb49c780550042187424281b3067e278469b81a91f9602cc0af86e10ce20c6a02fc4b90ac247643fa87f10e9a017c1c5806b835600443da930113c1017e00884b90ac21fc43a6805f09961fac3e687d50f0a1fb43bb89a113c61a7c3b98a350c3628dc29f930b066a4dcc1ed86470c96171c0e8832880bf0e1c1c481ab0f6a278a02ed00903624032026c56d09e901162d285a70bba0f42015c67f005500f65018a3507be287200fc519003d00be58481ef185d00ae28f93f526b5008601082ef00ba001c376861d24820cfc19b802f07160e1499d8455239a14fc85d90cb00560b2447a84c901a2114c77e8191277607347238ea5009a3d0a017c33705de)) (q (ReplayFast.packedGroup 5 0x4c00680090002005c88c83991fba006e1b680d9009259c456b4017800a0004009868d001e001c34180150d92002400680170ad21324274801b003a0db436180b700a600dc9a1802521b1007657d8abb15b2014c219837909f9006e002800f000e1a0c00a86c90ad21324009800d0012000400ccfdd000a0db400c8ad715662b140298185119100664528ac9004e014a00bc005051e02fc8048fdd0a7e14641b6911920390056002800f06e2001a008c117000a003c0038009002a002c97480350199003e009800d00120004007809f07324054986884f0fd20cf40028fdd22320db457d918f1595003e0008013001a00240108005001e004400b836d1fba0d341b88ee714a9005e002800100261a340068009004228f45538371286e0b94a58961f0066123c0518567005a02f45854011800a06140068009202a00044b0900d01b21af42b395411616045c0198592801f000401080050022003c02d824f1471003e0008013001a00240108005147a2a9c77383710016003c034401180220012009c005002600461b6800d0021004e0028013002e0034004800100422ac45808a45030e25842ca900d01b20d9c2b38ac31bba0ddc03188dd1fcd005e00c8005000e005c0068009016e50dc1b88ac3153a0dd400e85690ee200fc18a80a71f36009400d401d80322b0c0028007286e004c58080010012159c06c84b72c3e44fc3e88ae1076a2aa43e74019800a001c006800906da0dc47ee4017802600340048001002e50dc1b880051fba0db457c853f2012017405f8ddd1615005e006800100422ac402580108027000464c802117660034002943706e2159c6ee802e801b002400281ed002e001a004c0050012078c28b81ec8003001400680130002078c2878008800300340008017800a0dc40284001800a00041b6859480270014000836d002500460088004802707b4008c0090b2900360008005001a0db400381ed0b560cf4149800480030004002800703da09d40068aff14860dac0c38f631fba40341a686bd1dce473458a4001800a0004a1b938f0dda2c545688aff0862004457b86972db6013c30b8a43016e2a6a008caff15a210c4002856909921dc456080591192013c0c2805314850006a1b8aff1e7e159c000850501b22c541cc8ae30d2e14f2000c56715fe3cfc0088af7162a0e645768b110d4a0002008c56715fe3cfc00285a9271e1af457b8b1515da1a5430796f700822b7c5218ac1191215b454d831500a24752002c011000a008c4cf4011802e0044002899f0042004c1b88049003e00744c64017800a265a000c371000100464d080058022036400c80130042) (q (ReplayFast.packedGroup 3 0x4e3c14940018012001400b8aa9002a00345858015000a002400b8aa9001a01bc00a8005001e001c00580030012005c55486830d920034000955d00224464279801320123fc471290030a7e11240994013801e064c00280070d0600543648009002e2aa400881172aba002c30f80190d85000e00b861f000a003c0038683002a1b243618013001a00241cc83b1001600fc001955d022e064c00cc037009a00949744017800a003c0038683002a1b24009800d0012000400b801b0032000e88c8005000e02dc6ee803f268600a40018b028033006c88c84c90031006e00280071fba001400d8398802f00140078007002a) (ReplayFast.packedGroup 0 0x280010dda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34911 : (runProg 6 (evenMask 217) (s34911,get4 s34911 0) p34911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h86 h91 h93 h96 h109 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u120 (R u117 Z2781 117) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s34911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R (R Z7475 u16 16) u46 46),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4856 u78 78) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R Z5500 u91 91) u124 124),Z1818,Z1818⟩,⟨(R u117 Z2748 117),(R Z6710 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4011 u78 78),Z7650,(R u68 Z170 68)⟩,⟨Z1087,(R (R Z5029 u109 109) u112 112),Z1087,Z1087⟩,⟨Z2010,(R Z5796 u112 112),Z2010,Z2010⟩,⟨(R u126 (R u121 Z2978 121) 126),(R Z6941 u16 16),(R u126 (R u121 Z2978 121) 126),(R u126 (R u121 Z2978 121) 126)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4322 u91 91),Z7835,(R u68 Z373 68)⟩,⟨Z1314,(R (R Z5171 u86 86) u109 109),Z1314,Z1314⟩,⟨Z2187,(R Z6154 u46 46),Z2187,Z2187⟩,⟨Z3341,(R Z7134 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),(R Z4745 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,(R Z5326 u91 91),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6449,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3570,(R Z7369 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,Z7510,(R u65 Z27 65)⟩,⟨(R Z916 u86 86),(R (R Z4877 u78 78) u109 109),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1859 68),(R (R Z5680 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6788 u16 16),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z214 65),Z4060,(R (R Z7684 u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1151,(R Z5076 u86 86),Z1151,Z1151⟩,⟨Z2052,(R (R Z5844 u112 112) u124 124),Z2052,Z2052⟩,⟨(R u121 Z3036 121),Z6982,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4502 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R Z5205 u124 124),Z1346,Z1346⟩,⟨Z2228,(R Z6222 u47 47),Z2228,Z2228⟩,⟨Z3412,(R Z7197 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4767 u78 78) u86 86),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5382 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2606,Z6502,Z2606,Z2606⟩,⟨Z3633,(R (R Z7420 u16 16) u47 47),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7576,Z88⟩,⟨Z970,(R Z4915 u86 86),Z970,Z970⟩,⟨(R u117 Z1913 117),(R Z5717 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6831,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨Z281,(R Z4151 u86 86),(R Z7711 u64 64),Z281⟩,⟨Z1176,(R (R (R Z5099 u86 86) u91 91) u124 124),Z1176,Z1176⟩,⟨(R u121 Z2117 121),Z5994,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3205 u118 118) u125 125) 126),(R Z7038 u16 16),(R u126 (R (R Z3205 u118 118) u125 125) 126),(R u126 (R (R Z3205 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4609 u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5255 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2253,(R Z6318 u16 16),Z2253,Z2253⟩,⟨Z3451,(R Z7244 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z737,(R Z4789 u78 78),Z737,Z737⟩,⟨Z1739,(R (R Z5447 u91 91) u112 112),Z1739,Z1739⟩,⟨Z2661,(R Z6553 u46 46),Z2661,Z2661⟩,⟨Z3684,(R Z7436 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3976 u78 78),(R Z7630 u47 47),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4960 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R Z5758 u124 124),Z1968,Z1968⟩,⟨(R u121 Z2934 121),(R (R Z6882 u47 47) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z330,(R Z4242 u124 124),(R Z7751 u47 47),Z330⟩,⟨(R u57 Z1250 57),(R Z5147 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2169,Z6066,Z2169,Z2169⟩,⟨Z3256,Z7084,Z3256,Z3256⟩⟩,⟨⟨Z546,(R Z4698 u124 124),Z546,Z546⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5286 u109 109),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6386 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3503,(R (R Z7303 u16 16) u46 46),Z3503,Z3503⟩⟩,⟨⟨Z754,(R (R (R Z4810 u78 78) u91 91) u124 124),Z754,Z754⟩,⟨Z1787,(R (R Z5474 u91 91) u112 112),Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R Z6642 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3729,(R (R Z7452 u16 16) u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R (R Z7480 u16 16) u47 47),(R u1 Z13 1)⟩,⟨Z877,(R (R Z4861 u78 78) u112 112),Z877,Z877⟩,⟨(R u4 Z1828 4),Z5657,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6737,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4024 u78 78) u112 112),(R Z7659 u64 64),(R u68 Z174 68)⟩,⟨Z1095,(R (R Z5039 u112 112) u124 124),Z1095,Z1095⟩,⟨Z2016,Z5802,Z2016,Z2016⟩,⟨(R u121 Z2982 121),(R Z6955 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z384,(R (R Z4344 u91 91) u112 112),(R (R Z7843 u46 46) u47 47),Z384⟩,⟨Z1326,(R (R Z5177 u86 86) u112 112),Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z6174 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3355,(R Z7159 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z606,(R (R Z4751 u78 78) u86 86),Z606,Z606⟩,⟨(R u93 Z1594 93),Z5362,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6458,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3579,(R (R Z7396 u47 47) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7514,(R u65 Z31 65)⟩,⟨Z938,(R (R Z4884 u78 78) u112 112),Z938,Z938⟩,⟨(R u68 Z1864 68),(R Z5687 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2846 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z228,(R Z4092 u109 109),Z7688,Z228⟩,⟨Z1157,(R (R Z5081 u86 86) u112 112),Z1157,Z1157⟩,⟨(R u120 Z2062 120),(R Z5867 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3072,(R Z6998 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z440,(R Z4526 u112 112),Z440,Z440⟩,⟨Z1363,(R Z5213 u91 91),Z1363,Z1363⟩,⟨Z2234,Z6246,Z2234,Z2234⟩,⟨Z3418,Z7217,Z3418,Z3418⟩⟩,⟨⟨Z716,(R Z4773 u78 78),Z716,Z716⟩,⟨(R u65 Z1689 65),(R (R Z5390 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6515,Z2613,Z2613⟩,⟨Z3641,(R Z7424 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R Z7584 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),Z4925,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1937,(R Z5722 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2917 57),Z6839,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z301,(R Z4166 u86 86),(R Z7724 u47 47),Z301⟩,⟨Z1180,(R (R Z5130 u86 86) u109 109),Z1180,Z1180⟩,⟨Z2136,(R Z6014 u46 46),Z2136,Z2136⟩,⟨(R u126 (R (R Z3209 u118 118) u125 125) 126),(R Z7070 u16 16),(R u126 (R (R Z3209 u118 118) u125 125) 126),(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩⟩,⟨⟨Z512,(R Z4653 u112 112),Z512,Z512⟩,⟨(R u93 Z1474 93),(R Z5261 u112 112),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2261,(R (R Z6334 u16 16) u46 46),Z2261,Z2261⟩,⟨Z3458,(R Z7262 u47 47),Z3458,Z3458⟩⟩,⟨⟨Z741,(R Z4793 u78 78),Z741,Z741⟩,⟨Z1749,(R Z5453 u91 91),Z1749,Z1749⟩,⟨Z2668,Z6562,Z2668,Z2668⟩,⟨Z3707,(R (R Z7440 u16 16) u46 46),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z3980 u78 78) u86 86),Z7637,(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4995 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u118 118),(R (R Z5765 u109 109) u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2942 121),Z6904,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4254 u91 91),Z7803,(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5151 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,(R Z6090 u47 47),Z2175,Z2175⟩,⟨(R Z3261 u125 125),(R Z7094 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4725 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1511 32),(R Z5293 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6402,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3528,(R Z7328 u46 46),Z3528,Z3528⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4841 u78 78) u109 109),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1791,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1791,Z1791⟩,⟨(R u53 Z2724 53),(R Z6662 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3735,(R (R Z7460 u16 16) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R (R Z7485 u16 16) u46 46) u64 64),(R u1 Z18 1)⟩,⟨Z888,(R Z4867 u78 78),Z888,Z888⟩,⟨(R u4 Z1836 4),(R Z5665 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2818 53),(R Z6780 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4032 u78 78),(R Z7670 u47 47),(R u1 Z186 1)⟩,⟨Z1101,(R Z5057 u86 86),Z1101,Z1101⟩,⟨Z2023,(R (R Z5818 u109 109) u112 112),Z2023,Z2023⟩,⟨(R u57 Z3002 57),(R Z6968 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4358 u91 91) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R (R Z5184 u86 86) u124 124),Z1331,Z1331⟩,⟨Z2219,Z6190,Z2219,Z2219⟩,⟨Z3373,(R (R Z7171 u47 47) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4757 u78 78) u86 86),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u32 Z1607 32),(R Z5370 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,Z6474,Z2560,Z2560⟩,⟨Z3615,(R Z7402 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,Z7522,(R u4 (R u1 Z36 1) 4)⟩,⟨Z944,(R Z4893 u78 78),Z944,Z944⟩,⟨(R u53 Z1879 53),(R Z5695 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2893 120),(R Z6802 u46 46),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z249,(R Z4122 u86 86),(R Z7694 u47 47),Z249⟩,⟨Z1163,(R Z5087 u86 86),Z1163,Z1163⟩,⟨(R Z2078 u112 112),Z5966,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z3077 u64 64),(R Z7015 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z462,(R Z4564 u112 112),Z462,Z462⟩,⟨(R u32 Z1395 32),(R Z5217 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2238,(R Z6294 u16 16),Z2238,Z2238⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R (R Z4777 u78 78) u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u65 Z1700 65),(R (R Z5400 u112 112) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3647,(R Z7428 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,Z7588,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),Z4936,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R Z5737 u112 112),Z1952,Z1952⟩,⟨(R u57 Z2921 57),(R Z6852 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z306,(R Z4186 u86 86),(R (R Z7729 u46 46) u64 64),Z306⟩,⟨(R u32 Z1187 32),(R (R Z5135 u86 86) u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7074 u16 16),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4664 u112 112) u124 124),Z523,Z523⟩,⟨(R u93 Z1479 93),(R Z5270 u112 112),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2272,Z6350,Z2272,Z2272⟩,⟨Z3489,(R Z7290 u47 47),Z3489,Z3489⟩⟩,⟨⟨Z746,(R (R Z4801 u78 78) u91 91),Z746,Z746⟩,⟨Z1760,(R (R Z5461 u91 91) u124 124),Z1760,Z1760⟩,⟨Z2690,Z6602,Z2690,Z2690⟩,⟨Z3715,(R Z7444 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3986 u78 78),(R Z7642 u64 64),(R u68 Z162 68)⟩,⟨(R u53 Z1036 53),Z5012,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1998 u47 47),(R (R Z5771 u112 112) u124 124),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2946,(R Z6917 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R Z4286 u112 112),Z7810,(R u4 Z347 4)⟩,⟨Z1299,(R (R Z5157 u86 86) u109 109),Z1299,Z1299⟩,⟨Z2179,(R Z6110 u16 16),Z2179,Z2179⟩,⟨Z3319,(R Z7115 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z577 68),(R Z4735 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5304 u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2447,Z6414,Z2447,Z2447⟩,⟨Z3536,(R Z7342 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z4846 u78 78) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1803,(R (R Z5487 u91 91) u109 109),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6682,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3741,(R (R Z7465 u16 16) u47 47),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,Z7502,(R u65 Z23 65)⟩,⟨(R Z911 u86 86),(R Z4871 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1851 68),Z5671,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2822 53),(R Z6784 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4040 u78 78) u124 124),(R Z7678 u46 46),(R u65 Z207 65)⟩,⟨Z1134,(R Z5068 u86 86),Z1134,Z1134⟩,⟨Z2028,(R Z5831 u109 109),Z2028,Z2028⟩,⟨(R u57 Z3012 57),Z6977,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4368 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,Z5198,Z1337,Z1337⟩,⟨Z2223,Z6206,Z2223,Z2223⟩,⟨Z3384,(R Z7190 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z658,(R (R (R Z4761 u78 78) u86 86) u112 112),Z658,Z658⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5375 u112 112),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2585,(R Z6490 u64 64),Z2585,Z2585⟩,⟨Z3619,(R Z7413 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3859,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R Z4905 u86 86),Z966,Z966⟩,⟨(R u117 Z1900 117),(R Z5710 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2904 120),(R Z6825 u46 46),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4142 u86 86),(R Z7702 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨Z1167,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z5982,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3196 126),(R (R Z7031 u46 46) u47 47),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z470,(R Z4578 u124 124),Z470,Z470⟩,⟨(R u32 Z1412 32),Z5249,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2242,(R Z6306 u16 16),Z2242,Z2242⟩,⟨Z3441,Z7236,Z3441,Z3441⟩⟩,⟨⟨Z733,(R Z4783 u78 78),Z733,Z733⟩,⟨Z1734,Z5411,Z1734,Z1734⟩,⟨Z2649,Z6537,Z2649,Z2649⟩,⟨Z3674,(R Z7432 u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3931,(R Z7604 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R Z4949 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1959,(R Z5753 u109 109),Z1959,Z1959⟩,⟨(R u57 Z2929 57),(R Z6870 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z322,(R Z4196 u91 91),(R Z7738 u47 47),Z322⟩,⟨(R u120 Z1218 120),(R (R Z5141 u86 86) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2163,Z6050,Z2163,Z2163⟩,⟨Z3244,(R (R Z7079 u16 16) u47 47),Z3244,Z3244⟩⟩,⟨⟨Z541,(R Z4682 u124 124),Z541,Z541⟩,⟨(R u93 Z1487 93),(R Z5278 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2292 u124 124),Z6362,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3496,(R Z7297 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z750,(R (R (R Z4805 u78 78) u91 91) u109 109),Z750,Z750⟩,⟨Z1764,(R Z5468 u91 91),Z1764,Z1764⟩,⟨(R u120 Z2698 120),Z6622,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3722,(R Z7448 u16 16),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3992 u78 78) u91 91),Z7646,(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z5018 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2004,(R Z5787 u124 124),Z2004,Z2004⟩,⟨(R u57 Z2954 57),(R Z6935 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4302 u124 124),(R Z7823 u46 46),(R u68 Z366 68)⟩,⟨Z1310,(R Z5164 u86 86),Z1310,Z1310⟩,⟨Z2183,Z6129,Z2183,Z2183⟩,⟨Z3331,(R Z7124 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),(R Z4741 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1560 32),(R Z5318 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6430,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3550,(R Z7352 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4851 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R Z5493 u91 91) u112 112),Z1814,Z1814⟩,⟨(R u117 Z2742 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3760,(R (R Z7470 u16 16) u46 46),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R (R Z7476 u16 16) u47 47),(R u1 Z8 1)⟩,⟨(R u65 Z854 65),(R Z4858 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z5502 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R Z6716 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4016 u78 78),(R Z7651 u64 64),(R u68 Z171 68)⟩,⟨Z1088,(R Z5035 u109 109),Z1088,Z1088⟩,⟨Z2012,(R Z5797 u112 112),Z2012,Z2012⟩,⟨(R u126 (R u121 Z2979 121) 126),(R (R Z6942 u16 16) u46 46),(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4330 u91 91),(R (R Z7837 u46 46) u47 47),(R u68 Z377 68)⟩,⟨Z1316,(R (R Z5172 u86 86) u112 112),Z1316,Z1316⟩,⟨Z2188,(R Z6158 u47 47),Z2188,Z2188⟩,⟨Z3351,(R Z7141 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z595,(R Z4746 u78 78),Z595,Z595⟩,⟨Z1572,Z5354,Z1572,Z1572⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6450,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3574,(R Z7373 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R Z7511 u64 64),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4878 u78 78) u109 109),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z5682 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2843 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4076,(R Z7685 u47 47),(R u65 Z218 65)⟩,⟨Z1153,(R Z5078 u86 86),Z1153,Z1153⟩,⟨(R Z2053 u56 56),(R (R Z5851 u112 112) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3037 121),(R Z6988 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,Z5207,Z1347,Z1347⟩,⟨Z2230,Z6226,Z2230,Z2230⟩,⟨Z3413,(R (R Z7198 u16 16) u46 46),Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),(R Z4768 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5383 u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨(R Z2607 u118 118),Z6510,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3635,(R Z7421 u16 16),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3864,(R Z7577 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4918 u86 86) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u109 109),(R Z5718 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z6835 u46 46),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨Z289,(R Z4154 u86 86),(R Z7714 u46 46),Z289⟩,⟨Z1177,(R (R Z5101 u86 86) u91 91),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R (R Z3206 u118 118) u125 125) 126),(R Z7053 u16 16),(R u126 (R (R Z3206 u118 118) u125 125) 126),(R u126 (R (R Z3206 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4611 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5257,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2254,(R Z6322 u16 16),Z2254,Z2254⟩,⟨Z3452,(R Z7247 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z738,(R Z4790 u78 78),Z738,Z738⟩,⟨Z1743,(R Z5448 u91 91),Z1743,Z1743⟩,⟨Z2662,(R Z6554 u46 46),Z2662,Z2662⟩,⟨Z3686,(R Z7437 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z3977 u78 78) u86 86),(R (R Z7631 u47 47) u64 64),(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R (R Z4963 u91 91) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u118 118),Z5760,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2936 121),Z6894,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z332,Z4250,Z7780,Z332⟩,⟨(R u57 Z1251 57),(R Z5148 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R Z3258 u125 125),Z7085,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u4 Z548 4),Z4705,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5289 u109 109) u124 124),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6390 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3505,(R (R Z7304 u16 16) u47 47),Z3505,Z3505⟩⟩,⟨⟨Z755,(R (R Z4812 u78 78) u91 91),Z755,Z755⟩,⟨Z1788,(R Z5475 u91 91),Z1788,Z1788⟩,⟨(R u53 Z2721 53),Z6646,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3730,(R Z7456 u16 16),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R (R Z7482 u16 16) u64 64),(R u1 Z14 1)⟩,⟨Z882,(R Z4862 u78 78),Z882,Z882⟩,⟨(R u4 Z1831 4),Z5658,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2763 53),(R Z6749 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z175,(R Z4026 u78 78),Z7660,Z175⟩,⟨Z1097,(R Z5041 u112 112),Z1097,Z1097⟩,⟨Z2018,(R Z5804 u124 124),Z2018,Z2018⟩,⟨Z2999,(R Z6958 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z387,(R Z4346 u91 91),(R Z7844 u46 46),Z387⟩,⟨Z1328,(R Z5178 u86 86),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6178,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3357,(R Z7163 u46 46),Z3357,Z3357⟩⟩,⟨⟨Z608,(R (R Z4752 u78 78) u86 86),Z608,Z608⟩,⟨(R u93 Z1595 93),Z5364,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6462,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7399 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7518 u46 46),(R u65 Z32 65)⟩,⟨Z940,(R (R (R Z4886 u78 78) u112 112) u124 124),Z940,Z940⟩,⟨Z1871,(R Z5688 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2847 117),Z6795,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z242,(R Z4096 u112 112),Z7689,Z242⟩,⟨Z1158,(R Z5082 u86 86),Z1158,Z1158⟩,⟨(R u120 Z2066 120),Z5954,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3073 u64 64),(R Z7005 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z453,Z4533,Z453,Z453⟩,⟨Z1364,(R (R Z5214 u91 91) u109 109),Z1364,Z1364⟩,⟨Z2235,Z6250,Z2235,Z2235⟩,⟨Z3420,Z7220,Z3420,Z3420⟩⟩,⟨⟨Z717,(R Z4774 u78 78),Z717,Z717⟩,⟨(R u65 Z1692 65),(R (R Z5394 u109 109) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6517 u46 46),Z2623,Z2623⟩,⟨Z3642,(R Z7425 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R Z7585 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),Z4927,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),(R (R Z5725 u109 109) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),Z6843,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z302,(R Z4169 u86 86),(R Z7726 u64 64),Z302⟩,⟨Z1181,(R (R Z5131 u86 86) u112 112),Z1181,Z1181⟩,⟨Z2138,(R Z6018 u47 47),Z2138,Z2138⟩,⟨Z3211,(R Z7071 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z514,(R Z4654 u112 112),Z514,Z514⟩,⟨(R u93 Z1475 93),Z5263,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2264,(R (R Z6338 u16 16) u47 47),Z2264,Z2264⟩,⟨Z3465,(R Z7264 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z743,(R Z4794 u78 78),Z743,Z743⟩,⟨Z1750,(R Z5454 u91 91),Z1750,Z1750⟩,⟨Z2670,(R Z6565 u64 64),Z2670,Z2670⟩,⟨Z3708,(R (R Z7441 u16 16) u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3982 u78 78),(R Z7639 u46 46),(R u4 Z158 4)⟩,⟨Z1018,Z5001,Z1018,Z1018⟩,⟨(R Z1976 u118 118),(R Z5767 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2943 121),Z6910,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4266,(R Z7804 u46 46),(R u4 Z340 4)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5152 u86 86),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2176,Z6094,Z2176,Z2176⟩,⟨(R Z3263 u125 125),Z7107,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4726 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1512 32),(R (R Z5295 u112 112) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2444,Z6406,Z2444,Z2444⟩,⟨Z3530,Z7333,Z3530,Z3530⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4842 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1796,(R (R Z5482 u91 91) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3737,(R Z7461 u16 16),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7486 u16 16) u47 47),(R u65 Z20 65)⟩,⟨Z892,(R (R Z4868 u78 78) u109 109),Z892,Z892⟩,⟨(R u4 Z1837 4),Z5666,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2819 53),(R Z6781 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4037 u78 78) u124 124),Z7671,(R u1 Z192 1)⟩,⟨Z1102,(R Z5063 u86 86),Z1102,Z1102⟩,⟨Z2024,(R (R (R Z5820 u109 109) u112 112) u124 124),Z2024,Z2024⟩,⟨(R u57 Z3003 57),(R Z6970 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4359 u91 91) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1334,(R Z5186 u86 86),Z1334,Z1334⟩,⟨Z2220,Z6193,Z2220,Z2220⟩,⟨Z3375,(R Z7173 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z639 93),(R (R Z4758 u78 78) u86 86),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨(R u32 Z1608 32),Z5372,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,(R Z6478 u46 46),Z2576,Z2576⟩,⟨Z3616,(R (R Z7407 u16 16) u46 46),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3841,Z7526,(R u4 (R u1 Z37 1) 4)⟩,⟨Z950,(R (R Z4895 u78 78) u124 124),Z950,Z950⟩,⟨(R u53 Z1885 53),Z5697,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2894 120),(R Z6814 u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z250,(R Z4125 u86 86),Z7695,Z250⟩,⟨Z1164,(R (R Z5091 u86 86) u91 91),Z1164,Z1164⟩,⟨Z2083,(R Z5970 u16 16),Z2083,Z2083⟩,⟨(R Z3078 u64 64),(R Z7018 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z464,Z4566,Z464,Z464⟩,⟨Z1398,(R (R Z5219 u91 91) u124 124),Z1398,Z1398⟩,⟨Z2239,(R Z6298 u16 16),Z2239,Z2239⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4778 u78 78),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1706,(R Z5402 u112 112),Z1706,Z1706⟩,⟨Z2646,(R Z6529 u64 64),Z2646,Z2646⟩,⟨Z3649,(R Z7429 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3884,Z7595,(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R Z4937 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R Z5740 u124 124),Z1954,Z1954⟩,⟨(R u57 Z2922 57),(R Z6855 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z316,(R Z4188 u86 86),(R Z7730 u47 47),Z316⟩,⟨(R u32 Z1190 32),(R Z5137 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2157 u46 46),Z6034,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7076 u16 16),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z526,(R Z4671 u112 112),Z526,Z526⟩,⟨(R u93 Z1481 93),(R Z5274 u124 124),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6354,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3491,(R (R Z7291 u47 47) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z747,(R (R Z4802 u78 78) u91 91),Z747,Z747⟩,⟨Z1761,(R (R Z5465 u91 91) u109 109),Z1761,Z1761⟩,⟨(R Z2691 u56 56),Z6606,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3718,(R Z7445 u16 16),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3987 u78 78),Z7643,(R u68 Z163 68)⟩,⟨(R u53 Z1039 53),(R Z5013 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1999 u47 47),(R Z5773 u112 112),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2948 57),(R Z6928 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4290,(R Z7811 u64 64),(R u4 Z353 4)⟩,⟨Z1300,(R (R Z5158 u86 86) u112 112),Z1300,Z1300⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨Z3323,(R Z7117 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4736 u78 78) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R Z5311 u124 124),Z1553,Z1553⟩,⟨(R (R Z2448 u109 109) u112 112),Z6418,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3538,Z7343,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4848 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1805,(R (R Z5488 u91 91) u112 112),Z1805,Z1805⟩,⟨(R u53 Z2731 53),(R Z6686 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3756,(R Z7466 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7503,(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R (R Z4873 u78 78) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1853 68),(R Z5673 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z6785 u16 16),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4046 u78 78),(R Z7679 u47 47),(R u65 Z208 65)⟩,⟨Z1135,(R (R Z5070 u86 86) u124 124),Z1135,Z1135⟩,⟨Z2029,(R (R Z5836 u109 109) u124 124),Z2029,Z2029⟩,⟨(R u57 Z3013 57),(R Z6978 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5199,Z1338,Z1338⟩,⟨Z2224,Z6210,Z2224,Z2224⟩,⟨Z3385,(R Z7191 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z660,(R (R Z4762 u78 78) u86 86),Z660,Z660⟩,⟨(R (R u32 Z1628 32) u64 64),Z5376,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2600,Z6493,Z2600,Z2600⟩,⟨Z3620,(R Z7414 u16 16),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3860,Z7568,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R Z4911 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z5712,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2905 120),(R Z6826 u47 47),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4146 u86 86),(R Z7704 u64 64),(R Z277 u86 86)⟩,⟨Z1169,(R (R (R Z5095 u86 86) u91 91) u112 112),Z1169,Z1169⟩,⟨(R u57 Z2100 57),Z5986,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),(R Z7034 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z476,(R Z4579 u124 124),Z476,Z476⟩,⟨Z1418,(R Z5250 u109 109),Z1418,Z1418⟩,⟨Z2243,(R Z6309 u16 16),Z2243,Z2243⟩,⟨Z3443,(R Z7237 u64 64),Z3443,Z3443⟩⟩,⟨⟨Z734,(R (R Z4784 u78 78) u91 91),Z734,Z734⟩,⟨Z1735,(R Z5416 u124 124),Z1735,Z1735⟩,⟨Z2658,Z6541,Z2658,Z2658⟩,⟨Z3675,(R (R Z7433 u16 16) u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3954,Z7618,(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),Z4951,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1961,(R Z5754 u112 112),Z1961,Z1961⟩,⟨(R u121 Z2930 121),(R Z6874 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z327,Z4214,Z7743,Z327⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5142 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2164,Z6054,Z2164,Z2164⟩,⟨Z3245,(R Z7080 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R Z543 u91 91),(R Z4683 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u93 Z1490 93),(R Z5282 u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6374,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3498,(R Z7298 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z751,(R (R (R Z4806 u78 78) u91 91) u112 112),Z751,Z751⟩,⟨Z1765,(R (R Z5470 u91 91) u124 124),Z1765,Z1765⟩,⟨(R u120 Z2699 120),(R Z6626 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3725,(R (R Z7449 u16 16) u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4004 u78 78),Z7647,(R u68 Z167 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),Z5020,(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z2005,(R (R Z5789 u109 109) u112 112),Z2005,Z2005⟩,⟨(R u57 Z2955 57),(R Z6936 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4303 u124 124),Z7825,(R u68 Z367 68)⟩,⟨Z1311,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1311,Z1311⟩,⟨Z2184,Z6130,Z2184,Z2184⟩,⟨Z3333,(R Z7125 u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z587 68),(R Z4742 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1561 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6438 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3563,Z7353,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4852 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5494 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2744 117),(R (R Z6699 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3761,(R Z7472 u16 16),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3778,(R (R Z7478 u16 16) u64 64),(R u1 Z11 1)⟩,⟨Z859,(R Z4859 u78 78),Z859,Z859⟩,⟨(R u4 Z1825 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),(R Z6733 u16 16),(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4018 u78 78) u109 109),(R Z7656 u46 46),(R u68 Z172 68)⟩,⟨Z1090,(R Z5036 u112 112),Z1090,Z1090⟩,⟨Z2013,(R (R Z5799 u112 112) u124 124),Z2013,Z2013⟩,⟨(R u121 Z2980 121),(R (R Z6943 u16 16) u47 47),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4338 u91 91) u109 109),(R Z7838 u46 46),(R u68 Z378 68)⟩,⟨Z1317,(R (R Z5173 u86 86) u112 112),Z1317,Z1317⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨Z3352,(R Z7144 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4748 u78 78) u124 124),Z599,Z599⟩,⟨Z1573,(R Z5356 u112 112),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6453,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3575,(R Z7384 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,Z7512,(R u65 Z29 65)⟩,⟨Z922,(R (R (R Z4880 u78 78) u109 109) u124 124),Z922,Z922⟩,⟨(R u68 Z1862 68),(R (R Z5684 u109 109) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),(R (R Z6790 u16 16) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4078,(R (R Z7686 u47 47) u64 64),(R u65 Z219 65)⟩,⟨Z1154,(R Z5079 u86 86),Z1154,Z1154⟩,⟨(R Z2055 u56 56),Z5856,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3039 121),(R Z6991 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,(R Z5210 u91 91),Z1349,Z1349⟩,⟨Z2232,(R Z6230 u64 64),Z2232,Z2232⟩,⟨Z3415,(R (R Z7199 u16 16) u47 47),Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z4769 u78 78) u91 91),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5387 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u118 118),Z6513,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3637,(R (R Z7422 u16 16) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3866,Z7578,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R Z4920 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R u120 (R Z2911 u118 118) 120),(R Z6836 u47 47),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨Z290,(R (R Z4158 u86 86) u109 109),(R Z7717 u64 64),Z290⟩,⟨Z1178,(R Z5127 u86 86),Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6006,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7068 u16 16),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4629 u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5258,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2255,(R Z6326 u16 16),Z2255,Z2255⟩,⟨Z3454,Z7248,Z3454,Z3454⟩⟩,⟨⟨Z739,(R (R Z4791 u78 78) u109 109),Z739,Z739⟩,⟨Z1744,(R Z5449 u91 91),Z1744,Z1744⟩,⟨Z2665,(R Z6557 u47 47),Z2665,Z2665⟩,⟨Z3690,(R Z7438 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3978 u78 78) u86 86),Z7633,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),(R Z4965 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1973 u118 118),(R (R Z5761 u109 109) u112 112),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2937 121),(R Z6900 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z333,Z4252,(R Z7790 u64 64),Z333⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5149 u86 86) u109 109),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2173,Z6078,Z2173,Z2173⟩,⟨(R Z3259 u125 125),Z7086,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z554 4),Z4706,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5291 u109 109),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2320 u46 46),Z6394,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3506,(R Z7305 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z756,(R Z4839 u78 78),Z756,Z756⟩,⟨Z1789,(R Z5476 u91 91),Z1789,Z1789⟩,⟨(R u53 Z2722 53),Z6654,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3732,(R (R Z7457 u16 16) u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R (R (R Z7483 u16 16) u46 46) u47 47),(R u1 Z15 1)⟩,⟨Z885,(R Z4863 u78 78),Z885,Z885⟩,⟨(R u4 Z1833 4),(R Z5660 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2806,(R Z6764 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R Z4029 u78 78),Z7665,(R u1 Z176 1)⟩,⟨Z1098,Z5046,Z1098,Z1098⟩,⟨Z2021,(R Z5815 u124 124),Z2021,Z2021⟩,⟨(R u57 Z3000 57),Z6961,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4349 u91 91),(R (R Z7845 u46 46) u64 64),(R u1 Z389 1)⟩,⟨Z1329,(R (R Z5180 u86 86) u124 124),Z1329,Z1329⟩,⟨Z2216,Z6182,Z2216,Z2216⟩,⟨Z3359,(R (R Z7167 u46 46) u47 47),Z3359,Z3359⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4753 u78 78) u86 86) u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1599,(R Z5365 u109 109),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6466,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3613,(R Z7400 u16 16),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z7520,(R u65 Z33 65)⟩,⟨Z941,(R (R Z4888 u78 78) u112 112),Z941,Z941⟩,⟨(R u53 Z1874 53),(R (R Z5690 u112 112) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2848 117),Z6798,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z243,Z4101,Z7692,Z243⟩,⟨Z1160,(R Z5083 u86 86),Z1160,Z1160⟩,⟨(R u120 Z2068 120),Z5958,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3074 u64 64),(R Z7006 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨Z1367,(R (R Z5215 u91 91) u112 112),Z1367,Z1367⟩,⟨Z2236,Z6253,Z2236,Z2236⟩,⟨Z3422,(R Z7223 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z719,(R Z4775 u78 78),Z719,Z719⟩,⟨(R u65 Z1694 65),(R Z5396 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6518 u46 46),Z2634,Z2634⟩,⟨Z3644,(R Z7426 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,Z7586,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z4930 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1949 u46 46),(R Z5727 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2919 57),(R Z6845 u47 47),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z303,(R (R Z4177 u86 86) u124 124),(R (R Z7727 u46 46) u47 47),Z303⟩,⟨Z1182,(R Z5132 u86 86),Z1182,Z1182⟩,⟨Z2140,Z6022,Z2140,Z2140⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7072 u16 16),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4662 u112 112) u124 124),Z515,Z515⟩,⟨(R u93 Z1476 93),Z5268,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2266,(R Z6342 u16 16),Z2266,Z2266⟩,⟨Z3467,(R Z7275 u47 47),Z3467,Z3467⟩⟩,⟨⟨Z744,(R (R Z4796 u78 78) u124 124),Z744,Z744⟩,⟨Z1752,(R (R Z5456 u91 91) u109 109),Z1752,Z1752⟩,⟨Z2675,(R Z6586 u46 46),Z2675,Z2675⟩,⟨Z3710,(R Z7442 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3984 u78 78),(R Z7640 u47 47),(R u68 Z160 68)⟩,⟨Z1023,(R Z5005 u112 112),Z1023,Z1023⟩,⟨Z1977,(R Z5768 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2944 121),(R Z6914 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4270,Z7806,(R u4 Z341 4)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5154 u86 86) u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2177,(R Z6098 u64 64),Z2177,Z2177⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7108,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4733 u78 78) u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1514 32),(R Z5297 u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2445,Z6409,Z2445,Z2445⟩,⟨Z3531,(R Z7339 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4843 u78 78),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1799,(R (R Z5483 u91 91) u109 109),Z1799,Z1799⟩,⟨(R u53 Z2726 53),(R Z6674 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3738,(R Z7462 u16 16),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R (R (R Z7487 u16 16) u47 47) u64 64),(R u65 Z21 65)⟩,⟨Z899,(R (R Z4869 u78 78) u112 112),Z899,Z899⟩,⟨(R u4 Z1838 4),Z5667,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2820 53),(R Z6782 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4038 u78 78) u124 124),(R Z7672 u64 64),(R u65 Z202 65)⟩,⟨Z1129,(R (R Z5066 u86 86) u112 112),Z1129,Z1129⟩,⟨Z2026,(R (R Z5822 u109 109) u112 112),Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z6972,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4360 u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R (R Z5191 u86 86) u124 124),Z1335,Z1335⟩,⟨Z2221,Z6194,Z2221,Z2221⟩,⟨Z3376,(R Z7184 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4759 u78 78) u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1611 32),Z5373,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,(R Z6482 u47 47),Z2581,Z2581⟩,⟨Z3617,(R (R Z7410 u16 16) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3854,(R Z7548 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z4897 u78 78),Z956,Z956⟩,⟨(R u53 Z1888 53),(R Z5706 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2902 120),Z6819,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z251,(R Z4126 u86 86),(R Z7696 u64 64),Z251⟩,⟨Z1165,(R (R Z5092 u86 86) u91 91),Z1165,Z1165⟩,⟨(R u57 Z2086 57),Z5974,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7021 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z466,Z4567,Z466,Z466⟩,⟨(R u32 Z1401 32),(R Z5221 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2240,(R Z6302 u16 16),Z2240,Z2240⟩,⟨Z3428,Z7233,Z3428,Z3428⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4779 u78 78),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨Z2647,(R Z6530 u64 64),Z2647,Z2647⟩,⟨Z3651,(R (R Z7430 u16 16) u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3885,(R Z7601 u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z4944 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,(R Z5744 u124 124),Z1955,Z1955⟩,⟨(R u57 Z2926 57),(R Z6859 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z317,Z4189,(R (R Z7731 u47 47) u64 64),Z317⟩,⟨(R Z1205 u56 56),(R Z5139 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2159 u46 46),Z6038,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3237 u47 47),(R Z7077 u16 16),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z532,(R Z4672 u112 112),Z532,Z532⟩,⟨(R u93 Z1484 93),Z5276,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2290 u112 112),Z6358,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3493,(R Z7295 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z748,(R (R Z4803 u78 78) u91 91),Z748,Z748⟩,⟨Z1762,(R (R Z5466 u91 91) u112 112),Z1762,Z1762⟩,⟨(R Z2692 u56 56),(R Z6614 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3719,(R Z7446 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3988 u78 78),Z7644,(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z5014 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2001 u47 47),Z5778,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2949 57),(R Z6933 u16 16),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4291,(R (R Z7812 u46 46) u47 47),(R u68 Z361 68)⟩,⟨Z1302,(R Z5159 u86 86),Z1302,Z1302⟩,⟨Z2181,Z6122,Z2181,Z2181⟩,⟨Z3325,Z7118,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z581 68),(R Z4739 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1558 32),(R Z5316 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6422,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3539,(R Z7349 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z811,(R Z4849 u78 78),Z811,Z811⟩,⟨Z1808,(R (R Z5489 u91 91) u112 112),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3758,(R Z7468 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7507,(R u65 Z25 65)⟩,⟨Z914,(R Z4875 u78 78),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5677 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6786 u16 16),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4048 u78 78),(R Z7681 u64 64),(R u65 Z212 65)⟩,⟨Z1137,(R Z5072 u86 86),Z1137,Z1137⟩,⟨Z2030,(R Z5838 u112 112),Z2030,Z2030⟩,⟨(R u57 Z3014 57),(R Z6979 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4493,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5200 u109 109),Z1339,Z1339⟩,⟨Z2225,Z6214,Z2225,Z2225⟩,⟨Z3386,(R Z7192 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z669,(R (R Z4763 u78 78) u86 86),Z669,Z669⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5379 u124 124),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2601,Z6494,Z2601,Z2601⟩,⟨Z3625,(R Z7418 u16 16),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3861,(R Z7574 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R (R Z4913 u86 86) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5714 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R Z2906 u118 118) 120),(R Z6828 u64 64),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4149 u86 86),Z7707,(R (R Z279 u78 78) u86 86)⟩,⟨Z1172,(R (R Z5096 u86 86) u91 91),Z1172,Z1172⟩,⟨(R u57 Z2102 57),Z5989,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3200 126),(R (R Z7035 u47 47) u64 64),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z482,Z4586,Z482,Z482⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5251 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2245,(R Z6310 u16 16),Z2245,Z2245⟩,⟨Z3445,Z7238,Z3445,Z3445⟩⟩,⟨⟨Z735,(R Z4787 u78 78),Z735,Z735⟩,⟨Z1736,(R Z5445 u91 91),Z1736,Z1736⟩,⟨Z2659,Z6545,Z2659,Z2659⟩,⟨Z3679,(R Z7434 u16 16),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3963 u124 124),Z7625,(R u4 Z151 4)⟩,⟨(R u68 Z1006 68),(R Z4954 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,Z5755,Z1963,Z1963⟩,⟨(R u121 Z2932 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z328,Z4230,(R Z7744 u46 46),Z328⟩,⟨Z1235,(R Z5143 u86 86),Z1235,Z1235⟩,⟨Z2166,Z6058,Z2166,Z2166⟩,⟨Z3246,(R (R Z7081 u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z544 u91 91),Z4690,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5284,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6378,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3500,(R Z7301 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z752,(R (R Z4807 u78 78) u91 91),Z752,Z752⟩,⟨Z1770,(R Z5472 u91 91),Z1770,Z1770⟩,⟨(R u120 Z2704 120),Z6634,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3726,(R (R Z7450 u16 16) u47 47),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4008 u78 78),(R Z7648 u46 46),(R u68 Z168 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R Z5022 u112 112),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z2007,(R (R Z5793 u109 109) u124 124),Z2007,Z2007⟩,⟨(R u57 Z2956 57),(R Z6937 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4310,(R (R Z7831 u47 47) u64 64),(R u68 Z371 68)⟩,⟨Z1312,(R (R Z5166 u86 86) u109 109),Z1312,Z1312⟩,⟨Z2185,Z6142,Z2185,Z2185⟩,⟨Z3337,(R Z7127 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4743 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1562 32),(R (R Z5320 u91 91) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6442,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3566,(R Z7359 u47 47),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z5496 u91 91) u124 124),Z1816,Z1816⟩,⟨(R u117 Z2745 117),(R Z6702 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3762,(R (R Z7473 u16 16) u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7479 u16 16) u46 46),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4860 u78 78) u109 109),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5656 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z6734,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4020 u78 78) u109 109),(R Z7657 u47 47),(R u68 Z173 68)⟩,⟨Z1093,(R Z5037 u112 112),Z1093,Z1093⟩,⟨Z2014,(R Z5801 u112 112),Z2014,Z2014⟩,⟨(R u121 Z2981 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4342 u91 91) u112 112),(R (R Z7841 u47 47) u64 64),(R u68 Z379 68)⟩,⟨Z1320,(R (R (R Z5175 u86 86) u112 112) u124 124),Z1320,Z1320⟩,⟨Z2198,(R Z6166 u64 64),Z2198,Z2198⟩,⟨Z3353,(R Z7148 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z603,(R Z4750 u78 78),Z603,Z603⟩,⟨(R u93 Z1593 93),(R Z5360 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6454,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3577,(R (R Z7392 u46 46) u47 47),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7513,(R u65 Z30 65)⟩,⟨Z935,(R (R Z4882 u78 78) u109 109),Z935,Z935⟩,⟨(R u68 Z1863 68),(R Z5686 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R Z6791 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z225,Z4084,(R Z7687 u64 64),Z225⟩,⟨Z1156,(R (R Z5080 u86 86) u109 109),Z1156,Z1156⟩,⟨(R u120 Z2059 120),(R Z5861 u124 124),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6992,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨Z1358,(R Z5212 u91 91),Z1358,Z1358⟩,⟨Z2233,(R Z6234 u16 16),Z2233,Z2233⟩,⟨Z3417,(R (R Z7201 u16 16) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z705,(R Z4772 u78 78),Z705,Z705⟩,⟨Z1680,Z5389,Z1680,Z1680⟩,⟨(R Z2611 u118 118),Z6514,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3639,(R Z7423 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3868,Z7579,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4921,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,Z5720,Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z6838 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z291,(R (R Z4162 u86 86) u112 112),(R Z7723 u46 46),Z291⟩,⟨Z1179,(R Z5129 u86 86),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z6010,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R (R Z3208 u118 118) u125 125) 126),(R Z7069 u16 16),(R u126 (R (R Z3208 u118 118) u125 125) 126),(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩⟩,⟨⟨Z493,(R (R Z4637 u109 109) u124 124),Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5260 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2259,(R Z6330 u16 16),Z2259,Z2259⟩,⟨Z3455,(R Z7261 u46 46),Z3455,Z3455⟩⟩,⟨⟨Z740,(R (R Z4792 u78 78) u112 112),Z740,Z740⟩,⟨Z1746,(R (R Z5451 u91 91) u124 124),Z1746,Z1746⟩,⟨Z2666,Z6561,Z2666,Z2666⟩,⟨Z3691,(R Z7439 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3979 u78 78) u86 86),Z7634,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),Z4993,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u118 118),(R Z5763 u109 109),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2938 121),(R Z6902 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z334,(R Z4253 u91 91),(R (R Z7795 u47 47) u64 64),Z334⟩,⟨(R u121 Z1270 121),(R (R Z5150 u86 86) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2174,(R Z6086 u46 46),Z2174,Z2174⟩,⟨(R Z3260 u125 125),(R Z7091 u46 46),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u4 Z555 4),Z4708,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,(R Z5292 u112 112),Z1500,Z1500⟩,⟨(R u126 Z2391 126),(R Z6398 u64 64),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3527,(R (R Z7306 u16 16) u64 64),Z3527,Z3527⟩⟩,⟨⟨Z757,(R Z4840 u78 78),Z757,Z757⟩,⟨Z1790,(R (R Z5478 u91 91) u124 124),Z1790,Z1790⟩,⟨(R u53 Z2723 53),(R Z6658 u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3733,(R (R Z7458 u16 16) u47 47),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R (R Z7484 u16 16) u46 46),(R u1 Z17 1)⟩,⟨Z887,(R (R Z4865 u78 78) u124 124),Z887,Z887⟩,⟨(R u4 Z1834 4),Z5663,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2817 53),(R Z6779 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4031 u78 78),(R Z7666 u64 64),(R u1 Z180 1)⟩,⟨Z1100,(R Z5055 u124 124),Z1100,Z1100⟩,⟨Z2022,(R (R Z5817 u109 109) u112 112),Z2022,Z2022⟩,⟨(R u57 Z3001 57),(R Z6967 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4357 u91 91) u124 124),(R (R Z7847 u47 47) u64 64),(R u1 Z392 1)⟩,⟨Z1330,(R Z5182 u86 86),Z1330,Z1330⟩,⟨Z2217,Z6186,Z2217,Z2217⟩,⟨Z3372,(R (R Z7169 u46 46) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z624 u29 29),(R (R Z4756 u78 78) u86 86),(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5366 u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6470,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3614,(R Z7401 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R Z7521 u64 64),(R u65 Z34 65)⟩,⟨Z942,(R (R Z4891 u78 78) u124 124),Z942,Z942⟩,⟨(R u53 Z1877 53),(R Z5692 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2890 120),Z6801,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z248,(R Z4112 u124 124),(R Z7693 u46 46),Z248⟩,⟨Z1161,(R (R Z5085 u86 86) u124 124),Z1161,Z1161⟩,⟨(R u120 Z2072 120),Z5962,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3075 u64 64),(R Z7008 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z461,(R Z4562 u112 112),Z461,Z461⟩,⟨Z1394,(R Z5216 u91 91),Z1394,Z1394⟩,⟨Z2237,(R Z6278 u46 46),Z2237,Z2237⟩,⟨Z3424,(R Z7224 u47 47),Z3424,Z3424⟩⟩,⟨⟨Z722,(R (R Z4776 u78 78) u109 109),Z722,Z722⟩,⟨(R u65 Z1698 65),(R Z5397 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z6519 u46 46),Z2635,Z2635⟩,⟨Z3645,(R Z7427 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R Z7587 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z4934 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R (R Z5735 u112 112) u124 124),Z1951,Z1951⟩,⟨(R u57 Z2920 57),Z6846,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z304,(R (R Z4178 u86 86) u124 124),(R Z7728 u46 46),Z304⟩,⟨(R u32 Z1184 32),(R Z5133 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2145,(R Z6026 u64 64),Z2145,Z2145⟩,⟨(R Z3233 u64 64),(R Z7073 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z517,(R (R Z4663 u112 112) u124 124),Z517,Z517⟩,⟨(R u93 Z1478 93),(R Z5269 u109 109),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2270,(R (R Z6346 u16 16) u64 64),Z2270,Z2270⟩,⟨Z3488,(R (R Z7287 u46 46) u47 47),Z3488,Z3488⟩⟩,⟨⟨Z745,(R Z4798 u78 78),Z745,Z745⟩,⟨Z1755,(R (R Z5457 u91 91) u112 112),Z1755,Z1755⟩,⟨(R Z2689 u56 56),Z6594,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3713,(R (R Z7443 u16 16) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3985 u78 78),Z7641,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z5011,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z5769 u112 112),Z1984,Z1984⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z6916 u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z346 4),Z4274,(R Z7808 u46 46),(R u4 Z346 4)⟩,⟨Z1288,(R Z5156 u86 86),Z1288,Z1288⟩,⟨Z2178,Z6102,Z2178,Z2178⟩,⟨Z3317,(R Z7114 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z574 68),(R Z4734 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1517,Z5302,Z1517,Z1517⟩,⟨Z2446,Z6410,Z2446,Z2446⟩,⟨Z3534,(R Z7340 u47 47),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4844 u78 78),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1802,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z6678 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3739,(R Z7463 u16 16),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,Z7501,(R u65 Z22 65)⟩,⟨Z905,(R Z4870 u78 78),Z905,Z905⟩,⟨(R u68 Z1848 68),(R Z5669 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2821 53),(R Z6783 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4039 u78 78) u124 124),(R Z7677 u64 64),(R u65 Z206 65)⟩,⟨Z1130,(R Z5067 u86 86),Z1130,Z1130⟩,⟨Z2027,(R Z5827 u109 109),Z2027,Z2027⟩,⟨(R u57 Z3011 57),Z6976,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4366 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z5193 u91 91),Z1336,Z1336⟩,⟨Z2222,Z6198,Z2222,Z2222⟩,⟨Z3382,(R Z7189 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R (R Z4760 u78 78) u86 86) u109 109),Z657,Z657⟩,⟨(R u32 Z1617 32),(R Z5374 u109 109),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,Z6486,Z2582,Z2582⟩,⟨Z3618,(R Z7412 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3858,(R Z7562 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4902 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1891 53),Z5708,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2903 120),Z6824,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z258,(R (R Z4130 u86 86) u91 91),(R Z7701 u46 46),Z258⟩,⟨Z1166,(R (R Z5093 u86 86) u91 91),Z1166,Z1166⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z469,Z4569,Z469,Z469⟩,⟨(R u32 Z1407 32),Z5247,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2241,(R Z6305 u16 16),Z2241,Z2241⟩,⟨Z3430,(R Z7235 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z732,(R (R Z4781 u78 78) u124 124),Z732,Z732⟩,⟨Z1729,(R Z5409 u124 124),Z1729,Z1729⟩,⟨Z2648,Z6533,Z2648,Z2648⟩,⟨Z3671,(R (R Z7431 u16 16) u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3886,(R Z7602 u47 47),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z4945 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z5751 u124 124),Z1957,Z1957⟩,⟨(R u57 Z2928 57),(R Z6865 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z321,Z4190,(R Z7732 u64 64),Z321⟩,⟨(R u120 Z1215 120),(R (R Z5140 u86 86) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2161 u46 46),(R Z6042 u16 16),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3243,(R (R Z7078 u16 16) u46 46),Z3243,Z3243⟩⟩,⟨⟨(R Z540 u91 91),Z4673,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u93 Z1485 93),(R Z5277 u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6361,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3495,(R Z7296 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z749,(R (R Z4804 u78 78) u91 91),Z749,Z749⟩,⟨Z1763,(R Z5467 u91 91),Z1763,Z1763⟩,⟨(R u120 Z2693 120),(R Z6618 u47 47),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3721,(R Z7447 u16 16),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z3990 u78 78) u91 91),Z7645,(R u68 Z165 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z5015,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R Z2003 u47 47),Z5782,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2950 57),(R Z6934 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4293,(R (R Z7814 u46 46) u64 64),(R u68 Z365 68)⟩,⟨Z1305,(R (R Z5162 u86 86) u124 124),Z1305,Z1305⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨Z3327,Z7119,Z3327,Z3327⟩⟩,⟨⟨(R u68 Z583 68),(R Z4740 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1559 32),(R Z5317 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6426,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3540,(R Z7350 u47 47),Z3540,Z3540⟩⟩,⟨⟨(R u1 Z814 1),(R Z4850 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z6694 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3759,(R Z7469 u16 16),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7508 u46 46),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1857 68),Z5679,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6787 u16 16),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4050 u86 86),(R (R Z7682 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z1146,(R (R Z5073 u86 86) u91 91),Z1146,Z1146⟩,⟨Z2032,(R Z5842 u112 112),Z2032,Z2032⟩,⟨(R u57 Z3015 57),(R Z6981 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4501 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z5201 u112 112),Z1340,Z1340⟩,⟨Z2226,(R Z6218 u46 46),Z2226,Z2226⟩,⟨Z3390,(R Z7193 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R Z4765 u78 78) u86 86) u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5381,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2602,Z6498,Z2602,Z2602⟩,⟨Z3632,(R (R Z7419 u16 16) u46 46),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3862,(R Z7575 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4914 u86 86) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1909 117),Z5716,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R Z2907 u118 118) 120),Z6829,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4150 u86 86),(R Z7708 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1174,(R (R Z5097 u86 86) u91 91),Z1174,Z1174⟩,⟨(R u121 Z2112 121),Z5990,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3203 126),(R Z7036 u64 64),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z487 u78 78),Z4601,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5253,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2248,(R Z6314 u16 16),Z2248,Z2248⟩,⟨Z3446,Z7243,Z3446,Z3446⟩⟩,⟨⟨Z736,(R Z4788 u78 78),Z736,Z736⟩,⟨Z1738,(R (R Z5446 u91 91) u109 109),Z1738,Z1738⟩,⟨Z2660,Z6549,Z2660,Z2660⟩,⟨Z3683,(R Z7435 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3971,(R (R Z7627 u46 46) u47 47),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z5756,Z1965,Z1965⟩,⟨(R u121 Z2933 121),(R Z6879 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z329,Z4233,(R Z7745 u47 47),Z329⟩,⟨(R u57 Z1239 57),(R (R Z5145 u86 86) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,Z6061,Z2167,Z2167⟩,⟨Z3247,Z7083,Z3247,Z3247⟩⟩,⟨⟨(R Z545 u91 91),(R Z4697 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5285 u109 109) u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6382,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3501,(R Z7302 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z753,(R (R Z4808 u78 78) u91 91),Z753,Z753⟩,⟨Z1782,(R (R Z5473 u91 91) u109 109),Z1782,Z1782⟩,⟨(R u120 Z2705 120),(R Z6638 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3727,(R Z7451 u16 16),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4009 u78 78),(R Z7649 u47 47),(R u68 Z169 68)⟩,⟨Z1078,(R Z5026 u124 124),Z1078,Z1078⟩,⟨Z2008,(R Z5795 u109 109),Z2008,Z2008⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z6940 u16 16),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u68 Z372 68),Z4312,(R Z7833 u46 46),(R u68 Z372 68)⟩,⟨Z1313,(R (R (R Z5169 u86 86) u109 109) u124 124),Z1313,Z1313⟩,⟨Z2186,Z6146,Z2186,Z2186⟩,⟨Z3339,Z7128,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4744 u78 78) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1563 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6446 u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3568,(R Z7366 u46 46),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R Z4854 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5498 u91 91),Z1817,Z1817⟩,⟨(R u117 Z2747 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3763,(R Z7474 u16 16),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34911 ok34911)
