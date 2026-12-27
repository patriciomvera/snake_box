import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 96767358402586) (lf 90117)) (node (lf 1384489) (lf 1144052852743716988) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1117005965339344974) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 2056412) (lf 8389533805) (lf 8389533805))) (node (node (lf 1006739467) (lf 98964972404764) (lf 127554087092256) (lf 1006739467)) (node (lf 105015105872015) (lf 1026943867054456860) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855378520966094717072) (lf 8855473106447699329120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007267) (lf 14765096972) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 688133) (lf 122060556238916) (lf 10403111059)) (node (lf 16577257623) (lf 7600977391653600460852) (lf 16577257623) (lf 16577257623)) (node (lf 1117012018962432152) (lf 1022405086409916438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521802424) (lf 118756785979406) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10478020867438799962132) (lf 126452897726548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026932878649892996) (lf 15435874394) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 1022421580158320678) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 1044956069761974292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3211625) (lf 990899680496353306) (lf 1335435)) (node (lf 12416524453) (lf 737308) (lf 12416524453) (lf 12416524453)) (node (lf 12322920480632667160590) (lf 125351037190228) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211047) (lf 7674512144379207122956) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 123154362794012) (lf 107763951239216) (lf 81000833945388945089052676)) (node (lf 16174686377) (lf 1135039055815114780) (lf 16174686377) (lf 16174686377)) (node (lf 12544308434414017740820) (lf 1022398488668962828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 7305586271203111387150) (lf 8121131109) (lf 8121131109))) (node (node (lf 98966248267908) (lf 16107233392) (lf 122060556337232) (lf 98966248267908)) (node (lf 1548349) (lf 8486511179185817124916) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 1022408385213284378) (lf 140202699579599) (lf 140202699579599)) (node (lf 139104664527069) (lf 7969687075554907602964) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214830105) (lf 1035945571099918422) (lf 2214830105) (lf 2214830105)) (node (lf 4899528773) (lf 131956831289446) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 15235153968) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408193) (lf 7231844335302459260950) (lf 3408193) (lf 3408193)))) (node (node (node (lf 122887) (lf 3473779) (lf 91270202834976) (lf 122887)) (node (lf 11879620749) (lf 1135019264605519900) (lf 11879620749) (lf 11879620749)) (node (lf 8781587041621250719886) (lf 1144046255204073556) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 999883789067042828) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837190414786694) (lf 11677319175) (lf 990910677626060856) (lf 927837190414786694)) (node (lf 31339638464533) (lf 138550143057966) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 15234859020) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7231844330904412749838) (lf 2023543) (lf 2023543))) (node (node (lf 5972959257) (lf 1026932871938015237) (lf 5972959257) (lf 5972959257)) (node (lf 4228358177) (lf 126457528238156) (lf 4228358177) (lf 4228358177)) (node (lf 123710025179345) (lf 1022407286104293408) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678910) (lf 7231862348601457147924) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2885984291) (lf 139646903238746) (lf 2885984291) (lf 2885984291)) (node (lf 15638012101) (lf 9371873843126332932172) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 1044959920737026108) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490125) (lf 103364159832086) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187975) (lf 3539325) (lf 7969849211738563002400) (lf 1187975)) (node (lf 34637904994343) (lf 131948912214044) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858317001) (lf 1117015860944044122) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856689) (lf 990893082486964236) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14026940559) (lf 98964972666932) (lf 999907981678657598) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 9371972905825460846638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584173128) (lf 1022401787740766228) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2023639) (lf 999902480899211278) (lf 2023639) (lf 2023639))) (node (node (lf 10403070090) (lf 1026933973664432206) (lf 10403070090) (lf 10403070090)) (node (lf 13624729795) (lf 737364) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 16845635616) (lf 1892579) (lf 1892579)) (node (lf 3260685) (lf 999902481301864468) (lf 3260685) (lf 3260685))) (node (node (lf 15369412773) (lf 1117018059967332359) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 9372081008709192351820) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 127553416003606) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 101165404979226) (lf 286739)) (node (lf 7046766631) (lf 1026916379263352860) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 8486529207877977800782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 15571116136) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 112159246352412) (lf 127554355527716) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 1135030259721961500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 5903624714399380570126) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 737285) (lf 127556503011396) (lf 14161240211)) (node (lf 1107986675349635222) (lf 9371864822732938641460) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1558312547387064346) (lf 1022425977131155478) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2056315) (lf 127552879132686) (lf 2056315) (lf 2056315))) (node (node (lf 2214813711) (lf 136348368306260) (lf 2214813711) (lf 2214813711)) (node (lf 98530627489893313900199942) (lf 17046683738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 1022435873809694758) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162407) (lf 5903651740395191353366) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3457387) (lf 990906277566218266) (lf 1597603)) (node (lf 15637881001) (lf 16107044892) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945543) (lf 139646433181780) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735143) (lf 8559955859918876213260) (lf 8523735143) (lf 8523735143))) (node (node (lf 13758505101) (lf 126452897726492) (lf 114361021104176) (lf 13758505101)) (node (lf 1378130076700524562) (lf 1144052852273938460) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 12618104419557713788950) (lf 1022407284762116108) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566549) (lf 5903651735997144842254) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 16912523388) (lf 1044956074325377112) (lf 14429659287)) (node (lf 68723570810909) (lf 9298185932829023305780) (lf 68723570810909) (lf 68723570810909)) (node (lf 139653010940110) (lf 1130506870898262042) (lf 139653010940110) (lf 139653010940110)) (node (lf 1139548161054703804) (lf 84672327663636) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214830105) (lf 1135024762902249558) (lf 2214830105) (lf 2214830105)) (node (lf 5436416069) (lf 136355548954736) (lf 5436416069) (lf 5436416069)) (node (lf 62129454227529) (lf 1022431476971077688) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178821) (lf 999887088273063958) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3424633) (lf 6936804522011184791584) (lf 1171591)) (node (lf 12684927117) (lf 113255738097692) (lf 12684927117) (lf 12684927117)) (node (lf 1712209) (lf 1080981565830021206) (lf 1712209) (lf 1712209)) (node (lf 9372026984762097385646) (lf 7010483400919983849484) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214731791) (lf 963865986829303854) (lf 127555697705016) (lf 2214731791)) (node (lf 103916265447603) (lf 927837186387722286) (lf 103916265447603) (lf 103916265447603)) (node (lf 8191327264458147414166) (lf 1022401787338113038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 999887087736193038) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 1080976068271767557) (lf 12416393367) (lf 12416393367)) (node (lf 4094107697) (lf 139651667968076) (lf 4094107697) (lf 4094107697)) (node (lf 123709890961569) (lf 1022420480244023328) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 990883187419037716) (lf 3416479) (lf 3416479))) (node (node (lf 12013838499) (lf 1026943867054456839) (lf 12013838499) (lf 12013838499)) (node (lf 8560262142083443769540) (lf 8486466156383682871372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 1022431477373730878) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457359) (lf 104463671476246) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187973) (lf 3441023) (lf 7305793446681575456800) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 117653784674332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353743) (lf 1144039658134208602) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587504) (lf 990895281510252556) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 1080962875541815348) (lf 14765506622) (lf 11879587985)) (node (lf 12416606375) (lf 9372080992216517935150) (lf 12416606375) (lf 12416606375)) (node (lf 103972048137830297584074776) (lf 1022413882368851988) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 104463134605326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403070090) (lf 1144027563976278094) (lf 10403070090) (lf 10403070090)) (node (lf 55531042021443) (lf 16107044948) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 1022420480512458788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227925) (lf 999903580813508628) (lf 3227925) (lf 3227925))) (node (node (lf 56628003266595) (lf 1080990363332509798) (lf 56628003266595) (lf 56628003266595)) (node (lf 12248998395249496195084) (lf 1135020364117213262) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958115) (lf 124809335406672) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 7010483408616565243930) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 8560136011600552755226) (lf 1138821)) (node (lf 3825606697) (lf 1026919677798285340) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 9371981930616901648462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974509) (lf 990869992742436876) (lf 1974509) (lf 1974509))) (node (node (lf 11476787339) (lf 8926167068) (lf 999907980068044838) (lf 11476787339)) (node (lf 7583703081) (lf 1117018059967332380) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 9372081021903331885156) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 990873291411587086) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 15033491552) (lf 114362497499206) (lf 46732801187861)) (node (lf 8120639541) (lf 98962086985780) (lf 8120639541) (lf 8120639541)) (node (lf 138553499295948) (lf 124809469149206) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 7969669061156398088212) (lf 2072827) (lf 2072827))) (node (node (lf 4228128783) (lf 139646433132551) (lf 4228128783) (lf 4228128783)) (node (lf 118211393151171) (lf 136354475212896) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 1022418282294476848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457327) (lf 7674539171474529533974) (lf 3457327) (lf 3457327)))) (node (node (node (lf 172037) (lf 3408241) (lf 118757591285786) (lf 172037)) (node (lf 1400971) (lf 927853678659469340) (lf 1400971) (lf 1400971)) (node (lf 131405666967695) (lf 1144037459110920276) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 999881590043754508) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 136348368306204) (lf 14899609648) (lf 81605370723237347941498886)) (node (lf 1466531) (lf 11677630510) (lf 1466531) (lf 1466531)) (node (lf 119311441748119) (lf 1022420478901846028) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852433461) (lf 7231817309306648477710) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 927853682350473292) (lf 15571058792) (lf 1677910037)) (node (lf 516143) (lf 9372062981116543303732) (lf 516143) (lf 516143)) (node (lf 53332287299617) (lf 1022435873004388378) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 7010483405318030360596) (lf 2089087) (lf 2089087))) (node (node (lf 10805772432) (lf 125353251864666) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 139654620758136) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 12348842040) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 990883187553255446) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139271) (lf 3187075) (lf 101165807632416) (lf 139271)) (node (lf 846773498378748044) (lf 1080977167783411740) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434513) (lf 8486529212276024311894) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 999887087601975308) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1116988374025961518) (lf 108864268189756) (lf 3288473613)) (node (lf 103916265447573) (lf 9371873826633658515502) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 1022425976594284558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 990883187016384526) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563877013) (lf 1135019265209892940) (lf 14563877013) (lf 14563877013)) (node (lf 1441185969646010416) (lf 123159127523406) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8302034753247350751392) (lf 1022431475360464928) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178761) (lf 6936804515414115024916) (lf 3178761) (lf 3178761))) (node (node (lf 10773132748219717271556) (lf 1144037459110920199) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107553867) (lf 1144026463994593356) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052578913616040) (lf 16845881406) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260753) (lf 999907978994302998) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253521) (lf 9059926021) (lf 990900780410650656) (lf 1253521)) (node (lf 97318524510351) (lf 1144031961552699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579145) (lf 1144040757645852762) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 104463000387596) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675923) (lf 1144013270325116980) (lf 999907982081310788) (lf 1543675923)) (node (lf 16577454265) (lf 117659824472116) (lf 16577454265) (lf 16577454265)) (node (lf 123709622509721) (lf 1022431474555158548) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 107761669537806) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 6040485893) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 14362034262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644037) (lf 1022435873675477028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 8560172037099036901396) (lf 3277079) (lf 3277079))) (node (node (lf 10847144907794660253702) (lf 1135033558995271782) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301387) (lf 8486466157483194499150) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 16846028880) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 990879889286758426) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 7969849208440028119066) (lf 1204359)) (node (lf 11879653543) (lf 13690830876) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1026938369496236116) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 6051198665889813790732) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 117656670355484) (lf 101166881374256) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 1117019159478976540) (lf 11879702673) (lf 11879702673)) (node (lf 46734814781461) (lf 9372081023002843512934) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 127556637229126) (lf 810731505810817156)) (node (lf 16711622809) (lf 1144013269855010868) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 16845553686) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 6789095454835348815892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228046863) (lf 1026938369496236037) (lf 4228046863) (lf 4228046863)) (node (lf 8486466154191170060422) (lf 131956697071716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755045) (lf 1022431476434206768) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473717) (lf 84672461881366) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1220741) (lf 3506545) (lf 127553684439066) (lf 1220741)) (node (lf 11879669901) (lf 1008918473160097820) (lf 11879669901) (lf 11879669901)) (node (lf 131405532684431) (lf 1080990361923141716) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 7010456379322219577356) (lf 16175194319) (lf 16175194319))) (node (node (lf 113811198697611) (lf 139646903238684) (lf 7969876246530466807864) (lf 113811198697611)) (node (lf 31339638579221) (lf 125356003328046) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1022435872064864268) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 84671925010446) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797333) (lf 963882479369502796) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 117661435084876) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401054597152) (lf 138003608715290) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832075838) (lf 990879888884105236) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 123156108083344) (lf 131950321729626) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 927853679464792140) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 1022431477239513148) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342663) (lf 96767089967126) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598033) (lf 3416479) (lf 990895282852429856) (lf 598033)) (node (lf 1062952877562298508) (lf 117653516222492) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553310987325458780586000) (lf 9372026971011221946454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074449) (lf 990883186882166796) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219409) (lf 12080685108) (lf 14765490236) (lf 5436219409)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769431) (lf 124809469083662) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 999895883829346318) (lf 17114783959) (lf 17114783959))) (node (node (lf 6107144219) (lf 963883579015348302) (lf 6107144219) (lf 6107144219)) (node (lf 4765294659) (lf 136353267253326) (lf 4765294659) (lf 4765294659)) (node (lf 1013430876934635680) (lf 124809469231136) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293449) (lf 101165002326036) (lf 3293449) (lf 3293449))) (node (node (lf 12148056227) (lf 1080989263820882020) (lf 12148056227) (lf 12148056227)) (node (lf 13758980291) (lf 9371972922318135263308) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 16845930564) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 118757322850326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1646745) (lf 126452763508743) (lf 118757993938976) (lf 1646745)) (node (lf 131404458762415) (lf 131948912263196) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353737) (lf 1144052852273938522) (lf 132506252353737) (lf 132506252353737)) (node (lf 974899) (lf 108861046964236) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 13691297868) (lf 999913479639531588) (lf 10134659219)) (node (lf 12819259543) (lf 131953475846196) (lf 12819259543) (lf 12819259543)) (node (lf 136904298930329) (lf 1044959918052671508) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641107641) (lf 990906276760911886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537319477269) (lf 125351037140997) (lf 33537319477269) (lf 33537319477269)) (node (lf 918844288368394372) (lf 136353804124246) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 16845668388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490077) (lf 990906277163565076) (lf 3490077) (lf 3490077))) (node (node (lf 11745419427) (lf 1144046255673950320) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301381) (lf 1008919572671840334) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 15235481688) (lf 1663147) (lf 1663147)) (node (lf 3473755) (lf 990882088310046746) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 6936804518712649908250) (lf 90119)) (node (lf 2751782949) (lf 1144052852273938439) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629957) (lf 1135020364117262414) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 127558584352872) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 1089564) (lf 96768029491236) (lf 1812045835)) (node (lf 131403384938639) (lf 1035951066443415580) (lf 131403384938639) (lf 131403384938639)) (node (lf 8855446076609906966672) (lf 9371981940512506298464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007251) (lf 14899314700) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 1089620) (lf 1044956072983199812) (lf 12013723795)) (node (lf 855785096216887446) (lf 918833286070501428) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9150593986187843141784) (lf 1022407285433204758) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9187586568371679461560) (lf 14765113358) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10478020865789331144716) (lf 131948912214021) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 16107044954) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022424878693253158) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 14765162516) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3342697) (lf 107762474844186) (lf 1597579)) (node (lf 15637749925) (lf 15033171996) (lf 15637749925) (lf 15637749925)) (node (lf 114912858300615) (lf 126450683035732) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523751535) (lf 7969660049559096819724) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887797105876965343236) (lf 125351036682245) (lf 999907980739133488) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 1144046255204073500) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1022399588180606988) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 990874390923231246) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 16643981317) (lf 14765654096) (lf 1237015)) (node (lf 4094074909) (lf 8855446060660679245876) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446862) (lf 1022413882771505178) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139104664395965) (lf 990876590349172756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270365) (lf 1080981567373705302) (lf 270365) (lf 270365)) (node (lf 5436416071) (lf 136354877866086) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755017) (lf 16845766704) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473729) (lf 7674566193072293806102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 188423) (lf 3252619) (lf 990888685782564896) (lf 188423)) (node (lf 12685025421) (lf 1144026463994478620) (lf 12685025421) (lf 12685025421)) (node (lf 8781650092566125297806) (lf 1135043453861691476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 8559982881516640485388) (lf 17114718415) (lf 17114718415))) (node (node (lf 927837190347636870) (lf 918829990421299246) (lf 118759604551736) (lf 927837190347636870)) (node (lf 33538661720085) (lf 139649654702126) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 16845471756) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523817079) (lf 7674566188674247294990) (lf 8523817079) (lf 8523817079))) (node (node (lf 5973155865) (lf 1026932874152804428) (lf 5973155865) (lf 5973155865)) (node (lf 4228325425) (lf 131955086458956) (lf 4228325425) (lf 4228325425)) (node (lf 123710025179297) (lf 1022408385615937568) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443547838) (lf 990882087907393556) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3422855203) (lf 139646433181703) (lf 3422855203) (lf 3422855203)) (node (lf 14564335817) (lf 112156226519116) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803273) (lf 12617277500) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 7969849206241004863510) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1253511) (lf 3359103) (lf 990896382364074016) (lf 1253511)) (node (lf 26941189316623) (lf 136347495596060) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 1035953265466703962) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057660081) (lf 101164465455116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805715085) (lf 98961684070407) (lf 990906279982137406) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 9371981913024715604014) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103971162662587912732344344) (lf 1022405086275698708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 103363622961166) (lf 2039929) (lf 2039929))) (node (node (lf 1269906) (lf 1026933973798649934) (lf 1269906) (lf 1269906)) (node (lf 14161600707) (lf 15033172052) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1022408385884373028) (lf 1859779) (lf 1859779)) (node (lf 3326221) (lf 8560136008302017871892) (lf 3326221) (lf 3326221))) (node (node (lf 8412526037914533249156) (lf 1144039658134208517) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 963883575726997582) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 15235334214) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 6493974574551758274586) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 7674692296060883664922) (lf 548883)) (node (lf 3288670245) (lf 12080021532) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 9150611994532729618510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177957) (lf 16846225512) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 113254932381701) (lf 96768163708966) (lf 11476770955)) (node (lf 1450033) (lf 1144037459110920220) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 9372026978707803340900) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 6051198666989325418510) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1089626) (lf 990906280519008326) (lf 7748434236364146507923)) (node (lf 1107989974287171734) (lf 7896134304032744914996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1558312547386998810) (lf 1022431474689376278) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1024123) (lf 5682272796012252938260) (lf 1024123) (lf 1024123))) (node (node (lf 4228128795) (lf 136347495596039) (lf 4228128795) (lf 4228128795)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1044959919260631078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211559) (lf 6493947550754970746902) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 114359544709146) (lf 7158066364012550996100)) (node (lf 1400875) (lf 16643981340) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1026943867054456916) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 81373255860236) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 131948911755269) (lf 118759067680816) (lf 918813498284261508)) (node (lf 1482931) (lf 98967723868206) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 1022408384273760268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566517) (lf 6493947546356924235790) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 16912539772) (lf 14765719640) (lf 14429642899)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621446862) (lf 1130507970409906202) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1139548161054572732) (lf 6051252713483388846100) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830097) (lf 1144031961552699399) (lf 2214830097) (lf 2214830097)) (node (lf 5973286981) (lf 138554572243056) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738633) (lf 1022435875017654328) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 87970996813846) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3449251) (lf 7969822190140798730272) (lf 1237127)) (node (lf 15906349221) (lf 1008919572671741980) (lf 15906349221) (lf 15906349221)) (node (lf 53331750412365) (lf 1117010363385856086) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 7674566187574735667212) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 95666437832750) (lf 104466221613116) (lf 3288473615)) (node (lf 101716973740181) (lf 7896134300734210031662) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 1022405085873045518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 87970459942926) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 1080976069681348684) (lf 14563877015) (lf 14563877015)) (node (lf 4094107681) (lf 13825114190) (lf 4094107681) (lf 4094107681)) (node (lf 123709890896033) (lf 1022421579755667488) (lf 123709890896033) (lf 123709890896033)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))) (node (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1035940071327088716) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 124809469476926) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490127) (lf 999906879482658838) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253509) (lf 3473791) (lf 990899680899006496) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 1026938369496236060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573265) (lf 1080990361923141722) (lf 123709085573265) (lf 123709085573265)) (node (lf 8892402629997261095088) (lf 999902480764993548) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14027071633) (lf 1116991672560844852) (lf 14899724350) (lf 14027071633)) (node (lf 12416606359) (lf 112162266251316) (lf 12416606359) (lf 12416606359)) (node (lf 103972048137830297449857048) (lf 1022418280415428628) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164280) (lf 7305793436785970806798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888236565) (lf 1144027563506122759) (lf 18143888236565) (lf 18143888236565)) (node (lf 46734412161093) (lf 16643981396) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 1022421580024102948) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277077) (lf 104463537258516) (lf 3277077) (lf 3277077))) (node (node (lf 10846892702916925472774) (lf 1080990363466727526) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124497688531386380) (lf 1144027563506171982) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056431) (lf 124809469624400) (lf 2056431) (lf 2056431)) (node (lf 3211609) (lf 7231844337501482516506) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 103364428267546) (lf 1204357)) (node (lf 7046832169) (lf 1035926877187244060) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 9372026966613175435342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 78074720927756) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624270987) (lf 5637373959) (lf 999913477626265638) (lf 13624270987)) (node (lf 7583703057) (lf 1135032458745249820) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 9372026979807314968678) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 999880490666328078) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 15301640197) (lf 999917877820325958) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 1026919677798547508) (lf 12416622761) (lf 12416622761)) (node (lf 15034196172) (lf 138003608682518) (lf 15034196172) (lf 15034196172)) (node (lf 2089211) (lf 990874391325884436) (lf 2089211) (lf 2089211))) (node (node (lf 1812127759) (lf 139647037456468) (lf 1812127759) (lf 1812127759)) (node (lf 127008023109831) (lf 138553498501216) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 1022420481317765168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 7969687076654419230742) (lf 3211569) (lf 3211569)))) (node (node (node (lf 303109) (lf 3441009) (lf 122060555894810) (lf 303109)) (node (lf 11745452195) (lf 112155823800348) (lf 11745452195) (lf 11745452195)) (node (lf 113813078204559) (lf 1080989262411497556) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 82472767504396) (lf 7449731119) (lf 7449731119))) (node (node (lf 96216999387275) (lf 136348502523932) (lf 127555160834096) (lf 96216999387275)) (node (lf 1466515) (lf 117659421818926) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 1022421578413490188) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 7674539167076483022862) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797335) (lf 927853682484691020) (lf 15571075176) (lf 2214797335)) (node (lf 8523341871) (lf 9372080995515052818484) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 124809334964250) (lf 193520556769360) (lf 193520556769360)) (node (lf 1720444884832141422) (lf 7231844334202947633172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 123156108083344) (lf 125353386082394) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047159881) (lf 139654889193596) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 15235219512) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 999890386807996438) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335879) (lf 3219847) (lf 7010609512704666730528) (lf 335879)) (node (lf 1062952877965000868) (lf 1117005965339246620) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62128917192781) (lf 9371972927815693402198) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 8560009903114404757516) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1135002772669693998) (lf 114361826410556) (lf 5435957261)) (node (lf 101716973625493) (lf 95663552102446) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1022431474152505358) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 999890386271125518) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458905) (lf 1144026464464650316) (lf 12416458905) (lf 12416458905)) (node (lf 1441185969646010400) (lf 125358150811726) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1013431976714764448) (lf 1022435873407041568) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 7969822183543728963604) (lf 3211529) (lf 3211529))) (node (node (lf 10773348921001831055364) (lf 1035953267547095140) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6107521091) (lf 8412724216084984234060) (lf 6107521091) (lf 6107521091)) (node (lf 909421) (lf 1022435875822960708) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 990906277297782806) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384593) (lf 112159246352389) (lf 990906277968871456) (lf 1384593)) (node (lf 105015240155303) (lf 123151745499164) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353741) (lf 1144046255204073562) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 990899679556829196) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 1144013269854748679) (lf 8560181070686570725444) (lf 1812111379)) (node (lf 12416508055) (lf 12080332852) (lf 12416508055) (lf 12416508055)) (node (lf 136903762043081) (lf 1022435872601735188) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 990900779202691086) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537051025429) (lf 8926216276) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 125358687682646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 124809335046180) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 107762072190996) (lf 3326231) (lf 3326231))) (node (node (lf 11342766243) (lf 1144040758115811430) (lf 11342766243) (lf 11342766243)) (node (lf 114912724082829) (lf 8855401038958056620110) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 124809335472216) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 999887088541499418) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 990896381961420826) (lf 1335431)) (node (lf 12416524455) (lf 13825064988) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551622) (lf 1035945568885194836) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2072813) (lf 6936642381429482881036) (lf 2072813) (lf 2072813))) (node (node (lf 1155085) (lf 117656804573212) (lf 103365904662576) (lf 1155085)) (node (lf 16174686383) (lf 1135033558256893980) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 9372081028500401651824) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 6493929531958414721038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83572884127876) (lf 15436144742) (lf 990910679236673616) (lf 83572884127876)) (node (lf 136901614280873) (lf 9150548929844295155764) (lf 136901614280873) (lf 136901614280873)) (node (lf 123710025162959) (lf 1022405086678351898) (lf 123710025162959) (lf 123710025162959)) (node (lf 1711436586065756220) (lf 6936669407425293664276) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1288063580436119566) (lf 1026938371710943318) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8486466157489772093574) (lf 136354743648356) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498697) (lf 1022435874480783408) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 6493974572352735019030) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1351813) (lf 3359091) (lf 990882088712699936) (lf 1351813)) (node (lf 12684976293) (lf 1026932871938015260) (lf 12684976293) (lf 12684976293)) (node (lf 131406606491791) (lf 1135033558256894036) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194287) (lf 7674539165976971395084) (lf 16175194287) (lf 16175194287))) (node (node (lf 783705509597364358) (lf 139647037456412) (lf 990899682509619256) (lf 783705509597364358)) (node (lf 29140480991253) (lf 126455514972206) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 124809334849548) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 112159112249420) (lf 3825410069) (lf 3825410069)) (node (lf 17047216302) (lf 13690945612) (lf 17047216302) (lf 17047216302)) (node (lf 123710025212121) (lf 1044959918455324698) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204310257855) (lf 999887088138846228) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 123156108083344) (lf 136347495645189) (lf 123156108083344) (lf 123156108083344)) (node (lf 15638012103) (lf 8412643151291691417676) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1022435875286089788) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375437) (lf 999900282412793878) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598041) (lf 3441021) (lf 999902482107170848) (lf 598041)) (node (lf 1062952877964951692) (lf 6040485916) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553901283135817486237712) (lf 9298276023513268551766) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 990888684440387596) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9731956877) (lf 12080701492) (lf 14899707964) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 1026916379263713326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769429) (lf 1044959917650018318) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 96766553096206) (lf 2089207) (lf 2089207))) (node (node (lf 6107127827) (lf 113258623877198) (lf 6107127827) (lf 6107127827)) (node (lf 13356277955) (lf 138552290541646) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 138003608764448) (lf 827491) (lf 827491)) (node (lf 3326217) (lf 7010609506107596963860) (lf 3326217) (lf 3326217))) (node (node (lf 15369281699) (lf 1080989262411497479) (lf 15369281699) (lf 15369281699)) (node (lf 13758980235) (lf 9150621000632472748108) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 14765178902) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646761) (lf 139646903238663) (lf 122060555943968) (lf 1646761)) (node (lf 131403519221903) (lf 136347495645212) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353681) (lf 8486529217773582450784) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 990906276626694156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 13691314252) (lf 8560226106682844512324) (lf 10403094675)) (node (lf 12013854871) (lf 136351522422836) (lf 12013854871) (lf 12013854871)) (node (lf 1117015867454570696) (lf 15234924564) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 114358739402766) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537319477261) (lf 125353251864660) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412634141899923931268) (lf 138552827412566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 1022413883576811558) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522845) (lf 999913476418306068) (lf 3522845) (lf 3522845))) (node (node (lf 15503515811) (lf 1144046255204073479) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 1026933971449757774) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023323630321834) (lf 16846094424) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490139) (lf 990883187821690906) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 7969822186842263846938) (lf 155659)) (node (lf 3288670247) (lf 1144052852877934716) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1144027563506221134) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 1859806) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 1105948) (lf 101166076067876) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 1080987063388209180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609906933904) (lf 9372026976508780085344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007219) (lf 5534689832924518449166) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1106004) (lf 14765555780) (lf 14161207443)) (node (lf 1107989974287270054) (lf 8265060178308352278580) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1117015867454455960) (lf 1022408384944848918) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531562716496056) (lf 1044957168870948878) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478020867438799912972) (lf 131950321729620) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 47834058006599) (lf 16643981402) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 1022425978204897318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 14899380244) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3359083) (lf 990900780007997466) (lf 1335443)) (node (lf 12416589993) (lf 15301640220) (lf 12416589993) (lf 12416589993)) (node (lf 122609573945547) (lf 136347495645268) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584211023) (lf 990873291277369356) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474236461060) (lf 125351036682247) (lf 108863462883376) (lf 9887797112474236461060)) (node (lf 1080961229026295952) (lf 1135043453861691420) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 1022401787203895308) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 999881590177972238) (lf 8121131061) (lf 8121131061))) (node (node (lf 10256777027746147745798) (lf 16644087928) (lf 14899871824) (lf 10256777027746147745798)) (node (lf 8389107765) (lf 9371954894725486215220) (lf 8389107765) (lf 8389107765)) (node (lf 123160269340878) (lf 1022418280818081818) (lf 123160269340878) (lf 123160269340878)) (node (lf 139104127525053) (lf 999883789603913748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830173) (lf 1117010363385823237) (lf 6509830173) (lf 6509830173)) (node (lf 5973286983) (lf 138553901154406) (lf 5973286983) (lf 5973286983)) (node (lf 66527500754985) (lf 1022420481854636088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522881) (lf 7969714098252183502870) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3375481) (lf 999895885037305888) (lf 319495)) (node (lf 15906349233) (lf 113255335444508) (lf 15906349233) (lf 15906349233)) (node (lf 8781650092566125265038) (lf 1144050653250650196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718383) (lf 84671790792716) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 927837185984806919) (lf 14765457464) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 7600977388355065577518) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 7969714093854136991758) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893333) (lf 1035940073407561804) (lf 10268893333) (lf 10268893333)) (node (lf 4228325409) (lf 136353133035596) (lf 4228325409) (lf 4228325409)) (node (lf 123710025113761) (lf 1022413883174158368) (lf 123710025113761) (lf 123710025113761)) (node (lf 9408965512754617893054) (lf 90169885884436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11208532131) (lf 139647037456474) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1135019264605585484) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803241) (lf 15235252284) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408207) (lf 990896381692985366) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1384583) (lf 3383707) (lf 999903581618815008) (lf 1384583)) (node (lf 34637904994319) (lf 138546787287068) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 1117018059967332442) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789224625) (lf 7010609501709550452748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456909) (lf 98964972716084) (lf 999913479236878398) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 9298276001523035996206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103972048137830297584173080) (lf 1022407285298987028) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 66528440164409) (lf 990896381156114446) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1269898) (lf 1080977169192976462) (lf 1269898) (lf 1269898)) (node (lf 8338874188302428700867) (lf 15301640276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 1022413883442593828) (lf 1859747) (lf 1859747)) (node (lf 3162383) (lf 103364025614356) (lf 3162383) (lf 3162383))) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 113255738146894) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 16845946950) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 6789122479731647971354) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 7969840201240773361690) (lf 548899)) (node (lf 3825541157) (lf 98961684070428) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 9371972923417646891086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980517101) (lf 5903597691702104670220) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624254603) (lf 113258757996572) (lf 101166210285606) (lf 13624254603)) (node (lf 3288719401) (lf 1035953265466703900) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 9298276031209849946212) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 6936642382528994508814) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1106010) (lf 999913479773749318) (lf 1220629)) (node (lf 1107989973884518550) (lf 9371873829932193398836) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696388194831515674) (lf 1022435872735952918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507))) (node (node (lf 2214780943) (lf 139646433132549) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 126458870415456) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 15235072038) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3285391) (lf 990910675612794906) (lf 1089541)) (node (lf 1433771) (lf 16912449564) (lf 1433771) (lf 1433771)) (node (lf 131406606508239) (lf 1035951066443415636) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 5903633720499123699724) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 131950321729564) (lf 1044956071641022512) (lf 1171471)) (node (lf 12148170915) (lf 112161863598126) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1022413881831981068) (lf 122610110882003) (lf 122610110882003)) (node (lf 7852564565) (lf 6936669404126758780942) (lf 7852564565) (lf 7852564565))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 14899937368) (lf 963853893275631750)) (node (lf 16912982196) (lf 9371981916323250487348) (lf 16912982196) (lf 16912982196)) (node (lf 139652943757518) (lf 1022425977399590938) (lf 139652943757518) (lf 139652943757518)) (node (lf 1139548160517701820) (lf 6789122476433113088020) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6509830173) (lf 123154362794074) (lf 6509830173) (lf 6509830173)) (node (lf 7047028805) (lf 139654083887216) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 124809335210040) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260741) (lf 999889287296352278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3473785) (lf 990893083829141536) (lf 1368199)) (node (lf 15906152589) (lf 1026933971449659420) (lf 15906152589) (lf 15906152589)) (node (lf 62127843434573) (lf 1135024762163773526) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 7969714092754625363980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 1026916381478387758) (lf 990899682778054716) (lf 5435957263)) (node (lf 103915996995749) (lf 927837186790375470) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 1022408384407977998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 90169483231246) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805780629) (lf 1080976068271767559) (lf 10805780629) (lf 10805780629)) (node (lf 4094042145) (lf 117661569302606) (lf 4094042145) (lf 4094042145)) (node (lf 123709622460577) (lf 1022424878290599968) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 990888684977258516) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 1117004865827717196) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 1044959920871243838) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211601) (lf 107762206408726) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384581) (lf 3506559) (lf 107762877497376) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 1080981565829988380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 1117019159478976602) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919390896) (lf 103363488743436) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027202705) (lf 1116991671687872519) (lf 7674737355146901635140) (lf 14027202705)) (node (lf 12819308711) (lf 113261777895476) (lf 12819308711) (lf 12819308711)) (node (lf 123709622509769) (lf 1022420479438716948) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 990899679691046926) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888236557) (lf 117653516222469) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 16912449620) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293461) (lf 7969876226739257507860) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 1117019160351539302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124496039062568972) (lf 8265105228598277226574) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958091) (lf 1044959922079203408) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 7674566195271317061658) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 7231979445490303877146) (lf 1597573)) (node (lf 7046897705) (lf 1080962874132037660) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 9372062995410194464846) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 5682263784414951669772) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 9060384796) (lf 14899527718) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 1144039658134208540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 9298276032309361573990) (lf 117661905731730) (lf 117661905731730)) (node (lf 1859795) (lf 81373390077966) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 15301910628) (lf 118760544075846) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 1116991671688134708) (lf 16711622837) (lf 16711622837)) (node (lf 16913268957) (lf 1044959918186889238) (lf 16913268957) (lf 16913268957)) (node (lf 2072701) (lf 82473304375316) (lf 2072701) (lf 2072701))) (node (node (lf 4228079639) (lf 117656670388310) (lf 4228079639) (lf 4228079639)) (node (lf 7896134315035445444742) (lf 139653010145376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3309875) (lf 990876590483390486) (lf 3309875) (lf 3309875)))) (node (node (node (lf 565253) (lf 3457393) (lf 14765211674) (lf 565253)) (node (lf 11745452171) (lf 963882476215304220) (lf 11745452171) (lf 11745452171)) (node (lf 122609439694991) (lf 1117018059967332436) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194343) (lf 5903651734897633214476) (lf 16175194343) (lf 16175194343))) (node (node (lf 113809185431691) (lf 138547525812252) (lf 103366441533496) (lf 113809185431691)) (node (lf 1482805) (lf 11677679662) (lf 1482805) (lf 1482805)) (node (lf 135804653084887) (lf 1022425976460066828) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114405) (lf 990876589946519566) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 112155823800325) (lf 3825410071) (lf 3825410071)) (node (lf 1040447) (lf 113263388508236) (lf 1040447) (lf 1040447)) (node (lf 193520556769312) (lf 138003474497562) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 7674566191972782178324) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15033704600) (lf 126452763508826) (lf 15033704600) (lf 15033704600)) (node (lf 13490512069) (lf 927853679062138956) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 16845832248) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 990888685111476246) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204817) (lf 3375485) (lf 7674692299359418548256) (lf 204817)) (node (lf 1062946280492531852) (lf 1135020364117164060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843418129) (lf 9150621006130030886998) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 87970325725196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1144009971790233646) (lf 990910677894496316) (lf 3288604689)) (node (lf 134702591025301) (lf 1026916379263664174) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1022435872199081998) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 91268994875406) (lf 2040055) (lf 2040055))) (node (node (lf 14563942553) (lf 1144026464598868044) (lf 14563942553) (lf 14563942553)) (node (lf 1441185969645944864) (lf 126457662455886) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1013431976714698912) (lf 124809335013408) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227913) (lf 990893083023835156) (lf 3227913) (lf 3227913))) (node (node (lf 10773348927599102173188) (lf 1035953267681312868) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 6107521035) (lf 8486529206778466173004) (lf 6107521035) (lf 6107521035)) (node (lf 893003) (lf 1044959921273897028) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 999913476552523798) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646737) (lf 9060384773) (lf 999913477223612448) (lf 1646737)) (node (lf 97318524477583) (lf 125351037190172) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085556881) (lf 1135043453861691482) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 107761535320076) (lf 958547) (lf 958547))) (node (node (lf 3422724115) (lf 1144013270459334708) (lf 108864805060676) (lf 3422724115)) (node (lf 16577405079) (lf 125356405981236) (lf 16577405079) (lf 16577405079)) (node (lf 136903762043033) (lf 124809334915092) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 999907978457432078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025421) (lf 9060434004) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115941660810297348) (lf 126458199326806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 1044959919126413348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375389) (lf 990900779605344276) (lf 3375389) (lf 3375389))) (node (node (lf 11745435815) (lf 1144040757645852679) (lf 11745435815) (lf 11745435815)) (node (lf 112713566560397) (lf 9298122896727891165262) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 124809469689944) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 8560009910810986151962) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 999903581216161818) (lf 1597575)) (node (lf 15637749927) (lf 688156) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1135024762163740756) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941709) (lf 7010429357724455305228) (lf 1941709) (lf 1941709))) (node (node (lf 42333143965709) (lf 6040027141) (lf 104465416306736) (lf 42333143965709)) (node (lf 132503030849705) (lf 1144040757645852700) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308436063486623812) (lf 9372081032898448162936) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 7010438366023221690382) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 16107044869) (lf 999917878491414608) (lf 810731505810817156)) (node (lf 136901614280857) (lf 1144013269855060020) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202833862871) (lf 1130491477735243802) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711436586065690684) (lf 7010456383720266088468) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1288063580436086798) (lf 1026938371845161046) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 8486466157489704943750) (lf 138553766936676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273498665) (lf 124809469362224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 6789122477532624715798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1613957) (lf 3391859) (lf 90170691190816) (lf 1613957)) (node (lf 12684976269) (lf 1080976068271767580) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125297862) (lf 1144040757645852756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 7969687071156861091852) (lf 17114718439) (lf 17114718439))) (node (node (lf 927820697673220230) (lf 11677319173) (lf 107764488110136) (lf 927820697673220230)) (node (lf 33538930286629) (lf 131953073193006) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 124809469067276) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 6936696425724523053070) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893717) (lf 112159246467148) (lf 5972893717) (lf 5972893717)) (node (lf 4228358201) (lf 123158993305676) (lf 4228358201) (lf 4228358201)) (node (lf 123710025212113) (lf 15234973722) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 8560009907512451268628) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1335331) (lf 136348368306266) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 8486430127586663841868) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 124809335242812) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440973) (lf 101165136543766) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 8560136014899087638560) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 125351037141020) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 9372081014206750490710) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 96766418878476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715087) (lf 918833288956182580) (lf 127555966140476) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 1144009971320176686) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 15234875406) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 999900281875922958) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 1008919575289135182) (lf 6107127819) (lf 6107127819)) (node (lf 13624713411) (lf 139651802185806) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 1044959918857977888) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 7674692292762348781588) (lf 3195149) (lf 3195149))) (node (node (lf 12148088997) (lf 1080989263955099748) (lf 12148088997) (lf 12148088997)) (node (lf 13893198019) (lf 9298194953222417596492) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 1022435875957178438) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 1044957169407819798) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7379454317793767374980) (lf 95666437472284) (lf 14765260832) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 138546787336220) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609906966728) (lf 8855464099248444571744) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023669) (lf 118756651761676) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 13825515598) (lf 114362363281476) (lf 12013707411)) (node (lf 12819161239) (lf 138550545711156) (lf 12819161239) (lf 12819161239)) (node (lf 1008925627905540248) (lf 16845537300) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933528) (lf 990910674807488526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537050976269) (lf 125353386082388) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 15033172058) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1022418281623388198) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359007) (lf 114359142055956) (lf 3359007) (lf 3359007))) (node (node (lf 15503581351) (lf 1144050653720461432) (lf 15503581351) (lf 15503581351)) (node (lf 130306960662733) (lf 1035941170838716494) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941613) (lf 15235530972) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 990888685379911706) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548875) (lf 3473761) (lf 990893083426488346) (lf 548875)) (node (lf 3825541159) (lf 11677319196) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 8412724217184495861838) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693645) (lf 2056414) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 112159112134684) (lf 103365099356196) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1117015860944044060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8855446076609772716176) (lf 9372081019704308629600) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056439) (lf 5682263785514463297550) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 14362402902) (lf 14899773508) (lf 12013756563)) (node (lf 1107989974287270038) (lf 8855355988668131672116) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1558312547387064394) (lf 1022413882503069718) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1121530463204868280) (lf 14899331086) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214813719) (lf 136347495596037) (lf 2214813719) (lf 2214813719)) (node (lf 56630687948871) (lf 16912449626) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 1022431475763118118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 127553281785876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3441003) (lf 7969930273233320935450) (lf 1597587)) (node (lf 15637815465) (lf 15435874332) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 138546787336276) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 999880490532110348) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758472331) (lf 125353386082332) (lf 999913478297354288) (lf 13758472331)) (node (lf 1466419) (lf 1144050653250650140) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1022405085738827788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566565) (lf 82472901722126) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 16912449541) (lf 127557308317776) (lf 118207768879251)) (node (lf 8389107741) (lf 9150611980239078457396) (lf 8389107741) (lf 8389107741)) (node (lf 139653010940118) (lf 1022420479841370138) (lf 139653010940118) (lf 139653010940118)) (node (lf 1139548161054703836) (lf 8559982885914686996500) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 794657) (lf 1117010364392734806) (lf 794657) (lf 794657)) (node (lf 7047028807) (lf 139653412798566) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1022425979412856888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 990879889018322966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3408249) (lf 96767761055776) (lf 581639)) (node (lf 15906250893) (lf 963883575726948380) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092016033906830) (lf 1144052852273938516) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 6936696424625011425292) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 95666437783598) (lf 14899675192) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 9371864819434403758126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 1022399588314824718) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 990879888481452046) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805780631) (lf 1035940073541779532) (lf 10805780631) (lf 10805780631)) (node (lf 4228259873) (lf 138552156323916) (lf 4228259873) (lf 4228259873)) (node (lf 123709890961617) (lf 1022418281220735008) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293443) (lf 6789149498030877360148) (lf 3293443) (lf 3293443))) (node (node (lf 11476967587) (lf 1026943867054456837) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 1144026463994544204) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063176) (lf 16845865020) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440975) (lf 999903580947726358) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646727) (lf 3408255) (lf 104464342564896) (lf 1646727)) (node (lf 25841409253391) (lf 139646433132572) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573321) (lf 1135032458745249882) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 7969840193544191967244) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940557) (lf 1026919677798285319) (lf 999917877283455038) (lf 14026940557)) (node (lf 12819308723) (lf 9372062977818008420398) (lf 12819308723) (lf 12819308723)) (node (lf 103972048106303450790821912) (lf 1022408384810631188) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66527500640313) (lf 999903580410855438) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403070090) (lf 1135020364855738446) (lf 10403070090) (lf 10403070090)) (node (lf 1613893) (lf 15435874388) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1022418281489170468) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 990896381558767636) (lf 3195157) (lf 3195157))) (node (node (lf 56628003282983) (lf 1144039658738401380) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386436) (lf 1117005965339295822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 1022435876628267088) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 6936696432321592819738) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 990895282449776666) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1008905279020367900) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 9150621001731984375886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 7674485122781442850828) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403045515) (lf 5637373957) (lf 103365233573926) (lf 10403045515)) (node (lf 7583703087) (lf 1080989262411497500) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 9372063007504822370404) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7231790287708884205582) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 15033475168) (lf 8560226107782356140102) (lf 46731190542357)) (node (lf 1515577) (lf 963869282075836468) (lf 1515577) (lf 1515577)) (node (lf 139103322218701) (lf 124809334931478) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007707) (lf 6789077440436839301140) (lf 1007707) (lf 1007707))) (node (node (lf 4228128791) (lf 139646903238740) (lf 4228128791) (lf 4228128791)) (node (lf 98531217821735768226848774) (lf 131956428636256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394310) (lf 16845684774) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408175) (lf 7231817313704694988822) (lf 3408175) (lf 3408175)))) (node (node (node (lf 106501) (lf 3375473) (lf 999917874867535898) (lf 106501)) (node (lf 1400995) (lf 17046683676) (lf 1400995) (lf 1400995)) (node (lf 122609573945487) (lf 1117015860944044116) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 990874390789013516) (lf 8523735119) (lf 8523735119))) (node (node (lf 5301985295) (lf 136347495137285) (lf 14765391920) (lf 5301985295)) (node (lf 12148170899) (lf 113261375242286) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022418279878557708) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564533) (lf 7010456380421731205134) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 17046757502) (lf 1818844) (lf 1253401)) (node (lf 1564735) (lf 9372026952319524274228) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1022431474957811738) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 6936696429023057936404) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 125351037190149) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 138555109113976) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 1044959920468590648) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 7305658333195195957270) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630343) (lf 3506553) (lf 999900283083882528) (lf 1630343)) (node (lf 15906349197) (lf 1035941170838618140) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192783) (lf 1144031961552732246) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 990879888347234316) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214731789) (lf 1080959577006932014) (lf 107764756545596) (lf 2214731789)) (node (lf 103916265447589) (lf 8412643134799017001006) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061472918) (lf 1022413881966198798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114800375) (lf 7305658328797149446158) (lf 17114800375) (lf 17114800375))) (node (node (lf 12416393365) (lf 1117004866700378188) (lf 12416393365) (lf 12416393365)) (node (lf 3825606689) (lf 13825163342) (lf 3825606689) (lf 3825606689)) (node (lf 1013431976714764496) (lf 1022425977802244128) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3383707) (lf 96766955749396) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 1135030260460388448) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107537483) (lf 1135019264605634636) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579047833768) (lf 15235268670) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244369) (lf 990900779739562006) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646725) (lf 3539327) (lf 7674737335355692335136) (lf 1646725)) (node (lf 105015240155307) (lf 1135024762163740700) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085556937) (lf 1135033558256894042) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367650955440) (lf 990896381021896716) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7674638256168252850316) (lf 1144013269854748677) (lf 990900782826569796) (lf 7674638256168252850316)) (node (lf 12819308695) (lf 12080283700) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930391) (lf 1022425976996937748) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496542763149099064) (lf 999906878945787918) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477275) (lf 117656670355540) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 17046683732) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 1022431475628900388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 990899680093700116) (lf 3162391) (lf 3162391))) (node (node (lf 10847144904496058220550) (lf 1135033558861054054) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531337228) (lf 8412679181188222074958) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958059) (lf 15235416144) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 7969714100451206758426) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 7674701303260138422298) (lf 1138823)) (node (lf 11342766245) (lf 1144013269854748700) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139599) (lf 9372081009808703979598) (lf 44535523139599) (lf 44535523139599)) (node (lf 1941733) (lf 5903624713299868942348) (lf 1941733) (lf 1941733))) (node (node (lf 13624369291) (lf 117653515763717) (lf 990893084902883376) (lf 13624369291)) (node (lf 11879702697) (lf 1080990361923141660) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 9372063008604333998182) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 15301927012) (lf 14899789894) (lf 83418980840614172431630340)) (node (lf 16711622825) (lf 1135006070466052148) (lf 16711622825) (lf 16711622825)) (node (lf 16913244364) (lf 15234940950) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065756268) (lf 5903651739295679725588) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 4228079631) (lf 1008923973335646294) (lf 4228079631) (lf 4228079631)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243941) (lf 1022425978875985968) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424565) (lf 999883789738131478) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3482023) (lf 14899429402) (lf 1155205)) (node (lf 12685025451) (lf 112156226453532) (lf 12685025451) (lf 12685025451)) (node (lf 122609439662223) (lf 1144039658134208596) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114734831) (lf 6936669403027247153164) (lf 17114734831) (lf 17114734831))) (node (node (lf 113811198713999) (lf 139646432673797) (lf 104465953177656) (lf 113811198713999)) (node (lf 31339638579237) (lf 123156980039726) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881943) (lf 1022431474018287628) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712114357) (lf 999883789201260558) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972893719) (lf 112159112200268) (lf 5972893719) (lf 5972893719)) (node (lf 8523341871) (lf 13690896460) (lf 8523341871) (lf 8523341871)) (node (lf 193520556703776) (lf 124809469181978) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832141374) (lf 7969714097152671875092) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15033704592) (lf 126452897726554) (lf 15033704592) (lf 15033704592)) (node (lf 14027399367) (lf 7896134317226884448332) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 1130507972691607612) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293511) (lf 999895884366217238) (lf 3293511) (lf 3293511)))) (node (node (node (lf 335889) (lf 3391869) (lf 7969840204539308245024) (lf 335889)) (node (lf 1062952877965000844) (lf 1144027563506122780) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62128917192721) (lf 9371981935014948159574) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 90169349013516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 12080021509) (lf 118759872987196) (lf 5436088337)) (node (lf 103915996881045) (lf 1144009971320127534) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 124809334865934) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 990888684574605326) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 113258623828046) (lf 14564139161) (lf 14564139161)) (node (lf 1441184869865881632) (lf 131955220676686) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1013431976446263456) (lf 138003474546720) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260681) (lf 8560117993903508357140) (lf 3260681) (lf 3260681))) (node (node (lf 11342749859) (lf 1080989262411497477) (lf 11342749859) (lf 11342749859)) (node (lf 13893214411) (lf 9150611993433217990732) (lf 13893214411) (lf 13893214411)) (node (lf 892971) (lf 15235317828) (lf 892971) (lf 892971)) (node (lf 3391829) (lf 114359276273686) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1384601) (lf 117656670355463) (lf 114359947362336) (lf 1384601)) (node (lf 105015240155279) (lf 126450683035676) (lf 105015240155279) (lf 105015240155279)) (node (lf 132505178579089) (lf 1144050653250650202) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 990900779068473356) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 13690830853) (lf 990906280384790596) (lf 5570207763)) (node (lf 12819259559) (lf 126455917625396) (lf 12819259559) (lf 12819259559)) (node (lf 136904298930377) (lf 124809469132820) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238713) (lf 108861181181966) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18143888187405) (lf 123154362794068) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 131955757547606) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705543946405) (lf 15235055652) (lf 134705543946405) (lf 134705543946405)) (node (lf 3440925) (lf 999907978860085268) (lf 3440925) (lf 3440925))) (node (node (lf 127005338443943) (lf 1144040758250029158) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793849485) (lf 9371909873022863589454) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 1044959922616074328) (lf 2056363) (lf 2056363)) (node (lf 3440987) (lf 87971265249306) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3506535) (lf 104463939911706) (lf 1204363)) (node (lf 11879653541) (lf 14362001436) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 1144031961552699476) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 9060433948) (lf 990899681972748336) (lf 9887580933094851559428)) (node (lf 132503030849681) (lf 1117024657037197340) (lf 132503030849681) (lf 132503030849681)) (node (lf 12544308436063486623764) (lf 1022395190134030348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389599349) (lf 7231799294908138962958) (lf 8389599349) (lf 8389599349))) (node (node (lf 98966046916740) (lf 16107217008) (lf 118761215164496) (lf 98966046916740)) (node (lf 1116994424494424216) (lf 8412724202890844700724) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 140202833862863) (lf 1022407285701640218) (lf 140202833862863) (lf 140202833862863)) (node (lf 1711436585663037500) (lf 7674539170375017906196) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1318945) (lf 1035945570965700694) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 139653278580836) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 1044959919931719728) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375425) (lf 7010483406417541988374) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3424627) (lf 6789149504627947126816) (lf 1105927)) (node (lf 12685025445) (lf 1117004865827602460) (lf 12685025445) (lf 12685025445)) (node (lf 8191291231262545068174) (lf 1117024657037197396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 990876589812301836) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 11678031918) (lf 108863999754296) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 136351119769646) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1044959917515800588) (lf 122609976631447) (lf 122609976631447)) (node (lf 1135043461982748852) (lf 7010483402019495477262) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3825475609) (lf 1008918475777507404) (lf 3825475609) (lf 3825475609)) (node (lf 4228358193) (lf 125358016593996) (lf 4228358193) (lf 4228358193)) (node (lf 123710025212065) (lf 16845586458) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443678942) (lf 87970862596116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2617548835) (lf 138547391594586) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 9298086866831360507980) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899593) (lf 138003474776124) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 999902481436082198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1106053) (lf 3506557) (lf 103364830920736) (lf 1106053)) (node (lf 26941189349415) (lf 126450682986524) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553901350691461164236816) (lf 1080987063388209242) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856721) (lf 7969822179145682452492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11879456911) (lf 98961684070405) (lf 999906882167013438) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 8412724199592309817390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 16845488142) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023655) (lf 101164599672846) (lf 2023655) (lf 2023655))) (node (node (lf 10403070090) (lf 1026933971449659397) (lf 10403070090) (lf 10403070090)) (node (lf 14161584323) (lf 14362001492) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 15235022880) (lf 1876195) (lf 1876195)) (node (lf 3244301) (lf 990895282047123476) (lf 3244301) (lf 3244301))) (node (node (lf 15369314469) (lf 1117018060839911524) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 9371981929517390020684) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 124809469542470) (lf 1958125) (lf 1958125)) (node (lf 3539285) (lf 14899396630) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 95666571690012) (lf 14899478560) (lf 1138699)) (node (lf 105015105904783) (lf 139646433181724) (lf 105015105904783) (lf 105015105904783)) (node (lf 8265082710607389065360) (lf 9371972933313251541088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056437) (lf 122060555780108) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 13825531982) (lf 118760409858116) (lf 14161191059)) (node (lf 16577454231) (lf 139650057355316) (lf 16577454231) (lf 16577454231)) (node (lf 1117015867454570648) (lf 1022401787874983958) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933496) (lf 999917874062229518) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10477894764999764770828) (lf 126452763508820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026932878448541828) (lf 15301640282) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 1022420480646676518) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522847) (lf 122060555845652) (lf 3522847) (lf 3522847))) (node (node (lf 8486285992611741450374) (lf 1144052852273938437) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301325) (lf 1080977167783510094) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194661) (lf 1859804) (lf 7584194661) (lf 7584194661)) (node (lf 3318163) (lf 999895884634652698) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p31834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1612902c7cd0ebb214c3ae4e0b86760c1248dc155122f03a403e48db80960134184478386ae487c2f586690cce1e0c01d803d1c1635e42b48dd88f0703b433f86870dfe0894902807d22ee17ac34786870b22013c48d8e0b1b1e160c6f24357a43e1a3c34385eb0cfe0d5c90b87830b7a19a433385790dfe15ec11280ed007a01f44958dc7064a078446d4783a43e17ac3c18917044a1714334521f8d0e17ac33f85c30cce483e1e186fc922f485c1ab85eb241e19b46e38da3069a245c48a8d61243b03ac03e520fa42e245c48a920e8f07485c1ab86870cfe1bfc2e285c31b8e36d41a583491ac2368c3328782a42f0d5c343867f240a371c90b87011b6a05541a58d60a42f16f45ce831d0b7a2bd61928af4a40b1a1c33f86fd02ae1bfa4b1d2051c0d1e0e2fa85eb0cda37c43c180e900fa45cc0248de50882337c20c896286af19fc34383570dfe170c3809217243a13bc90a521d89fa486e700853b1c0d485e33f868706ae485c38052198a22380290bc4f9242b1454700520b8a46381a410c05d03a616c68b4875286af16c42e1920b06ae20846d186650f060a8c11f8d790406363c18c9176904308141058d8f1af20b3c17243578b621bec2e1920b06ae17ac3368dfb16ca38044108cfd0936376401e83f9070125f6275875780ba1d5c3f7482185a20cb21abc243241616c433287830df637ec6f883af0516170c114830f173a0c84384864b0dc6330c01780d310420e041f1897d0d520df438d835b10ae379442c80470f420d5c0a0853100ba117c908d2110ea925f61f192151ac203a40a9897d00f948561d781410a6213ac909c45f0fda484642187cea41f0a8c03e4821998637c42fa840d1bb20f9459f47839be217d401e8037081a376466183e5128516c690587130d0e17ac33f864b0dc619a433386fd044a03b41e18157241a382c14d8243047e330c6bc802f041e483c2d8882110a61e0c0e981bf1b1e0bb48bb8dd106662332907c3a7075a37946ec804f007a01f23c2c8430f0948364f289e700f9482e34785eb0cfe16f4334823f0af54826070807ca40f44dc1a8416582ae01f20b1c165003e058a902c4650a45480e14d863b0511480689d86a90baa1c5a8aac7130dae18f43a047f3a2aa1fca8ffc1a70a6d1f8e42587e28f97202c3e551fd82ae0894076807c903b20dc40e51fb8726163a8fcc8030a6947de32a828b050947d62478506a3e706d46af51f190b2200a8f7c8550f8721943e151ed8d9218a439951eb83fa0a1a8f4c0df0179479e1c38584a35706d483e44fb89f646aa8f2c5970ca9478e2328440a3c31d5c02e51df891e12a28eec58b0b99476e3078666a39f188c8e751d98e9e1cca8ebc6230e6520a641485dca3ab18dc39f51d38c760a128cac6d90e7d218e38586cb0e6d1d263a488568feb113432b474f8e1e218c433874f0e9221543fa91950baa1c728cdc70f079e18248cd51d1a36617ea8e7c70f09f646ac3f987330e9e19cc42a8716a39b21943f951ab8e1e142c28485d923551ce63868738a39701d403c81b2a3930e4c0db48098c5e1ce23a5c1b520fd13ee385886310ce1d3c3a488550fea13ea27fc74b101113ee28585090baa19d438b44cf89f601e427f44c9899e1a2c26451c787be0f7401551c5a31e1cd638686c90c521cd22c4c55d0b11470e2b0863f07261b742c9471f8c121aa438f51c186721d028dfc5610aca07fa412c74f104a17728dec61122f6094c14d81fe8ff71d2c3fd51bb8c1246e638691b70e2e453642a874f0fe6218c8a651b787a218bc38686730cea1ccc2418506a36b21643fa51b387b60f6401551b18e66120e24187f4a35f009c0b051ada32e21a28d5c6770e6546a62b185650055469e3658732a34b21743dfc8370f7d468e28786190e59468632a919f90ae2164418519da26a20ba8cdc8670e921fd4431874f10aa1c5c33a8506a3331c3439a518fa31e218a8cbc84b10351f9640e88370fc9465638785070cea1c6a399c70d0e650fae1f587f310ca1eea8c9c157063d46463f9918f90ca21523c8c8370f21463606180c1003e01c40964757905a1d5a8c5c2b30d360414183518986b60e5a172c03b042e07140f142db85b61a1417240ff81d206ea07ec0ff01fa1a6a8c3c6e1025946161558306a30700e435b8120836f1b7c0db5181895a12d434d506f874a0ebc837517f8072053c03e517d8ac216342fd517b8432085c12951798c7e0f5c2fd5177809a086c03e411981f6053c08c517582a606c28b9c04f077601f28b8d0810ca241da8b7c5610e261b5c34d516d81561874129516b81c606c28b4c8530f05459e0a981b88003001c001800100ba0e243a887b390a21eca8b2c0af0335458e07280aaa2c31c4430986b90e51457e1e2807ca2bb03e408f515b80e213f28acc7c10bba1d2c41551578c8e111a8aac8651001120e3a4886688fb11f403a8482a2a7112c29b51518abe15e28a7c6e10d354536386862f07a21ccc33b85068f4b21bc1aa874d8e9a1e928a5c3bf0df9452689a8800a28f1acc8a2c7110c361ca28a1c3c10b9d450638687f30fea1d3c3a4885510ce1c5c2e98732a27f069429a513d8d4a0c44376513b8e1e1234283513986b60ed435a837ca26f1e7c89ac86510c506de2b0864103fa164a0dac1b500e206da2e4c6db0e89171e2e3807b0b91) (ReplayFast.packedGroup 6 0x163a0f1c03b03c50dee01e837a86f300f41bc437f807a0dfa1bec03d06f90e0601e83808afb157c2be457f8abe15fa397c7110e5d1cb6388872c8e531c4439447278e221c9a942c049250949f6385927ca4f31c2c93c47838c161e0a911c611244546fe02691bea27300f489c445d8746117294bc0bb01224a5604985faa5273c240c49038a5230e642b183630d3538b67168f0d02e23e22947c69b02164a22946c491092600aa945d05f21a614c486b52898be64a22915c13d006a48aa944c5f1013246a2943d05f216a0d3c84d528581c2109c93f528386c20e5a940c6810d121bf293fc093017948f62b081fd247949f63878b86a4f71ad42de86fca4f31c3c3868c78a3f71b4c31c85610b6e47ea383c70724ef013c26452758aca17cc0f18254a4e70f34225841ea4e3431c937c34f20fd3dee18c8f7a8af31ad48a58578a1cb04a4872526da4da0d3c800816d1cb949b67ac816b201149ae36984cb0d061c02910c02307be4882383c6d30992132c1b183968e0b1c1433e8706a4d3258c2ac4e6f9cde3d9c0bb9062a4cf05540dd526587720efc1b2496389ee258a931c16b02ee38fa930c14b02921c0292fc4f50999497627c8556a4b718e492cc3d70885439627a84c89ef70c5c03e4f778daa171418b86fe9d273dec74984191eed438677390e5083243827d0cea91c1a05c47444ec19d823e840c98feaa4af3fc47d381931d8d3dbe00b801902c139ce7b7902102e239ca544c1a3034e2a228f8c63908ca19b2236c63908da19b242bd1f110ad495634184b10e01494e35386050e331c2c38c52518ac248f2927c6cf12b1017e911805ea49b00dc01e84730825492e0d38d5ea49300dc01d8258a48f0f4489d52458346338c653924182e2346a02fc05f2481490e1938880a48337ec46c523f8c7211a4222471b8e161c6a91ec5b70da22322661c2370bf5017e661805ea477068c79f8e5502e23fda91cc63908d219b291bc5b70c6a19a291ac48f0a111f2641b87c8a4670ccc45f405f80be24a415a8069002202ec19683250072004c008815f24663c6c79781891d1948ce009801102be0c9401b8e4711053f9e0d3905e9c8f38dc72381711fcd38de0b581771c6d48c6430874d06a1471638591c50e3148ae24d922aa45f152407f5223806e00ec14d822d04a937ee35b8dfaa43f17bc336521b865a0962908c51b0aad37ee01c803b05560c541704df18ad238226f2c2031b15376690d805c9ba3017490d80a49af318e42348666998701ac03481b092b318dc3a0492b806e00ec33485ef04a923e631d829b0cd1232631a85909037432484285692179204e36984ef0df91e0e2af87828fdb206c42587c68f071ad42de85788e13069c83f435786ae00dc01e85f50f06103438488f88f070d5c01b803b0f0617dc33282548eab20dc40947099be237641f28cc28d271c4c13b833a8d0f18a42c2452390861d5402e445d88ba13ae908805c86af148c33f8687243e1e0c2e285eb119219b41ab892b12b248642db85950ace1c24349864b1be2358427586fb0fda01f427a814b02a233f46fd8de50746488c0188d19008636d409f8df101ae17ac336829b1ba206f49178d79041a0b042d8c05d0b620742917c6930d0e0b9418452238d4e18142ad82e105be0734190856d0e32458e408884b10b537ee1cc802905363746349868703fe0c223f6c0df053e337c389819106763742275cdf10cfe1a1c90c8d6101ae1b8c3808dfb075e0504298845d0f9e210c3f684eb09d2128c8b18399004e0d6c6ec849b19fa053c08d516389461c4c2fa85eb1bca129468c8e07029201f406f84410a59148e33f8687243e1e0c2e285eb119219b44ac92190b6e192c37184151be2358406b85230e0237ec0a0853122c60e6c91180df1b1d458e6f88dfb075e10543488687094613a43f688430f9e117c8b19223099a037c0a4807ca2c70f8c1cb9189004637641f291631985148e29184f500fa037c91184b31c0d148e20a87130736488c06f807d1c0e13e4291522d84e607fa90cc91b122e1c023b7c7e910a21dba4b1c4f900f9245e0a9891692b317ac2fa8049009e11044b186fb2432488c4ac483d90b220f433d52239be2379420c8cde92b31a44025804f0d0e13344ac8dfb094a379290cc04b1a3123263c1921f24461a1c33f92190e0219942e288c91b1f0c6403e48c99bf6368c34886870bee17ac0258049009a013c68c8cdf1b1e0a1c6f284cd04c61294464522ba44e0454914c7eb0ecf214c3b3522388f6488a913c3ab09d5489602e809f24371d743a952198cca1bec90c80eb242b36d490a8da2a4331bec33285c51b6a368c4b1807d02aa48561a78d6092c7013402586870d260c22495c7830b8a487c38986930d0e17ac33f92150cda24ac38088db2436488c03e84f512c64862911c477243148861cc8446a43713e490bc47b00f924ae2f592150cda1e0c2e2921f0bee24ac1979217063201f407082890e262ecc1998ac0a42f0cbc34986872417012c026830c92571e0c37d85eb242a19b42db85c506ae159c90f85f7063224ac07382572416095241fc84b107e19ea905c7130d221a1c16781e30052006c03e847b08da37441cb82ef099a482a3b2c8510ec948563c1921f0d0e19fc90a870106321714151892b925601f290ad21b24291f9636684a70fca)) (q (ReplayFast.packedGroup 6 0x4cde31f9336a71b185435e9150a7171b3c3a15389810e00aa9c3c6d10b254bfe35592fe8953135c254538589ae12729c1c1e10af54e062ca8590a6ff0ca4355871aa6fb02bc319826a9f87061c0c58fc2a6f71a7c3548c3ea6f31d6c42a537780f64dd603b8504a4e702bc3199272a6e71a7c95d537187a202bc319841ea6df066c9b6c77f0ff94dae071840ca6d32eac1948af8a6cf0f5c292536580ea0dea9b1c07503714d8627f884ea6bf01c4243535d82c63fca125c24b0bf54bf624592fca6b71d9c3a8535983c24d5e30b857ea6ab18541be53538d524aec9a8d1911ba14d3e2ea8716a69b122c24e51498e6e452429a534b8d52135438d934990ae14d215cc7d90ffe20fc24f82b90dd94d1e1d88215268b13ac22d5343866a1cda9a0c7fb10da1cda8a0c6c30d3e450299fc867267b1d2438b533b8c0a1a9c38b532d891a4cb299cc15300f94cde1c9843ca66b0d7c1bc53338dae18f439f5141a282141c2ea85d90e2e463c399532d8d5221448a0850710ce4cb2998c4d90a694cbe89a8507265b1764399532b836a419a994c5950df94c9e1b786070d5a122c24e87db0faa1d543e8856b094e4c962ca83830b1d4c8e85f84a51f794c862ca84d30dd14c7e8c78718a63b044419484a10e324c6e3ee885ea6330384144531786b60e52952d2a510bd4c560c384a8a6270dbc24e83e726231efc3ed52e7815e3b7a2dfc69f0d8e4b9c26b913b07061fdc2df858ea61f1a8424784d725e54c3628792d2a617164c2c7821d0ba14c260c38fc8a60f0d4c1908728a60b217c38b530389363e12980d1b50a0d4bfe1948718a5fb135c25352fb8c261ae439352f987720eec37e52f78fc2211297ac3c7222916fe3ff85950dd115e62df8578a5ab184c96a52f386de4952978c08f01754bbe3599297078e1c02976c749108d4bae0ab8504a5d308a42e551f98d421664375481f89aa1f9e42891f889570f442478819103e46d43e587e70a1a10840c984aaa5cf123c26b913b25cb129c3f187f6a5c7053c08e52e1811e030a900c6072401495692a8dd0a5bf219c8da8dd0a31b463489952dda3221c62961c1a502b24b0a428d1b50e92214296dc02301754b6635b82dea5af069c29a52d58d724542969c6190e4d4b4604791e8a59f023c05e52cd88c60f5c21e52cb8c8a4b26367873ea58f19148ca52c58c8a1722961c5090fe71fcc29a52c18ad64afe24e87dd10294af62898726a577182438b52b9834641e295bc60925464ad68c88716a567038406052b18f921fe2957c6190e514ab63219194a557136c29952a981d606ca953c1890a6d4a9627f8532a547123c950c3cf0a0d4a7e321851f0e7d4a76765818f1d4d4a5e35986fea4eb089c2e5525f87a2141a92ac49d246b1f643fb522d8d46136c3745221879e142a900c36f0ad547d636791e78c861cfa8e0c7c70fc6129a8dec0df018110fe2f6843ea31b431c373912ca2db0d6c1cc4e3789ae1ba26e8c3cf22751176023845c922f00bc6e8486580924a5a42cc55f24e9214e00b92208fcb15743f248518e164802425c04d2379212601b916c8af3157c2bc48438d9a479a420c68b24a920ee38991c0906f05e471b46878aba1a1a41ac04d245920b6112891690571c3491a48298da6497a413c70f23e9205e025918c824300dc090480f8112057a2b5c55b0ad5044e01881128b0b15742c241d38066074a0e8c03303a10dce01a837286e300d41b84375806a0dd2051c02f0145027e017809e814300bc05040a5805e0292092c0430249045e01881168163010405841ed808a07b20f7c04503dd07ae02281ea83ab00cc0ea41f1808a07c208ac03102290e2e023838a871b011c1c64389808e0e221c7c047071d1cde38687368b0f15742c347d790b21f5a405c859101d1d6e432875a8fc3219440b47d190ca1f823bec8650ef91eb641687ac8ec320b43b047a7905a1f423b4c8430ed11e6e3d3879a8eff1e9c3bf477b8f4e1dea3f3c80b0fcd1f7640587dc8f83202c3e0477990161de2411c8371051204641b88348fff212c424479790961e5a3ecc84b0fb11ec642588108f3b1e743d847f18f3a208a3e9c79d0fe11ee63ce87d28f571e743dc42a98ffe0aa23c6c7ff0f191e1e3ff87868f2b214c3d5478990a21e2233dc8410cf51d6e41d867a8bbb20ac2ee4759904e1772154c795055101763ad805c8ea71d6402e47518ea601723a3c75100b9003e3a3800e90131c3440447178e161c5a38ec70b0e39142e387850a8a0f1c3c28345098e1e1422286c70f0a1915b62ad856c8adf156c2b75283809e4a0a93fc04924fd49962b19264a49f1c4c92749598e2625628f4c04923d123262b088c8a4b7119492d51f18c1e47c2926c60f24990d5e3888356a40708b490151d58e2647528cac7132329461e0259186a313013c8c451a38e22468a94dc62f234d046601c811883ff01340ff4399809e0e621cec04f07390e5e0278396872b013c1ca439b809e0e6a3a1c7130e851d0638987408e7f1c4c39f47458e261d122e4c7130b911cae388872a815700dc05541cb8aca072a1b2c56306c9047e01c811e823700e408d40bf809202fa061c0490185164e2b08592a2bb00e48ae412d809604b2060c049018102ee02480ba817b012405e411d8072047294cc039024115ee2af857a8b2315842c8458f8ac2) (ReplayFast.packedGroup 6 0x3a542628f01029612e41dc850122721ad437a8ef105ca0c0478444c5a2ba3a540228ed505e63b7c17d80471dee15c424d8ef1076a13122b8c0451daa238c1608ecd05ca15cc35a8f090dce262a262d15d1d2a0bec0238ef722720d6c4738571098a3c224f0c21d23b923b6373856913c1239e1ad837c8aef1eb43f744c585f6011476a82f31dbe1b9c4c588ed09360b047788ecd0aee0df2180cecd058215a447342fba9fa3b2c0a380451daa011c77b8cdf19ba0bf418082fb05e6462c262812ca9fb011476a82fd05e63ba41a28ede898b1304262869aa8471d9c0895187a30e508aa03c48f280d53ee2bf822322a153e630e8258a9371a84a4d536b81ca03b4206466381d64daa32ec6630cba17eaa7bc0e924cd53d6247850ca9e70dbca5554f18a2e1552a77c855226a4f92a76c3e30a2553ae31a85b70ccd53a619a93caa9cf136c3f354e5908a1bb2a71c6d5060d19c698f87328cdf19c42ef866ea9c3183c23986669087157442154df828e04b2a6ec7172322497a956c5212559536e3a4943aa9b31c5ca6bd2ed0dd14a9e22783d10c4a180438b885d10aa217c3e491cd09fe107c953850aa60b1fec300930483db083c0f654d58706112421e54d38c861722a68c7e110a9533e42e88110ca55336300871710be13fc8ff54cb87261b7426354c98b4e1ba2a63c855226a530aa62c7fb10da530e19a8738a983211489a9342a2f315848bc5303a20e4c0c8964793834e4cc214ac2950eba1e4a97bc6e925ee1612a5fc0bb088152f637594bb8ffe20caa5cc3e70892199aa5bc6350ccd52d636d91d4a96718dc8ca54b18a3e4ccaa57c51f23e952b63aa87f8a95715ac1f394a98f8220528a5c3810782452aa53c3c107014b8e9718700a94b0e1c94d886b0f92106a9ebc1a727ad528e38986db285552862ca828b0ca9524ea49886aa93f1804193871ca93b078430b8252a81b5034434549b8b4e15aaa4cc80b108d525e0aa92a8a92b44d48cc5493902219528c2c6d5062a46129c1c617270552463548716a913522c0a5812d09620be4a44548f8b8a017c03e548d88fa121c0708446a917040c08294898dea1bc434d4127804a007c09393f2a90f0b040e85485820a040c34d5483810e036c0559417017652061eb8647289551fe3208284a8fb03740d8547b8bbe17b420653878b964e1c2e84413882617942055479880e0fdc2fd5477829a046a3d7c3ab058211140e887870f5d51d63c481eb04ba02eaa39c0cf005e010c07887510ece51aaa38c5e70bf2103a052c177014951be1e2848728db197c32c85faa8d705dc08a546981e605ac08a54678a8e19b23b9c7ab0ee5111624d835906e110fe21f8444a8cb011c0218fd08e13512438454638a6244b2a30c64b0b5320ec15241ed808a00cc0df85a103da1e243c087470b52074a3b1c3710f3a1d8aa2fc0ed090d51760388502a8b70ffc243545981ce1212a2bc07b00ee13f2a2ac401090d4f4603b93d0a8a70a9411282270e0951461dd839aa4b3190c92c544f8bbe17b4207544d8db6479aa25c61d2741512629781b49043194489945a1806616842cb8820a88f01ec0398484a88b165c1b954438df6173aa20c0f90235468630091a0a87f0e9c291543d81da121403d82a4a877180435583250e3150e636d8742a86f1b7c32081fd0b2150d640887a2a867186c35d872e88030fcc20085fa861708340198043026a4782181c30b0d1a0c0aa18c229078e1bec2e8542f827a03c425281248cf7207433d4107820e1a6aa16c0f1022950ae155869a839307240f15429800a027aa13c0fb0235509617a82eb0d35508e17d869aa84315d41be541f81e605c408a541d811202aa3b6c7870ed9506e1ad916d0b6a0df2a0cc2b30055505e04380db0179505634b86890611504e10f81e2a343468438b541181d2459aa07c575070150363ff86eaa8171ab435786a116295026247848b184d501e36384d9094d174e2e99198a80b458c2b55403829e0b4418f5401806200d40198f40a7ff1b7c2c953fd875e37b26c4cddd1b12160c6fb53fb81be09dc3498864a7f31e1c3a94a8b83462a2a9fbc27701754fd60d68a94a7e74a34265531d8d564c729f8c087017545b61da916ca7df1ffc43453ed85360cea9f5c1bf03a14fa61918352a7cf054494c536382aa4d8c27e53e5866a20229f1c34920a14f868c7871aa7bf037406053dd8c7e07ec2c953db8c62466275fc1931d7d4f6608882c4a7af13fc29a53d58d3e1c6a9e9c4d50a694e6e303939aa7a301c415243ed879e0fb29e7c11109414f1e8f093c68edf1dbc27353cda39a1dd29e5c6c30e6d4f260848495004605829e3c7ef09cd4f1635986fca74b1b549d253c3866a19ca902c0d308be481405153c1866a4efe428867310ce1fec39c85d922754ef619393aaa777040409653b982c63fa296cc31525b119ce436885f0e721cdc2e986730e2d4ede0b18ff6a653134c99453a58d6e4e929dac63f0dba0e4c2c753b382222a8a9d8c3370e6d4eb619b93aca75f181438b53ad8c621ce296cc2ab25b14eae354871a90771b6c322883aa7531acc38053a7856207fa9d2c3150e014e8e1168256851308b414453a1845a17ea9cfc159273b1234284539b86de15ba9ccc3d10c6610829cbc1a703462a129cad1c70bf54e4e38b918f0e6d4e46231938f87ae))) (q (q (ReplayFast.packedGroup 6 0x19a46a686ff19f6090c4e38a909427357c1b9826103a60cac2d1c6890d021bfc67d94fd0b46272612189c782ee33021b9c3731abd1ebe07d811e8b47284c54f43738656457468b811f01f6061c69e42619c12074e0e9800d0abe1584340861b0e4e09842e6822729f9098634486810e0207a629d8e0483a71a2497783c107760f141e3807b00f20caca8485e90abe15842b2861b0b8e19b4121829b253207fc6eb8d77198237e46f18def19f6363410683e5037e1eba006c00d23e506ae1de95328353157c2b082290b9a01e418f400d84c20034371832b0be6157c2b085650c36352c5828a83035206ac4e391dd04aa0894a01831f00f254cca0083730b32168c2d28c7d163e27246158751053604448b481ff15be339467381e903a50dce2b08b2106e630b28eec55f0aca540a6a6c6810c3654a439349c7801a09845828a83035606a46a5819f06561584a9e94fd27ce08fc4e38b21062232bc0bb8cea938f157c2b085650b32168c2d28c7d163e27244e3875105420a6c188916903fe2b7c6b381d303d235f2541c55f0ac22a0c2cc8a80960b2c147044d4b960a0984006861b048638242f4855f0ac219a4640cc7d18f6169c6404c7d8b32167c63e4b0584c20034371832b0bd217c42af85610c36171ca9585cd00f20f141e0831f0cda090c2068d4b2a762c126a5cdef1bae0f946604c19803e02aa130c00d0dc6157c2b0951904c20f0c60c93750b9934262b48d4c94270c4450947ad8f5a1dc260cd51904c20f0c8ee800d0dc60cac2af85650c3614149f3807702ae078ca8e8d5f1c1217a42af950b0cd2090c6d98cfb1aee54a466082c102ee284256ac04700863422130d519001a1b8c195826100f201ec1e2831f2a7d0986006826109b637e2130c5630abe0df48ee861b06565464a98800d0bd217cca9c806d00ee550c26c952b1c121b9c60c842915aa35346a39177044a08841778d431a8a35041308d4a95ab38242f4861b2a810986142856904c22b52a95c00d0dc6157c2b0952aaa8b05ac69e5543a3ba0034371855f0ac2354caa18df72a5754ac2e355438bd2186c2ca9541aa160a8433455398ac6157c1be86e30ac215940f185cd2a72354c6e98d711bee15a40d68a5caa7315842af86e30b9a1364a9f831f029210a460c8e08983705242144c198abe158460d85991831477630d832b2a3254c400686e30abe15848ee954088531a2434a85610ac613342658429072d546600686e30656157c2b0861b2a724774a8c898b2a83499c0dd807900ee1734a9fce092a7b37e43738db2aa770c446d95539801a1b8c30d952d2a72357c37185610abe171ca858e08aa7317a42af85610cce19b41509537878e1732a85d50b035a54d62af85612a432a5c2cc8a8eaa17157c2b0859f0b4e06b454655098abe159411181e2a583181c1b792c0a273126c6eb48a59bae126c6fc487f885e505a2d0c48f0a110dce0888cfa835f0a8c336400daa42547489c832b0d12157c2b286810c3621fca84807500e601a4062898b2a5e078c37e93e72a62542ca9994011abe06bc6bb8e091bae157c2b083ad0ad2083c5478a8d114a01742d0879d1bde00341b955338abe158c1be550b80d2262ca85553180d201cc07380ed10b1542630d832b22725424a90552f8abe1584974927529f90dce2298372aa13542492555258ac2158c259839890ff1a24340887f035a549437f91dd1abd54962f485c52a4a01a4151885901ce19b2a92d5092a1706b46af5509aa32542a43fc87f0b861714a9282a3053615942b081ff0d121a0444288832a1201f2a92c55f0aca17140f185c30bd217cc3368255006e0ffc07380ab2a16005c7bd94fcaa13498418c941490ff1a242f485f30d021bfc37e86670cd20f0c12182a3110a220ca84487d90fa21fc03e5521aa3a44e42af861b2a422a44a92855f0ac254a4a9585cd00ea01e41e383c5037654b66fc8def0a62357aa95c07300ee0a8411481bb29f954a62f4855f0ac6199c3348e09047e35dc2b48dd72a4f0fe41de837aaa4b157c2b085c7153e3822a91c5971c11548689c81ad23e5547e15082290cd15476340951b8c361c9a46dc6890d2e236a766c0391d995466034806b03752a7e2af856115332a4454f8597153128560a792989427157c2b08a151426165c50855178abe158461b8c410b2e30f265dccbb02ee33d2a8accdf0e05544e6d7834f1b3d54462af85632a1f0efc1be550d9506165c54251dda3ba054c03481baa8b7039ca2d550982ae01f41129508aa171a2434091dd24ce1c02a84c22104a9541e073847eaa0b07fc184520f8d121a041e2920ea5f31a2434092f8aa0708840f15501a53233eaa7fcd471a820b0467154fd9abe36cc1a78da0a707377c6fa84a51a2147764c59166a273288c0da81630346346c76ac15916f93b3607d80892351337e2af856113c301e403b85ca931701cc07480e310b123b61e8850a91c703b4242472f8d721cba3b7c6230d8646623abc6bd270515c618f86e30ede049216cc04305b23a9a180c75709c50bee30b915085b3011476a80471dee0bec1798edf06021adc35e85711e02238c1dd83b51e120b6477848e38d7a1adc0228ed5008e3bdc4738ef113c23c2416cc6e711da262c766849b05b23a522b8c14b097213161dc85008603011476a82f31dbe0bec0238ef722ba) (ReplayFast.packedGroup 6 0xf04a0755f18c2219aaaf7c5ef0bf2111aaf6c0e707fe5072af5c27f0bf5457e113915e812b025c04a85faabd318e41eb95e78c1e17ea90ec1472439579636c8958abc7183c1eb925b2bc309ecaefc0df10c957761e683e6abb7467c32b55d9851e1952aebc6b326195756341868b0e01574e26486d31082131aae8c3b7072d573e38986450e7e1a242fd55cd829a06c2a2ec07528b909ae313826aab97157431088248e5f184c39755c9815e3a9477f84a51de9571e30e8408a6ab4d54207440b8816103c30a88e6ab8b21743aa856eab871a7c338511d814e08c404c51139dfe447420c9112ab8318d42c755bf870e165c3f255bd870e16643f2542d826250b2addd1e10fde13a2084c2b30215041e08481068103020406380a0ab7318542bd55b7806a0ea48f055b5878601f2914c437282d045608a922909cd0e3e1c787ab00b956ce29f81b4a853039ca1455b1885e038405e4dd982e2020c0698dd92b3906ce2a481b2ab5f197c2e8425b8a920554282425184a2179c12d4773824a1dcc1c6542f882a02f23d6c49b06b250bc3d68374ab5b15d42e655ab82e2566aad4c3c106f9569e1dd839885f70bec0f155a5880a02aaad1c1570df60f1c280542381c602aa3dad4230f6956861ad83b506f1567e1df84fcab3b034c1f280a0ab37020c05055998db21484ab7559787460e22acac22900f9564e2de860b0cd15646a42812cab1f0be417f869aab1b0ee41ca558b810e036c055558981f204b2178c2f105ce1a6aac3c229063d561607d9552a87f011ca1f55838026006403e55818022005c03e5183a306046aabfc0fd023555f603880750a0955ee1e180eb08fd460e8c180fc85ab10141bc42cb8452173208ec11d05960b5434d557988c6133a045c08b011a17eaabbc4b72ae555d61e1814b096e13f2a10c3c1284106be30881aeaae7052c9dd5571806e038c03e4427884e10c42fd437187420d641c483710f2a1ed2ab7c6430e8955b634f8718a8670caca19556b86be0dfaab4c60b1af110ce21984390bf509ee138827b0bf5559e1f180aaaacb03cc1608112aac714fc0d945738ae60b92ab0c14b096e04b2aafc1bf008a16c2aaec78d03dd556e03a807306fa00a40f15559897e04140965557886a49faaaac023017d554e0a8811aa2b701d48ad5551845208842bd554f886e4b3aaa6c09104e202fa8afc0ed22bd552e13a81ff004202fa70ac2d5142920de41b8e1502de386aaa4c6bb0d72078aa92d52502f605bc652554784a6096407280aaaa8b129468a5543901620628bdd17b106a0c1a052c0cf0149550618a8a14aa77023c8d4550d834e543454055399a6214c469755358a6236aa15ec2bd1ace36941618ceaaa630324669552b862a47728f9cce3027a354a15fc2bf0276044a5edc59717b537968f98de51ae954a60a0813919e54fc606d93f0aa4b349c0b68cb0aa3f020c04f4d939b2636941a68d909b270d2c1a78d92a827157c2b29412aa330544282550b81b2032c669544185be0c1c6b4c145288133b60a681ba857b35a467682bd19c935a615f82c11ad151a66a38d4906923512006c61b0d020034394542987fe02aa9bac55f0ac635c28f9c20f0412358a0ead3f903a935b601a80331ad944e60df85b09bab37540bc816f19c13756676816b1a4d374e0a794269b13157c2b1837e9af7033c06b8cb69ae310141bf4d4d81be09dc1524d4b8b4632c40bb8cec8b4705e42d14ce785da0a2263ec01700c202aa616c2d323b930ae6f685311bed2c7e04380be8b4705ec65043eb87d6367c1028d8a87d7084c1048d7a83a70ee4a92412f9bd614c46fa40f799e614c4678400d81ee0034340861b03d21c9a07bc5a30656074c006852f0d121a0430d930d142a04bc37186fd1abe33ec6fc81390abe158c1bf91dd07d603dc6b68ca90936489c06787eb02ee1d74a14922a938f05ac079922a81ef03dc1f5c55f0ac60dfc09c8b1f283a375c24d92270fd61d9ca348d3c81ef157c2b1837f2272477450a855f0ac60dfca0089c714ba224c5068a3314b6073c3038dd7079e04e41d5922724561fbc07980f723c2143406780d707d52c7e2f480752a6206bca97412f8b46357c19581d3153e06a430d800d142a157c2b18681261a0dfc8ee85e90ac2159458f8d792a3e19a41cb831f04860a6c097814903fe33ec61589c70abe158461691391ae2374c6c48569151930b62af856114be29742cc8a62985737dc6ba8d151baa32fc6c583ab0936080ca394b1f8656074c58281a9001a2854340930d19f62c7c590c3731c112c7e0bb9545283a3302582c07300e20c7a54fc07900f60c7a1b9c55f0ac20dca2d1c1d30656186c0a9898b0361074e00686810c36074c2d185490e4d168e54f861b0d0200340e98adf1bce36cc195930d0b452b7e2a58726953f36cc0e9800d06561a0430d8449261a37e42d1c1630d122a0c2af856306fe1a0438085a29523051c0d8498b80d2262a2d1c5e91bae33ec69e849b1522199c2d18e08952317a42af85612a12171c6bb866d0582090c506817119812a0e0a692988b47158437385a31746284e2cb8ba88b47157c5cd41d383a636ca1b9ca9f2a6a09862cf85a71519074e1958a1304c2186c00681d31506357c1b985a2950717a434086670e4e151ca9f4a139abe0dcc0e986890bd2157c340861b1426)) (q (ReplayFast.packedGroup 6 0x16cc9da54b98c0e0dbc1e786370c1a37443fc87550f7e52e490056ffa94e0e041de8666a9731654a5c56fd8ff637429a8d3510e355bee1c096f99f0644ac24d9104adef038c8b356f5870606da7ecd0791fb2061c818560786220c8cb0356f38c46180498f53e986224fa2a4ad49510a95bc6193871aaddf044479f56ed8d865ba49a1479f86a61e7c89a93caadd7120c92f56e989064e72b73c1a320f95b963188333064e4f848cc56e38a5244bab70d0d7219e126c7b256158c765852b6fc68309a15b7626584c909220e5ab6dd07d218a0d3c85755e3abc647c2b3cc4cb09921a4434a84930922013cb3c56d989ae3d4ab29c74d2ca55b5e35c857eadab135c95c56d38b3e5b4614791a0ad9f2df451181b52d9b058cb65c1a32d9305647fb56c7a0fa3e0c0bb8e80a56b4ad492356c586561ca2b3cd6790bf55b0e30784652cb15b0623296bf87ae1032b5ec3bd07012e2e1b78b8aad77123496147f38fe6491a04ac09521755ae60be8e34accf38541e39666ad6f18f42c753a18c3600349d0563b851e58eab5ac3bf070145668ac95dcad67184c2bf56b1851e189c32b56af807a00ec2bf56ad8db2131a95fc6a306de4afcb3852f3891a4bca975ca9f25d557ae24595ea8953122c25456ab89ae38dcb4dd69b09391e6e3cd8860ad53464499d565d881e597420856a782220602b52c6a90e16122c9c056a39ad24612b50c3b10a455a7e1b795dcad3b0444478569b8b2a0d9c8a856998da2163ab4bc13b093d5a563198822a9371ba424b949aad2705ac24f5691809a013c2c956498c425922b47c07b03fd4df6198937c8303068c0ac8180ad1b07140ff568b8c42167c3628586ad130a3cb2956878c2e15f2b42c3272c0d5a0e018803509415a062cf86c50dd559fe5578ab3276a2aeab3ec15914314e062ae9380acf703f408f561b8562586ab3cc235046600aab3bc44d2bb919361b786ad0ab60f3c30187550f7e208c900864d07cd52a6a5483ecaceb4734b224e378d4638dab0fc32f2c3d58c63519630a70b122c9c256738c4a59923ccc8110f3159c61b7949aacdf0df4209566d8dbe07f41845623a86e588c0db566b8ef6060271bc6c71c6d59a603c966780ee1742b32c44d0ca54e06366883e84d31e4440882690caa07949c0566383ca0c3c18247598f621d62b30c63d0dae1642af5c4d7093d0de61df837889570e1c2558842aadf147cab742598bca17e412c4f4d87ae57ac7a6565f807600dc12845c98c8a0ce42e444a98d8e12a2b2ec46f06f9596e231965987ae103ab2bc8330ffe1bba464c6dd119159565829174aca70cc40d18354a2cb068c8b2565183463fa479881711c91593e7af8e6902ee4162b26c4d718b9592e0be905886bb0d741f04ee186963efc0c68ee0a09f413c76ecedd1f753f960b98fe48feb18943fa56498b3e19527a6c4630885396e7a68ffd02e2396ab22c48d2c8941360d18f2c9cc3401c826816d1cc1591e9e89628ac8b0f3c2865643811602aa3b2c7652c05551eaa3808904b159062ef85ed081158fe1ae837eac7b1ab42ff85a7091a0dbc1e7856b295a1432b1dc6270ca958e63688590a35f008c8d7563780ba1ee422c563580ea58ce03c81b0ac631b1c26b86ecac5f086c0ff562d9ad20b82b15c14b025958a607481b0ac4f07f4a3f50c18b3e322285dc10702c13d568608f55093642eab12c48d0a194ece9d98b2ea9f70de48a1d4fb0b9e454241ec70f091a20f22bdc57b228615fa431c33510c54c068d3848f2602219ab11c22907761742b10c6110cd9587e0fe86df286e0c142ca830f0dd5524e1479492ac3b1474963561b846607e40e547a18c0a1a9c2b645d38d861a7c3d0879f0e9244d42e9871889f7056427d540da81a1dba621c6a10d4e310ab0cc2290ba1524e31185ff0ede169ca4956178d9e1d028fbc641286e07f42ca91f6ac2b08b430885faac270eec1ca51e5851e4792aecc62d0b2e5762a5ed4bd0ca94c7e98f9198a42f11e490b545581ce5152a47c5c3291d045609e8114823b053c08e5291809e4a422bbc3a50aed4d36354934cabb31804aec47ad874a1eb2ae1c6c32b85049e0358126a8e704cca3954a58c5e529292ac48d24a94bce35692f290b3178442c521d80964872ab2c13b2ac9584606880a2aa97037caa5546b827251aa222c3a50889521e1069486a88708a4a21541b8782506a8fcc6c523f1583e1df8500ab5b088cad6560d885e4acaafbc3bb2bed44761ed911cab130514ac455758a8255d216ac3bf05a955ee2a6957aa7d7080c9f5498b8bc2262aa4dc5ff2935210e3158842a7bb1b7c9ee46878d921a1a41ac219106904860a68120abff036caff560b829a509a16cc04105b1239e1da88e6963f036c58f53598d7a4d6298bc3b5262d0d5e2f18356a3130ed48c44097812e05a276ec18d1db94e8e14d93a2ac131b3c8ea560783460d4ab02c483233156e61ff866c9c2b0f1c2824165844a05922bbc13706b212941ba857709cd13960a78e1489c30de4adc837c80b7138402d84e4ac070ebc06c8746ac030f0c28055ad878256b270ace152afd57fe04394170c8e02eaafed2cf0c8e4bc2afdc07b00ea0a92afcc6b50af5553631c82a4a52b037c05f954d25290a0e11a8283252957de2c58396abeb038421792ce8cd718e433585e5088557ce3238440a81f) (q (ReplayFast.packedGroup 6 0x69c3f34ba589b62e94619d3d710bd2e965c086bd0d3a5bc45124ba38d8a18042cf94d897431804b4594d10e2d2e769589370972f1b0c26d9148905758144154b8d87a25e5a5c0c6bb0d7a2e725bac33122c92d9e6198c3f0b3230e25aac59f0b2e32325a0cb9d25e62d1a57bc07900ee172c382479f8d6a1e7a513c5bd0cdd1e7e31b86cf0af11b068d58ba522a62e3436092fb144e2e040b18159206e14fc0d18ff68d8346ac5d29153171a2d9c5cb879f1746575c3598b4106de289c5c081631ba205643fd902310da452c3608b748f3f2d9c5cb86ad23562e945d0860d22a62e345aa8ba70d860cd49e5886910de1ffc3a697850e4e1cb435d832115ee0c4489e86eb0f3e0d442698595033e0a2c2ac866908e6187c5c091b116815e168a98b8d16aa2e9c8d58ba516ce143c5a0970317012e865d08a26a68720fcb934ba196aa2e9c5d0862316ce4d0c5a08b81298a37429a1cb55174e188c8a98b8d23562e945b395d717461b0cb748b80a2a714bc5c08163144e05640d281b51fed45260d3833522912dd65aa9343174d2d565c0915316ea2d9c5aa8b8d09aa122cbc353079ba252b49cd4b55a3562e945c0915316ea2d9c513816302b240dc81a853d0a3e14ec287902b16aa40c45a084d7089a2e8c5d086cf0c1a18dcbca927b2dfe408a8a9d1530a3a2e04bce8a26a2a72e345c092ad16aa1b648d58ba516ce491c3fe91cd0e9a2004bd284d309b62e8c3598701061e069c8a9853716825e1430c832f260d5e965b3979fa48e473440092d6af0f4b0c5135785a55a57945aa844f174146ae55d87150a2a2aec8d58abb2f0a2e327a6c863231e5bc255dcf4d174e2aec5ba8b670d964cb45c04f4d97022d9c55d8b7509165eb45a086a910a2211c7a68b5529ba17f4300860517422e5c23986370cce16542de8e3717453d3628f979e95775eb45a08b670d522e042468abb174e4ab4baa8b5517425e1ca6e4abbaf5a2d045c08b6710a2219c9d68abb066a4f9430e94c32f4a43ac5aa861f1c0e38147a657af8c46530abd6cb672eea21548e68dd117015eae1dc8398846707e41198284a2a7069c8a947f5851e1fd28fec3110f3d15e630585bd2b2649ec2bc866723fa1bfa3cfc3350f3d5ea6361860127255e9e0d181591fe55e9628d851d16aa4f945d357a382b25e860b19034af3f1b6c41d91d523ce2aec5d08b55015e0a3c78391bd216156561e29594af3b058cbcdc159206d5e6618886a50dd55e5e3179300af2b0d9c1b78783172d475e36591d6af27113c300853310ae1c5abc8c74926755e3e3618732af1b0dbc7b9578b8e7221444335789a26a4ec2bc3c5ff0c022e5c5d286b926195e160d68a26a67b1a8c300933d1c6d1d163678744a2730cd45174203840644e2aa6c0df2bbe553406057838d661c9abc0c6f909621a6abbfd06d20f2126c79f50b7868e42da08bc76b022d5df6900836f29515dee232863923b55de6247925eaecb183cbb25777879e208ab55c55f2d555c163889704ac9705dcb2554938666524a093c063024d4e6e356939a8b131b242c457758d524aeab60c60f2d814e8638893a0a4031ab49004c438d5a310aa21c3c7288515c609b857085731a9415c555f8066557abb9c5950b32163c64c577180e61742bb7c60f0cd15266a4c91f8aedb177c8ca576b8a3a4652bb4c67d23a95ade36b96b6aecf11cc2078413289e0f64ad494e0aecb11cc336576388ca10f2bacc0792eb13c060578f00aec318dca70575f8d764c32baec53d26655d6e246848b189d4bb6976933aad5f184cb5757578b4e5d5aaeec36f2bb916ce2d9857ca5db16649765159879a4562aeec44b2bb952ee2ff85a7299252ecbab575980e21202babc625089e194a976d2ed24595a6eb4d922caeab1474a5947f58c061fd2ba9d6c516395d1e36e974686b70d6c1bd48f98c2223e2ba8c63908815d3e2ca922ca943188c32953958c724e52a4ec75729425272ba2c5ed0821532635094c89777113c2298bbaae6f1c44b9b52dfa5be4662b75d6eb2e895d3628d854e8513191c144574b89b214caba4c60d24715d1e1c984d0ae8b18bc8cc5743845a0a1aba0d74102ae154aba0c5532c021552b9fc1751ca9580e32a86532c061ba2b9ec4730cdd4e4628d9390ae7702bc773549b8d46526ab9cc0af273142e626b90b885b7043416d57378c8e4e82b9ac3672bb95cce31c95e2add30564b748732abd71a8caf557318c021c5a9bcc55b26f24ceab97c39106c95cb601e803708215cae33e8958ab2f1eccacb5325879a194c992841aa67b4cf442357298b3e1612b93c6c323ad5c9631891a79056120c8d3502f89ae40bab55c5610b8e3822a4dc48b2d55508e0449422907f169c2ff86c30d4621ac434883f0eaa1ffc2b682b70dd548d624f92350a0d20fe2d3855b0d861c34351886b10d21d543ff949b107d5c8e095802aae431124337571fabbe1102b4ac3d12d295c763a087430c861492b8dc6db12b15c663088254ae2f0ddc1b257158c5e1cca990d3b52642532ab89c61104ad16263148588ae235c3c42d4c7b8b4e31eab87c6c709ae122c3f187ff094e4c9471b554b8432552ab86c0dd017950661589418ad8b1aec30d96c4ae17435c86e86e721695c263068726859b0b3434d5707807600e417157058d7650aab81d2df268546c68d88dd0ae03) (ReplayFast.packedGroup 6 0x135c3638e37108a1f442538383088209c4aa6579587a61aec5f3c48d2f2a207a3c7c48d0d762ba41e9881f04be1a74bcb97950baf0f4c35d85ef0c1e11cc33697a50bae2f9c3c757a58c1e11cc2f7866d0bf25e943fc9246af4b11cc307841d04be1a743aa856b06ce5772bcbc60525695a161e98b5c95d30f4c340867f2bd22d7412f8ae907a64cec42a91cd248e2e229bec30f2d092ba635d83d31765175e14585d705364df4574569f891a5a7a16dd5972d9e1814a48885d10b61d543ec87ff0f4248b437781cd0cee0c3c16d849eaf2b5b3cacb969fa5862aa2b45d24718f13046608924718e156e62f7860f048656e2b31d6c1048647c2932c48d258130c6b319200883b0f4c12f841d24ca30c4bc39353079e4cec42a91cd2d3d499612f881f0b320f4c638979518625e1c20e859507a6207c12f9265276a5a2c6275265af2a1074618978707a64994602579587a630a2b9cc6670cd203b423f569f8a16056453353278bf21022618c25f103e0f4c2ca841d264e5a7cbca8599187a18d430794e10cce30c422497390a6d5e56b4f825f103e1664bca86350d815e5640f8595264e5a7c20e825f2676217c27f860f29c2199cb679597089214e2993c25f103e169c1e98bad0b2a4c9c12f841d0c0a0f4c34e977b2f2e5b3cbca81ad14fd5e5e61881ad14cd5e56b6781ad256a295a993d3272d3d304e9238c12aee742842b49082ad3f097c40f85a707a62eb2993d3270b2a18d4a7055dd8d0219fc2fd823908194c9e20e825f103e16641e98c71187a1234b54932724be3042993c25f103e16641e985a719261654bbd47c39d8e150c77e441d903e0f4c35d8c47083a565cb67825f0b4e326c2cc8c990c6a165463c87c3182e491c97991cd2f0e2004307866708924aaa3e1d3b52ef631749878be0883b0f4c35d881f04be169c64d8599193218d42ca8c4729c22f8433e841d0f865dcc60b47c3a76a317426b86c7264d10761e986bb103e097c2d38c9b08e62f842348c17188e181c224859511f25a7c35d83d315d218cc1e6867d103e097caee83830f761f0c057841caee7097c40f85990b4e16541e986bb24ca326c64c86350c22199aaeec5990b4e326c64c86352ee5499612f8605267621743df95dd2d9e5a7c224836f0d760f8c35e86830a2e4414b1f837f070201d403c926503621562bc3d78707a62d22bc3cb3b2f2a2cdcb67978704be19f499d8855239a491c94f8b34af2b2cdcbc3881f09b6097cbc8cc3323495e1e35d8b46af0b147439f573990ae4ceab72d6cf2da7565c96b5695a86e1b02b45c4d7269b0dbcbba931b26994bde2cc92f6acef18142d3933b2ccb188c361885d10b6215440887ff226a195437583430edd598e8b19774aca7169cb32561f90220d2432a56058b5a08343d0532fa39a4cba241d24709065c52ae0d5c10d81565e26d96ce85531d54900400f8552003a1e9d61f2c0a0f4c35d959710ce46d49ce81591459587eb028b978d762e1a55dc62f0c622aba2dfc51b0b7d0f4eb018b9716c60f4c1938a1c87a7207c12f86050d861a7434292530ce2216c42a86290c621ffc89a8abb07a62ac2b02c81f0d86097c34e8605066a4e4a8d8c6c32e4e4fbca644b9784be565c8d88b972c071aec5b64b97972e207aacbd4e9103d53668c78738a34b1814a484baf8a2e153a40fc25f175e46c48d28baf103e1adc5b5833529861764a5454d187265d1c99b93dd0256471aa54d13b0ff619ca9ebc36f22b14eb696e9246a67b122c99e537190d64eb29a4c48d06de128299ec4d509394c861b794a9273546c6bc88866a34b1adc5c24b818bfe0dbc5c09774a2cb1a0433f9480a1f7171c8994c6191ce4422617c6cb265913b631f86bd0d6e1a0c33e851b29960e4c276930a97cf46d49234b7390ce2a1e3118738903f1adc87d8b5917ce2ebc35b881f16e630bc246825f267621548e6850902b22a1a5b9cb730cfa4a7a5f3c81f16e61adc33e929f18c1207e87d825f175e18145b986b7034e2f9c956881f184a312c8a9d491227b215c9e9481f96d6069c40f8b7897cf2f9ca488855239a30049cf8a52a1f7097c5d786b70d3a2dac30292b5170930e624794dc98131b342554baf8d761adc5d74ba58b2e43ea5cecb9d1ba12e6eafd8b9981da12025c0d1a52ced2dce35b8bb096cb48048b1871884bf1adc12f86bd17352d4eb29886095c3216c3ff885d103a1b1434e86850cfa161cb3186ea84bf097c35e8b648b7f1a74341932087a7587c39b425f9702097c35e86c3265a2dfa12fc25f07a64ccc35e8b7f174a5b3c12f851d07a618f45c086bd16e61a7433e85bf2e1e175456dc85b0e2d282630094908f8b1fe43e4939887a71af45128a0907a61b0c5c0869d2dc90f4e3e2825f8d7a2e7a0f3c62d0d8a1574246870b0c02167c5d08ba30e2e468499e804503ce137c42e885b04be2074408969510461f643ff85850ca60f4cb4195972c051f1635e87c52d9e2dfc26d8c3917011f165c08a090d7a1a7433e929f15c2302456d8b992eaa21443e28b7316a60e1cb9c4c098d7a2dfa570c67d253e1a746048c63248e1fec42f96f115192b6e31696d294131af45d296cf227a454c57086bd1702282433e929f159e1a74b788855239a491c56d515390761af45cf913d8d7a2dfc361932d170132368c793aa987f069c9a493aa9873))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5c5af84d302fe2d2c1e883d50a1505fe007881f04be1a0c290959929965ab436083830d8a16640bf83391561105e5b0800f1076105c40f960304be1a745588633083a2da42d396d0883b097c0079603082e181434e975518722d7a20bc00f0cfa4a7c5a543d582b228721e9d33321f50e3e1478627297909c636383870c564bda0f7d33b10be13fc3c941d1834e41f20e1c25f0b4e1a74b68400f801e0f4c5b741a18c4a594a0cec0af0f8a491a0bfc62d0b09056e30893a2801f10741e9881f04be156c35d82b50d3a09c40078c9b140627fc2ff927918f205fc26e84df02b618941e8968b0ff21d5440888230ada195432981d1041606720adc6bb001e0f4c40f817f09ae317426f84dd09a6056c297825f04e2326c2ff89ff1406107434e86830cfa305c28d94cb098e32641c186c50c42161440c9197103a202c419884d2ce215b432a865323f208340cdc0d92c6d05fe0ad852f07a6003c35d8c79091a49e44ff8a0304e2326c20e881f04be0ad434e8aa902b24afc5f0819b182e06840bf884d1c6e532462e86c5272232620bfc5ff0ab61d542b5856d06da05fa0d0c48d0bb218842868c990fee4e443ff8e3718b905fe4088159091a1954329820b01b211643e787cd0f0a148c3ae81d10342043c411849f07aa1f7cb08877b02fd066e63c848d24f217fc4ff8a030ab60ad431283d1248e066c3fc87f70dde1d5440888230fb215ac2b686550ca60744275836d041a067622893f88337211c8da968a82b70f4c00786bb17ce31e2092c1a51c6e4d849e9400f84be4cec138841d07a6207c42d885510be1ffc8e684ff1c6e003c09281ef2da63212092c81f02b619dc007878f04be181420e869d10ba1d542b5836d0f4200cc42d87ff1c6e21548e687d904e20f4c35e86b70cfa04942ec861f0c4a13ac0cd96cf2b2e1bbc0e196050f16105c1c78c4f033a143220bd13b18e10e3e1c993b50b2608742e88461078e447c88a8457071d066e31285d9033614340ce83d30f164e445d3419d87a629c20cdc3d3092d049640f885d1022107412f860509da195432980d90eaa1e84105815b0cee003c34e856b06da00cc42d87ff1c6e21543be91cd0fb21c2c1e9855b056a13ac2df95b70e8e1d4c3b887890f0e074441283d1082e16c43728343093e0d3c0cd819d01e604922d8c81f083a09c41e986bd0d6e1a7434286ef093610542d88c1083a3082c0e0c1c103a116c632a820b0b6258ec56e45b184ba588cb3681fd03e235a47a344ed903e056c33b800f083a216c3ff8e3710be13fc3ec885d10221d5413883d304be1a74275815d13ea26ac4b581c309da565a0aec6050caa194c06c87a1041615ac1b680331862148c3e7845909b6057437744eb89be5a5c3774497989e0f4c63884ed1809070e1e986bd0d6e19f402389f5135625ac1c993b50c7e4bd4985415d8c0a195432980d90f42082c2b5836d006630c429187cf08b20d3c29a415b801e1e3c12f8605083a1a7442e87550ad60db43d08033103e216c3ff8e3710222154618870b07a60ad437486eb245a565c26f84972c0a4de40e1815d02b6468432980d90b62116427587cf1356148a275c45909d61f3c9c889f50a4516c637484df239a16c42dfd247138516c632980d9006616c2275c45912d613aa0aec81f10b61ffc34e841d0dd2565c0078e3710aa473413883d318b2324c2df815c82b709c442e875504be181420e869d0ad6003c40f885b0ffe1bac374870b092e4de40ad830f0936565c269878f0f42073471b8855239a07bc313827107a61a144fb8c5715b259b40fe95891e9527de313861f0f160f4c341867d09da0f5c28d846313ee27cc571843d0886132cb0d839101725c8a3c5c6252d0907be1e98c59192613b40aecc1318e5056e12f841d0f42070c40f9605056a07bc3c5916927d5003e12f8605083a1a7442e87550ad60da43d08033103e216c3ff8855239a1c2c13883d3056a1b14374849726f2070c57085d90c4227ec639850d02ba056c0074ae18d3a097c40f885b0ffe107442e87550c0a1b142b586e909be134c2eb96cf06da38dc42a91cd1022207413883d30d0619f42c2838315c2194c62c84c718e6146c6094ae1903e1b1420e885d103a16141c1858710b61ffc34e86e909a6097c3aa91f92c0a1e8442a877d07a60ad4341867d2abe033406c80d7234231642668ae102460cbc0ce45d78d8a4bb2138c5d704e21e3e20e825f267621743aa92012f0d175e138841d07a6097c35d8be1240220348e68c792c8a056455442dba4021d5442684db245a19dc9604271883a0f4c12f86bb0d3a09c463c8605280a0f4c35d827118f22ba42fc85ef0c1e107440f825f0d3a0d9c2eb82db08e6577433645d786ce31e4190925310be13fcb7285f90c1e11ccadc427195d217e4307841d04be1aec34e82710f1e598c23985d72e3e0d9cadcc4092b7210322ebc3d30d76175c60b571f8c0a5016a02933aacc714a48b2c515225d1e3e1388ae90bf217bc8b284650c1e1af4340867f2cc619b4473971e84e31e3cb42846515d217e4307841d07a6207c12f869d0d0219fc138860505b64cec428885d10aa211c3aa91cd1c6e15ac9ce8367081a520c92d851b14e3056453842718f1e5a14232848d15d217e42f7860f083a0f4c40f86bb0d0219fcbca94e10cda578c113851b18ba) (ReplayFast.packedGroup 6 0x4e4067852323c2245c3af876b16ca027c574c00528d52b865d485992d552b6e38083c724e92b66080953a953b1bfc5d485991c112a261e385ca94e355f4501c3c3090927feb4e88b893f74ecc62049f7878a115a4facb311656166459649c3954e2a542cc8a9c935713bc9e2496b96662aa40888c4692432a74553859f154524461e192088b1318048dc4183a3da46b42c4409b8136060a483d1912755241683e912b0a62448a47fd0af21d20d1c83e48fb807200dc01d8f451cae05dc81e48c5af122112442c6c30d46565c99794e4909f565c37648338a2a4362418d419229d202e24791408fbf182434f859f299e4aea3e6c5c30b8a01f23dac4810a8e5c220b4c7cd0092013c0b487b51222202c3ef8463087d202e40587b5122201240b4804f11fe10fc2a685470096207e7818fdb031a41f2405c80b124223ec0b4806100ce105422684812249206634f8ba290171f340b487b512220124027923f0fbf23fc3ebd125222e106478347cd82d21ed44888547225d1f168f686c08f8718e4027804907ae478a0b4c16912221ed62698905121a123496188848f4f0f34a52479b8c5e5e3a3c9c63d0dae5a423c7c6b325a51e1e949908082d3150c29d806300ce134c0b488ff0a36241c486848f0f0e1b0431f96910da214023c5c3d1260105a62a0853b0f16150c0278019002e0124269878f0f86061c0b48eb48f1f0634838841920e51e2e027804900963f3c7e984191d451e1e3668019002e0124025851f02d2243449792570c521e1c8cc882b10d21f8c98a4787831e062c7ca478587720f0c21e433d8d3e180431186c30f0a1e1c19e833f29791e1e3c2869f0c02188c361876f281a587c43547858c021a7cb32956c8efb19040fe838f274103d614780f52d611dc62db9698858f0ca49bf879b058d1b96025804f09a11af637082b10d351aee36d929e8d6f12947ef45dd8156184404545d98bf2179cb9645d7960a459a2dfd0cd1ebe126c86a45b186465a9a286c3270a1916ae36d851d0e8514369bd871a89db0f44bbc92b1084113ae0bb8e6489bf062477344dd855221aa253c3b70731125e365919888c318f422dc1fb27fd0fbe06f82a487d30fbc2ea83e888af15842af85cc88a3180438c43d38ab6181c1e685dc871f164c2c883612c250e2e7e0836d831a3b8a1b4d1cd226a142c28485d90cee4662138c28f16a509b630492fe84bf0224015417fa682142a0aeca2f064e2eca092c00f007600e417040f5a86a0d52007c2b50d3a097c40f815d02fe1b1c24584d7024a1c3c007860526764de442e885b10aa1d543ec87e30ffe47341b6849d093e1bb4374836901ea04ec2cc92470916129c9ce838b02b21ed2007c81f04be1aec138800f0b4e2eaa007c2710d7605fc40f815d0d8e1a7426b86e9109e13fc42287d1108e46d442681250916003c33e91df0a1206540c3819304da14d4b67929f16b509b635d817f024a207c0ae84d70916003c12f838f10761b045608bab0c7a0a3c1364271824a207c0bf815d04be4c3cbc3800f0cfa1a0434e86bb0d6e207c0ae817f024a18dc8ea895904e2135c24586c729c216543748847236a1f5c1e983cb0a0d0f4e31b976508e6183c34e95dd06ce1272138c4d709461b1cb6784cf0a4a44ac288860f2ef647c41eb84650b2a4fec3748441108a0e0c3e89406824b003c092863d04e2207c0bf815d0d7619f42288c0329625b3cb87880507a629f2228c67d001e049440f817f02ba097c31e97112349049640f817f02ba135c12f86bb08a25b3c092979118dd04960ae8451103e05fcb67825f0d7616642eb812514f91146138800f0d7619f42288457253e300a22bc81f02ba1b1c34e817f09ae097c2cc86e9108e1d249d74451a53e2ff2138c81f02fe057426b848b0d8e003c12f869d172e1144b678271269a115c3f187ff094e1ba4a6483830b2a5adcbc3976118d5115e5cb825f0c0a1a7456d445189ae5e421e9c1a527a509b631987910f9209b49cc81e507064ffa1c7c62b2b7907be1eb976283cf3b7c7de818d20a1070e2ff85a7071d05760bf800f04be1a740f3833907a605740e197971569070e1e9817f02ba097c34e9797038607bcb67800f16e25d545c141c382ba18cc40f81c307a5080e022820282bb07bcb6781e7001e0ce41e9815d0cfa4a7c5a6415d801e19f4baa929f16ae19f4007817f2f0a187c94f881f04be1a742d3815d2da22b320aec5a7091a4cec8d0885d10b6217c147875510221f643ff84ff118a13ac0ae43d387a6003c0f796cf0d762dec28e93330d81107631e978487a7003c40f81ef2d9e097c35e86b70d7616645bd851d2eaa0f4a0f3c67d001e07bcb6787430a3a2dc412f841d001e207c0bf81ef2d9e19f43a1851d22aa20ec4ac956f0d3a5e5c5658bf303ce2fc220ec00f03de5b3c33e87430a3a1aec5bd44178d8a52ea1b6c36d0b5615aa0f7c25f103e07bc0bf91a510be13fc26d92d687ab18dc8ed41ef972e05fc007881f04be1aec15a869d07aa181499d92b503de216a1eac3d516b62dec290870887ab136c2978a890fe507be26d848d0fb212741b6849f0ffe4bcc302933b29ce214442a8139100620c48e692ab273a141c06b969301e61764089876b0f4e116c2d38655069e1bba0bfc41716c6580c12f881f16c24cec42f84ff10aa473442e881d03de)) (q (ReplayFast.packedGroup 6 0x8a42f486970bc21a040d489f705c6090433642d3860a15845f98b4d062611141698a052b5a1e22502cbb3060a2fcc5a68445059e073418784550ac2370450286c117ce2ec23c4c55f0ac217344fb83c70be217842068def1982375c4528b52888b0c145f98b4d0626115414985f10be6157c2f0856104aa11142e683c10cca10343c44b658c0a2d92452c8a519f51e265d98b9f169230c45b74445852617cc2f0825505362d341828445056a11546ba8d8b1bca4fac0df87810f1207ac60882ef06623732608c6890d2e0cec1864b4d860a17cc2f091dd243524be18282930bc224bc5a64bf3860a0c542f085f32a56486a5f3d4990f412d4e1f28bc6969b0c64a474b2ba3ba0b3c12b4b2582a658a254ec5f30bc2095246dc1e304a90c1646d830529f9280667f8cc9031a346a4fac21d03fd0d2668a81871a750c161a489d1060a1a0434b82dd22ba0af450b8b33064e371247ad24119c50c1614983490609236e46d89d1028e58a246dc8db05261a242f486970bc219b407588f515220c2247ac5e10bd219a433683c50d12157c2b0868111ea08740aa87010b9923d62f4855f0bc215843368669078a03ac10e948f0b990d26149834928265424545434985261a2434b8349043e0a6c8df8e0a8693280447a845505260d2411189f516990d266d78d9f06923702500c23f11ea115414981dd13ea2fcc0ee823f0bd2178422b83c50cd927d6545963508ad23d647a82930d121a0437f803b11b61a242f485e10d02170c2e281af0cda01f493089d091eb270c47a89f38a9a525a4e1c6890d021c0247ac2930d121a0437f866529f9115634486810b2a23d437f84548b37358c2b48d8288ab16541498a8b08aa2804502859b0abe115414988f5191e27cc37389c31b4927ce1498dbb138708fc182459b8abe1154149859511ea27440a5859b13860a8c90649c38bd217841e186668b370a84149445585262c94150856108aa325c149859511ea27cc5928a0111b627442cd85e90bc2199c5a9953d01da0514ada459b8ac2157c11f8a9d1b89115647a8b2513a215844f98a010d4e181446d82930c961a5c2af86810b362cac2978be708aa504c11f8241043e0b7c07c81452352485c03f89c3064e32c46dc9253240a0f94ae2445591ea2c944e8829308aa27d25f3c8f5164a274414981cd08aa07344fac5610abe27d415189c322ba068c54894fe88ab274434b86812c590c16344869705360a8412191bf08aa0c12595c599172223d459289d11656069c0a38d5e965703fc9254b25964a0a4a4f9c9f30b3227f2592c595151717842f4866891eb165414985e90bc223d433449e5834e2a2a47ac8f51402279414985950bc217a43338b2b164a3712595c23f1aee15a40d58dd6964b157c2b08a9d864e270a4f2c2930b2a17842f48667044a157c2b08565191227946f185831b1a0bb417981ff04ea373c68b819919b927962af89e713ca03b411286890d2e1a3c2b08681076e48340b28c1b252128162af8327152923d6145830f14020a4c2f0831511ea017c50248f58d121a5c2af88f513ce482c192832f2462494a502c2930b2a17a42f08667241e03b47bd4a018b2a0a4c34485e90abe17842b08681192228145008c990b32327433386691eee1bfc90780ed1b1d274634486970ac21594183883528291fbe6848d4088ab17cc2f093ed04a911162f985e104aa0a6c15091be862f0f1c9c34293953a157c2b08c13052614bc18b85c719be4ba437d86e3062a54ac1cf83c507760f046b689d11aee37e46f78de31bae011c94c8cfb027a126c9138b190fd61fbc0e7879523c2115422249d1862e304c2af856125d20f042e383150df6337c2af8c371bf2375c24d9500862f304c4e88293153a1a2434083170dfa322c7044317862e1a242f485f10d2e1a3c2af85610d0227944f38c891c124a0427b84ef12c64a446298de30b060e1c6c68c0d237e11ac05b844093a3304454e498b99d2126c6ca42939826157c2b0898b0b8e4ba437d8c5d078a305c60985610abe262c2e3952b25d20f046b683bb073e0c543718c5d0df6165454e8c7f13a2320c59285ff0c4237e46bb8de3039e0034643943b10ba204432a82931656459c6af4b2b82820d1cadd8dcf094a0bbc68b498b953a157c2b0898b18fe548c641498b98262a747048be725022a742b0855f191632245f383151656279c4f2952b1aee134c0068c9128761aac42d87d913163dec2798c532a2e122cb5282bb093d262e2af898b27ea357a645cbe72a5635dc2b495111bad305e8b3952c98271a242af85610d02304c2e38cdf182e317438083c71916324e0dc952e991715842af85c70d121a0438094fd0a86381262ec55f0ac2316603a80730b9530e62af85632b51305e2b0855f1826171c344868115b5304e54e86890d021bfc608d6ab17cf15845f34bf3aa2635725f3cbe70b4e165c64b4be78abe15848608c8e974f19446d04b9781c657325a9c6970d020b842af85611c1235dc6d98cfb058227d25a6cd9328d12b866e28db30696357a54eca9d169a2cbc2af8c8b0ac2324c18a8ae0969b0ad454e8aa30346357c4c59174966315240da4a9d8abe1a242b08681153a171c66f8b310e012a762af8c8b0ac2324c344868115392cc61e385cb2a5e01cc0d84b2d8be2157c2f08563077a103c1bf409f8c0a) (q (ReplayFast.packedGroup 6 0x3152640c1ab0d121a043818dd71bfe2f9c2f485e102ee315633383728fa706ac6a38dd71bfe2f9c5f9855f185635bc07b87d31b5631544738ddc98ab08540d58177019e375c5b2c0470abe158c1bf83e3122d1f4e0d58dd71bfe2f9c6158d6f01ee05dc097852f019e00bc34486810e06351c5f9803d0d2a15842988da90dce08545278d871bb6011ca1f875100ba1d7c3b387d31b12135467b953319a6019c03d8ad9190213345b28c549b1317a42f8942d09ce342c251804b15b211042924d879b1e375a527c1ab02ee375c6ff8be7019e54e45278083005e157c2b1943f0ebe30440504d6f8356033c0178d471bae37fc5f3855f0ac654cc1bf88e700f20f8ca139539010605b4050875f1ade50fc6ee85311bb535be6b782152a69335623b8c5c98370284040808319aa306c698421b8bd217cc2b08565043607fc8bb82ed01da4c626c2cca9185a32ba6b7c215041e36a46168d6e94bf296452f8387148934ce699816b19e9360e699816f1b7935b6043829b017532b606a80cf195935760a081331a19356602380451b09302e19a8c0a9a8f050409f8daa9a13035ca984c818d121a5c2b0856503fe0a041834c399bee55146f04c1187c60dfa5facc970d121a5c18641ab83562fd46af4c0f845245fa5facdd719ba3564a3e445599022e42182c5e90abe17842b085c7060a19b21bdc667164106ae6eb85e90abe15842b18455035610548c4837b2a660dfcad49511077a303c5fa94e125020dca607cded08323782526ca1713410dee2b084152312353c20c8c10835711541bd8dd70356157c2b18dd72b5202b42f485f11b1e11046f085e90abe17842b08a4c949f157c4738dda86f711540568dd70bd217c42af85e10ac20e0c1bd8c39035611046f68a4d949e303c5264cf78abe158c1bf8de907c610140408cb6965b157c2b08b2c982306ac6a84b2d8cca49d21bdc38308aa02b42f485f1089211041bd8dd72a220e0c2af8563182256a45964c119aa60e0c34486951a0213342528a46965b1584527855f149a1a243408d5d16a6166452982f30e050dee2f883830bd202b4224844108aa375c5968dff0d1217a434a855f0ac654442028c3906f6003452a91cb0a7e131c39f92811492291c149880b14a52cb66eb84550be20e0c2f480ad089211045968c112a2256cc3448695098e35b49c18a46982317c42f0840f1b112cb66eb83830be217a405684490882223401e928918221a2405686950d02223434b803d0d1e4a3c0a3855f0ac654ccad49511148a01d45969563098e291c6fa84d70dfa294a608c3830d121a54a8880f9099a291c9c18c110a7e472ca994c119be612946874c0f8b2e199c5284bed81c6304222acdd7181e2fb422a93751aa9302e30286a72389115668d8041015a1a242f485f10abe158c3408ca7005e115406381752a2235546a48d5317ce363c502906f1aa211046a7837f2b52351c381841907c635740a186e718152fb660780ad1bae17a42f88d091b0654445f38d8f0882364c67b95331ad2361c297853f2706358c5f64d8780ea33b25d3ce09174e37ba67bcdd71b06361cad98cf702e232f26c9cd8f2a221a2434a95b3098d363e2af88e69b0f375c6c1953300ea01e4ab18d369a1334246eb4d5980f254ca684c0e32c6654ca608c1550361303e6078d591822375c6848dfc9823375c6088d83965a54ca608c0ad1bae17a42f8856117ce110c8c48c111ac737ac20c8dde9823375ca88856123121a5434484c71ada4e0c5f6852f17eb157c6eb856323960df25f6cdd717ce54445f68c1117ea0c9c6b14d6d828e4eea6b1c5e90abe17842b08bef17e22fd430286a70e3221743aa856b0b2a165c2cc866725022ea26accc0f1ab134262af8563011210149b295a484bf012c080825e981f375c6af953300ea01e4ab18dfe9817157c2b08c0f1816165c2ce934499ff03eca9980790235331e34486951963012c02784cc993701249c44c9987fe1462640c55f0ac23202331c6630375306e0248c1a894f15842b184a684bf15942b1803704bd325e10c8275237d324630394aa991f10541c44c8b84ee4bc2644c0dd22e9321e34b8681047e0b7ca0947a58f4a1cd2641c0c901aa333a4fbc21d13ed284e2cc8a12986f30dc0c38189198d2b6e344855f0ac21a0456d86fe98ff01dc0d84c5381ba573261bcd010326332a60dc0390aca158c04780fb0055305e0aa922e982705dc6544329945e0ca45d94c118abe158c340930d06fd2d965b28dda96a72d4c6a74bf397e60ecc1d88de697e74ff46fb4be78abe158ca934b659bda160c6c34b539a86160c6ae4a17942e38225a6c6050d4e571499d4a8b894a56ea50bcd8d0b06378a502c2d11429271e7048dd70ad235da3f7c7ef1ab9262e3568b64925f262c6cd48f599f6271c69e4293801a0a4a3c4cd6913a1115647a817702da3382222c22913ed0c16113845685270a4c5d942d380ea11c40554293860a0a4c22a82d32a821114114940302ba3712222c5e90bc211141128668888b500c0ae8dc086270cbc90542d386261114169829304862a2a222c2d308aa0a4c2f486970bc21a046e08325064e285c17182410cd10c4e182822905a60a4c2f485e1062611144fb82430cd911161898305062a0cb2189c30505a60a4c189844501ca24ba222c3052a5617cc2f082528627) (ReplayFast.packedGroup 6 0x50a46aa40578142002434a86971aa2033406c8ccb1a8a021c02a8241021601640508d41192e350c0df8057018a0ad40f693ea80b328544e84055806e15942b18c9a80133304068834906fe0fac0d584a70012365c68380d11b3612940508d45018a33b406880c7199e0314000836719d224bc52c8171013a348c1b88415259d00264e883491982031c05080c50012325c8b38cca801327441f5812f06fe06ac25383490142015402c8057018a000420891671aa6350c5a98d4f06b212941c687730f6e0024aae441193a20d2405080c522ce34020d5c6890d2a06ac26643eb8692330406880d3014203146a88d9922ce27421bfc349018a499c0508d5e86933304050834906fe15342a38d5486ff034c6f743499982034c344869506921334265851b02b637ba1a4ccc101420d241bf841108520fac680854b1a1d10a66a9854b1be5104600083670be21784208854b1abd0fae29780d1018e028402a80590002157c2b08389199635146a7812f192e0d642528b53071a2f2462887b306de1fa427143898a9637fa1bfccc101a602846a88de90a7e37aa1a4ccc1018e034c2b08563094e0e7466984371bd506ae1db842882270534ab140a1819e03240898d7b193e028465181ab030e32920d5d5f5197902860678113014235ec0978cbf0192327c64b8cab035632d42c1837f00922b641a4437f8002157c2b0803b13a615a46544349819e044c05080c9193e35ec652818b196609dcb068cbc8227028406b80c50226342412180871b724fdc1a08dc883db51d43c041138192044c66e41ab8856056a089c1132bda57d46fe4113810e028408991e882b715842b195d08227021c21780a1018a044c69b412f878a2cb2089c18b017609dc6e540f786b20e22050c0d5190632b406b8d9910fe3672040c75d0ece2ba4050407f87464782000cdd72a22375c2af85632b52375c6ff855f0ac635c4000400787d609046f24001800201fc10485a3035602040d58007000201fc10785a30402084c089812f05e603da097cd4b047e304c67241138be617845958d6481ef15842b281ff05da06ac07b8d6b031e340a07bc23f2a56056c1b9408181ee0fac68281871a4206340c78ccd0102360207bc2f307d60bcc6f2823f1afe0d041778d8080ff00042d181ab0be6178403f91dd059e37042d78257068237341778d150692063466d808181be322a03fc1ab1bca0bb41798dcd031e3452003c0010b4606ac616814f1bca509c1798349185a3794179820f1a06061c68f40018b4606ac0008007029e509c69881871ad23432003c0011b0e37742d186e70356375c6ff8be71bce035c6fb8bf30abe158ca948cf3006250fc3a8875f0ece0dfc1f18405022632e2000cdd71bfe2f9c0d5864f035600042d18dd71bfe2f9c5f98d870dce01fc0a0855f0ac603dc018875100ba1d743b387ab06fe375c6ff8be71b0e06ac2988ddb025e14bc0a0803d0d121a541f18405196e05dc52780a1010200140038cd328d6012456c84d5099a323c29240f78356000429885a31bae37fc5f38bf31b0e1b9c0a0830f0abe158c07b8d71029e0dfc67b8703196e0f8c3a8875d0f1100066eb855f0ac630446eb8dff17ce06ac3278dff1bae2f9c5f985a300fe361c00086e70356050418784590fa61c0c660875100ba1d743dc878903da33bc6e98d2c83db2f9c3f88c2d029e54cc67b942700ea01ec22f84191a3e332432586511a46325c1528d2104ba07b23f8c41519e2338422f84190ca233149688ce88fa74dd46eb44599bfe375c5f38bf30b46361c37381ab0282157c2b180310ea21d743b381131ae23302089c5a30356375c344868102ee02840028113056a54cc37e8a9e80031b9c0d58141061e375c5f3803d0abe158ca99837f00ce01e42028d7b0e061d4402e875d0f7211646ed8cb70f1233dc6978177014202040008cd3094a2b64685478982da566a381c031006600bc6c28ca08dcf35641798ad48c9f03146848d7b010e569203fcdd70abe239c0d58dd71bfe2f9c6f680d7185605045f9855f0ac6378402385af197e00bc3e9875100ba1d743dc953306fe01d41f180a10102116403f942f19b516be6eb93751bfd168e6eb8dff0abe158c3c4864f0b4635c465f45a39bae37fc3c4864f0d121a0438181ab1a8e2f9c5f9855f0ac60dfc47383e3080a32d465c8cb7195e011c373853101ae2e4428787f11ad232840188c550b4616ba3f8ccb5008e32e43448695099a328c25289a52b751e2634485f30d2e17842b085650f12084c10a820f041236446b38d7d047e321c6b4917a8f1336bc108820d1b3e35d43c48c868c9f06ac6a38dd71bfe2f9c5f9864f0fa606ac0678dd70abe158c1bf88e707c6378402389168fa706ac6eb817702da33e467f8d3a8c9f06ac6eb864f0fa605dc0b68ceb19fe34923e9cdd71bfe2f9c32781ab019e351c5f98d8f16ca369a327c7d30356033c01786890d021c0c6a38dd71bfe2f9c5f9855f0ac632043278cf32a660dfc473807907c63774a13943f1a621d7c0b68c1a8c9f06ac067802f1bae157c3738c5502da05ec4738b9117ce157c2b1953306fe01e41f1850f19ee16bc0238ad51ad233ba2d7c55f0ac201744be87b90fe2117c22c864f16aa16bc6368c9518864ad25aacb550b2e1aa49d68c6499ef33c4a138d2e98ab375c5f385e90bc2)))) (q (q (ReplayFast.packedGroup 6 0x27622c5cf371c9a05c47f744e38c021c72268c1931f51129e29d873e89333b2c7d5843983263fda219c1a720a110ae7f48ebf1f3d0fbe354860125690ed635a935686b720ec496433f9c363cbc0b68f1a852b0c447aa4283922a028c494427d908a12643ad427593fa263c035806d11e20c7c4ff8311117201ac034803903624132126c6ad258107f61cb84d083eb11345d24183ab2e2e8a051c6b92d5d024e00782ab2e0d014e116861b24910146026804b0d321a2c1864003800638c404980451f66519430e86110c2e00fc7ee8051076e0ed47ea82831299014604986170c2218740208ea528ca0d6c7e580511faa03842534051a8ca01147d980930c22185c01f8fdd0c3a000c718828307ca2532001c0030126010475280451f66519458f842b1faa187412686110c2e3eb401f8fdd050609f44ed403f843a0eec2c585ca80070cfc0498003049e38c2001c0451f6607d40fe85c900823a941408fc704ea3edc12e946500060144029803f068e0d0c7d48fbb01ba054c0c1807d22e60edc1da8fdd1faa028c141829483070114023887b030621e21dac3b7076a3f541f28fca867f01147d980411d4a0a047e382751f6e0cfc7df427d8ad23f2c1da835a81270104752809301ba3ea406f8fb7008a3ecc13e82ed069e3eea13ec0411d4a024c06e8fa901be3edc1a38fc68127010475280451f6651946898d1104fa024c21c886485070fbc3288fb6812702fc01180210122024c8be968f072d09f60208ea5008a3ecca328d131a2209f41418433017911662158459017e16341ed80910bf50fbe32580451f660104752827504320fba253c42b0901116607083b7085655541cb4429a90e1db4ab24417866a2b0a1a4d1e726660e6a16dd3e7001e55fa0e1c7110659016602c81c3145e105c515800f14162874510848d062222120e1ca1d00b2003c50582db038628a402c8a230d3a1acc35c8a2b144a565c51083492972286220ec1a72695070e0e18a2b082f01643598a2d001e282c192832d10650ae69da86c0838701640078a0b0386286c50e82b9144a1ae416dc32d145a0c9441942b980b2565c0078a0b0622288c34e86810cfe17fc2d382db0dde28644269481102258ec50341c3943a003c505831100b2288c34e95970386289435c97931459070e2ff85a72cae5d5a02cc00f14161a7415c8a2b0622070c3618059082e28b435c8a1d144a107450f851b143628843cd9703298220fc50c91f90dd628a430c84730d821654a5b441d8d860c44b188845226a1f449d891ed25fa281cb7a86c0882f0ae451583eb038510461bf8a1c80b30ae451581c300b228b41f5ca1d0d860dfe9968a2080b30dfc50f82b91456070c361800f14160c4434e86830cfa1ae402c8a1d144a0fac37691f90dd6134c36085950b4e131c2658a2911ce457446482f31ea90fae36194c086ff0ae451581c30d86003c5058311143a5304b18437187d6287215cc00f0d660cb40078a0b0d6628b41928a1d057228bc1b88a1b06fe146c50f83eb985e28821bfc00f14161acc516832521b50dc635a8a25001e282c3598a2d064a0ae451794ef24a50ae635a8a250d6628b43028a1d0d3a19f494f8a21275a286a0e1ca2f0cfa070c8ea97550c6e288428f8a1f14360ae450e8a250dc6003c98786bf14320164306837123450ae6363848f0e1e003c50586b9065a28b450e8325248e135c6e182b90fed070e0078a0b062228bc34e867d1452070c51286b9145a2874a1d885b0ffe5a04b1886c1083a287a0e1ca29001e282c34e85a70ace0c443718a2f0cfa1afc94f8a1b144218941bf851d143e1b1c25581c30d821df4503437f801e282c188869d0cfa4ccc39f86c10c8a1b140e18a0686e35d94121976680b301643598a2b0d7228945108a1d2b2e288c2898349891a1c3c2ad800f14160d245178371143e1b1c15c880525ad0dc6956979f14350d2624686c32362120c9978a2914362114ba7977a80b31acc5158a1d0d7228942878a21143201649878dd1143e1fec28d851d10da286c3cd8a2e80b3287435c8a250a1e28641b787210d6628ac341867d069201641b8837f18c2131a1b8ca1d144a28641b785990b4e1b0451486352dfe441a02cc3490e421acc5158a1d0d72289434e84d306e2151c02c85990b4e1b04a5b8a2886e3134c1a486b31456287435c8a250cfa288c2678371145e1b0c89985990d824ed450d848314410dc699994b323ce1b04514841714350d263598a2b143a1ae4512869d0d0619f42ca837f069228bc361837109a60f1c02c8e1500ee052c37485cd09a221141c991352e2a286a1b8c6b90b2a0dfc50e800f0d0619f426384cb11ce0dc21c4c60729e50dfe3598a2b143a1ae4512869d143e122c26b92c11432143c267912c86e345749814349a66652cc2e341ed8362155a02cc50f1442499450c4057a1f21064878400980ae00241c481b500ad002602b800903da0164062917483db00041b385f10bc21024ac58de9019a335a04ec2bd114a2c445878b1510162c5a02cc9d100ae002401b80c500b2021c00694170176145434485e90be217842b085630a9214fcb3c843d2c660e6202cd50b199e03346cc40578142031402b80591aa2033406c8ccb1a8a322c5fa40598012015c05095ed1aa9015e00480a11a36015c02a8c3680af015c0508009003e) (ReplayFast.packedGroup 6 0x3db214ac0a300da01bc163828f06b6247c30687271256003c2e686350cda0994035892d052a5d54b00435b8a72000448f850f0ab6028c388826500220054036806f0c1a5d241f0892b0b2a17341ad863512a6263c4b489c10bf6181c9008633079a1c3c11587588a73143c051806d00de15a41ad85cd0a72116630686370cd10d6e051801500de52c431e86d72666147429e83952616183433642c7814601b4037835b0a1e1164163860d0ad218dc334866d2eba17322b4c26512a60dbc4c742c780da01bc2e882c70a7326141b7894a88b300f4850435b814601ac01e806d06b6183415b8727001e0c7c84f9097062223741b788e086b7099400a806d00de174416389f9215a16644f496b729624ccc28e8394858f169c85942b78a1e493213ec27d126d09962b48dfb0e66116414783330ad2014c034806d056e0a94163863104ca00dc01d861b2cbe095419088d9050608ac2f788830a7217fc36086d504d21e8c1aa835b06a115a622c85690e660994a4982828ad30adc3998ba906662a1c15b8ba90e660a3c16380a313be014c034806d054a00ec01e85ff10d62044bb9963a8a7317fc199863123ca467439a4459923e0ade39982b708b2024cb2f828b124a2364361833306224ec4437874d0dce0d4222cc2b700be114630684238d661ca215bc2b7058f099449442b786560adc163429580da01ac18f8039007a249446c829512050b1e1908733058e0a2c49288d90d860c44199920727b50b1e306892b0b2a0b1a1adc039033e0d3c47d82c11e9d0b1e3998265124a0a0c46c86c30d420c4446286ea856f0cac306871106421ccc01b803b00de1accbc182c70d82236444186c906664ec4433886d10de46d427f874d0daa0adc14582550bde0d6c1a981ad121e5d24481890b248e23f21adc28b0cda1124187834f0e02134ca338539121d0ade39986c9276221bc3a6886704ca0a0c35783330aba1e941a8819f11f60adc481883d12150b1e31a85b7246e1b44928877129d608dc37e917d0a8e108c1f8973884db014c034806d06560a94b2f426584da1d742d186010c46240c386832104ca0f5c48585b311f909962d1826d0eba188c386832108a22174408835b0c021ccc2be8915120618740298069006e00ec01e840d0892194c32b85950b4e165c14589252356095436a85610bee17bc44185910b1e044422c877304ca4c7c33b8679263a15a41634773807200ec01e8e8b0ad23a3a386c61d0c0200dc01d803d04a20964145840d0892576cb98457d8e1a23621adc26d06b61ad4492826d0b461b0c30087330eba188c2be8321066e4c7a2bec03d0c2a00ec2be8595006e094414591a08ebb1a7435486a706b625ea381c2a504a909b63ae83330b4609b43b987032f5226223b6c8670e925cc2381c77d04da1dcc2d186010c46253c361876f263e219c190876d0e051df62d1977510aa44d454347738d3e1aa44c4426d8b4637ec13688dd16e61db6a6d85a284db37ec3b688670e925dd4470826d11211db654385a28ebb168c02988c3118e1d6ebba864f8c9e2152386c5a30c02188c0298dfb01260c8448189250d5248cc361931e8cab18d43b845a38b46240a2d9c6a927591636305858c8b47168c2d989250caa1c3404946558e66195419292428e67014c45f470d80a60c8445f86558d86014c9198c8d27b516ce38a805f8c22017a2d1c053119e18c4a6386a92de222b22c6c03b007a16ca1dac6a926a109f6443811111b9014e13e8dfb00a50d6e01d803d0c2a15fa029c58d076a488c48f85a3061e24a446c85ff06b6188c11689030d5a00e401b803b007a186c029825506420a2c3ad870d11061ccc088886b1e8a3dcc40885690ca91d6e90387388e1b0d6c36486790c46240c197888312324f643cc91f68b470d6c2d1882f0c9f44d4bd745a38bfe0d6c13e86d5045a240c01b803b0c9e168c32a828b04aa18744a89201101a47346e889be8c9f08b413e835b006e00ec30d8255252e0a2c2ca86548b1b0ed499d922310aa44d4302835b0b1a47b438689e92392193a386d7af06b5193e48186ad13725e5c32746558c461952373c323110516be3069782876b245413e803b007a0ed22d1c5950b2e168a2c6c35b10ba2154408913523da16342d78623150e0cbc11691f68b5f09f491e891e8b1b0d6c4cf922323ae27a215dc60b0af909f63ae86e70eb601b403792230b5e09f430e8617129616342e88c310b3250dc4f4427da44616bc1ad86e7045a1d743ad869f0d861c34036806f24920c8413e858d0ba2494c42a9135286e47b44f4427d80d600e401d803d00da15f49ac8595063e23a41888f590dd636c485e9085057609f22d7c22d06b61b9c3ad86230c0216bc92483212b8516be911835b0dce1d6c34f806d00de185c2e8967706b61b9c3ad85af06791d763ad86e706b600ec01e9223130a0cf42ca85a72d0e25ea3adc6e713121aa401b803b045a488c5d486010eb65dd438c894f064253e23adc6e724462ea4300835b0c4608b442e8855102244d48f68a8713da0cbc8fb46e7924a24a405186e711b20c44036806b063e00e403789151206488c48f85d11106169c0888f568dcf1b9c4944721866a3daa381c09311b9128615d84a08dcf0cac04946bf84e60c22338c3250ce1193e91189648b5f167ca1b89d28b4750dc4f7458da446)) (q (ReplayFast.packedGroup 6 0x53423cfc0110f3d15e600885788fa300449ca47b7802250623d5c011242d1e96008921c82cb00440b247a38022457a3ccc01127e51e5e008928c8f13004442c478180224a3a3bec01124d11dce0088f7a8ee300444b1475d802248623acc01110591cce00891c68e1b00448d94703802246a2015c011005501f6008807c8d7b18c435e46ef89de153a0ffc6450c7a07fa375d29d033206447d546e78da65e022c7c00f0b1d01fe023807e8103033c04042038066080a0d0c5ff03411b1e35697968d7b1b2c415467f8d524ad233cc691014d0e3e2f6838e8cbb159435e464d8d464e122fbc6ad269117663158c088b47181c99042bf8d3e2e82079c0f3057d03de1d080f680d30f7c034459781be4fda2c9c4912e5d0b7600782dc85c7003c17142df801e0b7a001c0430005047633f86810d0619f408e4591829e0544382458f855651022c6c60f2ecd161619b973a8afb1c3c326457382b22dd22b5c011078e089c48d4569801e15ca03fc0d700fd14e683f90eb03223c1a255d05f068a42d223fcfdb03263c0a219c1891d4510a60c38fda87c306440cc8fa286eb050409f86ec86873f4420c8fd4863f3744a56920085f35dec8f884650c1e0f5c31c85630ac20004ad3836708825b049b58d6c85c30044bbd91f1044e119431c83d724b610f4af180df077645cc34086950d12115c27a926109950b6e17c869a837f06fc21442c5887610d42fd42bf82e60afa15dc00f05c10ade0a4955928490abe3e58838850700448c591d084eb4a1406080bd090a11fc048863b2bcd09b6008959484cb0d641d08374846b0ea401a80d7027e1d420fac0ab048e022a0e3c5850fda106a0dcc0110d161bf4aea82292671057e18193a7060d049634f86a9184902fe1d483b121e502e6018802f1c2d029e0a882da8147189440887c9089a4c9204fc45325464734400974a81273d940bb8e6c80df01bc833834320a101be1a790b680db187411880a704a901ae00782af05c501a611a80b90131017e30d825104ae071c0f14053802201f40b282270dfd00f600880ed22be059437f403b8c1616f4afc4039860e20d4184403782e25592016c6a925ba5892008c053117e0cc401e801126b224540af80930642494c430874d11060aac9be81248027217438e401180a601a40368011054a028c00940158bf21032008c01111b1004e196965e8023099402f827500be01b4035831f02be249419286ab00da01bc18880110ace1814929885d10b61d543cb87ff002616542e686eb0f4215ac37786790d8e073c1d582c50936494c430874d006e00b4731933322aa0cbc1a9817728e6027c7de804710ee130c85f401380220c4401d803d1035004601d803d00220aec48a40118622014c034801100da01bc0dc9755002623342e694b1017e4b9c4b0401380723d6401e90bd00d6004c00a806f0b1a14041cc90c3093604b4991896e83735b3c188806b00d206e4219415f814624a202fc05f01470044009815f00d601a405181b9121e220c48581a52d91028e388826500a6004400a826d0d66575c141855b01461834bc181f5056e0a4c46a89530ad22704303870f0a7235e44b483e10c6612ac22491590456197449544aba9d612aa29cc28304da575c13282b712a627040fa86ad0b2a480440a87dd2d8a27fc9a444ab84ca014c0348011002a00f403780bf12d20e5c02b86d50551015e02b8eee855314ec6e886fd0ff2165415442b784da028c306978308a2575c3888011002a1b3cb048637253e14f41f0866d001a330a0fac26d01461834bc186b304ca014c463898f12e61b3cb0486372eaa4a7c29c853d0cce25bc4ab897f0b2a1b3431984aa81470a0c13695d70d66028c1328069002a01b403781f5131e24dc4c286cf253e14e44ab848112fe0e5c2e5844d0b2e26ac887838712dd07d6132892d050609b4aeb86b30146014c036806f0d9e4a7c29c85cb0dfa134c15b81f511864bcc46542b792624bcc4ad41f580da028c037826d0d661b3c29c85cb00d2575c94f8481050600f431982b7127626e44da836f03e914e694f8013002a01bc31e933322aa147424a839506b745bc17b8592856f123413686cf0506575c35980a300da01bc2e586fd1356134c979894b127256fc4a2428384da575c051826500a601ac034806d00de4834466897b12861b3c4d8929f12c20a0c4ec8295889a2e72141c0a304ca01b4035806900de483413686cf253e25844bd89b100a6233435996090c1a5d54b84853d133653ac0ce838713a509f600794a284db09b438a828284db028c029806b00d201b4037826d11a221f413e85d1056e0a5446142b780a609f446788cb118e169c2ff8039007a58f4bbe836f02e23dc213ec05304ca235446586a1056e230ca5c88c684db099413e89fd137a09b415b894f13120b1e35694b884db09f44588039007a262413688eb02220a54bc6894e852b186c0298069006e00ec036850f0bb21c0a13ec26500a601ac034803900da01bc14a82a5056e5b1418f82c712a624dc46e827d2eaa0c4428096d912710b1e036806b00a60a54b62831f00d20a94132803d00de0b1c45c889111025d541b783110a0242e444c42c780a60a54b62806900da0a9416389032d8a1a84a5c826504e90b1e132897306de09d44b9806b007200f4037975511ca14044ca811109ae) (q (ReplayFast.packedGroup 6 0x24560c68ed892273bec0c68fd6922304fc0998f0e921f167c63d490b9db6411c0c4900092070a2c4819286921340ac83b81871fad240e1a693e291ef04e447b47939d0e3c5c0c68f0a83d7173c3c9807c837b06f40f549019d6606347c848fd80823a8247dcfe1031a3c2247bc13d02623e92478c13302823c42475d081069a43723b3c0e7090d08d63b382348c2f185c35a915091d312944d048e582aa567a470c3a91bb1237e389852691bb17842f8840c91b339340ba8fee91a342341029098919f0854b504837867e05ec41b480990ce05648da85088fbb05cc0ba8e16867f391c19f47ad9f1a3fa40c68eae8ec71d8c0cb818b032a3a623b1c42b0312061c74e42db89620b6a268c76309a2061c75247639fe61344764400b834e068c5074005a456126c002800b0ec5086e224821b21dd0b9e0da95d7295e1b3c359871111ae14fc2a5854923aa4b243a193330e021bf42f4917509ca01d407180dd05ce316417781632dba1a6c9488567266a1f5c59a88d9119e234440487dd07ca1eb473c48d9a1fa447c7be8fd70f5a444246bc6b32a3523568918e8107ca4412468cef12046064c7e648cf9cfa0f9487f48cd841a084484148cb9d2a3ca40c98f149193123c97297788af31ad42bc48c789de4842462c6b1279d1cde36887369187154c2a788bf82a603ac13648b9845a157c30b85fa859b003c16648b78c824e8207dc0fb101d1fc602487f0916317c42f48440915f5214a6f4115894a03c408a48ad82aa13f21efc6a307bd13460c484d091573aac7f1818d1f15228e35686b1142122768318f6702d6406a44cc12324ae061c0c68eb4912f14c48154891a02a405c1f28e38911f037c03e488b9daa288a181c04b009a0c0a443c8010a6922168e486c09107013410e807c91033e140b5907e90fb06949cf81592cd61ff243dc6d10e0121d69f392e290374abc289446b82fa05ec79d446788d6119c03e44eb89d63924829817d1e6113ae2758179103521cea3191248897114c2258a5090e32a1451c844d149521667358f6102ee416a427d0012056194481c44ed870e13b2426c36f1e65059eac0958302cd141e28383cf2cfa142241ec27f250a17ea170c2e105f25cca275c4eb1eb520e600783150dfd20d635992ae906352549de47758052009424a4369866a16c40ac83690ee920b61558315057520ae351884e90373cc40bd8e1c902b01e49af48099fae0f9471947dd9c560f947be47db844608a415d47d3816e0a64ba147c1a8162c9c3588c348f7b183431b86668ddb0374aa746e981a656aa1bac0d70dda1ba41ba93468ec756741f287628f63157c35a869a8f435bf43184777863e4ca497947398d6a1bfa39bc6b30b6e48dca759691252e1bf41e18157007918c643693cb0e6a1b0454388090e6e1ce436586310eee48f43d046318c622aec5598abf23f62af23d0cb7923922d623bbcb5723922dda36fc5df0e7d0f7e26d969a842f085cb4641fb8dbe18fcb4891c307264ed40fd821d098e1a443cb83df266e111c1e280e1012201f4432946f21ca1854ad744c7a76a470c10e81fb07261b7c31f96910fa6131cba3812b02961ccc3f884468e9f1c3cbbb456f805e00cc01a80311e8638642028f4087d316f433341df8baa141a0c2c3cf2601004e1f48777002606120c0c6d309de49ea009c6c10f62077c00989d711561f0419387a08027077c0c0862b0e9e165400994e10c6e15bc364971510d61d543e087bd11451f0601980350c0a206a0c0c033006a06042b786c90c521ef45a688a28f7b0c9c8ec456f806600d445b89e3064e1814353856f0f43458c9294181806600d401894af1116257c19386050d4e15bc0c0877910291d3e20a8033006a1d3c3d086050d4e15bc418880d064e1f8445b88432eaa225a3d0c84d13c51d3e01986c92e2a21ac3aa87a111460c9c3a740138026250430286a7105620543ee88351269077e0ef83270f79077e3de801303be20b42de87c10fb621d2416c7db13051f0635a879f29c2204c30f87db12da263436691d88f7b1ad445588710b7a1e7c40988b7111e30bc44b41df929221cc01d85bd10b221ec0ef87708f771b3c38047b192021aa441a931b2e61004e3858609079e20b441e87bd0f761efc3e087b110ba20e441580130c42572ca1d871d04560c844bc949d11bd004e304883d0f7a1ec4415882d00260c9419388ab12f2237c2de875690ef039c240418587d20614193889c830b22741f48971005e00c443b81a3030921de3bd886127791dde1f48777115d1f6e35488350fb2216c9de4777864e00c44dd81810eee1f644c386a91069168e2ca85d880271824009883c87d3249c49189010c361acc39495d72d8a24240178033006a23dc46b85a30d62244c43b88350c061f6c48e87bf007616f41f4823f2e4121ee23d82a30cdd21e6aa1868690ef00bc01a83ed262220d242cc6d524f51f9631483870fc921364af89d72eaa26642ec89ae8aeb15d481e483f8b7a55a241ec02f006a0fb241ac48d2d0520ce36596ea906318149299163105520be9b991ef24e5004e3df8012905b1aa424696830fb61efc01780350c120fb2415c033006a206e353856e90170c9457548058d9a0e1c31583d1091e470420d421ba2160f9473b40118022086a3f8c01112211f3600887cc8fdb004441847d38022) (ReplayFast.packedGroup 6 0x1cc18b861504ad22b620585430a7610ca41ac413077e24ec1ec837d131e0cb2205c40b078613f40ab84cf0c9607ac456883527a122b6205864b22b6280c2179575078613f40ab88ad115722ac0f3c1e7093110e671684391f41283e0b58179202526c682f8ff702e63cfa48ec61d15b1102e41d840a906b1c4c56d94810a49102e8ad9267099e1b3ca2b864b054a102cad186f9123a27ba205d4570c96456c15289b1099e07ac389840b141e20d435986190e4e14941fb864315b308f42fd4a0f8c96456ca2b82a524ce133c367971d0a2a283a205d4570c96456c15289b1099e1b3c0f587130816186494b85250c860f5c432840d28361102205d4570c96456c15281eb22b614944d785150c860f5c1e3840b07b652fa525ca4b216526be28a89d69357266442789ab02d626ba1a2d047068a426256ad0bd11c240224ddc9bb211524c68368e55208e3fdc49888e08f031a0434b86950f01280661b8a00953341f40b590348e070124a4180870e05293e0b581771c89292e8458583214928e62ef9744942322b417383c70a2314444eb49fd85e21bfa1a0c05300ca0a920f5ca110a76147c4fe81eb20fa436481a834d0682062485790e912063c0a508c513099e192c8ad89bf0d9e515c4fe971d28c2283e38989d71362522421449ff8d661caa4fec54326c5257e76b8fb503263ff223fc47f2069240e13b91bc8697240c9439047069642624adc95f12b6416248ec7dd05de24724fcc0e500a527be4cc884f030e242448c86511fc127b60b7816b1ec527a60c78ff71f560654833418f93d2407c0c78f9893d3062c98449e39076030213ec06700c6140a0f5c1eb04fa14ec267435ba2aa1b5c1ad49df93be3d3a0f5c27d03d6192c2d4c97900f616a20f5c64b04fa278c267854312f201ec32589d7078e07ac0a5842893c70f0c2a08815902a140a4efcf870ca23df24dec1891dd109f613e86cf137a054429d8a0509fa4bbc28c49bd84fa1b3c38989bc93b3003c16886fe93af448c8578651226126f66ff80a684fb26f42a1853b04fa1accbc185e10fba10a2497cec1125e06240c38e9e93a7266442781891df5270642781891db526e624c881793723ae40c68f9884fb26f429d85430a3e09f4214883b102d09f64de84f90a76150c28f86cf0e26192c13e873d0866558417e9559004e040cac687b1065a20e43ed831684fb26f427c85432c2e17a4215955904f926f6325945722b616a428988d726c6192c8ad89bf28ae26f24dfc3c3090d26f64d884292ac2041413e426b851e09aa4d8c64b0ac2157c5448ba6920326c44dc890083cf0d3c0f349bb808a0e5472e90a121323d3c800820711c126e60c481871d4d22ae45589b90312061c74d49b99d76064c7cd49b581be014a214c42920f926c67d18ec303263fb24d7cf4f0ca23e1a48cc919200110a6214903492df41dc7be816b2055226634d82f105ee1edc37f8065270d10ce4b788990866495a4a5c94b20f926ae427899902d63df24d2c5bb00f9267e7a7816b2001266e7bc8e7b02e240a24ccd171208d263e0f0882c92af39bc4ab898e932b147ca6949579cde063c4ab498f9f4e066476340158bce00524c4d51113050f6e209802307b64d524afc95f1cd205b4807498791060a04077495f82de257a4b0c9611e4e05dc721498582d605dc71d49838bc217c4204497f85560b7a381c6970d2a1c0a4bdc1731fe125c60bb83b891fb010c47e45c98b92541203dc07b12e125e603a80710a0125ce1e385cf12e301dc280496f91323e520ffd5fb27a214020e2c1c503fd25b67db81871ffd25a6501840c92cb0914661494ba4c63c8c0b68e24906f05c40df47dd8296252a19fc837067e1f74b5c8f1692c70c94516496182d605b4714400b8582002a4afc17b1c7d256e72781751fe1255e71781771e25254ea928d549163074c4584805900a0c9c4a8c3251415253e11c82470bf525365dd8c07177611345e9494b8e2604b436d94849293571c05549459eba05ac8054911928a244479c4945ac9e05ec0bc8e249223592c72748718b4e167c5ea42618c96098209dc91102750ee632588710896113c518439b9e7a394c0b88ff484c3098454c424b87720e6a11dc23b0495250e0b88e4a92834f44afd850286c31c4cb3096b706c245f249dc61d081d24e615582ba84fb09f419648058d822dec5ad8805170d24de023804500823b3a496d2d5078e24b21cac031006a00bc70f42fb85f607241ca48fd808e23f209dc13b1e1a04d4796492b8e6610f23d6c43f077224aa05fc3a3017d10ae3d6842a926b179c99349318422081481f470382161c0a497ceb1031a3e3a496c5cf0b8e088cb59492b8c86110c493c43f07ba0e623b1c043124d10ae21587631d5206647c44929830e063c80e4911827224421cac5650d350d861b08394924f011c0228fae8433013410c807c924b3b8476e4923a08e3b6c0c68fb89233411c0c38fb88dd71bac7749067031a3f223c9c9190f25247e7c9818f2031243e4878b90923b17a43a0413b827604e40988f9c9237368c6d0869a8ec31dac3b095aa911f01244474919923206240c38e8492333c340c98e888f5b1d8c3d68191031e3a5a1d8c3b1224e0e9c88843b187620e8c88c4917922e246406980cd1c19246672580c71d85245e06780d70192383a41cc6d51071)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d41e188150d7621da0fac1eb00f62b520f5c0db0296030403d87130c9647d4964812d0bbe17a4bc1948b0a2213dc43b89d681b7192c06080db00f607d40f5840707ee09bc99983ff27e21eb412583e301ca293c12082a50ade080411382250276515c29788fd062e0ec42d443418b5225ba0f5c0c101b607ac325807b01ca02ac1238239011a573c0ff41eb80f6036c32580c103d601ec96485df018207d406d8243084614620faca4f00f60d040fa8a9915d10b360d1907e83eb0d0406080db01ca293c03d8713059a479c321868903e90b3603d82cc84df4b1413795ce859b192c4f182cc8683030406d864b00f6293c8fa8243282e4b2c07282a5044a249483f421fa82e10e20f5c4f92596039415282250681036e52780c10c9623ec10f81eb00f64ccc389864b11ca505caff80db27e2479ca69827f0d1251e4a0e897313dd087e47d8adb15d255e4574807b23ce1a243218adb0786030447d8a4f043e4ccc389948310a52ba60608a4f282e207a56dc07b11f62b5652782cc953355e416641eb87fe07aa429c853015523ee03d91f501821b3ca0b92c90bd2293c389864b15322b6456a88fb01121bd485d4ad987fe1f7256ac07b23ea0304a0b8a4f1371267e4cf9046953301ec8974a4f97da03021a0c6cf259613dc1a0821914231a141844915a346133a39cc32d04920aea2d4c7d72c6e035c0668eca89a30f0c2a69458843f51740738554818301ec32580c10e72087c0a586db0e7e479c28083bf1229087e32580c10b52087c32580c100f64ccc4b984d1099e25e42a38a110d764b3c4f74a118182133c2a388e58c9601ec999897311f5134603d80c10e72192c9998973043e23942aa847508c65d0426892b3250a02f4962827f2b9e008c30c8a1106951346268926f209d2846196861d0eae59724f1c3c317311ce632580c10b521ce24ddc903258a46f24c7c83d10c91ce639c896d80f6513240ac3c310291ce632580c10e720f0c4bc84808e73239435d8739018225e44f148e58182133a39cc21f018201ec999864b0f5a092c39c814b2ae6583ca1c82ef072a0bf449b89731332277c09c829113a51ce603d93330182192c4b9821f11f50b362aa84ce843f03040aa89790361024e049905e83d70f0c2a38814838b546c19640c181824b64367807b259217a406091f50e26192c0e28915062a20b4166835f0e710776389814b2b21071606081c5047e20b20e2c6cf00f64b2406081c50c964ccc2ef85ef09ee003c12a82cf03ba07842e586fe838b144c0f540c192da01ec32591f52592071448a8835077e23942f792cb27a20304a7c821f111e26160b184388e73543ca10873892db01ec96485ef0bbe095c060c64b00f647d496481c5122a25b4060915b2bae0cb2060d1f52596030248ac5ed0bbe28e4206854712291346268904492db01ec41a864b23ea4b240e288e512d3058c4dc4915a2b6280a41ac6cf0e26052c0968027020a040c41a48e58bda177c48a915b11ca25a248ac5490a9a513a0e2c1630389232e0bd81791c551f762a3847c89a324547db43ad875a0e9c87a41c580f647d432581c50d6613443ee88cb09ee2e64a78493183123c12489c13911b704fc7ac48cb8fba01ec965864b28ae456c15247dd80f647d40e286b30dea4b2428884f909ee134435a85ef0bbe4b2c32585170aaa1204959843300e604b401288da8a23192c23e851089a3071437a81552c5201ec8fa957b142215244eb429193760d3c1488e6315aa3d620e2c96d130a152403d92c90bd24b2c367864b038a0d0406f87dd0873134481b41c580f64b2c4b681c5140e26142a492c90bd21f741478912838b25b44c2854900f64b242f492cb0d9e192c0e2834101be1f744658a4f087107164b689850a8e152449d807b26661b8c00992c90bd217bc2ef91f5049626ac37d8255281e088c0e287dd0ec604ec93689311e7d26164b684f700f64b242f785df23ea192c4c2898f0aaa12040768256931f01ec8fa92cb27be4b242f487dd08fd0d0627c84f70681261603d92c90bbe5e0c1964971a06a3e0c0b88e8092db01ec8fa915b259217a496581eb0a320b9c3ee8943818226e249dc93b1e3e26147f6493b927626140b68e209277250c79a41eba2b601ec8fa926703d5244e4b6904483d7192c23e81ea92171c4c39e809487170e2c82f407b82c601ea1f0c3b921c60f8477c48fb933223ec4918651062d20d63d8950e8f0f055c27e440b82ee397218bc91320ed07ae83e8e81224625c47c1407b83d6102c2a0853b00f60c5c39d87131312029a18bc40b00f6054429d85410a86147c0f583170f0e505cb0784128f0f562421543178e261b3cb0b85e9014d01ee41a897900f6102c28f8317282e15042a1864b137255840a5958310760f1cafd878713a6194448548998ca243f241ac40b09f213dc0f586cf0a3e14ec2a085430e26192c1ed88352ac25564013801f020656343d8837d2c82260cb0b8059113120d62058543062e147ca0b89b887b72a647c1431783d6102c2a0853b08260efc28f831707b625e405e8834915b104c30c92fb081e0f641be48358a02052c456431783d6102c2a0853b08260d9c00083bf062e55843ee80270d6a0df218bc40b03d6150429d944f2c2e575c20983bf0a3e150c1ed931728e2192c41a88ad1206030c05e89ef0502) (ReplayFast.packedGroup 6 0xf1c05985cb0dea13d436982c900de012c25884b7097201f428a938f0e221b7c34d81c9036e02a403680c301dd01be03480a50c960f1c05985cb05921bd437d8105123212b4259806f0a2a1c448c0813b0a5218f41ad40b38da6029437a80b3097212dc258822300e6019416480690a2a1c44a4582db0d360ac4036870d100a101406a80bd0a7102ce16480b302c606364dc82010a2902ce4b482c90da602940c6806902c6087411186fb1212041425980b31e7e414472a8ff7208220dc81e418d8bd6145209dc2f72385035621f83d7087a51ec32392db2b5102ce08282230ade0874039818f0166100cad48023017602f413f825b058902ce3b1813b052101a630a80a50dea0b240348405049215fa034c615014a16d42e086f50df613d436983c70592192c03484b1097202e42c980b30fe2058c05ac5150e22447439540b389ea012c03e80ef0a2a1c4439580b5016501a605285c109ea192c03487f102c6205c0c64069814a0f1c2da806901aa0f8c37d8163006f00dc48c81a7069e222c80440d58da61b9caa983dd0e26009c0fe4069814a170437d84f500d21fc4491816303cd01a61eb80a5255a18541f186f50df61b4c164840d06ee058c28a8711014e00dc4dc818f020a012403440b389621b4c16d872b0cba02cc0488649050502e625b80d4806f04ec05c9077208e3cfc8288e551fee3eac374821100861d7c470876920da00dc2ba425b9a7e061c68c40d58e6e1d0a052c1630c9603541e182c928b6029412d957d14e21414031814b075a121c1fc8303255a14543888723087210ac034c4ad00d10eb61e18487072b10c41fe85150e22520443240db8a260b2206ac0a52afa499c0b1878e814b06d406d84b720fe192c16484d101b612e425b86d3014a26fc23e80e1088e194494b8518814b192c27982c909a2516c06d84b9096e1b4c40a84a307c60fe488b8767226642c41d6821301aa011c1ca943f0e8e1d443af87b30f2a208473a80a51ee520861ac944507191d9e2588139122633f437c942489a31d9c06dc1630c96036c4cc818d820a1ed424c40db859213cc325878f01b6061c0c68eb909a203843da8431090e24a469c83fd131d036e3258f990312036c3da8ea6902b27649f34805896212e41b2872a8fbf4b3c4c247b5885e1342209c101101d0b5616a841285930b240da87df100a26bc3da8e14900b192c97d966713ad1f7e16483c3036a14143dac1572db51e3e4f78767896e0c5a39bc6d90e260b6a345c60d0e6d02060bb80808cf322c42624627827223c22c9c3d92e2d07be31c81ee87bb1a2c33c430387ba164a141c303050509a63138268807b0f0c01e4761a61a1ed2373c1512305071e31581c683071a8c0c144af8c421f7a1f9cf0320fa062481a42c98ec21bec1f982c9135d0fce7008dff0c9613cc25794590ece44bc1f9842d123912be6ff84f52552192c25792ad08fa1d8438986f90df61b4c27988ff13fa12b424891951472138416781c4895f3804257912e8ca30bac37344af8ec213d495496e30df20adc217881e85931d8432886d30ec21be43c797830bca177ca8e871109e6192c257869b05920712257c4ad095e52323d6d271216107f629481fc8f0b0ee44804761a18a06d43b090ae80d30cec03487ec8ec30d3c83e44178662105a005cdad1aaa33d40058d728e57012c25887ec8dbf1b4c25897048ca31bec4eb45eb8e22029a223c5eb0bea111a2d4c48d049914467ba902502e239da281c67d2dbd0d160378345213913460708a02898b17c42f48442880f1bfc94b800f06590ec6884889921410d060698760862f449441090b085ab4bec1df88ad2d690a5e8908e7f07ca4402137c333155901ee438807a8403505c9f8958b07ae5cda0ffc299052e01f20fac1f503fe3ce40b78f2283ff07d40bc897a83eb3d7c82c816b201d07ae8198f7f02d641ea0eecdbf02de34d20dfce911c2205c475a4105a0fe036e81b81871fbd030683e8e8102da40d2035c96d00d501ee5ed8bd680d701ec03580db2b0a562406089bb08710306060806b02a25804325807b266625cc06d95852b1227ba06dc0c100d625e406d41038e561cb433e86de81b705440d840c180f64b2403585e90d9e1c4c053406b80f6513441d864b020607fc325807b2666030403580db149e040c4b9957310762c7c56c8104820701ac06080db029601ec5279439025a009c16a801f2ae620ec58f864b15b24ccc12587130d9e4b242f4948b03ba1be417e8937020a03941218241054a500410094570a5e0164ab38102820b266442789d3138219444984103876226c41a08a0f11b501ae03d80db1076052c0df81eb00d6190c1eb84c50f0a4b34281406b80f6036c06081f5287255cc0a5812d02060bf432581bf266607ac2698243122a090403582ef12821554224810483eb040c06d80c101ca052c0d841eb837e040c06d80c100f64ccc269864b0d9e4e2c8fa92c92ae6090c2ef85e90e5a077417e800f0df2090441a964108921344082c80507b604120dfc0c10206039406d814b183204b2082d087211e42d47b281bf2025040e06d814b020658040f5807b0206036c0a586db0e7e583cb20410383d6036c0a580c100f61c4c32586cf23ea4b2409685df0bd2009c0828103290a5e0c3d886f92a1e59042688739069507ae060864b03d6)) (q (ReplayFast.packedGroup 6 0x2d405c84f509e607241738163048a1c9c289911d0e2610ac21c918102d20b6a14ec1d10e2602d43698037014e53dc121851502c6252c51441d183a202d427a84f329ee0a8414d82a301aa223c19d8167009610aa0c6c29d053e01f206ac2a1054601f205ac2f7016a582425b86d312b218dc27a86110cd219b437a85c5292e242c3f889b8816b02d401b8b8e816b0bdc05a86b30e2613d436980d50c6e25643068737012a11642e286370c1a19b43f882e7034e126206ac2f7016a0b9c01b8b8302c65b2c51440b585ee1c4c27a86d3006e02d45b486372c12184425b86690cda1bd42e294970fe202544dc40b585ee13d419084d306b618dc308866d016a112406a40b5ab26134c0b4818d01690d9630285b286b70c842698c3f006e2eaa1acc1a726550c0e2f285ed0cd90bde0e8832106ee0bdc181835b16c50c0e5b08b6d04b60d9217bc37703a213d41ac860d071a0bdc4d6839106062fe21c8c163082a14a40da888b14e6068c7f942f7a46e123419a82f72dd605a41818b50871b07441bb835906b7183491b84d305ee45221acc38d16fa134c1c8835906b50e461e8833529522e4a1c6c4d3071a069c19a8b870a6a13fc339438d89a60e340d383350fce1e845a3438da3e2598a1bbcb6f03a20ddc1c685af0a2647c45ae438d972a069c5c484d30fe50dde1908b951712134c61f84d32d3d036e30680da860718e4181866886cb2d845a591fb23e21b0459b919b23d90d6e190848d17261aa49d5885b0fb212741b3878317162cf21acd1f116a10c0e23687cc85ef1b2436042c9a8f619b2148c31b00f90a0e483924683df0e440f7425ba36e453438d41d184b607443698711014e00dcb628b69036a0a0c5428c5f06d22c8a141c1a71e7e28a40888af884ff4cbc400425b83a200dc6428c7318822a8c190887d2d8a27ea0e8c0370a2a06d40e881b52dce2a120fec3331579063630780dbaede19b423b87cc81ab4a949d540b596822e1a01bc0b501b600041b38037047e035412188dc81ab157c2b0864b1bde035412d96aa81ab37bc00083670d12157c2b086810c9613cc27a81c924ea19e44e3894c816b00dc06d823f13e604bc00083670abe158470489c71abe02d448781ad01a902d6097855f0ac21a0405a818d009e059650b89d481b707f495681fd02ca1c4406d80370c96134ca7b827f05060a4497d824306565204b5a93e711aa5b1c5218a3b236228fa141c03702ca1acc13f82450e4d09fe0fe81650e2200dc325827f05225204289427f82ca1c8c01b94f709e61b4c27a81c9050609fa0fec2f703fa0b2425a84b702ca1c4406d80370c96029ca7b830304860d6cabe8291048a08dc32285fb02c6555c1ac435b806e0c0c121816503fa12d4a7b8711014e0bdc25b80db09e613d435981c902c60d664a58784860700dc0b282f701b6090c16a42f782ca1c440fe82c902c600dc60b84b70c960bdcabe82910c8a2594aab89b885ef00dc0b281fd096a0b2428987110e4646042568163182e12dc27984f503920bdc4fe842a85ef0724113883b223a192c152806108560b6e39e896507b21eda164c52903f90b16bb6872683fb44bc13f864b006e0a440b2957d0e4a1c8ca7b871102c607f429c827ba4fe09ea0fec90303f90a469e895fb0a0909fe13f8165006e53dc39186d309ea13cc0e4853884ff00dc27a84f302ca1c8c36981c90e2253dc0b181fd83fa10e20f3c1e7081d072602489b482cb072401b827f22ca10ec21a851502c909fe0e4803729ee036c13f8283896e25a213fc43f0a2a12e440f425b921e114c03d41fd89760b6a0e4c515006e53dc06d9165096e12d4294824303fa1d04322944f237a07220fec5151206207a0f3c3d92cdd072628c8713014e255c1f0418f831643aa077c601239d036e01b864b0786517c47183d701b61c44077843112c903be32580370786238ca2f83d701b61c44077842d12c903be32580370786238ca2f83d701b604ec076818f078603bc0c68504831f01940279157054904eeb9b93d081b7036c325813b292e063c3da86ea831f192c01b83c311c604ec06d945f07ae063c2188e0712c9063ea4b86ea831b1b4c27a803c827727cc32580370786238c09d851502c60fca0b2ce0112c904ee13b869308620914aef40ef8d66141206dc0370786052c02580ed0f46059428284bb080d02d61e186890d0213d400886fe806f0b2401b8689016a2e9c1e180db0c96516c2af856113e638246608cfb1abe05dca8640db902a546206ac55f0ac2192c13096aa816b00dc32583c719be31746494037836a00da059cf6b1ce205c480f407780ee02960528195032e3a9a052ceb903323e6203bcee91f92064c80f403782c600da034c5e30bea103201bc0a5059200dc0348e150296063201bc0a5078e01a4a8c864b1c2a599c0ab814b00ee242401b84532d9d02a60d396ce80ef01a43258a71059255f44df83f9014a599c30a83c71c2a01dc2e7863f07ae14543888723047615fa037c35907420e32036c40b1e9d01a606d816300d213d403687f105920fe41f880a50dea01bc25884b906ca02d2037c0a50df601a427a806d0fe222aa036c163059201a41fc864b288e029403986f507e20ff41e3945b0a2a1c440368395137101b625c84b7100a01b4af7809880db109c048880480d3058c03480a50c96) (ReplayFast.packedGroup 6 0x10942c5967b2532047c50a8513004e007c09d85290db2149209dc07100f200341eb9481027602ec39e86430a421b5c1cc84408e7b0cec1a2458b884a022c8ae878f085e10b60b181b513711096045832d05a61c8c00681c3084a162cb3d88532c4208dc4b295e926ce1b64294442581160cb41698723001a070c2c584652cf6216439d852881170b4c196861b001a070c0b181b5011610941218249047a0804216858b080a51e4b6b88170e7a5b3c0d38446902f06d4294948122f20cec2e3816b135607f22c5c51305a510b61ff887681170cb430d800d0386022c212c163036a48ea169c32d001a070c0b181b505a610949f3929900f2030411e842d120a5b3a216d455085a1e3a212c163036a0f6a169c32d0386058c0da80c10c360034045c243047a214c127962101160b2421282d28a7314e440b858b1e7d1cae3958ebc90ef039c438842d2c8505ae8338f6b02d6407a438c3ff08f91736336866f0c6a17323b4c76911b205ec0b78e3c90b31494af2852882db412c0b68e5e90435b041eb916d02d11946410865090a718dc31c852889d30ebc90984e880bf458402f481f865a207a39bc50f0c32596a0c6c63b031a519a25dc4bb0e6d213e36984ef275120de36986b30846014c3804835a1923e1c160908890432084b9f8ff6904305bc0bd8e44903f16d429c4817941e05cc7fb48158126232c72a817d1e7d162e0b78f2882ef05dc2c5439b92c20e6a402c6d32baa13323f9c4ef24d51fc62f3921e87eb03941fa47678e22039400685dc87eb08e4b21435d87ea0d72313c6d3024d12ee3b381791fc9025625d809489bf189c26f424f847a093c2fd47998992013c3cc47e78cfa1a0c26547b7a2363de424d90f68f6b3e04894849b22051e3e25c9298806700c40198f2a89bf23dc26f81371e1905de0bb8e2302da3c820bbc17702d638f2374c6e90f1d1da682b8769201909e607282792c851e861d283ab21d907ee2b081fa8b7316e44d2478f928a41523c2d5251a911da60b68e668ecf3c640b78f2c8ec7285494c93e72a2a59ea3a1c22f0f2d1ba6374816f02f23c7a374cfed02e63cd22dac3230dd1164e2da85928e6f400c7a8816b20911cae746816b1d59049e94c811f27ce049a274c3af09d1133e2679078847308e4a3c43f78c6e183c38981f5067e0fdc0459429129e19b2374c32715f9198e33192468dcf4cbc443468b8c6a1a2a0e2c1c50205182e31c83d70e221144006896523e10fa630583e88dbf119c49546bf864e4f52355d6a31059103e239860f081d19ee14d863b2ec919ce3548b108cd71904b4c46638ff621b43cd45cb8d66172a0edc1db2c3519762ad93d68ca3417c736816d2025192600786488b7735a419f41f783ee16ecb1c464985221c0212dc32704b517d63cd918f27a917b636a93a5014e4b622f5c629106117963468700861b58bc18645e38da21904051c6030145172e0e289fe8b83122c33d45b58b6a05bc0b98f3c8b6b3c9c0bc8ff48b2740444f6905c8aff34cc6aa45759baa35222b7c63b0536588229ccf6520be05ac80942ad803e02ac06041d9865a0ab40ec82ba895712ac8654505910240da235c46b10b10ff61fe90d888d711ac72881791c4d0ee62f285ed0ccd075e1dc81d720c913d6b0492cb28a513ce30d93fa89bf189c47b8f3681e700c49ad80f289a3081c108908a897700041b388dc897301e4038848481b7036c7728fc50326406a06dc0db1d6a065475144b5896a136c26a8b1a896b2c3c26c8b14887b10f47f79061032a3e92256c8971fed1266439907e831f063c83f448781060214709440b890e102c33544878c72110c33585b7124d0ee60eb83b888ef538c36a86be88e31b54508870088db04dc09e81431e1d116622c818b09bd116680e81911d6d075e0eb89291f2d112e37b86f30d35111e7fb8ecb032e419a0ebc18b030e3f1a0e5c1d7039510f67e1891e88170eec21f44078e0a1c0435a94a6880300a401c43b99fe606547d4429f87720a7a1fed07d02f23e0a1f9d36914510fc6073941c87c301d4bb8438f8da20e3a0afc6d502bd07f60fe8bac87bb003ca1543ad8d521a9c3558b1285a70b4ca8343a1864647f21cac623234d0a4618e8290872311dc238807c871b08bc015437788ca57a4b6185ef047258820b4c63908ca05a48f8435b9f0a3a0c0bb907e812b01a4a3d809485ef240c959866c85b740dc74181711f090b26200866c853f112c51e429d853a3cec72881711fe50a7614e8f2502da389a14ec17702d6390213ac5e90bc20c14333424581c209d20e8c6372c41072688b91330b06425206dc19703323e5205ac60f0591014e0298061016a499c1224053839202d4a8e81c909e602d4a9985e90be2178434084f50da6144c0e8805301b5074627a80b50bc217c427995330a26198c01b93971abd072605a80010abe0c840e881c9053a273c4bb89cb0c0a0dbc49f87c312ba16cc4d6429d853a37fc05a400b836a002a14ec519016a0744279953309ea1b4c2f885e10d020a74029d36b00a50a762f485e10cd219b466a948e848b012c0248f6f1401074601b8b8f039302d428a81b5034e35520b4d5e10881059e7b7842a81ff123491a40b9834e0cd483240b583a21b4c05c8959016a13d4b0480ff096e4ab448184f305420a8c0b389b88173074414e86b30da6))) (q (q (ReplayFast.packedGroup 6 0x46002800b0d1215842b1868102ae1bec0d581c70a8e0f0c00880532f56074c01e88a91142069c5a941d3abda1bec06c8a9c838f001437d80d9001600041b385e90be2157c2f085610aca158c333815b00a6071cbd581d3151a2a3c50b8ba72c5e325c12195f3081a2eec6f741d3800237c46bb41ab800a06ac2a3805307861e1a0e3c6fb01b2002c0e341ab82b615842b1800500a65eac37d80d9001600041b3855f0356090c0e98a17138e2a320e3c00106ce157c4e38a808357001437d85e90bc2199c005800106ce157c5d38a85151e069c3f7415b83d20012097c285192e356206cc00106ce1a2434a868f0abe1a0411082cf05f500166ff800d000a1452050c0a11aa203646a24005938600140ad82030d121a0437e81c707e204bc114831d0f11056e00580010d12157c2f085610d0214f437e920f038e04bc9748149247211cc0d5815b270628d4535836f14b1080e34486810e020be4002814f038f112400586890abe17842b086810dfa483c2ca812f04524ba491c84730f5622a4663889b111a2224366838703870f340e340e7914e22541b78888800b1a2434087010f0a0012044cd7704063632002c52f000a4a042f4855f0bc2158417c825f01ce0904336808925d1039e073852f0d2e0b8c0e142f98dc614bc6af800111ea37e215dcd5d0f410a16023804119a109b600083a90756379a0e9c6890d1e013464b82f30f01073ea9491f2800b00046fc83ab00161b8c0008df91bde33ec0028cc08387002c3718001006a0d9c2af8df9114a357c6bb8cfb075604f4506889314ba02840e7897c81cf4e94073411b984e2fa461d85d91839039e006832c81134be41cf800b0dc600041b38df9114a378c67d81151a2d002e42980890016070c0e981c30016039c04484d110b2561408d41c38112002c0a880e70786134402984fc8017039c005817d0aea57b46de8d5502f233d208cc12f0dfd002e04484d101ce0f0c02981190f0e070c34b82490576002a08cc11909a2216407341d3ab0a05d2073c26d01ce20e40e9426d9c0a022426885e104da014c211851507f909b608c86890d02039c37f808909a2058c2ba8243050a19e413642858bd217cc34793f10e060bcc177828484db1a242f4852b282e1e3c3a040e79c0a039c04486fb09a200041b385f10bc209b420682f9106e014c28c85bb12a50be604480e702a20f1c26884fc84db02240a883c70df6134434485e90d2e157c2f085610d02074c22a84fd13f2014c33682dd0447088c54441d3a7ce0222073c0e70233058c92240e781121bec34b88770112074c37d84d10d2a178407384b7106e20a408c85151311046604483c70d1217a42f0868118fa562c4fc866d18ba5074055801f2ac22802073d5090112134400083670bd217cc2af85e10ac2515c544866d01ce260c2bf84452a8d039e2f480e705f21492073c7670a31022642986890d021c0404480e7062a0462073c9c30112039c502817481cf02240738a050237360c6aa40e78112053c34486810dfa039c006811a81cf0ffc0738c7d04d9046e34486810dfa08a40448c2d029e17846b48455140a046c00f873d01ca523c5008d4d13d10226429808890ef0aec12482de90a713440da40898112214c0e1857f01ce483c1fe86890d021bf43808229001a203c196831d2b05022642981c30afe00041b380890be2252434485e90d021bf40d78c5c90b3003464c485389a2003428a481780020d9c2f885e1081a145a3e8cd6319b113462688e048f43354c09b8d008f1f0bbc50044d18d0237fc344853b0e0213443c2d3a514291cf62f485f30bc219b462e884889a3058c2688575001a1cf22bac5751baa346c0b98ce28e7b37fc29d86d7a74a0cb21f8c6890bd2157c2b086810dfa156438083c5025e0fc4bb292e882eb54943c28ca702ea346a2ddc6890d0256146e9870089a3150c94086810d121c040a985450bd217848ba962909a1162e0a985e90bc258a40d884d18cda31720eec1dd01f6162c20984d101f60774045800f1ad20adc4bf458b82c616ea268cd611b8e05bc69f44558032018c08d41dd82c603ec22a87110a2a0772256c0e50472177222ac45502c6162a0eec1dd1aad115eacb8ab088ab03ec0b1865085a32e444e58599139903ee0da80fb001a03ec168851508aa097c6b4857e88ab35a40e142d181f60b4421244458486070a032c06700ca115a168c0fb0116111422a82d11abe272467d445581f62744222c0fb0bd21784334866d13ee1114a0a426f84de2d22195c3032ea106ee21a8639085e5784336414d875e1e8207dc45501160cac25680fb01c65bdc0dd814d05561ce207dc4ad09a203ec7008d690b17520c4dc40fb89a203ec25644d182c60f6a256c455036a058c060445581160cac28a444789a22342216c4470322062c75c42c98c6e0b220b6c16d200910962af85610b8e38246af81ad08a905f66a58ca71a9205f4671430d861a0c1a1b6d72b2e11070e65d8d548117058c0da808b038600342da8d271a9206b444542d3895a40c20e1c36d05a6070c100915d08590e660108017003e08c43e8436d8732022c0e1915d0b6a06d46e3905f1f82520c1b643998116058c0da851512b50b4e0b1808b036a19420e1c08b02c606d429c413b8c2218dcb2180e7035d022e196800d038606d416987230116) (ReplayFast.packedGroup 6 0x20443ff91cd11da2fac9c88c3d0c42167c40c82bf2d02592432983af0286081c0cd410b83460c9c36b905e812f025c407840c81df145c077810a850321141ba427da9d2463c35f425fa71a31a2085c557021609f412f8c27189a5b5463a425f84fa056412f828105265bb460e42938b420a163fd886d29d10a060ac8ba918b65c942b78ae484fb14b40dc812504fa04941408b8323e20a2c0d18327066a174c1aa42819e9a312a085c28102164ae2140c2811852313cb6a8c76850309d43fd885f0d7e2ec213ed73110aa44d4b9391d7189509e634f86a91889097e3118159072a3074a62939c8473188c3008327066a536438e40ef8002145c2ab852d01de183c1ab91f10c7253ac11c882081df145c2ab852d02c603bc0d1825e81df09e40778b83274a09ea077c0ef16d230bc5bb427984fa068c6b0827884fb05740b18159274a0cb4809427b8c9e09ca13cc001064e31cc27188610e9a5a24a408adc84eb05649ce85a1183d03be0ac80ee84e75cc4a1d867284db000431c85e70bf206ec220425f9fee094e0ac8b86841b08340e94235a7ca294a114c15926b908369b685728407135caf5810d02ed07de1b7838720d100e6012803883d31e4c24d892e83a705642d088ed0a160f3c5db41cf9fd63fb41f28e34838f056498288ec837313ec3fd93c2836731cc0ac81a31a3906ae0d18d5a83530a04184418594fa29040c28a6e832f46f406fc00101be09ea0bec163103d05ee05e843882eb1884b944115800204520b7c539048648ea0b2c0010de613920abd19f2ce504beb9886a90d3e298a08cc11908b23fcc0cb8ec8823311648324115848e09e2085cc9d2c9a311a073c0012b1d0366311862f14a1028634285e4813b000437b82b6811b0cbc2164089909e20da032c08d06b900d632081f6802309cc4c3400d8db61722005c683037100261e18760800f1ae44964005874a0452000cdff0002018c0038061036600140004007801a0004004800700150016663800500ca013c026804b0ac237e468b8a1711d2378a005c00500ca013c02586890d2a157c2b086e504fa4e0c4d3899d1342166470140078016000400b800728520042005c001000a157c2b088b51166229c454800b0d3e4cec362859909a6535a008c0090002001407d8f6f02e9002e663800500ca013c025855f0ac2226c45988a71152166461c400780120014000806500ce036407d80112a32002c0034011800a0194027804b0abe1584663952d132e0b4461c4009800a0004032804f009a012c34486950ac2002437280110a8e4e0c52640118002002434a86890dca018c03380050a02155a004c00500020194027804d00ce14ec29e827500222e9c01a81191c123714120800906e500d629e80050002019429d806704ea00445d3804f009a08fc08c4011998e0014032804f0096157c2b089a313ba27ac5098c388017001434b808b02fa09041714001800206d4000924b2d9d001e00285e90bc219a421280050bd217843348b208003000429e8e04800307a40068817000201540034001806a001c07185e90d1214fc39f82930d2a132c0088ecd000a00041b3869722ea0b7c0058c8701390046003853f172e004201ac035000d01560a3916a806b038c12191750015004634a868909961a5c2b0856302160154262839d27061f440008367114a2f8a004cd5f02f63302003c817002235a40088007006a274400380111d9a00142f485e10012199c5908d5f1b8a05bc69e4009800e004401a8a15056a157c2b28241057600242f9826d000a15842e3884b011100d62f985e1001630b41294011800e00d434b825f0aea0014050824105c6036418283bb025e00440ab40d9800a17a42f0837a8143001400085e90abe17842b0866d0b8e0dcc5d38df719f2126c5304035800e00d412080a10d2e090417181aa81431a5c1718009039e09b400285f30abe15842b285c70022212c15e8088806b001400083670bd2157c2f085610cda171c5d38035114a00142af856116cd00d600285610abe17a42f0866d0b8e23ac6cf4011800a06a2003c817000e28146b489d1001700142f4855f0bc2158433685c7174e54fc5d440078a2e058c12183e3039e09b4297800500020d9c2f4855f0bc2158433685c7174e2ea4a9f80d900160bcc0038011008a276c2cd8d8a802300142b0855f0bd2178433685c7174e0284000803500ba1ee422f8dee80171a5434b810b00aa2802002c00b00220012005c1c7198e013c0258005001600041b3889b2706059429f85451306039a0e3c005038e00464f980110406074c0b2420380222cc400241d3800a150c6fe41c7a502001400886890d0222fc380401180224a020b2c1b50009004634486810e02162c002c00500222b8208cc00106ce157c2b089c702c900160028119185a1bec005800106ce157c4e38a2482330c5408c80052826004437d81ab8bc21a04394800106ce157c6e28cfb1aee271c57a82c31651056e6178a60823300446af86810d121a5434b8dc5069a246a073c0010abe039a008c0111bfd00f65308a8f06de28f2008c00500a61a24340801102a228140ad803c80a713bc029403d89fa0f1c37f40118d121a0400881ab023200f20d5c03d00020d9c2f885e1048610340ad851282af00046af8def1aee33ec69e8db3041a08d4ab2403da9fa)) (q (ReplayFast.packedGroup 6 0x1acc3679609249e1e7c37e87bb02ca14f453a96ff0b2a0bbc336824d068e07a20b6c12300b6143c59d805b01b2058c07a87110a1e04ec0918b612eaa2dc40d181cf170a135c3b48177140a05b418896c515e5073ebaa8b710c1a18dc359868b0d9e52bc3cf86fd0d8251445a78b7f2dfe07da091c05b0a1e073c50c81cf00b61c4428780d901ea183409d86372eaa058c50e8a1f1ba21fdc3ec87e3041a28ac26b84a90406048c0c381930d7620ec21e82f71d89083602c86cf2c121e7c1548a248407135c817864d1c7a14f41f29026839f016c06c80f502c6073c287815903463fbcbaa8b3904be1acc34586cf295e1bf436085a31669073e02d87110a1e036407a813b02c6083430686372eaa143c0ac81a32c8a1fdc3fe87d90ef616c413c82031fe609cc29e879f2dfe073a13cd6c515e109ceb628afa841b5d54287815903463fcc29e851f0ade2d2c1068ab081eb09cc51082730a1e2cec0d182731706180c35d883b169e2ad422683312d8a2bcc19180f484e7143cb668a192d9a287451486bb1076286c14a8a0684bf2cdc5a284d71671036602d80d904be288402d80d904be143c138ca2f1432287489c8dd1046b1fec43693cb0e6a08d4515425fad9a143cb628b6115e6068c088832304be2e14188905f1e7e2814828425f8e221acc36a8b6116760fc493d914b109a2dfa11ac68b0d8103b60d183a081b3016c06c80ed2272016c2878a2114522a1c43391b5025f28646e88a1c81db03640b1833503465b2c5b08b8301da2e143b7886f0e9a5b149f48af281db1c4435993a50daa2bcc3b196ee81b328bcb668b8881031b0cb81405b80b600e429e94b502c6061401c805b0a7a0414040853d0db61cfc30f9333089228ac51686c1145218042cf94cf025d02069c58081274a0bbc06c408181da13d202dc08100b629f40c2c0390a7a0b32092c87924010366196834a810300e406c805b007214f422480810a2e0fe41ff8185024a29e452d8a7f14f61804311812f10ba215440891350cae52843b785950b3e169c53b8a750dba4e340938270824b00e429e805b0102145c1ff818507f20494370812702c648ea092c12508c6112411a825f17fe2ea419385f484bf0494b988855226a4f9415d423598e6301463b86010c4a5cc442e88110ca616542d3825e830b11bc23a844901de061453c8a7f0c0209cc42e8811294216540ddc7730e09061623a846f01de189c23187732ba61c143f981290b720e5c8d7923a8103016c01c853d0a2e118c1668a7914d2296c53f8a490c021aa499f929a80b700e406c81bb01022aa401c853d0a5e2a8431181850946145c1f183f908c611d423783ff14ca2954331805b057e2a920c2ca6f030a2e342318a54810300e404080d988e6145a040c1bb007214f429780d90a2e0f8c1fc846308ea11bc1ff83ef010208d453085891489020625186e30da603bc093805ba0fe44b47418f852606016c04087ea81b306ec01c851708c60fbc06c850b0f1609e21f7ca6714ae0fbc551450b948a30bc52341bb8072145c23a84630a7a0ffc1ad81591ad21f7c81b4001800206ea1ccc00107311426000946c895b000425642c980020b2227dc001104104ee000813a83bb00040ee43f580020fd2127c001049d13ce00085ec89cb0004279444b8002112a1bbc00106ed05a6000816889c700044a743dd80020f72268c00112391316000959088b30004b2144458002263a220c00112c908ee000823a885b000441e4427800222ba15bc001056d09160008244884b0004a1240a78002029a211c0010bb90ff600087ec87ef0004aa643f1800259ea1e1c00129010eee00096148753000494a439f800213921cec0012bd10e560008426820f000408342f180020bc21bdc00129090dd6000918686e70004a41435d8002512a1a6c00129110d1e00093fa863b000443240fd800203f2182c00123010be600085fa85a3000434d42bf81de189a13ec601294109c61a3977e837335a408240ef8da6192201cc039144200e4516803901de06e42ab851d143a1aa42468a1b10a2537492386c7108e17f430087f70ff61f6442f93ab144a09c451580592936287a138c6b50f3e1eec18a83f28373147c2ab40ef807228b401c851704e228742ab848d03724cb436480ef0c1e53ac36040ef81de036489c978a81df146c0774235891a45044288867046909e65368589148d09c601c8a2e8373450451540ef985e287a01cd6cd170e03bcb6685570a3a2d8401c8b852daa2dc201cc00101de1b3c28b96cd02c61c4c41d93a5065a00e45c18ab5064e09c4a4f40398c1e18dca75976507ee35a4272811f014200e2085c32727aa527c5d440ef81de068c12993b681df042c13c81b9024a03bc13e42bd82561e6213ec27d180253bcb7840efa42203ba0dcc1b90215026e04d96be85770c9c271885510c244d43a683352d121cd455a8885169d08e6bd3823917050a4e19a86c90bd509e607788c7274a05f46b49299023e285440284710b22009cafb42079842302c611419b82b21422085c10b2d9a31e20a1c60f29d5042e28b810b01de155c5c481430a3605640cd939d0ffa1fec3bf885f0a1a1afc60a85730cf62b9a0cdc159188a2fac35f919111d9050e13c864b2e6221548e68159273a09e41f1852f131a26446228c410c025cc442e885b10aa) (q (ReplayFast.packedGroup 6 0xec2de84730c1e03a43f880b52ab60952031c01b0076170c2de84730c1e079a028c01d003600ec2e185bd08e6183caeb960900a200e429f81e680a318dc00d86d5007616f4253858c803b0074026c06300c206c200ec063009a0074025801b0daa00ec2de84730c1e575c028806706121634ad484ef0dea0aac94c853b012a49f414e806480a3012400d8473122e1f0c0278019003a012c36a803b0b7a183caeb83e306ae192c29786e30df61bdc18a855707e256a404b84df081a057c1e584a30a3a1334028832f01ca05dc274893a81cb22d444f8895295222ea032c7c3009a012c36a803b0b7a165423981432bae0c2415380e4803701943e1804f0096006c36a803b08e60d5c2b7815b00ce155c0af851d099a0cec028415f8dee006400e849505e2493c296415b80ca1f0c0268019003a0124025801b0daa00ec2de859508e6050caeb835709de568c053950f06120a9c93e880f01ca056c29d843882b711ccb2081f504865d92072c8b5113622a44538895111a1a9c0ad40658076575c239801b0b8a019401c84ef00e20394bb286370c76050c0af403980721562032d5d70efa1dc401c401b8daa00ec2e185c501c619ec03297650c6e006c3b8807d0ee6051c050833b060d015e02b8e930936444a00dc0652eca00ec2de8473003a006c2a495a92c81006e00b801b08e601943f880e3007616f4aeb93a500ce540c196884880cb1b5401d85c30b8a0194090c75d00c658a2032c03b0cb6038c2e185c50b2a11cc0a195d706ae1a0c00786f50dee090c090806700fa12b40a384e306ee4a0c0328829039216d402c41c98b7e1b045af8b610bb22d2a033c04b009a11c201dc4730c1e5cf41dc81c9081e102401d8067003a0df412086b509c100eeb9e84730772072420780e500760a843b891750e0900eeb9e847307720724207860f081215640f6801d2a1e090401d41edae7a11cc0e4855909f213dc06a41c983921c140f6806302a6016a0f6c1c92e7a0a8c0f686d310261a0c0d88cb100b507b6b9e81c908e60a8cbbd83d50a5a07b20e4c53b09ee13e427784d308e6183c333863b2e7a5dec0a195d7068e039410c81c901aa26a4469896705ee27c20e4c5490a7613bc125800d08aa07247b78504868f152429d977b08e6050c277824b09ee183c333973d28f60d1c006801d009a11541be803b047e11ac0e4c1c911510d1e27c834710724a621a3d77b08e60f5427795d70c1e199c31d83470a9214ec27b84f92e7a0a747b780d4868f29bc5038aa914aa29f4a04833310650cfe32287408673191c3209188864713bc28e855285ef10540578387237a3bfc1258ef4857f13bc03542bb80b6154a123c24707e90ae607e88748553498426241858a7e14ec0c24295809649da10bc41f0f924dc20a8c151042e20b213dc053274908e619c962683bf14cc4038803102246d40ef96b0843f016c2ac41fd8d3e1b0cb7941b38daa1e0c3d8927b06be0de20d5c05b0aa1063e24686e6831b4c348d1850f2eca1ae4121858c82b7157436685c110850436118838c81eb28bc066c159171102fe3f8828680d319bcad187ac804f14ec02d4011831e40da006c18d00b613bc38a8163001a0c5419693e7002201ac0864011831a016c006831527ce1c5419686f902c6004436a84f909de14ec0ad8bad0e2652bc2628a29043e0cfa006c715031a016c28b801109f213dc27785470a76003419693e7004e01ac19d80f5049a12aa013c18d00b61c5429d854709de13dc27c80110a2e058c00693e7065a1b54371852f07e6056c5d694af26660d240098a2907c612ec19f86e9282e10143958041019a009c2c980bf08be1f3c467813f1e5e043c5b440278dea27e41a5400d8daa0034389833b0b1e4614355812d04920784013837d00d1003636a80a70019056e398815b1705003636a800f055620e414a84f3098a1f6c19d81d9266600320bec731082d00460c6805b09f213dc27785470a7620ec38a816300220c5419693e7021b043407ac715065a058c0fe853901ea2872008c1630e2a145c41d817d00220cb49f3810d8a7228ba008c83b0e2a05740b184d3055600440d5860116de1aa4bad871910b61f6424e849f06ce0434034873925b106ae0d98aa282fb058c0be8239143905f641d87150d5206ac9f381fd02fa03d689c80f504f507f638a817d055106ae41d87151072165400881ab0c4646846b0834f1b6906ae0d582a880231b5405386d5001e0aac41c829509e6131439c801082b707f45bb815b02b21af455e42a9954629b45308c2f14f106360c685b705521844a7542a98a8e06ee23d847903750a5636a800f098a4612008c0110611063602d853b2c1213e427b84ef0a8e1c5428b860f031a03540afc3570daa19bc2e286f50df6131419d815e84f30e1c464427389161f920fbc3b503ee181459f425f9852308c5e18b110c521b24304867083ef1aa41da871903ee2152126c32515fd083687390df09363da2101c56f07764a1490141f7a39a491c59a41e98c7e4cdca65839308b6124c39941cf9ba205b63fd886d150d048e15b870081eb188cbc540d98b2a167c15c405b80b6036407a97550c6e1834091816d14b629a40e78a7b09ae1b6c35d883b12b2292450382f71e01073e02d812302da296c06c80f52eaa29a4245850f146e183431b81630e22) (ReplayFast.packedGroup 6 0x67c080900103123b6c072842f01850396080900103123b6c0cf801f00fe42ac02580bd01c2030e8548531215e016cb67407f81be067c07280ef2162427484c95772ac212dc800801f01f20bf40c48f4f133e422c2238edb008a045c03f80c3107614ac29d90ae80ff00c46d1843b085e10dc21a90a9214a0e8c03f80f30ed6426cab2823b2105045e06280d7017a10bc85440ef81ca0bbc84e40e583164004abb90b081bf368c0a0813f026604e485590991f723d3c07c958905ea0bac08e84b105a102d63088398813342c429f90ae80c703c418582c1022d013e1a18ea48077006c01d804f00c62c2412683b4812f11ec0d7404f8076013c031d35300c502566e887f70fb24c1c16185f680c7018ca57801b101607da031d6090c6e1b3c93d854107d1013e01d800b0036013c59c80630f0616f441f95a1178219545ef838711f206745634063864a2f649298855239a09d4521404f80760c941da403b8016006c01d94af16e22bcc19286cf10762cec38f885d0f9224345a78ab50f3e0f3431980af16fe10844c58383070e1654ae0403b8d521c2c005801b06ae313cbad8bd1163a1824192871910ba216c3aa87d9007631c49c082a7036631a41b784a1273500ee5e88609138a2c7431a86d10af231a41b7931d14fd002e277800b0e0a013c0a9803b00c358a4337404f89de002c36988130d0632c410f803b89de1b4c00588130d0632c40dd400b8016006cbaa806317a216dc5e586290d922f0c51b803b012a2f3a01dc00b0036018c5e181810b860e0402785b70da613bc1ab86b30c1a16bc427805b073e1d648ba8adf0a7e5d2406e80610e0e00ec5dc40638016006c0c085c30702013c2db86d309de0d5c03180970d6618342d7884f00b60e7c3ac917515be14fcba480dd00c21c1c9d284c105de02645da80a1866a438204cc05714620da4580409780c6002c2db84ef0036145c032809717ba2f145df86c90905025e00d851709de0194031800b0b6e060404b809914761b1c518409984b60a4c5de4097976a096c519406380365d54005818117b2018c5f08605178e13bc28b8a4300ca2f0419385b280c7006cbaa800b178e06042e18381009e16dc36984ef06ae1acc30685af109e016c1cf875922ea2b7c29f974901ba01843838bc10077130402b400b803606042e18381009e17142db975509de018c00586b30c1a16bc427805b02a61d6456f853f2ae25d2433687070c760bbc01d8163082e22440ac8a2e807717142e1804f00161acc2d7884f2eaa13bc02d853f0b6e1d64ba4870705de183456f81532ae2018c00d818107020cd40b1889102b209c2005c01b0a2e00ec005407d8c12019e1d687188077013c2e186d309de0cb400780ef0c221c04038847b05460b3c2ac87f122d60952005c01b0a2e13bc03285c3009e16dc2e286d30076019c2ac807d01d21d743ac962900161a140a384cd08020e5a03ec7f100fa038cb89407d8fe202acb89406789de013c01d81630036145c03380650b8a11ec3d58545017a04a4219403b8042058c00d85170302170c02785c50da613bc1ab803b08f6199432f86590c9211640f18250807713bc03285b70b86008c1cb804f0ab201f40a9803a80fb170c2e287cd2ae258a406e83030fe20262033c4ef00ca170c2e285b70dde154c3d2870680cb11a4ba64063803606042e183810b6e1654baa835700c6146c032853f0b5e49e40338c7918d229fc61483271315019e2ca807d012e019c5fd8c311805025e6378c3118c5019e31786c900ce29d46338095866a20c203ecc2714b60c9c10340678c0e1b242ae862f079a1654356920106de203464891350fc2209439a86870b0e08ac197841903ca3bb49ef91d30cc2037a032c04f09de087c031851b009e170c2db859503025d5436984ef00360d5c224847b0a7a19242d7927900ca019c402838325061424115807d012a31c463c8c69180a18ac304865c812b02545fd812517f902561e6862f08361f1c3e5919707a61a1c631407d984630a45f286c90385019e1c08c0f2df2309c1d6825e80cb018c29e85af009e17143d584ef0b861b4c23d8649003606041c085b72eaa49840a2869d2df2097c6134063809e170c2e284ef0036018c35987e705761e945d74063803606042e18381009e17142db97550da613bc1ab870111860184249849100c622fc3ae94770016145c06e860d2e9219b438383970c760bbc0328c0500ae30a2032c06517ca1614569406580ae083419b8acc80c7013c27782ba80c31b4c27782d105d6132a027c01b0302165427782952eaa018c02586d3009e133434c84890a3616dc0308933128e24f436483132dd50186277801b2eaa06042ca806300961b4c02784cd091216dc030832f00ca4a843fc87fb0eaa21b439a898124022752032c9b3136e25d426e873480c30184025804902cd0186277804b009e0184402406392aa264c4e2831f13cd0186030917480a30f5c31c84e323e100ee0a395d51051007632d84e28037014400e801b0daa00ec2de859508e6050c30795d706ae018c01c84d309de029c27d858d001a14ec08d835b155229bc52a82731535018e028801d00361b5401d85c30b8a16f4239814300c61524032807d0ee6051c23880a1060e019c23b833a80cf11ccbb280b50c7656a401489f480cb018c2a493a50036))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba03fc09500fe2adcbaa8ac30d862ac49968ab480ff2ad407f807f10bd03fe04a869f27aa1c5c2ea8ab109b6539c07f8179140d05a6b8087c4812b2afc03e8ac3082e2ad4318807f8ff62ac49cf8a0680fb01f455792ad00fe2af40358ab300fa2abca578ab70d9e1c4c55884d5012a2b0435982e70552058c7ec4095834e06ea03fc175157201f45578ab5295e2adc55986430e262ac426a92f3155a183c1eb816923e25deca0d84e32d8101f655a86cf00fe2adc0f1817500362ae45568ab11ba21ddc16387fb001e2b0442f8aab012a01f20f1cab103c621548e692471569078e55e81e3155601fc55b82bf2749078e03f8ab7157a0afc55a83d10d6250ec56095d705ce04e4556805b0b2a113497d8389157101fe55a8ab1248e4734400807f157a113c29b81ad140d01fe55a8ab1248e1ff43bd852f082a493cb04852500fe195492885b709660bb4382407f95622ad4297807f155616c450341bba27a2822066c809298501ee1f1807b03765b14aeb80cd03c61b0c10a820683c72bec0f18369170906ee03d850f2d8a575c1f180cd14565c9c437874d10d21ffc361913903c6282c9a18a250e5e0c840ff979906a2165410b828f0375072e0f981ca843308f4a384217941628ac36086a52d01085631196e903c5081e0e48af283ff282c1888a2a80f70f8c03d80cd040e5b3c0da81fe841b28849238a1a8413113c50d42078c960f8c03d82072d8a06d42948163225e082481b907f0a0a222c9f38872841321c425c929906b5081e1f1807b019a0cbc5438867236a07c20ffc529017107c65108a1b248e2872066c07b145e058c06681f1036a14a40fdc9e51fe507c6517850f019a5e820f6c1b5034605260b180cd1fe504b619d93b88167105c833407b804201ec38883c30676105c055c3592d9d01ee8d187110e6e0f5c268863f0486118c28795d70c964bec2e389d680435b1450c81ed0c96186c3888a15016619f434286b30d722a7c582961922ea0084055962300f6058c1cd40ab867609bc737872309d50086582917506e65074055845903e2008400f863f06760c3408c8149025a146c04540b383da186c38880b306e607c419d81ff283a45d4215814903f507fe1b9807101c62c1436a81fb020f041c40741fb88560464aac842483e3191c22c829919ce07da059c1ed142a02cc323816303e248ea0fbc6470fa507c60a991752c520374673974281670cec1378163016507b60f886b303da14bc30d92bc83e307b429796c51432022c2978513225d07b6b6781ed2d8a2baa0f6cb490c9607b450c82b50c361c445a281a30d665e0c36a8b370ec61c0408885491e7d07b60e48a1883d30504b9b41e78d864f2c9f7882a83cb1b841ee41e383c65b145b18a1d011606b43a541e3966e5d7c5778b6b066a1dbc437874d2c0e28720e4c33503461dbc89b93e8835713bc0d541c38a3a1b6439f85df09de0b9c02d978281c3038422241258726146c0998125099106f62ca81bba86e281a099c51b072604ca080c5ef0bce038418e40c9851e00aa028c53f001900561ce846500a2032400a4017802e0402013c017004d06de00b82ba8073005c01c41ab802e06aa0c2c0170309043600b810c80b7005c02d400d802e00320d9c0170b7106be00b8290833b005c1c840d5802e03520c8c01703fd060600b856a82ef005c1fe4175802e1e7a0b3c0170f55058600b957082bf005c3d1415b802e1e5a0a8c0170ee5051600b87708287005c3ac4141802e1cca09fc0170e19030e02884fa809b18842cf817529aa194a00bc04d002d02fe13f853280db44b435b91168097181c06140498c7602fa00cced30832424a00bc019002e0124025806c82731b3c9e24133a76a470c10e86dd0c7e5a449ee84c7010e124c27886de824b4ed48e1821d052a04a423381e8823b3b6420c90a681cb02bc072411787ae187417c41018c3a0be4118874281f309a436040f38b2a59fa077c0ef0b6a28b2077c5b512a103963fa82af0c4a0f34226841e81bf18bc057821681af0bc438040c991ce09b2061c48d079e4c4a013c53f004d02f641d8a06817718d40c64099a0ce26f480f4001800226e2047c1b503b9021e8e481fa80ff003c3678713249e582418a82ab10724e942e1834d060a0c240a884fc80db05844dc404586e61942015c02b008a411a023c42f048901160da8099208e00ae015819f02c62462015d0b1034e01fc855802b0946130c8528d691e9e00c404383a5008e012c06f819f008a0c04add806d2b2d021e06b80cf019242a472e887f1db5011601584bf0186368c0229099088e085446690b30ad204a41ba406d80b642ba022c02b097e368c0a482b705e60bac007908b041242cc22595868057030c6d1812d00f200ac8548087085e091429e90ae8057030c096807f0056008c04390ab0a62035c0a495891e9e00c403880df033e555c05d80bd0c8e105421b804505fa0d12022d0a5008e06dc12e90ab075e368c84584470ea611743c6864b03e2292c45c89e08057030c09680710096011484e818b0322400476d808f2bfa4bc4119802a808b01fc85583af01ae030c09681492b123d3c01880710096037c17e908b088e01143a985230f1a1d7c03680879db606240b1900080db0394043808f1cba01b4a8f900081cb02ec015825d0379030e03f90ab0096) (ReplayFast.packedGroup 6 0x4d4031413b8e2604ea02fd6c500bd051604981be811f5d5404740178d22005a0a1c22f039504ce09987c0805b151c016413182aa2bda091c18102be153a089d01f02e63daa080c159170900d601a81b3028a1c12049c0931c020dca049c093018103de218842d02020e52067c1591705024e629897081230f1c441406f9cb205c47a4404780e631fa021c04300de0e2ca2480928087436c049852f02ae02448688043036a4a2a021c15721ae01bc7e0852f0226371c2179417008e39b41de83c52dc2010a048c09302ae01bc7e0809120be4a2cafa80f68123024c21b852f1b8e037491486ed2e1a555c73693df2026024406783b7008d033e6e390d321b2033c19c82f908065682067c15700de3f040898f650262433cb7083e50245024e067806f0286024c1c54143a1b2436c29f8142819f436406796cf0a7e436a067c0cf02af055c86d853b21b1024e0898dc706e6024a0abc1b50152417a0a1c15d0a2a003c359808a8227050c0378fc102ae404c08980dd030d044e86c81430226436a0c3c1931dc5055eb05814382ae050c86c815d001e1eba0a1c14300b601bc86d81430ab257d41c5415d903614520abd01320be01bc0c38fc08287417c0378fc12b0a03de0c39012818f4e948ae406fa1b601bcad990d880df3f9c82f806f2aee404c06390b50312062cab08ee32196007c2cb834f0055031e0379577018d01be03780ce818f031c17790ca819f436402d8a22818f417c0c5901280df35a429c8413102901766b48538808704dc25290cf21ba0e9c017804302ae426c06782650aee1ea43ce87b300de03dc2c085830b4a105484780c700b9033e02190dd219e129409b81572136134c1d3802f070605743d987e909ce5c2c2d68747019e050c82f415d82ae426c1d3802f00de03dc2c085830b32167420a908f278e031eaa580c71dc5055e1d3802f01a2084c3a88747278e1e543d982650b3201ba0a1c4d302860f24a08854b21b1048e1a0941e806304c40188043074a2a2a06fc6b3024502f641d8064814707b405e80a3143618940de860301be2aa455297af10d6204432987f5140e16542cf815c81bf286c0de80df02ae5ebc435886710221d240d0827d2eea165452e875703ba28320abc0df01461d6c53140df817a299c05180bd0c96286c31281bd0c065dd40ab885d031e2482051c1ed143607ec0518a652376296a051ca1b03f607b431280a301be2a6c19a86c925be29f206fc75b03f5028e0fd81f30da6286c0de83cd01be281c32080a310d65eba0fdc1ed017a06f40fe8a1a83e7286c05e81ed079a06f40fe80df140e07cc0fd8a6e83e706f450d81ed017a07f41e686252f5e21ac43387c910221d2420d827d2eea0e0c2ca81f283fb180c5548a6717025dd40ab8a9510ba16543df97350c2d07ee1e6929b0f4e037c4358a9b0bc6281a0abc60302ae5dd205eca1b01ca02f20f6c1ed00b245120f6c0592a361c941f1864b03f607b43ee8adf00b507b6a8d81fb037a07b20fdd4ed2a3507ce3358a5e83db009c89241e385ce0afc02d418f9022063a0eec64f2875070602d8558837b113450d418f8ca65ac40de41838e6244e20aed437153504f654a801514fd026e9a78826805b152c02d4015945e058c0ac802d01a600540ae832d027a34a48078473004e00e4170809b1e350056517816302b200b406980150a1e063431d833b082e406a00ac56701a600b45178159002a022c0da816303f500560b1801b027a1c4400a81ec827b057428a832d201d026e5b7811112d60d945864039a7ce2a0c01c402d975a034c03d8aff16de12340698bad176617fc07a861d145e0ca408892ff263a00b443e885f06ce0f445ca877916ba118c04d40d396de2d241b7848d01a628bc46280f52cea1f52069cb090c0e2c641b783cf11de23cc2ad8dd1063e4bcc98387f90fee1fec2ca820f07661efc3ec885f07ce0fb42fb844901a604f43a8916903821d3c2be861f165e05e499d8b3282f31834333404b8aa615542698449009504a60d8807902525b7200ac0150a5105a60888f8482671a8c35286a1162503fe9f38a8300b503ce0ac922081c3183427280e10cd9019655a8a0700ca2acc05f8ab7091e025426c92c2817f2ad450380b982c6068c0ac9037206a14fc7fb407f82b21682032c065158601fc55b8ab50a3a5e74503407f80fe2ac2047c6d9011e475203fc095140e136cb5d8ab480cb01fc56080b901e6025437180ff155e019422b80950dc601fc56080f301fe2abc05c8065156e02fc55c97010d8247b4099886c817f02e403f8ac101e6192c07f8aaf156a02543718065156e230445e80bf156104ce27f913f140d02fe35086c3091a063c979932f050202fa032c60d2e9235e411392fb00ca04cca9b40b980fe2b0405c8ab70a1e2ab407980ff155e18346bc8595156a2ac46e8831f0ff62ae443681688173281c2978731012a1b8c19d81b503ba02e207fcab51562198c04a40f3957a2ac404a8ab50c461b0cb748a0680ff128c04a807f157a180407f8ab7156252440c1885b10aa1ffc89a817915861b0c3cd80f3245905e604a807f157a2ac407f8ab703061b0426d869f010e5e4c55740878a42021a07fc09502f21cc403f8abd067a16542d38ab901fe105c0fe417995622b0c36c929f155e01fc55e86010cfe2ad207fc7150eae)) (q (ReplayFast.packedGroup 6 0x1c440c080ff030e28845c18073045a015c10080a50226016c4d585c72cd20f84048864100ce51fa089d6c501fe009c5b080690a9258d41c09302814b090c14c811502de010c0d88113028e02920c3c181030615bc039d6c501fe2d84510833b030e0444ba9833500e5061e19d81631e521c8407a4181830228820c1c02d02fa2884239818180822cea0bed43311ae2e0c03d8a2100822f445e681c91605048e2aa854f06060ee40aa81228263054c43d813082d300e441a4069ad8a01a2066c0cf206d01a603492fb01fe009c287816302fa03345a48b8915fe03d45b785b1279a5912066c0cd2f362d82066c623019a05a457940cd891a03320beca1d145e288450c8183039d02660ed81e880d301a404c8a2915f22e0c1b48b6881331ae497d8069013205f419d8073804e43aa034d2fb030201cc0c48187188201a4622418995f601a4597407395462a9c034c5bd00d201ca0c3c6b925f603fc0b1811101ea061c04c8bac830f0cec20b8f1c83034bec07f86b90c26058c07a8b6f15fe1b8c1888a2f02223c64aa89193009e016a0bfc5950b3e5a5405f4167836a02a483e40e78daa0bbc154884101cd025e2d784510c1a14bc0da81630d663ddc289809700a6022416983190339059606984d314a22a5c53686cd04f1035e36a80d682a3056496e85a0829f192c0e0944313bd0536b1a80470b9d051629781b5093104de39a93e518d604945ff40e595da2bac41d80e5017d047602c930c82374f9c07f8a830aa503ce11282a481e312c40f240e9815e2d5a06dc51d0589035614f96ce81a728dc0518a78802716bc35986d500d2004c38040c5835a4cc442b86be8187056419a817e8143009c8ea4099ae1200b42b74045808a26e2046c08d013102766b483da809f054c02740978e26582434580c280e7004c382406f9d0201bc0da406d8d2601b2037c0271d0501b66a682770c220fda033d1eb0675018694c81632c6a011c0b081b512e2015e01382da809f58d4023816102c6013c50a82da809f058cb1a804702c24a640da802712e101268c68317175100ee2a4800c80730984a908ba88063183c206401ba5f65af41fd816312e100660698bd8800b14fc005801b002616bc38285950b6e16f436a8701001e001400c8b3716c2046c07986090ff6217c19380668033006c009853f0daa1c0400785af0072101cb7c40058a7e004c36a8701001e1c14005852d00321cc42d780390036101c2db94510b7a0d5c308856f021e04ec0cb80050076035453740058dc6001459b40198c6e025c5484005800a297c10d4005a2361edc7e9910b000a3de2009c14f06ae002c009846922ea03a406e866f0656102c2db86f72b4e009c04e8363235e0bc406d4013829e054c0d88073029e03a406e806f0a960514024866f0dee002c1ab86f305521b8c2db801328a2289c06280272c12018400d806d11fa1654013852f2226013c749813700ae0284078811d0062081400c40f1a14644348488205075e56ea050c62b070e210c77a9197033221a424b4057804e14bc88994a700ae053460f8ad712fa0e1c14690a280db01cc2ae814f01d20374037854b028a01243378595144e009cb04819f0036002c0368ad114ae2fdc5e08c0d0c5a1b343038331180a1c3c0e98159079e1fe40af8823103a099c2c3406d80e61b240a780e901ba01bc2a58145009219bc37b800b06ae1bcc15485b728a2165451387f101c6006c0368b3915962fbc9d8860710d6184412b97190eaa0734167856d0d5e2c2a036c02700d901ce0a780e901ba01bc2a58145009219bc37b800b06ae1bcc15486e30b6e004ca288a27018a01cc013960902a6018400d852f014201b45f840a181422b8cae48c56814323f43719113009e3a4c078813701420c54178956b00ae05344be8571094a428c1029090828b053c037854b01d2038c51387f1062a0b94b8c406f829e01841ab801b001614bc0a8847b01d203742a7866f013a01bc174844b279211fa037c0e9144e19bc37b86f3229616dca2880dd01c60d5c024816700de058c4cd81450a2239cc20c8ac9158a0dbc567406f813a037407180e9018a1b8c0b18e5b02ca01bc7fd4167813a037407480c50dc6281c0b1895f02ca3ec476881931ff5059610282631dfa3bcc74880311d4505468ba814f82a20702030c061038211ec23c81af142901860a78357142a059418d816700c1054623d847902a103565038a551536290454980af070e0dbc77540698a76151c2a4800b00d213dc27c80d4804b007c01286e10579030e292860f018505ce305851282e31b8c267415fa6de53d20abc33527864efc3fd8b372542182433a86772725043e308923903a214b2038c0c106e626e2031d7a316c10106a1992fb0e220f8c30d872d2f0601c40af837304860924020810f2846038cb1a965517da06c41c0814716c2056475a8ffd1ff240847919007205a3e5406583ab00c5043e0ab907c8083186c396815f0492090c388943306e601c40ab978307c64bec0b88f391d8e410c019903b021e044402080cb041605cc83596bd2d6a15640ae417386de0dac0ea417182be01c41f192fb2c6a2fb4b7d415f82c625c4038c3e328662a0c038415787c650cc0cf815700e31ebc94c811f00e20ab20aec08b225d055e0b1819f07b504d6a1993e70ab104c60a9813080c7) (q (ReplayFast.packedGroup 6 0x4ab400ac089061e00540048a1d041a1ff43a68353065e0cc419f807c80435b1401c401fad8a007c2498029004200e65058013145500a6388804080435b14003801f0926022c370812b024e058c084401fad8a186c00380390a260084bc180070a2600240da801f20c5008600380390a26058cb628009036a047c19d80210b5e5b3c014852920f500a638883bb0c760a6c1168007036a186c04c81e92392050c0fc8287086a03dcaf895370931008611680070a2606d430d87110e5a00a4b9b8647013207a4b1f961b03f2092411f8287129610d407b8297004228f2014c007036a14a401440398012001c0da871100720cec1e1803e8073058c0048007036a00e411680b2807301ec01e871104060e7420b8038807b002400381b50e2200f41e1852900723fcc19a80f480831acc36982d0807f14a483f403d8012001c0da8417025a033c5144039800e06d429480a920c900d6359871101cd00a623e81eb01aa41d2011c0a90e95007e00f833515fd007e00983351761006e37592e113d10066003851302cd005619091468027001cb6780130dc60ad400381a7002a175c9759079000e565c50e4013834a001c0da86e3056a022c009831120a22a7c58292eb0db605148ea91e70909004e0038013034e06d437182b5145e022c0a44015834e001c0da831120a1004e18880ed066a001c0f38a1c801302a4003c0190026002428780272666001c17394af03860054b04816500b5001e00980090a1e00640039755255a28a40518a18800f004c00480272666143c00c801b00f2007cb1a805b09a6583c035800714c228f453c8a8f007216a200fc01b00f201d400480130c6e11e40bc83c70362016a00dc01b0d76004a00dc0130012009c999850f0036184c35c802929f6450c011800900261ae43098027266646bc00f802700b6583c4bc814b02f5007e2a48047029a15ec0f0801e8037004c0048027296a006a014c013006a002200dd6c50026002401393330b8e0064287801b003f0024009805b2caa20ec004805b005a009cb2380488013006400992fb2866282c00482e7003e186498691a30cfa2a0c94f80290a3a1514b2a9635008e22b410c8243049217342e8836102d100a601e8013003e4c3433e800928662a0c173801925f64ccc2a791d508de171c01c803f00520df43da804e807f0024009801928660b9c00f930d0cfa4ccc023965525f6475401c85c71506282caa48834807b007c986867d0026002417392fb0a9a150c0aa82d50e7e038cb208a9111ce0efc2818500803f0064009800905ce007c0aa96350a02016406d401f8012004cb1a943300322a0c97d801f0a3e00f402c9708807b0e04025401f8012004cb1a94330a9e0714075867d253e4754240401b89a601ac01e400982c600fc00d801900264bec02096bd0012154c28f801f0095013e00c8a1c803f007cb84404badf229840518b368013004c2a080092592177cbc1400980261aeca1992fb0266150400c801300125874baa8a1d140e2e6c06980c9147a012c54740098a82004cb0089792eb25da40044041807e50cc97d801900261c442ac855509a6147428f806b007a18dc2d7836d008203840a58432807b034c5308a3d007a228c92a4041802601ac269943325f600640998501078e1ef40698a61147a00f492a403fa61a007e00c8058803750cc08d813522ba047c00f95b11371006600980192eaa18dc0c6813b007e013c2d780412e12018c59c867d02c6475405c8bcd1606135c08883110036398450a894a809f006401a8012807f00640099433006b009ca5a401b9506013c2a18f528033006405c8b828033004c41d803525f6004cb6281630032006c28e806b007e156403096472cd2275a01fc5452c1a02744dc401b806a4bec00996c502c602e45b080192666046c2e383db00c2591c0aa89d700365be201ac0132d8a058c05c8b610032143c013802d01fe4ccc41d86bb01ca044479480350622040201acf59160a013c079814e8033235c00ac1e300275b1401a8013002a00fc033811d091a006402b4067807e143c0318a1c807f00fc00a8013006a2cdc50e83cf16d61b0c061403f802600fc0338a2b006a020400a4067806a00fcb6280150026020402b403f807e286202bc36915f500feb628aeb002a0da401a4015ad8a00d40348015173d0066142819a8027575c00c80131431006600996c500d204f400c8013066a00d46e887fb10da2a1c11a8a2880332874009c0132bae5b1401a8069007e006459b848d066a0da40cd816d160d00feb6280690d6600d40208027007e068c114403f80c215240984035830601a438896c50c36058c02b86b32bae5e0c0138067007e49740d580350676075c36a84c4806b015c30d978300d2060cb6286b32bae019c01f805b09ee5ad401381ab24ba1c441168191006a1b541548073130a080412a40738d661c4494b82212a061dd417d403580ae186cbc1806903065b1435995d700ce00fc02d84f7004e49740c8822d03561c44378943105522614100825505ca088c01a88b7016e0e3a01fc02716c21524b1a8131070258a40d880610056037453a8a3714f2034c147836f087e281c1d8803f03ed019e00980578c36060c03480572346143c0be858d0cf6063405d82430676590433783c10b9a0b2c023834480af058cb62818300d2) (ReplayFast.packedGroup 6 0x28bc020860100c214bcb98885d009a004c50f404d902220743218521010e1b04362804c80cf28ac02b8055145e14bc02083d71442286404f8453143e12bc04386c080cb015c0208065144a288499d8855239a019c1eb812e80cf28840208065144a4cec42a91cd00ae0154517885d0f22217c27f80670a42287c41385db091e141c36786430e2601a41ae8a0680d32044300828f0662576407c406780ae015451786430e261d1419791ff0892114c50c84430786045c0568a07045609aa032ca2100ae015451780610c861c4c29780412e62216c42a87d9239a2874097803f07ae185417c8065089224d4b2c836706e64cf492c8521143d019603094cd00810186033804080af015451780571456019403040678d522872032c0410c02181451481751449018650d804100bf288433f8a1c80af286c02a8a2f0082015c50c882f0179015e50d852f00ae19dc510925f239a2004b698a1c80af010434f8a1b00b228849538a290c1e28740f888510d8e12343fb8847144a1f641ef4055808228741bf8a1d00820154514864f1411015636486c10d8628ac3658a1f008247ec91e8abb140e0cccbc58a2080631044020401dad9e007435d8a1a803b5b3c514801f08e6183c020867b140e18dcbb2975507aa1c4c20a83a900aa010c1928a0b055600c4123801d0482048c17182dd0e760e7a018c6372d9e11cc307867b2eca1c4c20a83a92eaa015c2078031004e4c5c3eb40578c1e5b3c23986370cf65d94389841507525d541ea83d904b2584c0f087d7004e163202ac415143e1c4c1f1844104860f64b098163015e3bdc75c8efb1c260e142439204803f20ecb8d8055003e2e0a02ac995003e2d5c05f89950b56455400f863300ca1b040748b5709da2dda00fc5ab00d6265400f805502c6023202ac5ab00d61b6c4ca801f0e26058c03b8427028e003c01a8061004a010a00fc01f27be016a01ccb3b007201540ab8b4880ab00e402f8b4500ae2ce402a80671679018e96b8803236a1d2404d40558db600e402a8b4300be2d1434f929f166a2cec0e38a1880ab1b6c8ea802700aa2cea02fc05f00c62cf202fc057167200e4a578b3500be2d0c0ba8b3b167e5aa4bbc406380ae2ce401c81a700c62d0c0dd8b3680c7069c02b8b39007205d459f860522a62cda02bc039167601a45a2805f00c62d0c2908175166a2cfc302805680d32cec0348b432eaa2cf401c81a729ce2cda034cb3b0db200e43008069253e015c59a406980721a7c59d8b3d254e4ab459a4067818a2862031c05f2c122d0a02fc05f167600a402a405fa95e2cd401c8b3b0c02015e33f8b3680ab5e8c50c4007800e00d402140538a9244ba027d0371fbe064c7834007800e03ba025c00704a5012600387388083001c516403f800e145201ec007175500e60038b46806f03449124035800e0cb2019c1f5020e2442014c0070a31009600389631415008601092ad0a3a4ccc36c80250a9e03ac094402580421474b0e92ad27be5dac2f785df26665d5436c8713004a58d4b2396dd00aa095a012c007004a51dc0b196350a2e0cb4b6e911d03ca0bbc0ec815a8043152428e912e803f4acc9ef8558802b058c00a4019a8ee003c07e4015800e00540c2809308fd00560038185013a051c6b4916b12e1004e34f84d918665cc2004c37b2c55001e00381b5002600540038527001241fa009c0210026001c00a85250d9e5c7401a816305ce006410084388033004c36786b32d8a00640b187110572007a010c01900265b140b187110d66172c36782b9228e190c003801523ea144c9b3824f003f0b9c91d401980265b142e58007003205cc00980192c12001c00a85248033001cb6780150e220064384801f140e0f0c292401f8026005451480072d9e006450f91470e220a3c5108a1d0056123c26a823703be0824321811680275b1401080070026022c0b18101206d004eb6280130012001c0da80152d9e12d40b840158052005489c801f145e18c43fd8033008207c2019c029002a001c89c800926550056b628029003e1a3401c92ad0c360052014c163003e1a148a296c5003e1a143468049000e06d491d8007003e5b1400486850d1a012401496cf0c361c9c0da871104020924121823d006600f476582d9207a00ac1058037059204ea01bc08501964ab4003871110e2033c83b8709006e0a3c227808b01be41e405884df0ec900f695680072d9e06d401e8871206e0b4c029808a807b001cb678097011d00a600381b50052090c01f80290402001c0da80410512105c0b54029800e06d401480412ca200f420b40498e220fc2020c33b007b5cdc15882b3028100a600385290539007e01e801f0052023c00396c5011606d436c96cf23ce4b1c020810300921264a238871287a017a024c00726ee4bacabe82a506950106003803d2d8a00a4045801f0db2479c093808f036a5b3c0b18041006e0332020c08b02ba48ec43884988053001cb6281b5003e5b3c8a380290b96014c2498513008212f4024863d002e118409f4049ad8a007c00396cf007a4ab436c87110d660fc430d8089228e014c01481b5008212fc02484930922043409c85cb0a26058c91d824904861014164935725d101260b18007036a01d441d8942808304e495686b30db21c449c593330932039c1e296dc807b007c36c861b0042)))) (q (q (ReplayFast.packedGroup 5 0xbc89283af006d004e89680130011004636d801e8013381c01181b70012046421c80070296003c07882ff098900260dc83730046002402d80108013002400380f102090026003800906e600464a5800080130414011805b001e002417f801080730054294400d81420032002c005001900d6087800c80635884006402588460032010d7550019007e8ea800c803b18dc006401b88e6003200bc47b001b2da401e80170d52002c38d88610e9a217c27f81a70a5e14d426984db17520034197835506a60a2c18781b50086575490a80d7001e00d2006c0170a5e02ac00b803d0d52002c38d885f09fe069c29a84db1752006c19a8c73007a005c354800b0e3621548e6939f05064f040d3800d0a5e29b40da8a51003a2a8a006c03d001a005e00b801f175a00f4354800b27c2218a00bc01f002e2eb401e93c11891007e5c1803d2d9e005c354800116ee068c0ac803d0016007c197807f02a21fec2ea885f02be042c35f94af107603a404a4017802e2eb401e93c12d9e0cd400586a90e36215489a8136802f0004b67851d002e0b3200ec521007e41ea00dc01b0d9e007cb8e401b803a1b3c19f87410c86006c9ef816300ed00769c581630e26007c01f84b7018e007401081b5008607d401240218e2600d400ec00f0daa46149d280f10551005e010801e802706d42a18052801b1074005c32700010016308829b24710006020805900025b3c0098005001a002c02a8a2f0e261b3c0b182a90851002e02080012d9e005c009800b145200140068a2114360c8c2c48a2e800b004c00096cf0082001401d80510a96011cb1a801d145e44e4875833b0ade4e9451481dd14150016002912e803b004c02c86cf259658240908a07019228a2002d635008e005c50d801300025b3c02c85450a86001451480a300720074517801f0d9e00843dd86fd0242287c51081530b2a00ac0b085d9051e51c43608239140d007600b80012d9e150c0098545000a28a402081dd274a282a00bc017143e0004b678013295e28bc1b88040802f0004b678013295e28bc09286c10d9200c2009c041002628a400b8a1b0c02017a00bc0131456005c00e8a1f008228bc51480d9067900760098a29002e28bc51580410d3e1db48eb401780021aecb674013808228ac00983eb145d004e325804114561a7c00096cf2eaa007450f8a19256e2882000c05700aa28bc389852f00b2004c514801714561b3cb048521036a0aa40b186110001005e00b84d900c201040318a20802f287c02a8a2f00ae004c51485210c861c4c2978059036a02a400b802920f9005e05a83d703de005c0bb401380ca019c515805700aa) (ReplayFast.packedGroup 3 0x66024923a802f000402e80450001003628e806b0019001612e80110072001400b8101009603d40bf833c802f058c013903480270054008c163000500260b18008801f0274038400d8042007438986db0022003400780130e26007436d8011001a003c00c8006802715140098b250069004e00382ab12720b7c11f8030801f00040b18013000e003c2a080a7129600cc12180308027156400b801b004a0302001c0010012000c6b49635028e011c0b082da8007000c81b8fdf032a43aa001c04f0012381c1b98c5305b60024023806d225e40dc0048e0706e601bc04180131912314c2368003004600b401590c70422)) (q (ReplayFast.packedGroup 2 0x3e41d803900050036700800e8013004c00681b501f60022006c01d001a06d400888df000e058c155831500360062008c023001b00340088543274a001a006c01d0daa001c00882ab062a4e9429d8163001a007c1ed82d72b121aac0d489b8803f0cec20b91852b12227200ec27b000d006e36a80a72749) (q (ReplayFast.packedGroup 1 0xe00a8002800f1c4c20b833b1a5636dc005804a800b001400381b5007e0032003c003004e3802002c00f07860024003883b09e600140da80290019) (ReplayFast.packedGroup 0 0x40b18009000a001c00181b5002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31834 : (runProg 6 (evenMask 217) (s31834,get4 s31834 0) p31834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h46 h47 h64 h78 h79 h86 h91 h93 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R (R Z7342 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z970,Z4730,Z970,Z970⟩,⟨Z1966,(R Z5729 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2755 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3986 u78 78),(R (R Z7488 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1172,(R Z4883 u78 78),Z1172,Z1172⟩,⟨Z2079,Z5843,Z2079,Z2079⟩,⟨(R u121 Z2932 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4381 u29 29) u93 93) u106 106),(R (R Z7812 u46 46) u47 47),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),Z5352,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2292 u106 106),Z6174,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z7030 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4572 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1764 u106 106),(R (R (R Z5561 u29 29) u93 93) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,Z6414,Z2613,Z2613⟩,⟨Z3488,(R Z7168 u46 46),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R Z7373 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z4818 u29 29) u78 78) u93 93) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2003 u47 47),(R (R Z5762 u106 106) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2807 53),Z6742,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z250,(R Z4024 u78 78),(R (R Z7666 u64 64) u128 128),Z250⟩,⟨(R u86 Z1221 86),(R Z4899 u78 78),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2161 u46 46),Z5958,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2948 57),Z6910,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4408 u29 29) u93 93),(R (R Z7837 u46 46) u47 47),(R (R Z492 u78 78) u106 106)⟩,⟨Z1500,Z5398,Z1500,Z1500⟩,⟨Z2444,Z6242,Z2444,Z2444⟩,⟨Z3201,Z7063,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z759 15),Z4604,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1822 4),(R (R Z5577 u29 29) u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,(R (R Z6490 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3615,Z7194,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1114 86),(R Z4847 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2026,(R Z5785 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2845 117),(R Z6776 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4199 u29 29) u93 93),(R Z7723 u46 46),(R Z332 u79 79)⟩,⟨Z1302,(R (R Z5233 u29 29) u93 93),Z1302,Z1302⟩,⟨Z2230,(R (R Z6026 u64 64) u128 128),Z2230,Z2230⟩,⟨Z2999,Z6938,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z564 4),Z4489,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1609 32),(R (R Z5527 u29 29) u93 93),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2485,Z6294,Z2485,Z2485⟩,⟨(R Z3259 u128 128),Z7087,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4646 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1860 68),Z5662,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2707,Z6562,Z2707,Z2707⟩,⟨Z3677,(R (R Z7256 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,Z7456,(R u68 Z160 68)⟩,⟨Z1134,(R (R Z4864 u78 78) u106 106),Z1134,Z1134⟩,⟨Z2057,(R Z5820 u109 109),Z2057,Z2057⟩,⟨Z2898,(R Z6835 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z367 68),(R Z4274 u106 106),(R Z7779 u47 47),(R u68 Z367 68)⟩,⟨Z1338,Z5302,Z1338,Z1338⟩,⟨Z2263,Z6106,Z2263,Z2263⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6998 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4530,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5543 u29 29) u93 93) u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6348 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3376,(R Z7134 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u86 Z908 86),Z4683,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1919 u109 109),Z5707,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R (R Z7292 u64 64) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7352 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z4778 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨(R u53 Z2761 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4004 u78 78),(R (R Z7566 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1179,(R Z4887 u78 78),Z1179,Z1179⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6886,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4389 u29 29) u93 93) u109 109),(R (R Z7817 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u91 Z1391 91),Z5362,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6206,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3105,(R (R Z7036 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z707 15),(R Z4578 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1787,(R (R (R Z5565 u29 29) u93 93) u109 109),Z1787,Z1787⟩,⟨Z2639,Z6430,Z2639,Z2639⟩,⟨Z3498,Z7173,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R Z7384 u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z4822 u29 29) u78 78) u93 93),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2008,(R (R Z5767 u106 106) u109 109),Z2008,Z2008⟩,⟨(R u53 Z2817 53),Z6746,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4032 u78 78),(R (R Z7677 u64 64) u128 128),(R u86 Z270 86)⟩,⟨(R (R Z1256 u27 27) u29 29),(R Z4903 u78 78),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R Z2212 u47 47),Z5974,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2952 57),Z6917,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4414 u29 29) u93 93),(R Z7844 u46 46),(R u91 Z529 91)⟩,⟨Z1519,Z5406,Z1519,Z1519⟩,⟨(R (R Z2451 u79 79) u109 109),Z6256,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z7067 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u32 Z770 32),Z4616,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1831 4),(R (R Z5581 u29 29) u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2678,Z6510,Z2678,Z2678⟩,⟨Z3632,(R Z7199 u47 47),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,Z7434,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1119 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2030,(R Z5792 u109 109),Z2030,Z2030⟩,⟨Z2857,Z6784,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z339 4),Z4220,(R (R Z7732 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1315,(R Z5258 u106 106),Z1315,Z1315⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u57 Z3010 57),(R Z6943 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4497,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1617 32),(R (R Z5531 u29 29) u93 93),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2493,Z6310,Z2493,Z2493⟩,⟨Z3331,(R Z7103 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z845 65),Z4651,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1865,Z5675,Z1865,Z1865⟩,⟨Z2714,Z6578,Z2714,Z2714⟩,⟨Z3684,(R (R Z7264 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,Z7461,(R u68 Z164 68)⟩,⟨Z1151,(R (R Z4868 u78 78) u109 109),Z1151,Z1151⟩,⟨Z2064,(R Z5827 u109 109),Z2064,Z2064⟩,⟨(R Z2907 u128 128),(R Z6844 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z4298,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),Z5312,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2267,Z6122,Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z7008 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4550,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1720,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1720,Z1720⟩,⟨Z2576,Z6362,Z2576,Z2576⟩,⟨Z3415,(R Z7142 u47 47),Z3415,Z3415⟩⟩,⟨⟨Z930,Z4694,Z930,Z930⟩,⟨(R Z1946 u46 46),(R Z5715 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2742 117),(R Z6658 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,Z7298,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,Z7360,(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z4793 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6727 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4010 u78 78) u106 106),(R Z7615 u47 47),(R u65 Z213 65)⟩,⟨(R u32 Z1200 32),(R Z4891 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),Z5862,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z6897 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,(R (R Z4396 u29 29) u93 93),(R (R Z7822 u64 64) u128 128),Z459⟩,⟨(R u32 Z1407 32),(R (R Z5374 u106 106) u109 109),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6222 u47 47),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7048,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4587 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1802,(R (R Z5569 u29 29) u93 93),Z1802,Z1802⟩,⟨Z2661,Z6450,Z2661,Z2661⟩,⟨Z3540,Z7182,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3827,(R (R Z7391 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4838 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2013,(R Z5773 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2821 53),(R Z6761 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,(R Z4038 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),Z304⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨(R u57 Z2956 57),Z6924,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4470,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5416,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2472,Z6274,Z2472,Z2472⟩,⟨Z3211,Z7073,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4626 u109 109),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1837 4),(R (R Z5585 u29 29) u93 93),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,(R (R Z6529 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3641,(R Z7223 u46 46),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3866,(R (R Z7443 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u86 Z1123 86),(R Z4855 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2040,Z5802,Z2040,Z2040⟩,⟨Z2878,(R Z6790 u47 47),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4242,(R (R Z7753 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1326,Z5267,Z1326,Z1326⟩,⟨Z2241,Z6074,Z2241,Z2241⟩,⟨(R u121 Z3027 121),(R Z6967 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4506,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5535 u29 29) u93 93),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2502,Z6326,Z2502,Z2502⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩,⟨⟨(R Z885 u22 22),Z4671,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1885 53),(R Z5686 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2718,(R (R Z6600 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3692,(R Z7275 u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3894 u78 78),(R Z7470 u46 46),(R u68 Z168 68)⟩,⟨Z1158,(R Z4875 u78 78),Z1158,Z1158⟩,⟨Z2068,(R Z5831 u109 109),Z2068,Z2068⟩,⟨(R Z2911 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4310,(R Z7800 u47 47),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R (R Z5331 u29 29) u93 93),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2275,Z6146,Z2275,Z2275⟩,⟨Z3086,(R (R Z7015 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z657,(R (R Z4557 u106 106) u109 109),Z657,Z657⟩,⟨Z1734,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1734,Z1734⟩,⟨Z2600,Z6382,Z2600,Z2600⟩,⟨Z3427,Z7150,Z3427,Z3427⟩⟩,⟨⟨(R Z942 u27 27),Z4704,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1952,Z5720,Z1952,Z1952⟩,⟨(R u117 Z2747 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7303 u46 46),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,Z7365,(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z4814 u29 29) u78 78) u93 93),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,(R Z5755 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6734,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z225,(R Z4014 u78 78),(R (R Z7642 u64 64) u128 128),Z225⟩,⟨(R u86 Z1211 86),(R Z4895 u78 78),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2145,Z5868,Z2145,Z2145⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4402 u29 29) u93 93),(R (R Z7832 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u91 Z1430 91),(R Z5381 u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z6232 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3180 u64 64),Z7057,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),Z4597,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1815,(R (R Z5573 u29 29) u93 93),Z1815,Z1815⟩,⟨Z2668,Z6470,Z2668,Z2668⟩,⟨Z3568,(R (R Z7187 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3831,(R (R Z7397 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1105 86),(R Z4842 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2022,(R Z5779 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2835 117),Z6770,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z323,(R Z4046 u78 78),Z7707,Z323⟩,⟨Z1291,(R (R Z5229 u29 29) u93 93),Z1291,Z1291⟩,⟨Z2224,Z6010,Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4478,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1597 91),(R (R Z5523 u29 29) u93 93),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6284 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7078 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4634 u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u68 Z1853 68),(R Z5655 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6546,Z2700,Z2700⟩,⟨Z3651,(R (R Z7237 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R Z7449 u46 46),(R u4 Z154 4)⟩,⟨(R u86 Z1127 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2052,Z5813,Z2052,Z2052⟩,⟨Z2891,(R Z6814 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4258 u29 29) u93 93),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1334,Z5284,Z1334,Z1334⟩,⟨Z2248,(R Z6090 u47 47),Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R Z6979 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z603 15),Z4520,(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R u1 Z1663 1),(R (R Z5539 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u128 128),(R Z6338 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3357,(R (R Z7127 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u86 Z895 86),Z4678,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1903 117),Z5697,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,(R (R Z7286 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3955,(R (R Z7482 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1164,(R (R Z4879 u78 78) u109 109),Z1164,Z1164⟩,⟨Z2073,(R Z5837 u109 109),Z2073,Z2073⟩,⟨(R u57 Z2922 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4374 u29 29) u93 93),(R Z7805 u47 47),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R (R Z5336 u29 29) u93 93),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2287,Z6162,Z2287,Z2287⟩,⟨Z3094,(R Z7023 u46 46),Z3094,Z3094⟩⟩,⟨⟨Z664,(R Z4565 u106 106),Z664,Z664⟩,⟨(R Z1760 u106 106),(R (R Z5556 u29 29) u93 93),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,(R (R Z6400 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3456,(R Z7159 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u91 Z954 91),Z4718,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1961,(R Z5725 u109 109),Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3738,(R Z7316 u46 46),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,Z7343,(R u1 Z8 1)⟩,⟨(R u4 Z973 4),Z4731,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1967,(R Z5730 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2756 53),(R Z6702 u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z3994 u29 29) u78 78) u93 93),(R (R Z7511 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1174,(R Z4884 u78 78),Z1174,Z1174⟩,⟨Z2080,Z5846,Z2080,Z2080⟩,⟨(R u121 Z2933 121),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4382 u29 29) u93 93) u106 106),(R Z7813 u46 46),(R u65 Z427 65)⟩,⟨(R u91 Z1388 91),(R Z5355 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2293,Z6178,Z2293,Z2293⟩,⟨Z3102,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R Z677 u46 46),(R Z4573 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,(R (R (R Z5562 u29 29) u93 93) u109 109),Z1765,Z1765⟩,⟨Z2623,Z6418,Z2623,Z2623⟩,⟨Z3489,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R (R Z7376 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4819 u29 29) u78 78) u93 93),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2004,(R (R Z5763 u106 106) u109 109),Z2004,Z2004⟩,⟨(R u53 Z2808 53),Z6743,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4025 u78 78),(R Z7670 u47 47),(R Z251 u22 22)⟩,⟨(R u86 Z1224 86),(R Z4900 u78 78),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R Z6913 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z493,(R (R Z4409 u29 29) u93 93),(R (R (R Z7839 u46 46) u64 64) u128 128),Z493⟩,⟨(R u32 Z1512 32),Z5399,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2448 u109 109),Z6246,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3203,(R Z7064 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4608,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u4 Z1825 4),(R (R Z5578 u29 29) u93 93),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2674,(R (R Z6492 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3617,Z7196,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R Z7430 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1116 86),(R Z4848 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2027,(R Z5786 u106 106),Z2027,Z2027⟩,⟨(R u117 Z2846 117),Z6777,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z333 u79 79),Z4206,(R (R Z7726 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1305,(R (R Z5234 u29 29) u93 93),Z1305,Z1305⟩,⟨Z2233,(R (R Z6028 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z3000 57),Z6940,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4490,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1611 32),(R (R Z5528 u29 29) u93 93),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2487,Z6298,Z2487,Z2487⟩,⟨(R Z3260 u128 128),(R Z7091 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4647 u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1862 68),(R (R Z5664 u106 106) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2709,(R (R Z6565 u64 64) u128 128),Z2709,Z2709⟩,⟨Z3680,Z7260,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R Z7457 u46 46),(R u68 Z161 68)⟩,⟨Z1135,(R (R Z4865 u78 78) u106 106),Z1135,Z1135⟩,⟨Z2058,(R Z5823 u109 109),Z2058,Z2058⟩,⟨Z2901,(R (R Z6838 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z371 68),(R Z4275 u106 106),(R Z7783 u46 46),(R u68 Z371 68)⟩,⟨Z1339,Z5306,Z1339,Z1339⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨Z3052,(R (R Z7000 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4532,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1700 65),(R (R (R Z5544 u29 29) u93 93) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3380,Z7135,Z3380,Z3380⟩⟩,⟨⟨Z914,Z4689,Z914,Z914⟩,⟨Z1924,(R Z5708 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,Z7295,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7356,(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4785 u29 29) u78 78) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z5740,Z1972,Z1972⟩,⟨(R u117 Z2780 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4005 u78 78),(R (R Z7577 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1182,(R Z4888 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6887,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,(R (R (R Z4390 u29 29) u93 93) u109 109),(R Z7819 u46 46),Z436⟩,⟨(R u91 Z1392 91),Z5364,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6210,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7037,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4579 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1788,(R (R Z5566 u29 29) u93 93),Z1788,Z1788⟩,⟨Z2649,Z6442,Z2649,Z2649⟩,⟨Z3500,Z7176,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R (R Z7387 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1023,(R (R (R Z4823 u29 29) u78 78) u93 93),Z1023,Z1023⟩,⟨Z2010,(R Z5768 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2818 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4033 u78 78),(R (R Z7681 u64 64) u128 128),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5194 u29 29) u93 93),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2215 u47 47),Z5978,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2953 57),Z6920,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4416 u29 29) u93 93),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u91 Z535 91)⟩,⟨(R u86 Z1544 86),Z5407,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2452 u79 79),Z6260,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R Z3207 u128 128),Z7068,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u32 Z772 32),Z4619,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1833 4),(R (R Z5582 u29 29) u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2680,Z6514,Z2680,Z2680⟩,⟨Z3633,(R (R Z7201 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,Z7439,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1120 86),(R Z4852 u78 78),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2032,(R Z5793 u109 109),Z2032,Z2032⟩,⟨Z2859,Z6787,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R Z4222 u109 109),(R (R Z7740 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u57 Z3011 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4498,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1618 32),(R (R (R Z5532 u29 29) u93 93) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2495,Z6314,Z2495,Z2495⟩,⟨Z3337,(R (R Z7106 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z859,Z4652,Z859,Z859⟩,⟨Z1871,(R Z5682 u109 109),Z1871,Z1871⟩,⟨Z2715,(R Z6590 u47 47),Z2715,Z2715⟩,⟨Z3686,(R Z7269 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R Z7464 u46 46),(R u68 Z165 68)⟩,⟨Z1153,(R Z4870 u78 78),Z1153,Z1153⟩,⟨Z2065,(R Z5828 u109 109),Z2065,Z2065⟩,⟨Z2908,(R Z6845 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z378 68),Z4302,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R (R Z5328 u29 29) u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2268,Z6126,Z2268,Z2268⟩,⟨(R Z3074 u64 64),Z7009,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z653,Z4551,Z653,Z653⟩,⟨Z1723,(R (R (R Z5548 u29 29) u93 93) u106 106),Z1723,Z1723⟩,⟨Z2581,Z6366,Z2581,Z2581⟩,⟨Z3417,(R (R Z7144 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R Z938 u27 27),Z4696,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1948 u46 46),(R Z5716 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2743 117),(R Z6662 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3726,Z7299,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R (R Z7361 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z4794 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z5749,Z1976,Z1976⟩,⟨(R u117 Z2784 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4011 u78 78) u106 106),(R Z7620 u47 47),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),(R Z4892 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),Z5865,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),(R Z6898 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,(R (R Z4397 u29 29) u93 93),(R Z7824 u47 47),Z461⟩,⟨(R u91 Z1422 91),(R Z5376 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6224 u47 47),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7049 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4588 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1808,(R (R Z5570 u29 29) u93 93),Z1808,Z1808⟩,⟨Z2665,Z6454,Z2665,Z2665⟩,⟨Z3546,Z7183,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3828,(R (R Z7392 u46 46) u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2016,(R Z5775 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2822 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z310,(R Z4040 u78 78),(R (R Z7687 u64 64) u128 128),Z310⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5226 u29 29) u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨(R u121 Z2973 121),Z6926,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4472,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u32 Z1562 32),Z5417,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6278 u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7074,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4628 u109 109),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1838 4),(R (R Z5586 u29 29) u93 93),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R (R Z6530 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3642,(R Z7224 u47 47),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3868,Z7444,(R u4 Z146 4)⟩,⟨(R u86 Z1124 86),(R Z4856 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2044,Z5806,Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z6791,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4248,(R (R Z7758 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1328,(R (R Z5269 u106 106) u109 109),Z1328,Z1328⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨(R u121 Z3028 121),(R Z6968 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4510,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5536 u29 29) u93 93),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2503 u128 128),Z6330,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3352,Z7123,Z3352,Z3352⟩⟩,⟨⟨(R Z887 u22 22),Z4674,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u53 Z1888 53),Z5687,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2721 53),Z6610,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R Z7279 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3926,(R Z7475 u46 46),(R u68 Z169 68)⟩,⟨Z1160,(R (R Z4876 u78 78) u109 109),Z1160,Z1160⟩,⟨Z2070,(R Z5834 u109 109),Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R Z6859 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4311,Z7801,(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R (R Z5332 u29 29) u93 93) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2276,Z6150,Z2276,Z2276⟩,⟨Z3087,(R Z7018 u46 46),Z3087,Z3087⟩⟩,⟨⟨Z658,(R (R Z4558 u106 106) u109 109),Z658,Z658⟩,⟨Z1735,(R (R Z5553 u29 29) u93 93),Z1735,Z1735⟩,⟨Z2601,(R Z6386 u46 46),Z2601,Z2601⟩,⟨Z3430,(R (R Z7151 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u91 Z945 91),Z4706,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1954,Z5721,Z1954,Z1954⟩,⟨(R u117 Z2748 117),(R Z6674 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7304 u47 47),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R Z7366 u46 46),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z4815 u29 29) u78 78) u93 93),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1998 u47 47),(R Z5756 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6738,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z228,(R Z4016 u78 78),(R (R Z7651 u64 64) u128 128),Z228⟩,⟨(R u86 Z1212 86),(R Z4896 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2151,Z5871,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z6905,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4404 u29 29) u93 93),(R Z7833 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1435,Z5387,Z1435,Z1435⟩,⟨Z2432,Z6234,Z2432,Z2432⟩,⟨(R (R Z3181 u46 46) u64 64),Z7058,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4598,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1816,(R (R Z5574 u29 29) u93 93),Z1816,Z1816⟩,⟨Z2669,Z6474,Z2669,Z2669⟩,⟨Z3570,Z7190,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R Z7407 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1107 86),(R Z4843 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2023,(R Z5781 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2836 117),Z6773,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4048 u78 78),(R Z7708 u46 46),(R Z328 u79 79)⟩,⟨Z1296,(R (R Z5230 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2225,(R Z6014 u46 46),Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4482 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z5524 u29 29) u93 93) u109 109),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2481,Z6286,Z2481,Z2481⟩,⟨Z3256,(R Z7079 u47 47),Z3256,Z3256⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4637 u109 109),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1854 68),Z5657,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6550,Z2701,Z2701⟩,⟨Z3671,(R Z7245 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3876,(R Z7450 u47 47),(R u4 Z156 4)⟩,⟨(R u86 Z1128 86),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2053,Z5814,Z2053,Z2053⟩,⟨Z2892,(R Z6825 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4260 u29 29) u93 93),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1335,(R Z5286 u109 109),Z1335,Z1335⟩,⟨Z2254,Z6094,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4522 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u65 Z1689 65),(R (R Z5540 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6340 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3359,Z7128,Z3359,Z3359⟩⟩,⟨⟨(R u86 Z897 86),Z4679,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u117 Z1907 117),Z5699,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3971,(R (R Z7483 u46 46) u47 47),(R u68 Z173 68)⟩,⟨Z1165,(R (R Z4880 u78 78) u109 109),Z1165,Z1165⟩,⟨Z2076,Z5838,Z2076,Z2076⟩,⟨(R u57 Z2929 57),(R Z6870 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4376 u29 29) u93 93),Z7806,(R u65 Z418 65)⟩,⟨(R u91 Z1381 91),(R (R Z5337 u29 29) u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2289 u106 106),(R (R Z6166 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3098,(R (R Z7026 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z666,(R Z4566 u106 106),Z666,Z666⟩,⟨Z1761,(R (R Z5557 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2608,Z6402,Z2608,Z2608⟩,⟨Z3458,(R Z7160 u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u91 Z958 91),Z4719,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,(R Z5726 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2752 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3739,(R Z7328 u46 46),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z7348,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4732,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R Z5731 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2758 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z3996 u29 29) u78 78) u93 93),(R (R Z7521 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1177,(R Z4885 u78 78),Z1177,Z1177⟩,⟨Z2081,Z5849,Z2081,Z2081⟩,⟨(R u121 Z2934 121),Z6884,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4384 u29 29) u93 93) u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u91 Z1389 91),Z5356,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2294 u106 106),Z6182,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3103 u128 128),(R Z7034 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4574 u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1770,(R (R (R Z5563 u29 29) u93 93) u109 109),Z1770,Z1770⟩,⟨Z2634,Z6422,Z2634,Z2634⟩,⟨Z3491,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R Z7379 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4820 u29 29) u78 78) u93 93),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2005,(R (R Z5765 u106 106) u109 109),Z2005,Z2005⟩,⟨(R u53 Z2809 53),(R Z6744 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z254 u22 22),(R Z4027 u78 78),(R (R Z7672 u64 64) u128 128),(R Z254 u22 22)⟩,⟨(R Z1233 u96 96),(R Z4901 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z5966,Z2198,Z2198⟩,⟨(R u57 Z2950 57),(R Z6914 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4410 u29 29) u93 93),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z517 u27 27)⟩,⟨(R u32 Z1513 32),Z5402,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6250,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3204,(R Z7065 u47 47),Z3204,Z3204⟩⟩,⟨⟨(R u15 Z762 15),Z4609,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1827 4),(R (R Z5579 u29 29) u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2675,Z6494,Z2675,Z2675⟩,⟨Z3619,Z7197,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R Z7431 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1117 86),(R (R Z4849 u78 78) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2028,(R Z5787 u106 106),Z2028,Z2028⟩,⟨(R u117 Z2847 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,Z4211,(R (R (R Z7729 u46 46) u64 64) u128 128),Z334⟩,⟨Z1311,Z5247,Z1311,Z1311⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u57 Z3001 57),Z6941,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4494,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1612 32),(R (R Z5529 u29 29) u93 93),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2489,Z6302,Z2489,Z2489⟩,⟨Z3263,(R (R Z7094 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z840 65),(R Z4648 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z5670 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2710,(R (R Z6566 u64 64) u128 128),Z2710,Z2710⟩,⟨Z3682,(R Z7261 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R Z7458 u47 47),(R u68 Z162 68)⟩,⟨Z1137,(R (R Z4866 u78 78) u106 106),Z1137,Z1137⟩,⟨Z2059,(R Z5825 u109 109),Z2059,Z2059⟩,⟨Z2904,Z6839,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z372 68),(R Z4282 u109 109),(R Z7784 u47 47),(R u68 Z372 68)⟩,⟨Z1340,Z5310,Z1340,Z1340⟩,⟨Z2265,Z6114,Z2265,Z2265⟩,⟨Z3062,(R Z7005 u46 46),Z3062,Z3062⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4538,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1706,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6354,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3382,(R (R Z7136 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨Z1937,(R (R Z5709 u106 106) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,Z7296,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,Z7357,(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R (R Z4789 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z5742,Z1973,Z1973⟩,⟨(R u117 Z2781 117),Z6716,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4008 u78 78),(R (R Z7587 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u32 Z1187 32),(R Z4889 u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2089 57),Z5860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6891,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7820 u47 47),Z440⟩,⟨(R u91 Z1393 91),Z5372,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2320 u46 46),Z6214,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7038,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4585 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,(R (R Z5567 u29 29) u93 93),Z1789,Z1789⟩,⟨Z2658,(R (R Z6446 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7388 u46 46),Z35⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4824 u29 29) u78 78) u93 93),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2011,(R Z5769 u106 106),Z2011,Z2011⟩,⟨(R u53 Z2819 53),Z6749,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R Z4034 u78 78),(R Z7683 u46 46),Z281⟩,⟨(R u121 Z1270 121),(R (R Z5223 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z5982,Z2216,Z2216⟩,⟨(R u57 Z2954 57),Z6922,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4418 u29 29) u93 93),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),Z5411,(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2453 u79 79) u109 109),Z6266,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3208 u128 128),Z7071,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u32 Z774 32),(R Z4624 u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1834 4),(R (R Z5583 u29 29) u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R Z6518 u46 46),Z2681,Z2681⟩,⟨Z3637,(R Z7212 u47 47),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R Z7440 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1121 86),(R Z4853 u78 78),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2033,(R Z5794 u109 109),Z2033,Z2033⟩,⟨Z2865,Z6788,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z341 4),Z4230,(R Z7744 u46 46),(R u4 Z341 4)⟩,⟨Z1319,(R Z5260 u109 109),Z1319,Z1319⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R u57 Z3013 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4499,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1620 32),(R (R Z5533 u29 29) u93 93),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2498,Z6318,Z2498,Z2498⟩,⟨Z3339,(R Z7114 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z864,Z4656,Z864,Z864⟩,⟨(R u53 Z1874 53),(R Z5684 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2716,Z6594,Z2716,Z2716⟩,⟨Z3690,(R (R Z7271 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3885,(R (R Z7467 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1154,(R Z4872 u78 78),Z1154,Z1154⟩,⟨Z2066,(R Z5829 u109 109),Z2066,Z2066⟩,⟨(R Z2909 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z4303,Z7797,(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R (R Z5329 u29 29) u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2273,Z6130,Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R Z7012 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z654,(R Z4553 u106 106),Z654,Z654⟩,⟨Z1726,(R (R (R Z5549 u29 29) u93 93) u106 106),Z1726,Z1726⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3418,Z7147,Z3418,Z3418⟩⟩,⟨⟨Z940,Z4698,Z940,Z940⟩,⟨(R Z1949 u46 46),Z5718,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2744 117),Z6666,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,Z7301,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7362,(R u65 Z23 65)⟩,⟨(R u4 Z990 4),(R Z4795 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨(R u117 Z2785 117),Z6732,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4012 u78 78) u106 106),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R Z1205 u22 22),(R Z4893 u78 78),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5866,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2942 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R (R Z4398 u29 29) u93 93),(R (R Z7826 u64 64) u128 128),Z462⟩,⟨(R u91 Z1424 91),(R Z5379 u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6226,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3158,(R (R Z7052 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z717 15),(R Z4590 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1813,(R (R Z5571 u29 29) u93 93),Z1813,Z1813⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3560,(R Z7184 u46 46),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3829,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4840 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2018,(R Z5776 u106 106),Z2018,Z2018⟩,⟨(R u117 Z2833 117),Z6764,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z311,(R Z4044 u78 78),(R (R Z7696 u64 64) u128 128),Z311⟩,⟨Z1288,(R (R (R Z5227 u29 29) u93 93) u109 109),Z1288,Z1288⟩,⟨Z2221,Z6002,Z2221,Z2221⟩,⟨(R u121 Z2974 121),(R Z6928 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4473 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5521 u29 29) u93 93),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6280 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z7076,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4630 u109 109),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1848 68),(R Z5653 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,(R (R Z6532 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3644,(R Z7234 u46 46),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,Z7447,(R u4 Z152 4)⟩,⟨(R u86 Z1125 86),(R Z4857 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2046,Z5808,Z2046,Z2046⟩,⟨(R Z2881 u64 64),(R (R Z6792 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4250,(R Z7759 u46 46),(R u4 Z351 4)⟩,⟨Z1330,(R Z5271 u106 106),Z1330,Z1330⟩,⟨Z2243,Z6082,Z2243,Z2243⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6970 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4512,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5537 u29 29) u93 93),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2504 u128 128),(R Z6334 u46 46),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3353,(R Z7124 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R Z890 u22 22),Z4676,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u53 Z1891 53),Z5693,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2724 53),Z6622,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R Z7280 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3934 u106 106),(R Z7476 u47 47),(R u68 Z170 68)⟩,⟨Z1161,(R (R Z4877 u78 78) u109 109),Z1161,Z1161⟩,⟨Z2071,(R Z5835 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4312,(R (R Z7802 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u91 Z1377 91),(R (R Z5334 u29 29) u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2278,(R Z6154 u46 46),Z2278,Z2278⟩,⟨Z3092,(R Z7019 u47 47),Z3092,Z3092⟩⟩,⟨⟨Z660,(R (R Z4560 u106 106) u109 109),Z660,Z660⟩,⟨Z1736,(R (R Z5554 u29 29) u93 93),Z1736,Z1736⟩,⟨Z2602,Z6394,Z2602,Z2602⟩,⟨Z3451,(R Z7154 u46 46),Z3451,Z3451⟩⟩,⟨⟨(R u91 Z948 91),Z4707,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1957,Z5723,Z1957,Z1957⟩,⟨(R u117 Z2749 117),(R Z6678 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,Z7305,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R Z7367 u47 47),(R u65 Z27 65)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z4816 u29 29) u78 78) u93 93) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z5759 u106 106),Z2000,Z2000⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6739,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z243,(R (R Z4017 u78 78) u109 109),(R (R Z7659 u64 64) u128 128),Z243⟩,⟨Z1215,(R Z4897 u78 78),Z1215,Z1215⟩,⟨(R Z2157 u46 46),Z5872,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,Z6908,Z2946,Z2946⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4405 u29 29) u93 93),(R Z7834 u47 47),(R Z490 u106 106)⟩,⟨Z1436,(R Z5396 u109 109),Z1436,Z1436⟩,⟨Z2433,Z6236,Z2433,Z2433⟩,⟨(R (R Z3182 u46 46) u64 64),Z7059,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4600,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1817,(R (R Z5575 u29 29) u93 93),Z1817,Z1817⟩,⟨Z2670,(R Z6482 u47 47),Z2670,Z2670⟩,⟨Z3613,Z7191,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R (R Z7410 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1110 86),(R Z4845 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2024,(R Z5782 u106 106),Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z6774,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4197 u29 29) u93 93),(R (R Z7711 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1299,(R (R Z5231 u29 29) u93 93),Z1299,Z1299⟩,⟨Z2226,(R Z6018 u47 47),Z2226,Z2226⟩,⟨(R u121 Z2981 121),Z6936,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4484 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1607 32),(R (R Z5525 u29 29) u93 93),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2482,(R (R Z6290 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3257,Z7080,Z3257,Z3257⟩⟩,⟨⟨Z811,(R Z4638 u109 109),Z811,Z811⟩,⟨(R u68 Z1857 68),Z5658,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,(R Z6554 u46 46),Z2703,Z2703⟩,⟨Z3674,(R (R Z7247 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,Z7451,(R u4 Z158 4)⟩,⟨Z1129,(R (R Z4862 u78 78) u106 106),Z1129,Z1129⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨Z2895,(R (R Z6828 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z365 68),Z4266,(R (R Z7768 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1336,(R Z5291 u109 109),Z1336,Z1336⟩,⟨Z2256,(R (R Z6098 u64 64) u128 128),Z2256,Z2256⟩,⟨(R u121 Z3039 121),(R Z6989 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4528,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u65 Z1692 65),(R (R Z5541 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6342,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,Z7131,Z3373,Z3373⟩⟩,⟨⟨(R u86 Z901 86),Z4680,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 Z1909 117),Z5700,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),Z6634,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,(R Z7290 u47 47),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3982 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1167,(R (R Z4881 u78 78) u109 109),Z1167,Z1167⟩,⟨Z2077,Z5839,Z2077,Z2077⟩,⟨(R u121 Z2930 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4378 u29 29) u93 93),(R (R Z7807 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R (R Z5338 u29 29) u93 93),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2290 u106 106),(R (R Z6168 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7027 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z669,(R Z4568 u106 106),Z669,Z669⟩,⟨(R Z1762 u106 106),(R (R (R Z5559 u29 29) u93 93) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,Z6406,Z2609,Z2609⟩,⟨Z3460,(R (R Z7162 u64 64) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u91 Z961 91),Z4726,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1964,(R Z5727 u109 109),Z1964,Z1964⟩,⟨Z2753,(R (R Z6690 u46 46) u47 47),Z2753,Z2753⟩,⟨Z3741,(R Z7339 u46 46),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R Z7349 u46 46),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R (R Z4770 u29 29) u78 78) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,Z5732,Z1970,Z1970⟩,⟨(R u53 Z2759 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4002 u78 78),(R (R Z7530 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1178,(R Z4886 u78 78),Z1178,Z1178⟩,⟨Z2082,Z5852,Z2082,Z2082⟩,⟨(R u121 Z2935 121),Z6885,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4388 u29 29) u93 93),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u91 Z1390 91),Z5359,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6186,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3104 u128 128),(R (R (R Z7035 u47 47) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4577 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1782,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1782,Z1782⟩,⟨Z2635,Z6426,Z2635,Z2635⟩,⟨Z3495,(R (R Z7172 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7383,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z4821 u29 29) u78 78) u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,(R (R Z5766 u106 106) u109 109),Z2007,Z2007⟩,⟨(R u53 Z2810 53),(R Z6745 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4028 u78 78),(R Z7675 u47 47),(R u86 Z264 86)⟩,⟨Z1235,(R Z4902 u78 78),Z1235,Z1235⟩,⟨(R Z2210 u47 47),Z5970,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2951 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z523,(R (R Z4413 u29 29) u93 93),(R (R Z7842 u64 64) u128 128),Z523⟩,⟨(R u32 Z1516 32),Z5405,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6254,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R Z3205 u128 128),Z7066,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4612,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1828 4),(R (R Z5580 u29 29) u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2677,Z6506,Z2677,Z2677⟩,⟨Z3620,(R Z7198 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1118 86),(R Z4850 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2029,(R Z5788 u106 106),Z2029,Z2029⟩,⟨(R u117 Z2848 117),Z6783,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4214 u106 106),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1313,Z5257,Z1313,Z1313⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u57 Z3002 57),(R Z6942 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4496,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1614 32),(R (R Z5530 u29 29) u93 93),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2491,Z6306,Z2491,Z2491⟩,⟨Z3325,Z7096,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z843 65),Z4649,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R Z5671 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2713,(R (R Z6568 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3683,(R Z7262 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R (R Z7460 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1141,(R (R Z4867 u78 78) u106 106),Z1141,Z1141⟩,⟨Z2061,(R Z5826 u109 109),Z2061,Z2061⟩,⟨(R Z2906 u128 128),Z6843,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z4291,(R Z7788 u47 47),(R u68 Z373 68)⟩,⟨(R u91 Z1368 91),Z5311,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2266,Z6118,Z2266,Z2266⟩,⟨Z3072,(R Z7006 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4548,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1712,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1712,Z1712⟩,⟨Z2560,Z6358,Z2560,Z2560⟩,⟨Z3413,(R Z7141 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z924,Z4692,Z924,Z924⟩,⟨(R Z1945 u46 46),(R Z5714 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z6654,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,Z7297,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7358 u46 46),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z4792 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z5744,Z1974,Z1974⟩,⟨(R u117 Z2782 117),Z6725,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4009 u78 78) u106 106),(R (R Z7596 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u32 Z1191 32),(R Z4890 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z5861,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6893,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z453,(R (R Z4394 u29 29) u93 93),Z7821,Z453⟩,⟨Z1394,(R Z5373 u106 106),Z1394,Z1394⟩,⟨Z2388,(R Z6218 u46 46),Z2388,Z2388⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7042,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4586 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1790,(R (R Z5568 u29 29) u93 93),Z1790,Z1790⟩,⟨Z2660,(R (R Z6448 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3538,Z7180,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3826,(R Z7389 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4825 u29 29) u78 78) u93 93),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2012,(R Z5771 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R Z6760 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4037 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u15 Z301 15)⟩,⟨(R u121 Z1271 121),(R (R Z5224 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z5986,Z2217,Z2217⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R (R Z4420 u29 29) u93 93),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z546⟩,⟨Z1553,Z5414,Z1553,Z1553⟩,⟨Z2454,Z6270,Z2454,Z2454⟩,⟨Z3209,Z7072,Z3209,Z3209⟩⟩,⟨⟨(R u32 Z777 32),(R Z4625 u109 109),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u4 Z1836 4),(R (R Z5584 u29 29) u93 93),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,Z6526,Z2690,Z2690⟩,⟨Z3639,Z7220,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R Z7441 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1122 86),(R Z4854 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2038,(R Z5795 u109 109),Z2038,Z2038⟩,⟨Z2871,(R Z6789 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z345 4),Z4238,(R (R Z7747 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1325,Z5262,Z1325,Z1325⟩,⟨Z2240,Z6054,Z2240,Z2240⟩,⟨(R u121 Z3026 121),Z6964,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4502,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1623 32),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2501 u128 128),Z6322,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3341,(R (R Z7117 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z879,Z4668,Z879,Z879⟩,⟨(R u53 Z1879 53),(R Z5685 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2717,(R (R Z6598 u64 64) u128 128),Z2717,Z2717⟩,⟨Z3691,(R Z7274 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,Z7468,(R u68 Z167 68)⟩,⟨Z1157,(R Z4874 u78 78),Z1157,Z1157⟩,⟨Z2067,(R Z5830 u109 109),Z2067,Z2067⟩,⟨(R Z2910 u128 128),(R Z6852 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z384,Z4309,(R Z7799 u46 46),Z384⟩,⟨(R u91 Z1373 91),(R (R (R Z5330 u29 29) u93 93) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2274,Z6142,Z2274,Z2274⟩,⟨(R Z3078 u64 64),(R Z7013 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z655,(R Z4554 u106 106),Z655,Z655⟩,⟨Z1729,(R (R (R Z5550 u29 29) u93 93) u106 106),Z1729,Z1729⟩,⟨Z2585,Z6378,Z2585,Z2585⟩,⟨Z3422,(R Z7148 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z941 u27 27),Z4702,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1950 u46 46),Z5719,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2745 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,Z7302,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,Z7364,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4798 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1981,Z5752,Z1981,Z1981⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6733,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4013 u78 78),(R Z7639 u46 46),(R u65 Z219 65)⟩,⟨(R u86 Z1209 86),(R Z4894 u78 78),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2138,Z5867,Z2138,Z2138⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R (R Z4400 u29 29) u93 93),(R (R (R Z7831 u47 47) u64 64) u128 128),Z464⟩,⟨(R u91 Z1429 91),(R Z5380 u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z6230 u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7053,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4596,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1814,(R (R Z5572 u29 29) u93 93),Z1814,Z1814⟩,⟨Z2667,Z6466,Z2667,Z2667⟩,⟨Z3566,(R Z7185 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3830,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1104 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2021,(R Z5778 u106 106),Z2021,Z2021⟩,⟨(R u117 Z2834 117),Z6769,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z317,(R Z4045 u78 78),(R (R Z7704 u64 64) u128 128),Z317⟩,⟨Z1290,(R (R Z5228 u29 29) u93 93),Z1290,Z1290⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,⟨(R u121 Z2976 121),(R Z6929 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4474 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u15 Z1573 15),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6282 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7077,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4632 u109 109),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u68 Z1851 68),Z5654,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,Z6536,Z2697,Z2697⟩,⟨Z3649,(R Z7235 u47 47),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,Z7448,(R u4 Z153 4)⟩,⟨(R u86 Z1126 86),(R Z4858 u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2050,Z5810,Z2050,Z2050⟩,⟨(R Z2883 u64 64),(R (R Z6805 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4257 u29 29) u93 93),(R (R Z7762 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1331,(R Z5276 u106 106),Z1331,Z1331⟩,⟨Z2245,(R Z6086 u46 46),Z2245,Z2245⟩,⟨(R u121 Z3036 121),(R Z6978 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4514 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5538 u29 29) u93 93),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2505 u128 128),(R Z6336 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3355,Z7126,Z3355,Z3355⟩⟩,⟨⟨(R u86 Z891 86),Z4677,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u117 Z1900 117),Z5695,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2725 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3708,(R (R Z7282 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3939,(R (R Z7478 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1163,(R (R Z4878 u78 78) u109 109),Z1163,Z1163⟩,⟨Z2072,(R Z5836 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R Z6865 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4373 u29 29) u93 93),(R Z7804 u46 46),(R u1 Z396 1)⟩,⟨(R u91 Z1378 91),(R (R Z5335 u29 29) u93 93),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2285,(R Z6158 u47 47),Z2285,Z2285⟩,⟨Z3093,(R (R Z7021 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z663,(R Z4564 u106 106),Z663,Z663⟩,⟨Z1744,(R (R Z5555 u29 29) u93 93),Z1744,Z1744⟩,⟨Z2606,(R (R Z6398 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3454,(R Z7155 u47 47),Z3454,Z3454⟩⟩,⟨⟨Z950,Z4708,Z950,Z950⟩,⟨Z1959,Z5724,Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z6682,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3737,(R (R Z7306 u64 64) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3791,(R (R Z7369 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4817 u29 29) u78 78) u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),(R Z5760 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z4020 u78 78) u109 109),(R Z7663 u46 46),(R Z249 u22 22)⟩,⟨Z1218,(R Z4898 u78 78),Z1218,Z1218⟩,⟨(R Z2159 u46 46),Z5954,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2947 57),Z6909,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4406 u29 29) u93 93),(R (R Z7836 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1446 u96 96),Z5397,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2435,Z6238,Z2435,Z2435⟩,⟨(R (R Z3184 u46 46) u64 64),Z7062,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z758,Z4602,Z758,Z758⟩,⟨Z1818,(R (R Z5576 u29 29) u93 93),Z1818,Z1818⟩,⟨Z2671,Z6486,Z2671,Z2671⟩,⟨Z3614,Z7193,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3837,Z7412,Z88⟩,⟨(R u86 Z1113 86),(R Z4846 u78 78),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2025,(R Z5783 u106 106),Z2025,Z2025⟩,⟨(R u117 Z2844 117),(R Z6775 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z330,(R (R Z4198 u29 29) u93 93),(R (R Z7717 u64 64) u128 128),Z330⟩,⟨Z1300,(R (R Z5232 u29 29) u93 93),Z1300,Z1300⟩,⟨Z2228,Z6022,Z2228,Z2228⟩,⟨(R Z2998 u106 106),Z6937,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u4 Z563 4),Z4488,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1608 32),(R (R Z5526 u29 29) u93 93),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2484,(R (R Z6292 u64 64) u128 128),Z2484,Z2484⟩,⟨(R Z3258 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4642 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z5661,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2706,(R Z6556 u46 46),Z2706,Z2706⟩,⟨Z3675,(R Z7254 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3878,(R (R Z7452 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1130,(R (R Z4863 u78 78) u106 106),Z1130,Z1130⟩,⟨Z2056,(R Z5819 u109 109),Z2056,Z2056⟩,⟨Z2897,Z6834,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z366 68),(R Z4273 u106 106),(R Z7773 u47 47),(R u68 Z366 68)⟩,⟨Z1337,Z5292,Z1337,Z1337⟩,⟨Z2258,(R (R Z6100 u64 64) u128 128),Z2258,Z2258⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6991 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z4529,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R (R (R Z5542 u29 29) u93 93) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6346 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3375,(R Z7133 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z903 86),Z4682,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 Z1913 117),Z5701,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R Z6642 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3715,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z175,(R Z3984 u78 78),(R (R (R Z7487 u47 47) u64 64) u128 128),Z175⟩,⟨Z1169,(R (R Z4882 u78 78) u109 109),Z1169,Z1169⟩,⟨Z2078,Z5842,Z2078,Z2078⟩,⟨(R u121 Z2931 121),(R (R Z6878 u46 46) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4380 u29 29) u93 93),(R (R Z7811 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u91 Z1386 91),(R (R Z5339 u29 29) u93 93),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2291 u106 106),Z6170,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3100 u128 128),(R Z7028 u47 47),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4570 u106 106),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1763 u106 106),(R (R (R Z5560 u29 29) u93 93) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2611,Z6410,Z2611,Z2611⟩,⟨Z3467,(R (R Z7167 u46 46) u47 47),Z3467,Z3467⟩⟩,⟨⟨Z966,Z4729,Z966,Z966⟩,⟨Z1965,(R Z5728 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2754 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3756,(R Z7340 u47 47),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31834 ok31834)
