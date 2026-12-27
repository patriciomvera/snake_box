import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s40222 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 999900282413105208) (lf 90117)) (node (lf 3288670245) (lf 14630821978) (lf 1153049062854688862) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 1026932871938015286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 972880880249536572) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3293529) (lf 1153024869437767712) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 102265185058846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 9298185946023162839116) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1153018271025725452) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 3539327) (lf 8560081975002093977638) (lf 12013723795)) (node (lf 64324987297813) (lf 112161729380396) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794259) (lf 9298276031209849946212) (lf 1794259) (lf 1794259)) (node (lf 8121147495) (lf 6789194530728616263694) (lf 8121147495) (lf 8121147495))) (node (node (lf 122608365609119) (lf 12080021509) (lf 8560172056890246201400) (lf 122608365609119)) (node (lf 11658900734477227950124) (lf 138550143057966) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 52232909938767) (lf 124807858536518) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304358953183) (lf 936849882931986452) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1204359) (lf 3424567) (lf 999907978994499654) (lf 1204359)) (node (lf 8560118009301034123428) (lf 16644104312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 1135026961187029046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1130531063778312272) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11611021453) (lf 3539301) (lf 936836689597956128) (lf 11611021453)) (node (lf 105015240155307) (lf 119857371365406) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 139651802185806) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 999876089399181324) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 1144001175697211422) (lf 7231952435987167510576) (lf 2214797333)) (node (lf 11437512784544570728498) (lf 1035922479812231212) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 103367511432038939215151174) (lf 1022413881831981068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1153024868229808142) (lf 2039929) (lf 2039929))) (node (node (lf 10805829777) (lf 1105974) (lf 7674728343549600366652) (lf 10805829777)) (node (lf 8523341883) (lf 1135006070465806388) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612319) (lf 1022439171941974048) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249059068) (lf 118753430536212) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1613957) (lf 3547567) (lf 6493992592248802672672) (lf 1613957)) (node (lf 12550758563) (lf 1117019160485757030) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 117660227125306) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 792710503452540940) (lf 909411) (lf 909411))) (node (node (lf 113811198697611) (lf 3285391) (lf 7969786163542802956324) (lf 113811198697611)) (node (lf 8781505959783715618958) (lf 6641611587432091074604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 9150621006130030886998) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488242360368) (lf 1044913185855012878) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1532051) (lf 11543085063) (lf 7674701315354766327856) (lf 1532051)) (node (lf 101716906541208) (lf 837765192095285294) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804653068439) (lf 1022421578547707918) (lf 135804653068439) (lf 135804653068439)) (node (lf 136904835801273) (lf 1153049057485979662) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414891845003001860) (lf 12482723847) (lf 1153035866567475262) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 117659824472116) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 1022421580158320678) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 999887088273571872) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187975) (lf 3457359) (lf 7674638256163890004000) (lf 1187975)) (node (lf 97318390292621) (lf 9371720695450234617886) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1135009369001164858) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 6789122472035066576908) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3506553) (lf 8560172045895129923620) (lf 5436088337)) (node (lf 97318323159184) (lf 8486313016404165951532) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843434569) (lf 139653278580836) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023603) (lf 6789122473134578204686) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 1026916381478387758) (lf 1153040263674527792) (lf 1302559)) (node (lf 12685107371) (lf 8412643134799017001006) (lf 12685107371) (lf 12685107371)) (node (lf 14564384921) (lf 124807857881108) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347516) (lf 855771894291628052) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88858040197222780681601030) (lf 1026932874287022156) (lf 8560226107782356140102) (lf 88858040197222780681601030)) (node (lf 4094107697) (lf 9298185932829023305780) (lf 4094107697) (lf 4094107697)) (node (lf 1044961022799544484) (lf 140754334122032) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3326229) (lf 828759098526203952) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286727) (lf 3457325) (lf 936852086653059132) (lf 286727)) (node (lf 7046832169) (lf 119855693824090) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 13825065014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 140750105632828) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 3440987) (lf 7969849211738563002400) (lf 13624270987)) (node (lf 26941189349391) (lf 112160789856286) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 117661569302606) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243006692703223812) (lf 837756401169678366) (lf 846767995585265702) (lf 1243006692703223812)) (node (lf 103916265447603) (lf 113261241024556) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 9298276032309361573990) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 792711605917188110) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819095695) (lf 1026919680013271092) (lf 8191291218610912624696) (lf 12819095695)) (node (lf 12685107373) (lf 1035923579323858990) (lf 12685107373) (lf 12685107373)) (node (lf 52232909873183) (lf 17181925526) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304358756543) (lf 1044938474622779412) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335435) (lf 3391803) (lf 999913476552638544) (lf 1335435)) (node (lf 3959791659) (lf 16912539772) (lf 3959791659) (lf 3959791659)) (node (lf 127007486173379) (lf 16643981366) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835915945) (lf 140754334498910) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3457383) (lf 8560262115688654241824) (lf 1171471)) (node (lf 131403519221927) (lf 126454441230366) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104501263) (lf 9150621001731984375886) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 82472901705742) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972959257) (lf 810742499852582956) (lf 8191183127821809025072) (lf 5972959257)) (node (lf 3825655861) (lf 1144008871808729132) (lf 3825655861) (lf 3825655861)) (node (lf 122610110882003) (lf 1022431474018287628) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164280) (lf 8560145012202737745934) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422855203) (lf 9060614198) (lf 936852082760745020) (lf 3422855203)) (node (lf 4228243487) (lf 102266661453876) (lf 4228243487) (lf 4228243487)) (node (lf 140202699514015) (lf 140754333990944) (lf 140202699514015) (lf 140202699514015)) (node (lf 3227907) (lf 140753058463764) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171591) (lf 3342661) (lf 7674584212968361459744) (lf 1171591)) (node (lf 33538393350181) (lf 1144040758250029158) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 119859250413626) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 1044912086343385100) (lf 811051) (lf 811051))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 6936804524210208047140) (lf 7600842263877932630150)) (node (lf 62125695688749) (lf 8043564137036567134252) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 126458467762266) (lf 122609439694991) (lf 122609439694991)) (node (lf 958547) (lf 792716007319142414) (lf 958547) (lf 958547))) (node (node (lf 1794235) (lf 94566926385196) (lf 7305793455477668479024) (lf 1794235)) (node (lf 136351858360472) (lf 1035923578652377134) (lf 136351858360472) (lf 136351858360472)) (node (lf 9076798002144061571222) (lf 140752723230734) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 101165136543764) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 125905692565667) (lf 102263507779642) (lf 7674737355146901635140) (lf 125905692565667)) (node (lf 140200551768223) (lf 9298122882434240004148) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 1044959919260631078) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 828752501456437284) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3260753) (lf 1153018272367902752) (lf 1253509)) (node (lf 97318390243469) (lf 95668115193886) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 113263388508236) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1153009474932572172) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3391869) (lf 8560181053094384680996) (lf 11879456911)) (node (lf 3959873587) (lf 9371756731943835041836) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 139653412798566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859795) (lf 7674566188674247294990) (lf 1859795) (lf 1859795))) (node (node (lf 52231030431759) (lf 95666572230702) (lf 1153043562209460272) (lf 52231030431759)) (node (lf 9224227824150620029098) (lf 8043744282121173909550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 138003608223764) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 936838887815544852) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 127005338443943) (lf 981897977524863054) (lf 999907975236386886) (lf 127005338443943)) (node (lf 1441185969646010416) (lf 9371981916323250487348) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563847118798918) (lf 1022425979412856888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211553) (lf 891809493309505584) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 140750106050620) (lf 548875)) (node (lf 12416524455) (lf 15301927012) (lf 12416524455) (lf 12416524455)) (node (lf 125907840311491) (lf 981902372551442486) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1022431477373730878) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887652990688889487364) (lf 3195229) (lf 1153025968949411872) (lf 9887652990688889487364)) (node (lf 34637770743823) (lf 113260301500446) (lf 34637770743823) (lf 34637770743823)) (node (lf 936861435992506508) (lf 981897975981359182) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 8191237151226128269324) (lf 1957999) (lf 1957999))) (node (node (lf 118208171548823) (lf 10604290078) (lf 1153025969352065062) (lf 118208171548823)) (node (lf 846777897163571364) (lf 9298140892434703007788) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14497235140) (lf 1144052852273938544) (lf 14497235140) (lf 14497235140)) (node (lf 7986667575) (lf 7305739393590442262542) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218043535) (lf 1116991671687872519) (lf 1153043562746331192) (lf 122606218043535)) (node (lf 139100905971885) (lf 9372080992216517935150) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418591) (lf 846764697520144416) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106302) (lf 140750239547412) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1044953870872936536) (lf 1597603)) (node (lf 3959775243) (lf 125353251962980) (lf 3959775243) (lf 3959775243)) (node (lf 1035941177349128326) (lf 1135043453861691446) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 5903597691702104670220) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370723237347941498886) (lf 3211625) (lf 1153043561135718432) (lf 81605370723237347941498886)) (node (lf 105015105904807) (lf 139648580960286) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 9298140915524447191126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040714415) (lf 828740400520003598) (lf 16040714415) (lf 16040714415))) (node (node (lf 14563877015) (lf 837764092583575557) (lf 7231970450385677025328) (lf 14563877015)) (node (lf 8120639543) (lf 7527082325669036064814) (lf 8120639543) (lf 8120639543)) (node (lf 135804653084887) (lf 124804099375118) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956299993) (lf 8191237152325639897102) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11476983971) (lf 138547391594550) (lf 999902477678247996) (lf 11476983971)) (node (lf 34638576148511) (lf 112162266251316) (lf 34638576148511) (lf 34638576148511)) (node (lf 1144036915530023070) (lf 1022420480512458788) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 828750302433181728) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204807) (lf 3260743) (lf 7010510433512864399392) (lf 204807)) (node (lf 90671650296583557193433100) (lf 1135043454599921784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 126456320278586) (lf 5167996939) (lf 5167996939)) (node (lf 1941731) (lf 792716007184924684) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3424627) (lf 7674692301558441803812) (lf 1140973581)) (node (lf 7583703057) (lf 9150368781461153497132) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 139652607492186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974899) (lf 936831195395260430) (lf 974899) (lf 974899))) (node (node (lf 14698373267) (lf 1135001673023848492) (lf 1153029268558086192) (lf 14698373267)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777753) (lf 137999446966292) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 114359276273684) (lf 1007707) (lf 1007707))) (node (node (lf 125906229502117) (lf 1135009369739460666) (lf 8191291225207982391364) (lf 125906229502117)) (node (lf 1144019321196232862) (lf 125356405981236) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076771388835266596) (lf 1022420481317765168) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 90170020560932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3424599) (lf 828750298540867616) (lf 1384601)) (node (lf 130304007577741) (lf 9371756724247253647390) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458688525) (lf 981896876469731404) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 1153011673955860492) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 3506557) (lf 1153035864822644772) (lf 14026940557)) (node (lf 12550824099) (lf 94565516623916) (lf 12550824099) (lf 12550824099)) (node (lf 14027440332) (lf 138555109113976) (lf 14027440332) (lf 14027440332)) (node (lf 8389599349) (lf 7674584203072756809742) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805829775) (lf 1144009971924451374) (lf 8191201146618365050936) (lf 10805829775)) (node (lf 8389107771) (lf 119858445107246) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191374922) (lf 124805308399648) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105000063164) (lf 828759092217905172) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1035920284480454790) (lf 13825531982) (lf 1153040265822011472) (lf 1035920284480454790)) (node (lf 1597507) (lf 918836583665713206) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 140752723574840) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178789) (lf 999895884366594096) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1044939577221775422) (lf 1204357)) (node (lf 15637749925) (lf 917511) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 1135024762163740726) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1022431477910601798) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940491) (lf 3375461) (lf 1153029267484344352) (lf 9731940491)) (node (lf 91277957943850287122169870) (lf 963857189192777758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027648652) (lf 126457662455886) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584210991) (lf 1153030365653811212) (lf 7584210991) (lf 7584210991))) (node (node (lf 963853893275631750) (lf 86870344990750) (lf 1153035864956862502) (lf 963853893275631750)) (node (lf 103366442524836) (lf 136350985551916) (lf 103366442524836) (lf 103366442524836)) (node (lf 1769668) (lf 124804637229068) (lf 1769668) (lf 1769668)) (node (lf 17114783975) (lf 7010609502809062080526) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846489) (lf 1144013270459334708) (lf 7969849227131725791292) (lf 2214846489)) (node (lf 1564735) (lf 12080037940) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 1022425977802244128) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 972891874627551252) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 303109) (lf 3408193) (lf 17181098076) (lf 303109)) (node (lf 11611234443) (lf 1144039658604183652) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 9298077849736501100602) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1152999579327774732) (lf 893027) (lf 893027))) (node (node (lf 113810124972175) (lf 3359083) (lf 6936768495413189017636) (lf 113810124972175)) (node (lf 7010555477762724118670) (lf 1035914783230836766) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 136353804124246) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 936826793187508238) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302675) (lf 927836090298646572) (lf 8560136023695180660784) (lf 1302675)) (node (lf 66524279119913) (lf 810743597954924590) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415255) (lf 1022408384407977998) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 1153040261392826382) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1351717) (lf 918836587625283642) (lf 8560181067388035842110) (lf 1351717)) (node (lf 69823216705567) (lf 113261777895476) (lf 69823216705567) (lf 69823216705567)) (node (lf 811075) (lf 1022413883576811558) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 891800697216483360) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598033) (lf 3457357) (lf 6936768493214165762080) (lf 598033)) (node (lf 90673421238057828838834188) (lf 6641602572536254922782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 139650460008506) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 936831195261042700) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3408249) (lf 7674701308757696561188) (lf 2214731789)) (node (lf 97318457409704) (lf 6862999537914772619308) (lf 97318457409704) (lf 97318457409704)) (node (lf 8781650092566125265038) (lf 126459138850916) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111830139851395718072385586) (lf 1044917586452348942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1548449) (lf 837765197128482862) (lf 1153030368069730352) (lf 1548449)) (node (lf 11585104751532957909034) (lf 9371783754641110941742) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248486510616) (lf 124806918242324) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056411) (lf 127553416003604) (lf 2056411) (lf 2056411))) (node (node (lf 8412526040113556504708) (lf 13690830853) (lf 140750642446404) (lf 8412526040113556504708)) (node (lf 4228358177) (lf 138550545711156) (lf 4228358177) (lf 4228358177)) (node (lf 130307497435301) (lf 936845487771353136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 891803995751366694) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2885787659) (lf 3178841) (lf 7674692299359418548256) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 963857187447685150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 136353133035596) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 7231916387398939181068) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 6789194543922755797030) (lf 7674638256168252850316)) (node (lf 33538930286629) (lf 9150422824656682041388) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027423888) (lf 9298194966416557129828) (lf 14027423888) (lf 14027423888)) (node (lf 8389566517) (lf 7305658328797149446158) (lf 8389566517) (lf 8389566517))) (node (node (lf 105014166282391) (lf 918833288956182580) (lf 7674701319752812838968) (lf 105014166282391)) (node (lf 4094074925) (lf 125356003328046) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967331868874) (lf 124806919012408) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902398014) (lf 936845484885409812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2751782949) (lf 14362402902) (lf 1153049061915164752) (lf 2751782949)) (node (lf 14161584323) (lf 102262098051126) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 882808887701962812) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 855785094336987192) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 1044936278686892088) (lf 548869)) (node (lf 3825541157) (lf 14630469639) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 112157702848566) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 999902478013808700) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 3342681) (lf 7231979448788838760480) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 837756399626174494) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1144026463994773580) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 7674674273965792755724) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 774706006386376734) (lf 1153018272770555942) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 918828889500385324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728707) (lf 9372063007504822370404) (lf 1728707) (lf 1728707)) (node (lf 8121147479) (lf 6936768483318561112078) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546511) (lf 12080685108) (lf 1153029269094957112) (lf 10671546511)) (node (lf 103916399665325) (lf 139649654702126) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 124808529625168) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953151) (lf 1044936275599491092) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335431) (lf 3473719) (lf 140750777139270) (lf 1335431)) (node (lf 1400875) (lf 16912449541) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 15301640246) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 140751447810128) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13758505101) (lf 3359079) (lf 8560226086891635212320) (lf 13758505101)) (node (lf 97318524510351) (lf 981871587702292510) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1026933972255146062) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 140746884349964) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410069) (lf 783720902088310828) (lf 7305739412282139934768) (lf 3825410069)) (node (lf 11437512784544570728486) (lf 9150620983040286703660) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12618104422856315822162) (lf 1022418279878557708) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528305946681) (lf 7305766415188206534670) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88521290481808) (lf 125353251864630) (lf 1153029269363392572) (lf 88521290481808)) (node (lf 4228309039) (lf 1144013269854765108) (lf 4228309039) (lf 4228309039)) (node (lf 140202699579599) (lf 1044959918857977888) (lf 140202699579599) (lf 140202699579599)) (node (lf 17249059064) (lf 140751984590868) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 122887) (lf 3195205) (lf 6789140497428692369440) (lf 122887)) (node (lf 12550758539) (lf 1135033558861054054) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 963872582355566650) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 891789696731086860) (lf 909387) (lf 909387))) (node (node (lf 113811198828687) (lf 3375473) (lf 792723700545093668) (lf 113811198828687)) (node (lf 8781505959233624260750) (lf 783720896786710572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 9298194958719975735382) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312604388730732592) (lf 140747017977870) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1794195) (lf 11543830572) (lf 8191210149419573297200) (lf 1794195)) (node (lf 136351858458792) (lf 963865983540707374) (lf 136351858458792) (lf 136351858458792)) (node (lf 135804116066455) (lf 1022425976594284558) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186392) (lf 87970996813844) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88255274414894044227608580) (lf 12483354682) (lf 140750239793214) (lf 88255274414894044227608580)) (node (lf 105015911243935) (lf 8486466143189543338036) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 1044923084547358752) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253511) (lf 3490127) (lf 792721501521838112) (lf 1253511)) (node (lf 103915460059301) (lf 783713200205316126) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 1144016568390123578) (lf 14698504387) (lf 14698504387)) (node (lf 1859755) (lf 7010483400919983849484) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3187075) (lf 1153029267752779812) (lf 5436219409)) (node (lf 1466419) (lf 810742498443296812) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 15435956326) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 6936696425724523053070) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121423) (lf 1035923580733145134) (lf 999895880608481328) (lf 34636831121423)) (node (lf 12819325107) (lf 8486430111093989425198) (lf 12819325107) (lf 12819325107)) (node (lf 136903762043033) (lf 124808529051668) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050675216444) (lf 936836688792256532) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811084653856798556166) (lf 112159112429644) (lf 1153035867104346182) (lf 88859811084653856798556166)) (node (lf 4094107681) (lf 9371972909123995729972) (lf 4094107681) (lf 4094107681)) (node (lf 1062975421309026468) (lf 846777891659677752) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408159) (lf 846773497035718704) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 103364160094268) (lf 548871)) (node (lf 7046897705) (lf 1117012563415990362) (lf 7046897705) (lf 7046897705)) (node (lf 11953940559313576148996) (lf 113257214492726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500755045) (lf 140752723607612) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 3473755) (lf 855771896305139744) (lf 1400971)) (node (lf 34637904994343) (lf 918821192918990878) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 963883577471844430) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 7674692288364302270476) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 918821194462494750) (lf 8560136018197622521894) (lf 10182836929063844724740)) (node (lf 101716973740197) (lf 117659287601196) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8191147080333092323342) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966579343) (lf 98964972896308) (lf 8560226100085774745656) (lf 14966579343)) (node (lf 139100906021037) (lf 1135002771931398190) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364451359) (lf 1022408385615937568) (lf 69825364451359) (lf 69825364451359)) (node (lf 140204310257855) (lf 140750105313300) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3440955) (lf 1044949472826425424) (lf 1597579)) (node (lf 3020251147) (lf 17046683653) (lf 3020251147) (lf 3020251147)) (node (lf 127008023044291) (lf 16912449590) (lf 127008023044291) (lf 127008023044291)) (node (lf 136904835899561) (lf 140753059471464) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 3506535) (lf 1153040262600785952) (lf 43433863667727)) (node (lf 105015240155279) (lf 10604118046) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465414) (lf 1135020364117442638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 720654007852498958) (lf 16040911023) (lf 16040911023))) (node (node (lf 5973155865) (lf 810742494416699399) (lf 8560118009296671146032) (lf 5973155865)) (node (lf 66524279136309) (lf 9372080991117006307372) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748167) (lf 1022439170599796748) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 1153025967741452302) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11208532131) (lf 136348368306230) (lf 8560226102284798001212) (lf 11208532131)) (node (lf 8523341871) (lf 837768494254080052) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088654) (lf 1022408385884373028) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260675) (lf 738678309885607968) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3162439) (lf 738678305993293856) (lf 1237127)) (node (lf 26941055082509) (lf 138547391594608) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 981886980865081402) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 140746883760140) (lf 614443) (lf 614443))) (node (node (lf 7600842271574581174406) (lf 3482023) (lf 7674674287159932289060) (lf 7600842271574581174406)) (node (lf 7583703087) (lf 95669054717996) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 14630649946) (lf 122609439662223) (lf 122609439662223)) (node (lf 958515) (lf 828744804338171918) (lf 958515) (lf 958515))) (node (node (lf 12550660243) (lf 94567060602924) (lf 7674728336952530599984) (lf 12550660243)) (node (lf 1116994424494424216) (lf 95665028251694) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9076770979996205891734) (lf 140754333843470) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058409375531192) (lf 103364159832084) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 125906229436579) (lf 102263641997370) (lf 8191246189211708604484) (lf 125906229436579)) (node (lf 105015844126878) (lf 119858847760436) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 140752723427366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 846766899965952036) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3342673) (lf 6936804522011184791584) (lf 1384581)) (node (lf 130304007577765) (lf 9371729702649489375262) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921869) (lf 927853680941187148) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 6493992581253686394892) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3416479) (lf 1153030367264423972) (lf 14026940559)) (node (lf 12550840499) (lf 837764092583657516) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226540187664) (lf 16643981424) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1859763) (lf 7969714093854136991758) (lf 1859763) (lf 1859763))) (node (node (lf 1288081174635479071) (lf 1116988374025961518) (lf 1153049059767681072) (lf 1288081174635479071)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 127558583386132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754468946156) (lf 90166127788052) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 127005338427555) (lf 13825064965) (lf 1153043563685855302) (lf 127005338427555)) (node (lf 1441185969646010400) (lf 1144013269855240244) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108203214782563847118798886) (lf 1022431476971077688) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 936845489583292464) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 882809990636142654) (lf 286739)) (node (lf 15637749927) (lf 15436128358) (lf 15637749927) (lf 15637749927)) (node (lf 15369543875) (lf 14362001462) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 1044959920871243838) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887797105876965343236) (lf 3162463) (lf 7305793446681575456800) (lf 9887797105876965343236)) (node (lf 34637770711055) (lf 9371873817837565493278) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 9298140911126400680014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 1153029266142167052) (lf 7584211047) (lf 7584211047))) (node (node (lf 118208171532435) (lf 10603446279) (lf 7674728331454972461094) (lf 118208171532435)) (node (lf 103366442524850) (lf 125355869110316) (lf 103366442524850) (lf 103366442524850)) (node (lf 1769682) (lf 138001326563388) (lf 1769682) (lf 1769682)) (node (lf 17114800375) (lf 7674674275065304383502) (lf 17114800375) (lf 17114800375))) (node (node (lf 122608365592727) (lf 1135006071070359604) (lf 1153049060304551992) (lf 122608365592727)) (node (lf 16980091061) (lf 837768490630168628) (lf 16980091061) (lf 16980091061)) (node (lf 69825364353055) (lf 1022420480244023328) (lf 69825364353055) (lf 69825364353055)) (node (lf 9445881521099733975230) (lf 936856480001851412) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 140751985098840) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 125353386180708) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 1144052852273938486) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093864) (lf 6493893502061884063756) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 81605370723245044590043142) (lf 3260777) (lf 1153049058693939232) (lf 81605370723245044590043142)) (node (lf 96218744414351) (lf 8486529181489698734110) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 9371927891819419615318) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144045712428351662) (lf 855761998686879758) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12416458905) (lf 837764097616855084) (lf 7674692308155511570480) (lf 12416458905)) (node (lf 3825639465) (lf 98967723868206) (lf 3825639465) (lf 3825639465)) (node (lf 122610110881943) (lf 124804637245454) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956299961) (lf 1153030365788028942) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12013854883) (lf 138547525812278) (lf 140750105575484) (lf 12013854883)) (node (lf 69823216705591) (lf 918833287546896436) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915261587614) (lf 936838889090973732) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3383707) (lf 846764700942696480) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335879) (lf 3293511) (lf 8560036935707285307424) (lf 335879)) (node (lf 90673421238059478307651620) (lf 1144050653250650119) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 12483166266) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 828744804203954188) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3539315) (lf 846766896073637924) (lf 2214731791)) (node (lf 97318524526761) (lf 9297942734051098345516) (lf 97318524526761) (lf 97318524526761)) (node (lf 8191291231262545068174) (lf 1035947768579670106) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 811091) (lf 972859992414289934) (lf 811091) (lf 811091))) (node (node (lf 14698373259) (lf 1144008872278605868) (lf 7674737344151785357360) (lf 14698373259)) (node (lf 11585104751533025091634) (lf 8412553062806469427246) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 66526426882121) (lf 124805575901204) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007675) (lf 118757322850324) (lf 1007675) (lf 1007675))) (node (node (lf 6641602578041397330052) (lf 1144016568860000314) (lf 8560226106682844512324) (lf 6641602578041397330052)) (node (lf 139650795946142) (lf 126455917625396) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307766132933) (lf 1022425978875985968) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 999889287296827428) (lf 3260687) (lf 3260687)))) (node (node (node (lf 756688309946728580) (lf 3473751) (lf 8560118000500578123808) (lf 756688309946728580)) (node (lf 103915460010125) (lf 837756396002263070) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140421) (lf 125358016593996) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 7674593209172499939340) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 3539325) (lf 999889283538714660) (lf 11879587985)) (node (lf 12550824083) (lf 1144008871808253996) (lf 12550824083) (lf 12550824083)) (node (lf 114912791199888) (lf 139654620758136) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131109) (lf 8191093037137563779086) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819112095) (lf 98964972421172) (lf 8560136028093227171896) (lf 12819112095)) (node (lf 33539064504365) (lf 8486484154289517969454) (lf 33539064504365) (lf 33539064504365)) (node (lf 12765696389844703002698) (lf 124805576835108) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 846773490995822612) (lf 2089087) (lf 2089087))) (node (node (lf 1035923583082487942) (lf 113258624057422) (lf 999913472794525776) (lf 1035923583082487942)) (node (lf 4765294659) (lf 963872580610506806) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 140754334187576) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195173) (lf 1044931880640380976) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 140750240268350) (lf 1335429)) (node (lf 12416589993) (lf 1106032) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 14630469686) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 140752723689542) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3391845) (lf 8560181050895361425440) (lf 11610988683)) (node (lf 91277957943850287122137102) (lf 9150548917749667250206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 13825343566) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 963857191877664902) (lf 86870479208478) (lf 1153049059096592422) (lf 963857191877664902)) (node (lf 31339772796967) (lf 138550008840236) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 7674692289463813898254) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214846481) (lf 102263507337270) (lf 8191210156016643063868) (lf 2214846481)) (node (lf 4228341815) (lf 1026919677798301748) (lf 4228341815) (lf 4228341815)) (node (lf 122610245099679) (lf 1022431475360464928) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304291885304) (lf 999913472794427412) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 565253) (lf 3440961) (lf 1044957169407819870) (lf 565253)) (node (lf 11745452195) (lf 126452763590758) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 113262180548666) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 82472767488012) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 3391851) (lf 7010555471708161441828) (lf 113811198713999)) (node (lf 8781505959783715651750) (lf 9150620975343705309214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 138552827412566) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 972855590743343118) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302667) (lf 981879285827190828) (lf 1153024870511509552) (lf 1302667)) (node (lf 8120639513) (lf 9150395804158429397038) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 1022413881966198798) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956185305) (lf 999877188910809102) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 55528894341157) (lf 981886982408585274) (lf 1153030369009254462) (lf 55528894341157)) (node (lf 34638307647519) (lf 8486430114392524308532) (lf 34638307647519) (lf 34638307647519)) (node (lf 811043) (lf 1022418281623388198) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 936836693490270240) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598041) (lf 3359055) (lf 7010555469509138186272) (lf 598041)) (node (lf 90673421238059478307602444) (lf 774706000950558750) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 1026922977138868282) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 999881590044344332) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3424633) (lf 1153025969217847332) (lf 3288473613)) (node (lf 797232803100295312) (lf 7527082324569524437036) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092016033906830) (lf 15301738596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 140747555848206) (lf 2056439) (lf 2056439))) (node (node (lf 1548429) (lf 837765197262700590) (lf 936845485690978352) (lf 1548429)) (node (lf 105016045559987) (lf 112161863598126) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691900403601495359512) (lf 103360737280020) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 17181098004) (lf 2056379) (lf 2056379))) (node (node (lf 8412526040113757855876) (lf 13691297868) (lf 1153043563551637572) (lf 8412526040113757855876)) (node (lf 4228325425) (lf 139650057355316) (lf 4228325425) (lf 4228325425)) (node (lf 1062977070778040516) (lf 1044959919931719728) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227925) (lf 936839992025153574) (lf 3227925) (lf 3227925)))) (node (node (node (lf 5033271307) (lf 3211609) (lf 846764697050382368) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 10603642910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 138552156323916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 3441023) (lf 6936768496512700645414) (lf 1204243)) (node (lf 33538930286613) (lf 9297996777246626889772) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 7674593210272011567118) (lf 7852564533) (lf 7852564533))) (node (node (lf 122606352326807) (lf 918833289090400308) (lf 8560145035292481929272) (lf 122606352326807)) (node (lf 8389107765) (lf 126455514972206) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605901) (lf 103364160151612) (lf 68725718605901) (lf 68725718605901)) (node (lf 14093884496544365527102) (lf 96763197653012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288670247) (lf 117656670568534) (lf 140751984623704) (lf 3288670247)) (node (lf 13624729795) (lf 1116994970222805046) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 891816086956720188) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 882806692101259320) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 140749837615160) (lf 90119)) (node (lf 7046766629) (lf 14630838362) (lf 7046766629) (lf 7046766629)) (node (lf 55530505183301) (lf 1135019264605519926) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1044938474623098940) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171595) (lf 3359067) (lf 7305766425083811184672) (lf 1171595)) (node (lf 1433647) (lf 9371783745845017919518) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9372081008709192351820) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 8191183108030599725068) (lf 15906676941) (lf 15906676941))) (node (node (lf 1466515) (lf 810734803405406238) (lf 8560118003799113007142) (lf 1466515)) (node (lf 93091568025198314593337364) (lf 9150503889449974857772) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 9372081021903331885156) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7010555459613533536270) (lf 8121147447) (lf 8121147447))) (node (node (lf 12819095703) (lf 12080021511) (lf 7674737348549831868472) (lf 12819095703)) (node (lf 12685107381) (lf 9298185929530488422446) (lf 12685107381) (lf 12685107381)) (node (lf 52232909938719) (lf 127558583763048) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887647) (lf 140749836845076) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597575) (lf 3522871) (lf 972891878788366416) (lf 1597575)) (node (lf 3154485291) (lf 16912523388) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 15435874358) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 140752723771472) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13758734477) (lf 3408231) (lf 1153035864554209312) (lf 13758734477)) (node (lf 105015240155303) (lf 9371927861033094037534) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 9150611994532729618510) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 1153043559793541132) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893717) (lf 783720902222528556) (lf 7674674293757002055728) (lf 5972893717)) (node (lf 11437512784544503578662) (lf 9371981911925203976236) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104422856315822150) (lf 846753702403866636) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66527500640313) (lf 7674701296663068655630) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 126452897726518) (lf 8560181066288524214332) (lf 1335331)) (node (lf 4228309023) (lf 7896044232040197341236) (lf 4228309023) (lf 4228309023)) (node (lf 122609976598687) (lf 1130531060557086752) (lf 122609976598687) (lf 122609976598687)) (node (lf 17249042680) (lf 17180622868) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 319495) (lf 3227973) (lf 6936714450018637217824) (lf 319495)) (node (lf 6862972516324592599178) (lf 1135033558995271782) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 9150548933142830039098) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 936825693675880460) (lf 909355) (lf 909355))) (node (node (lf 6420178585566483398790) (lf 3408241) (lf 8560081973902582349860) (lf 6420178585566483398790)) (node (lf 1450033) (lf 6862972516317008347180) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1144031961552912470) (lf 122609439695047) (lf 122609439695047)) (node (lf 974965) (lf 720658413281083406) (lf 974965) (lf 974965))) (node (node (lf 1532043) (lf 1026915279751708677) (lf 8560145030894435418160) (lf 1532043)) (node (lf 136351858458776) (lf 981880382318624814) (lf 136351858458776) (lf 136351858458776)) (node (lf 9076798002144061571270) (lf 936826794463068174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315186360) (lf 90170020102164) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517145063587) (lf 1026922978548154426) (lf 1153043563148984382) (lf 99517145063587)) (node (lf 140200551866543) (lf 963869283820683316) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 936839988602601510) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 140748227002400) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384583) (lf 3211601) (lf 8191147090228696973344) (lf 1384583)) (node (lf 95119232770189) (lf 6862972508620426952734) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 9372062984415078187066) (lf 14698504331) (lf 14698504331)) (node (lf 2056395) (lf 7674566187574735667212) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3219847) (lf 7674737337554715590692) (lf 9731956877)) (node (lf 3691421747) (lf 9150395803058917769260) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 136354877866086) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056403) (lf 7010483402019495477262) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165839) (lf 1035923580867362862) (lf 1044931877553274928) (lf 52229017165839)) (node (lf 12819325099) (lf 927837188266770478) (lf 12819325099) (lf 12819325099)) (node (lf 16711884953) (lf 15234465812) (lf 16711884953) (lf 16711884953)) (node (lf 14020088513050138345532) (lf 140748226035732) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88859811120682653817520134) (lf 1117004866834595916) (lf 8560262136579375169606) (lf 88859811120682653817520134)) (node (lf 4094042145) (lf 1035926877858742324) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 1022420481854636088) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 855780696290476080) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 999902481436360764) (lf 155659)) (node (lf 11342766245) (lf 1135026961925505114) (lf 11342766245) (lf 11342766245)) (node (lf 11953940561512800755716) (lf 1135020364117164086) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273498697) (lf 140754334220348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 3490139) (lf 8191210140623480274976) (lf 1663115)) (node (lf 26941189316623) (lf 7896134291938117009438) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 9371909873022863589454) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 1153024868095590412) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243022085866012676) (lf 927828393717252126) (lf 1153024869840420902) (lf 1243022085866012676)) (node (lf 103915996995749) (lf 119858310889516) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 9372081023002843512934) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 8560081961807954444302) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 98965107114036) (lf 1153035866164822072) (lf 14966841503)) (node (lf 16980091067) (lf 1144009971320356910) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418639) (lf 1022413883174158368) (lf 69825364418639) (lf 69825364418639)) (node (lf 140203773386943) (lf 891817184522125332) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3473723) (lf 140751448227920) (lf 1335443)) (node (lf 3959808043) (lf 17046741118) (lf 3959808043) (lf 3959808043)) (node (lf 127008023109831) (lf 17046683702) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 639588114242846732) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81604190059559036492267526) (lf 3539303) (lf 999887084515459104) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 136350046027806) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364581849158054887438) (lf 119861129461846) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 738668406630416398) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805780631) (lf 810742499986800684) (lf 1153022671488221232) (lf 10805780631)) (node (lf 3825655849) (lf 810743594062610478) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1044959917515800588) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496542763149099064) (lf 7305793436785970806798) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476967587) (lf 136347495350279) (lf 1153035866433257532) (lf 11476967587)) (node (lf 8523341855) (lf 9297996781644673400884) (lf 8523341855) (lf 8523341855)) (node (lf 1004422578034032798) (lf 1022418281489170468) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3416479) (lf 747685509140365344) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 3211591) (lf 1153011675298037792) (lf 1368199)) (node (lf 33538393350157) (lf 138547525812336) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 9298140900131284402234) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 720658413146865676) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842271574514024582) (lf 3359091) (lf 8560118002699601379364) (lf 7600842271574514024582)) (node (lf 7583703085) (lf 8486285994806401679404) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 136354072559706) (lf 131405532684431) (lf 131405532684431)) (node (lf 974947) (lf 846759202847686670) (lf 974947) (lf 974947))) (node (node (lf 12550660235) (lf 1116987274514333740) (lf 882802290162434096) (lf 12550660235)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 15234940948) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 104463671476244) (lf 1024123) (lf 1024123))) (node (node (lf 99517413531813) (lf 1116994970222804999) (lf 8560181070686570725444) (lf 99517413531813)) (node (lf 139650796044462) (lf 8412697181293080428596) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 1022418282294476848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 855774099220709412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3359063) (lf 7010591498306157215776) (lf 1253521)) (node (lf 103915728511117) (lf 6862999530218191224862) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688581) (lf 117661435084876) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 7674584201973245181964) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3441021) (lf 8191291207615796346916) (lf 10805715085)) (node (lf 12148170915) (lf 918828887084285996) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226405969936) (lf 16912449648) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1728691) (lf 1153009475066789902) (lf 1728691) (lf 1728691))) (node (node (lf 1288081174635470862) (lf 1135002772535476270) (lf 7010609525898806263864) (lf 1288081174635470862)) (node (lf 4094124085) (lf 963865985285799982) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 138004279394324) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1153060609606910140) (lf 1044925280483049492) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 783718705347707014) (lf 13825515598) (lf 1153049061244076102) (lf 783718705347707014)) (node (lf 1441185969645944864) (lf 9298276004821570879540) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 972874286602321968) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 936853186164686910) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 15436144742) (lf 11879653541) (lf 11879653541)) (node (lf 15369609413) (lf 1035945568885194806) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755017) (lf 1130531062570352702) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 7674728328156437577760) (lf 81000834017446539126980612)) (node (lf 91276186993368266130636814) (lf 8043744273325080887326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062963875027697804) (lf 9371927887421373104206) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523751535) (lf 7674737324360576057356) (lf 8523751535) (lf 8523751535))) (node (node (lf 711652314142883974) (lf 10604306462) (lf 1153030367398641702) (lf 711652314142883974)) (node (lf 101167217918116) (lf 126455380754476) (lf 101167217918116) (lf 101167217918116)) (node (lf 14497235140) (lf 1022395190134030348) (lf 14497235140) (lf 14497235140)) (node (lf 16712130791) (lf 8191183109130111352846) (lf 16712130791) (lf 16712130791))) (node (node (lf 8191210140627843072142) (lf 1135006071204577332) (lf 7305766440476973973564) (lf 8191210140627843072142)) (node (lf 16980091053) (lf 963869282075590708) (lf 16980091053) (lf 16980091053)) (node (lf 12913288357382309134366) (lf 1022421579755667488) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445881521099197104318) (lf 936857579513495572) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 106501) (lf 3350935) (lf 122055857782876) (lf 106501)) (node (lf 11611234467) (lf 1117018060839911524) (lf 11611234467) (lf 11611234467)) (node (lf 1035945575865442438) (lf 112162668904506) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355080077480) (lf 7674485122781442850828) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 96216999387275) (lf 3309929) (lf 7674593222366639472676) (lf 96216999387275)) (node (lf 105015105904783) (lf 9150611968144450551838) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945547) (lf 125358687682646) (lf 122609573945547) (lf 122609573945547)) (node (lf 62129856913457) (lf 882783596853755918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563942553) (lf 837764097751072812) (lf 846773493143404592) (lf 14563942553)) (node (lf 3825639449) (lf 8412526041208705155118) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 1022405085873045518) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 8191291195521168441358) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013887651) (lf 139647037456438) (lf 1153043563014766652) (lf 12013887651)) (node (lf 34638576082975) (lf 9298077846437966217268) (lf 34638576082975) (lf 34638576082975)) (node (lf 827491) (lf 936838890701586468) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 855771900197453856) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3342663) (lf 1153012774809681952) (lf 598023)) (node (lf 90673421184014633310388236) (lf 1144052852743716988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893214411) (lf 136351925076026) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 855766401968226316) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3252619) (lf 8560136017098110894116) (lf 3288473615)) (node (lf 97318524526737) (lf 9371729710346070769708) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781587041621250719886) (lf 9298194960918998990938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 82472902295566) (lf 811059) (lf 811059))) (node (node (lf 981886983952547978) (lf 1144008872412823596) (lf 7969885249331675054128) (lf 981886983952547978)) (node (lf 11585104751533025091626) (lf 837765195719196718) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1549304248486510664) (lf 124805710135316) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2072827) (lf 10067083284) (lf 2072827) (lf 2072827))) (node (node (lf 8412490009117514285188) (lf 1144016568389681159) (lf 1153035866970128452) (lf 8412490009117514285188)) (node (lf 4228358201) (lf 12080513076) (lf 4228358201) (lf 4228358201)) (node (lf 130307766132901) (lf 936845486160740400) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326223) (lf 1044925283570614308) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3490135) (lf 1153022670414479392) (lf 1138699)) (node (lf 130304812884133) (lf 918821190502891550) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 126457528238156) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 6789194529629104635916) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 3359103) (lf 140748494962724) (lf 14027071633)) (node (lf 837768498751226002) (lf 102266124582956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912791199888) (lf 139654889193596) (lf 114912791199888) (lf 114912791199888)) (node (lf 8121131061) (lf 8560027918612425900046) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966595743) (lf 837768495663366196) (lf 1153024871048380472) (lf 14966595743)) (node (lf 68723570860085) (lf 981880383795314734) (lf 68723570860085) (lf 68723570860085)) (node (lf 14967070931) (lf 124805711052838) (lf 14967070931) (lf 14967070931)) (node (lf 14093884496544902529118) (lf 855780690384781332) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1035923583015338118) (lf 113258758275150) (lf 140751447752784) (lf 1035923583015338118)) (node (lf 13356277955) (lf 981886979388424246) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 855787289937690684) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227941) (lf 140749300744240) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 936856484699570244) (lf 1597573)) (node (lf 15637815465) (lf 16644087928) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 1035947767908483126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1022435876628267088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758472331) (lf 3424613) (lf 1153030366995988512) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 9298122870339612098590) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784587) (lf 136353267253326) (lf 52232238784587) (lf 52232238784587)) (node (lf 7449927759) (lf 1153035863212032012) (lf 7449927759) (lf 7449927759))) (node (node (lf 963857191810515078) (lf 1134993976442454046) (lf 6936804530807277813808) (lf 963857191810515078)) (node (lf 34638441930791) (lf 139649520484396) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106587207) (lf 1022407284762116108) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 846754801445732366) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297054836638023696) (lf 113258757996598) (lf 8560145037491505184828) (lf 1297054836638023696)) (node (lf 4228341807) (lf 1035926877187260468) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612367) (lf 1130517866417356832) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304291885304) (lf 1044949469739221012) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1155205) (lf 3473729) (lf 140752387752030) (lf 1155205)) (node (lf 12550791339) (lf 126452897808486) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 927843785336537146) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 720652908340871180) (lf 893003) (lf 893003))) (node (node (lf 96217938911371) (lf 3457387) (lf 7231916400593078714404) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 1144001175227334686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 139652339056726) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 78071499751438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1532063) (lf 11543085061) (lf 7231979457584931782704) (lf 1532063)) (node (lf 136901614280873) (lf 9297969756748374245422) (lf 136901614280873) (lf 136901614280873)) (node (lf 118211661586583) (lf 1022418280012775438) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 140747018567694) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88253503491431971867082756) (lf 12482723845) (lf 936853182272372798) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 9298086853637220974644) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 846767996055027750) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 972865490509299744) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598057) (lf 3408207) (lf 7231916398394055458848) (lf 598057)) (node (lf 97318390292645) (lf 6862963501421172195358) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 9298185936127558189114) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 1044917586318131212) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3449251) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 97318457409680) (lf 8043591158634331406380) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 6051252710184853962766) (lf 2023651) (lf 2023651))) (node (node (lf 12684894349) (lf 11678031918) (lf 8560226095687728234544) (lf 12684894349)) (node (lf 12819341499) (lf 918829989012013102) (lf 12819341499) (lf 12819341499)) (node (lf 1549304248486395928) (lf 124807186710548) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072701) (lf 792721498568917012) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 13690830855) (lf 7969930297422576746566) (lf 1368103)) (node (lf 4228325409) (lf 8486529193584326639668) (lf 4228325409) (lf 4228325409)) (node (lf 1062977070778040484) (lf 140749300326448) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277077) (lf 999890386808455206) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3227993) (lf 8191201133424225517600) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1116979577059983390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 139651667968076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 792710506405560332) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570207763) (lf 3473791) (lf 7674638259462424887334) (lf 5570207763)) (node (lf 31339638464533) (lf 9371783753541599313964) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1135032458745348196) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 8191102044336818536462) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282383) (lf 927840488345157684) (lf 1153025970560024632) (lf 105014166282383)) (node (lf 8389107757) (lf 11677859886) (lf 8389107757) (lf 8389107757)) (node (lf 191323345494092) (lf 124807187447868) (lf 191323345494092) (lf 191323345494092)) (node (lf 115457101795695841518534718) (lf 999895880608120852) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825541159) (lf 1135024762902249558) (lf 140752387293276) (lf 3825541159)) (node (lf 14161600707) (lf 1135009369000722486) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 936852083230507068) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211559) (lf 936849887629803576) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3440941) (lf 855787293360242748) (lf 155655)) (node (lf 3825606697) (lf 1026940570868416602) (lf 3825606697) (lf 3825606697)) (node (lf 11953832472922519257092) (lf 981897974504865846) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1908841) (lf 1044959920737026108) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3391835) (lf 7674701306558673305632) (lf 11476787339)) (node (lf 26941189349415) (lf 7600977379558972555294) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 8043744299713359953998) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 8560117989505461846028) (lf 15906676909) (lf 15906676909))) (node (node (lf 1728659) (lf 86870478733342) (lf 1153022670817132582) (lf 1728659)) (node (lf 93091568025196665124454420) (lf 9298077842039919706156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 1135033558256975974) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 7674638246268285353998) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966579351) (lf 12080701492) (lf 8191246182614638837816) (lf 14966579351)) (node (lf 139100906021045) (lf 9371972905825460846638) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 17181728918) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358887615) (lf 936852081955274772) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3359035) (lf 114359276372048) (lf 1204363)) (node (lf 3020251171) (lf 16912449543) (lf 3020251171) (lf 3020251171)) (node (lf 118211393151171) (lf 917558) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608659625) (lf 1130525566756962392) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 972865486616985632) (lf 7527046280383705464964)) (node (lf 97318524477583) (lf 125354929586206) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1035941171509903438) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718439) (lf 1153049057351761932) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 810742494416699397) (lf 7969822198936891752496) (lf 3825475609)) (node (lf 1515577) (lf 1135001672419770412) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672326) (lf 1022425976460066828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164312) (lf 8191210130727875624974) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2617548835) (lf 8926396470) (lf 1153030368875036732) (lf 2617548835)) (node (lf 8523341879) (lf 8043618184630142189620) (lf 8523341879) (lf 8523341879)) (node (lf 140202699579551) (lf 140752723378208) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162371) (lf 140752387293204) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3260741) (lf 7010501426313609642016) (lf 581639)) (node (lf 1417261) (lf 1144040758115811430) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 9298122885732774887482) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 972854491231715340) (lf 811083) (lf 811083))) (node (node (lf 7600770206283894702214) (lf 3441009) (lf 1153018272636338212) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 7527055302971760164908) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 125358956118106) (lf 113813078204559) (lf 113813078204559)) (node (lf 958563) (lf 738672811790598158) (lf 958563) (lf 958563))) (node (node (lf 1794187) (lf 1026915281966759980) (lf 1153025970023153712) (lf 1794187)) (node (lf 1116994424494424216) (lf 11677384750) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8191327264458147414166) (lf 1044959917650018318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 96767089967124) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 99517413499043) (lf 1035930177802911802) (lf 1153049060707205182) (lf 99517413499043)) (node (lf 140200551866527) (lf 9150548929844295155764) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328477483045) (lf 1022431475763118118) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260685) (lf 792723704437407780) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3244369) (lf 8560081971703559094304) (lf 1187973)) (node (lf 103915728511141) (lf 7895990176750040891422) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 9372080998813587701818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056363) (lf 7969714092754625363980) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3375485) (lf 7969885242734605287460) (lf 10805715087)) (node (lf 3959857203) (lf 9297969755648862617644) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418129) (lf 138553901154406) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 7231844330904412749838) (lf 2056371) (lf 2056371))) (node (node (lf 52231030448159) (lf 95666438012974) (lf 140749300269104) (lf 52231030448159)) (node (lf 12550824107) (lf 9371873826633658515502) (lf 12550824107) (lf 12550824107)) (node (lf 136354006220952) (lf 124809468690452) (lf 136354006220952) (lf 136354006220952)) (node (lf 114852565098911132447113276) (lf 828752495148040212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 96218610196643) (lf 1135019265209892940) (lf 1153040265150922822) (lf 96218610196643)) (node (lf 3825606689) (lf 9298194940028278063156) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 1022421581366280248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178785) (lf 882802294054748208) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3408175) (lf 1044938477710147644) (lf 286731)) (node (lf 11879653543) (lf 15301910628) (lf 11879653543) (lf 11879653543)) (node (lf 13758931139) (lf 1144027563506122806) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 936853182742134846) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3539291) (lf 8560145022098342395936) (lf 1155085)) (node (lf 34637904994319) (lf 8043708244528061857822) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697860) (lf 119860592590926) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1135037413527748780) (lf 1153025967607234572) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1243022086067363844) (lf 981871589245796382) (lf 8191210143922015158310) (lf 1243022086067363844)) (node (lf 103916265447589) (lf 981879284283686956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 1135043453861691504) (lf 14564352197) (lf 14564352197)) (node (lf 7986798647) (lf 1153018271159943182) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014031999119) (lf 1116991672560844852) (lf 140749837140024) (lf 105014031999119)) (node (lf 12685058221) (lf 9298276001523035996206) (lf 12685058221) (lf 12685058221)) (node (lf 52232641437727) (lf 1022418281220735008) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445881521099734106334) (lf 936853181466918932) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3506491) (lf 999917874599149656) (lf 1597587)) (node (lf 3959775267) (lf 17046757502) (lf 3959775267) (lf 3959775267)) (node (lf 963883583311200390) (lf 1135033558256894006) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108541542568) (lf 675618018826502156) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81605370651179753903570950) (lf 3178857) (lf 140748226527264) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 138549069316126) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 981902374027870294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718383) (lf 792711602964168718) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416393367) (lf 94566925910060) (lf 7010609521500759752752) (lf 12416393367)) (node (lf 3825655833) (lf 6862999539014284247086) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881991) (lf 140754333827084) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956300009) (lf 7674728318260832927758) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013838499) (lf 136348502523958) (lf 1153040264479834172) (lf 12013838499)) (node (lf 34638576148527) (lf 9371783757939645825076) (lf 34638576148527) (lf 34638576148527)) (node (lf 1144036915530088606) (lf 846766896543399972) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3514795) (lf 792721505414152224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3227975) (lf 6789149504627947126816) (lf 1630343)) (node (lf 33538124849165) (lf 139646903238768) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 125356808634426) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 738672811656380428) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3391859) (lf 7010609514903689986084) (lf 1187857)) (node (lf 7583703081) (lf 783720900679024684) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 138553095848026) (lf 131406606491791) (lf 131406606491791)) (node (lf 974931) (lf 891795199121473550) (lf 974931) (lf 974931))) (node (node (lf 14698143883) (lf 1116987273641295879) (lf 8560172052492199690288) (lf 14698143883)) (node (lf 34638710399019) (lf 1144009971319881774) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798001593970114710) (lf 124805307432980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 108861718052884) (lf 1040507) (lf 1040507))) (node (node (lf 125905692598437) (lf 1135009369605242938) (lf 1153030369411907652) (lf 125905692598437)) (node (lf 139650796044446) (lf 9298140896832749518900) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598382910851810972958756) (lf 846773493613166640) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211535) (lf 936838892513525796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3408215) (lf 7674674284960909033504) (lf 1384593)) (node (lf 130304812916909) (lf 98966650126366) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 119860458373196) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 8191093036038052151308) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 3473789) (lf 8560226089090658467876) (lf 11879456909)) (node (lf 12148170899) (lf 11543167020) (lf 12148170899) (lf 12148170899)) (node (lf 114912858316945) (lf 17046683760) (lf 114912858316945) (lf 114912858316945)) (node (lf 1126035161941164210) (lf 6493992582353198022670) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805829783) (lf 1144009971790233646) (lf 7674692312553558081592) (lf 10805829783)) (node (lf 4094124077) (lf 9150548926545760272430) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185290) (lf 17181728788) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 140754468946108) (lf 140748494503956) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 8486285992611741450374) (lf 13825064967) (lf 8560262142076933308496) (lf 8486285992611741450374)) (node (lf 1441184869865881632) (lf 9372080995515052818484) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 131407277777095) (lf 1130531062167699512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326241) (lf 96767090327600) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 104463671722046) (lf 1138821)) (node (lf 12416524453) (lf 1089648) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 1117010363385823286) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500754985) (lf 140754334236734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 8560172043696106668064) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 117658348077086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 125358150811726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 7969885229540465754124) (lf 7584211023) (lf 7584211023))) (node (node (lf 7895918115861830975622) (lf 1035914784774340638) (lf 8191291208715307974694) (lf 7895918115861830975622)) (node (lf 103366241173668) (lf 11543642156) (lf 103366241173668) (lf 103366241173668)) (node (lf 1720516) (lf 124803965157388) (lf 1720516) (lf 1720516)) (node (lf 16712130775) (lf 1153022669206519822) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 1144013270325116980) (lf 7674701321951836094524) (lf 1318945)) (node (lf 1135011022429913260) (lf 981883680853508148) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245099727) (lf 1130507970812559392) (lf 122610245099727) (lf 122610245099727)) (node (lf 9408965512754617893054) (lf 972886377069330452) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3375425) (lf 127553416003676) (lf 172037)) (node (lf 12550774955) (lf 1135032459349426276) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 918836586081779770) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 8190993956846249820172) (lf 909421) (lf 909421))) (node (node (lf 96217938927759) (lf 3342697) (lf 6789194542823244169252) (lf 96217938927759)) (node (lf 105015105872015) (lf 9371972897029367824414) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 14362214486) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 891790796242714638) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14564139161) (lf 918828891043889196) (lf 8191201142220318539824) (lf 14564139161)) (node (lf 8120639541) (lf 8486313017503677579310) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 1022407284896333838) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 1153035863346249742) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8338730055520019054755) (lf 918836587491065914) (lf 1153049060572987452) (lf 8338730055520019054755)) (node (lf 69823216705583) (lf 8043708256622689763380) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 1044959919126413348) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 882793497961725984) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335889) (lf 3375437) (lf 6789194540624220913696) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1144052852877934716) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 138550948364346) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 891795198987255820) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3375481) (lf 1153024869706203172) (lf 5435957263)) (node (lf 797232803100295312) (lf 810742494550982700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297806) (lf 1135026961187209306) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 679987) (lf 999881590178562062) (lf 679987) (lf 679987))) (node (node (lf 1319053) (lf 95666437537838) (lf 8560181059691454447664) (lf 1319053)) (node (lf 11585104750433446281258) (lf 9297996778346138517550) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1549287205854838808) (lf 124806381305876) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2089211) (lf 122055857782804) (lf 2089211) (lf 2089211))) (node (node (lf 8412526037914533249156) (lf 981896878013235276) (lf 999906875724759108) (lf 8412526037914533249156)) (node (lf 4228358193) (lf 136351522422836) (lf 4228358193) (lf 4228358193)) (node (lf 128108474179749) (lf 1022431476434206768) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 828753600968065062) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006739467) (lf 3539287) (lf 7010609512704666730528) (lf 1006739467)) (node (lf 130303739076749) (lf 927828389891850270) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140365) (lf 13691125836) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 6936768482219049484300) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 3383707) (lf 1153049058962374692) (lf 14027202705)) (node (lf 1482805) (lf 837764096207568940) (lf 1482805) (lf 1482805)) (node (lf 14027440272) (lf 9150621013826612281444) (lf 14027440272) (lf 14027440272)) (node (lf 8389566565) (lf 1153011674090078222) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357582479) (lf 837768495797583924) (lf 7305766438277950718008) (lf 88521357582479)) (node (lf 68723570860077) (lf 9298140893534214635566) (lf 68723570860077) (lf 68723570860077)) (node (lf 14967070923) (lf 124806382141488) (lf 14967070923) (lf 14967070923)) (node (lf 14093884496544902529086) (lf 891809487940616212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1384489) (lf 14362386518) (lf 1153043564356943952) (lf 1384489)) (node (lf 13624713411) (lf 12482723894) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 1022421581634715708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260709) (lf 846777895082229816) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 936857584211198022) (lf 1138823)) (node (lf 15637881001) (lf 16643981319) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 1117012562409111606) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1044959922079203408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835723) (lf 3457381) (lf 7969930276531855818784) (lf 112711552835723)) (node (lf 97318524510375) (lf 9371909846634584522782) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523139599) (lf 138552290541646) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 1153040261258608652) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 1134993976576671774) (lf 7010591507102250238000) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 9371972904725949218860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 1022408384273760268) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144050661371723990) (lf 8191201123528620867598) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10805829785) (lf 1089590) (lf 1153025970828460092) (lf 10805829785)) (node (lf 4228341791) (lf 98963563135028) (lf 4228341791) (lf 4228341791)) (node (lf 122610245034143) (lf 124805307924512) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304291885304) (lf 140751447654420) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1351813) (lf 3522881) (lf 140753058840680) (lf 1351813)) (node (lf 11745452171) (lf 1117019159478976519) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9298086856935755857978) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 738667307118788620) (lf 892971) (lf 892971))) (node (node (lf 113810124955787) (lf 3539307) (lf 7674638258362913259556) (lf 113810124955787)) (node (lf 8781505959783715651726) (lf 9298275992726942973982) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606508239) (lf 8486529212276024311894) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510795824) (lf 999877188910219278) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1794207) (lf 11543814188) (lf 7305766433879904206896) (lf 1794207)) (node (lf 136901614280857) (lf 9371756733043346669614) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976533143) (lf 846754801915494414) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956054201) (lf 1153043559927758862) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 8560226103384309628990) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 8043744285419708792884) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 1022420480646676518) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 87970997305376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 7305703374689027883040) (lf 79791760605869320014184452)) (node (lf 103915728511147) (lf 94568603549726) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 1958059) (lf 6493974566855176880140) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3473785) (lf 8191237164420267802660) (lf 3288604689)) (node (lf 97318457376912) (lf 98967589650476) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434573) (lf 138553766936676) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635))) (node (node (lf 12617777292) (lf 11678048302) (lf 1153035865627951152) (lf 12617777292)) (node (lf 12685107379) (lf 113261375242286) (lf 12685107379) (lf 12685107379)) (node (lf 16711885015) (lf 124807320944660) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347548) (lf 846764694902669332) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 56628540203047) (lf 13691314252) (lf 8191291226307494019142) (lf 56628540203047)) (node (lf 4228259873) (lf 1026919678603984948) (lf 4228259873) (lf 4228259873)) (node (lf 8707908163813707907236) (lf 140752723509296) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293461) (lf 140748629655590) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155211) (lf 3277145) (lf 8560136014899087638560) (lf 1155211)) (node (lf 8707709976289488486540) (lf 7527109338470707314718) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1026932872743518284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 8560081960708442816524) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237139) (lf 3506559) (lf 8191147093527231856678) (lf 1237139)) (node (lf 33538661720085) (lf 8043699245025388494892) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1144039658134306916) (lf 1761491) (lf 1761491)) (node (lf 8523817079) (lf 1153012773601722382) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606352326799) (lf 981883683873701940) (lf 7674728341350577111096) (lf 122606352326799)) (node (lf 68723570810925) (lf 136351119769646) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 124807321665598) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 140749299908628) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046766631) (lf 14630469637) (lf 140753058463836) (lf 7046766631)) (node (lf 14161633475) (lf 13690830902) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394278) (lf 1022431477239513148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227943) (lf 101165136838712) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p40222 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eda3ddc7bb021223043ee528780be4a1c43f536790fa2354433536580be1eec460936390fe15729b0c04905854d7e021803500ee034405681c10fa21fd646a87f4a6bb03ac039535ba4120fa29acc13700e54d5e114837706a91dc63aa877090630d544188572a6ab1d64356845f0f2e1b7c2bc535381ea13da976c7570d5e4bb2418c8311082223a9a8c7570e321a9c3c8534f8e220c923b5c7590ed508be114822f03794d363aa876aa69703cc0d1531da63a1e42438c8dd10e14b1e28085789173193435d92c71171217634b84df0c9a21742554863912e218a9a4c0f700e54d1e4208830a68b208c454c8cb11514a7e326929f10594a6e3a983b325354d0e1638298a6831d4c17483b106a123d647a88270eef1d3c3bb86d106a14cfe91b88e6a6771d4c1cd929aa4871d4c1cf933b06a6192c921533d81ee13e299dc39f24194ce696c866a90b723dc42d52a78b6e4a9a99bc7070d361dd299ac0e9018d4cce20d85e8a663103c019532f8c121af2996d2032657086c1a55329858e0fb2993c455091d4c961c6875b0f461dba991d28700bd22ee10c863290bb22ec475885ca64313f4291531f8eb60f143ca47b38f66200a442c69511094c763708368a6371a543ba48bd917a1932474c71b0f1d1eb63d688e8a633137c35f52bf8ea2113c33e92bea62f08f433553158186135a96dc415091d22163a89301110a4b6a989c6ed0a254c463ad823d078a1abc1b486e10f2d4c2e346930aa61f1544289530d846e0e24985c0a504fd221644287750f661b14473875ea61323dc44252db8ea215bc2b6864325b51dee3a7877aa60f1a843bd530591d223ac41c53038e161de2980c74d11ea23e43d987ad11ce221c2b7856d0c7a1b243af52ff81fe047297ec38905b14b8e28192e285bb1d6c1e3879685b30b7403782d8a5f702a426b454d91861afa2a3c54d0dbe151a97cc6a30e9e1c2c1de8776a5ef118422e8032a5eb204c979c74f0e0e1a6c3bb45ed8b6e17b2978c5bf0d5210b438e8604a5df115496252ed878a1e42975c213041a1772974c5bf0b8607ba973c7b311721932446c64d052e22ec475880e8f5f1ebc44652c18eb64b02972c67d0af648b62c3874f25ca1d7c47387b3110a23d491652e58b0e114c350874f0d8a1b243ba92350ad5116e475888688af116c22b8032a46b48d444343ff811a0ffc971c10700654b861c5868b04f54b7e33a88f50f66230c96ec2cd0d794b6e3678774a5b317042e18032a5af1c242c6877490b3232c42c52d589ba135a969c14b029a00ca968c6bd259f23a447588c4a59b481c46152cb89fe152a964c67525521af440692c791ee230a962c68d24cd4b0e227874f257d4b061c68770a57f23e43d6888711ea1ecc473857b0ebe1b242b552bd8d2a4aee3a78776a5730b3435f52b78b7a1a0c2ee52b5836607d2959c23d057d4ac62de868724cd204e94788f48f631ec440952af87c20c7a956c8dd114d4aae1168296a55308941648296868b0d1432652a7883617b2952c4dd0d7d4a8e07782dea5431934445929f919622f294ec0a505014a6e1748350a53308b417483588eeb1d3c3ba529789ba1aea94ac13706954a4e11682cb052d4a46442928f91ee239a408c8cb10214a3640888cb11f94a2e06680cb004e01b408b5289809a07b43559248a50f23043dd528587ea10c2154c04d0be20aa40f752838082020c24280a6a50300fc10681ab03ad49fe026820f054a07b293ec7d911ca1fa293dc2eb06d149e637086ed0a8914a629485310ddd42a685490570416419a854c207041241ca851d0a32152111c84f50a38892111485152778bee49622fcc5bf0bf219aa93ac1ab03a949ce02783fb08aa10ba938c5bd0b82105a937d085087a423a934d2670cd61d640aa5097a4d2425c21f90a2a4db1a143175093a126426c21b9096a12710f42219092898b13141fd842ea4d70ac41b281b1048949a622384432129499e3ad82370cd5499635484550cd5498e01e82770916029a92cc04d24b14986026821100e5497e1e586af079d49760078001040606f292dc2330d1a1164335525983e200c42195257897213da92ac04f00e5494e85992518d724292927c5bf0eae1c64377524d82b20c5a3f9c8e50fe5491e0269246a4930834924524b8266068a924c04d035607c2923c1f1003601ca922c04d041e07ca425c8e31095490e36b8570a4831d3c38583bf0ef948fe31c8767247b239c3d98827119a0d4432486d88c7318e431f86d906a248ee46888dd105548e635884daa46f23dc41352358f5a23e290dc5b50df619ec90d523386520faa918c2eb062d48be3aa83950ee1176e2de85daa45b1d3c35084530eea1b3c2b5483f8f6220fa915c7650c7e0d42914c7590a0e165c22f8578a44f0744912c5bd082a178a90fc6f90cfe0dfc3b048298e9e487c3d988e7243220a43d688f90ef21dec36286370ec148661a986cb2431488e47c922191d620a290fc74f104e23d41a986d10ef148761738350a43706ec2e8521986aa18fc3b052178e9e221444387b30f5a239c47c875f0c6e1dd290ac74f0d4608943bb864d11f20d1647588ba86870d140388342a4271bc433e8760a4230bc40f8520f8dea0cdc395520d8ea20d52905c2c70d460eac1f48777241320dc903c8f711e9481633f837d0ec9480e036807105c1) (ReplayFast.packedGroup 6 0x6f2204c03b0811101e01d8406881700ec2054095806a0252048c0350121024e01a8092812f00d404b410b806e042a056c043015902c602180b0815f010c05740b3808602ca0f1c04503c5079602281e483c301140f0410f806e043a206c03b0819070e01c81c2821b00dc0864109806e042220fc047083d10860238420883b011c20e4425808e1092211c04708451de63a787788bd716dc2f5480591d6201244dc8eb11351ef647b87bc912f23dc451486d91ee21b240ec8f7103900564608014908f230442347f791821fda3e3c8c10f8d21a646088b28fa723043e94851918221a2427c8c110a11ea646a87a8908b235442247ff91aa1ffa3edc8d50fb5210646a884e904b2104412481b9082206a405c841101521d644b88748fcb225c3f248b7919622f245ac8cb1191227646e88da902f237440b484991ba227241ac8351091225641a88b6910720d4441486b906a21aa42ac83510a9224e44a88b49003225440047f9912a1fe2448c8e51121210e47288428f4f238c3d347fb91c6224a3dfc8e30ff51b6646986d88f7b233436c464d917e193202fc7bf00bd1ede3de805e8f6b1edc02f47ab8f6a017a00ac7ab00291ea63d48014a83724043be54198b160ee41a986d70e9e0d5432586d10c8a1df4443c8f911d6221c2b953078e9e4c1a1a8c75306a10d663a9835886a71d4c1a943578ea60d5a3afc74d0ebd1d9e3a687668ecb1d343b252138e9a484a3bec74f0ef915be3a8856e8ae71d442b9456b8ea215aa2b8c7510ae117362da85cc8b9f16d42e745d18b6a1742a01c04f280550160279404a717012c9c5533580924cd2986c68d26194d562ce9354a63f1abc98f48e98eae23a295ac04d25690aa610782a8a513083494452eb8b7a4baa942c04f25094b8611b92e0a5ff012c97f52d78d424b5a93dc75b24f5131602784c4a4eb083493a526b811649aa93bc21324ed498e078926283db01340f641ef809a07ba0f8c04d03e107d602681f48867013c2194431809e10c2217c04f085d10d602784348f271d5c3c947918eae1e423cac7570f291e3e3ab878e8f2f1d5c3cb41f3809a07ca0eac03f03a9484602692108af31d642bc52c78eb24b1a3b7c7550edd06de2e181b68803170420040c980920322066c049019918162df8604822f012c08b41198096046208ec04b0239046e025811a8197012406540c580920312063c049018d029e01e80a6822b012c08a45dd8b7a17722f0c5bd0bc1180e2df86028c0316fc30045ff8b7e17fa2fec5bf0bf9074e01f81d283b700fc0ed41d7807e075a0ecc03f03b1105e020841686d31d6c1b4521f8e9a487a2efc5bd0bbd178e2de85e28edb1d543b653ff80924ffa9fdc74d27f53e3601f8f8ca5d301349745271808249c2a0bc24d049239c2a0ac3c10b224fca3d3c7a70029504e06f80e320dd50460628087011302243354b8ba2d64584392912c964f2c9c16582cd15a52c9e5c582c7164d2e3e5c782cb1a1d503e21985c107fa1bbaa06c66304860904377940b8a12142c0195409a10245d41f3913aa80f057c03f80a6a7ff03ac25b93fea80b12cca01c3fb0861500636e8742a7ff022406353fd8092013415e53fb8ea21d4c62653f98b7a17743a2821727c54fde33d81bb04a54fd6667858b155d4fce34f87070ef94fc68c883e721614fbe383870919854fb638b855f0e8d4dde015846126ed4fae27f8514a7d3327c2c38ccea7cf04c40978746a7cb1b849f1c74327c31d1409b8340a7bf14043774f8d80ca008c0eb4eb39d663e3c2518f8c91eb16dc34f870f03be17aa413c74d11e91ece3d98826a7bb16d444c88150b9a0c0c30383270e894f6e37b86770ec31d343b053d98e264bb240cc8191013232c40453d7807e35746d882fd1bc94f5601f9230a7a708b499d47638e9a1d8a90ec22d24394a3e12f866a8adb13f42c1856c91eb1d8494788f490c3232c43053d18b061dd29e7c8f3107e0fa297ac74d25ea1d829e6c52b0ddd4ef60dd93bca79719a424b53c985ce0c0a9e3c2f50ddd4f169a293baa78700fc1758385062d4f06181889f913e232c40c53bf84520dbc99d53bd8df616d433d82c7044a0de42e68253100f227446e8806a7630b1c9d853bb85ca0ca418f53b9902220b291dd23b0db1203647b880ca76f07e46e45397a72e017a9dac05f272e025a9d9d237106d4ec61128296a75f140428b48a7914e237442f53ad8abe15129d5c8cb113d4ea6021839f073a02ca3dcc8d50f72017a3f7c86b033a20d43f7536980be4da40de53a78dee19dc2da8315062606e41b585cd0ec24e9644e88dd11d9385e1ee8e168f9b1f3447193a38fce06729d0c12f00e54e7e15281eea73b14bc29b8194a6e34dcc3a3813326e1233e47588cf0db11eee3dd805ea73721ec3ecc8e50fb14e662bd8c7ca72f1f0c3db53958af6277a9c9c3e71b514e469c88ca10b0232f29c8c5830b0e32229c7ccd1271b323c2c68caca71704c408a538999ea333c2c18cbaa6ef10cc26d4b57a6ee319c1d58b56a6ef0e849bb53878e0e1c3c619538585ce0ba45d0538386424e0647d882191ba20829bfc6fb11a3237446886d890fb235443e537d8fce4dee47187cca6f321f446a87eaa6ef0e745c8537590ca1f0e47287c2a6e704d49b8c0f300e54dbe07a8072a6db15943a3536b941e284403953698fe6)) (q (ReplayFast.packedGroup 6 0x112484785f720a217bc220908307ea03dc277905b0582105c146862516d6154c5bf414f88764214224908f0be617bc22290870882420c1fa95850f2e17dc82885e5211a0104027805900ba10bc27b80eb01e203dc77282c11cc6416c03b828d16be2e0c2c9858714d202b45b881130fa2053c01987ff034a078aac2c4b90a7e10baac0d5812b0a144aac6d58d1ec156167da958121121104841843b210a1114843806d00b214f4081946d093612f4772811d02c2561427c558d85fa562e02d805d0382561c08755898f7e1fc2ac3c7f90fbd561623484891cc655c603b9570ab071f0c3e7558182623ed2abfc6870cd609942ee557d9ec2016c02c84690912398c03b81092a62024aabdc2ef006555e603b80b0aae302bcab887ceaaef1cec8485575893610e4222908521120fd421795738a6e3ed2ab8c7c3012555be03e80e5018d1dde90392370eed55b641c88372442481c3bb556b8ea655a445b882d11fa1ddaab4c6cd0daa559e95d9565a4460d42ab1c21503ad558697b9534aabf0c4c18b821703a9557617283290605556e079924aaab301040394ae7975a0dbc573555786f20db457d555580fa029aaa9c3cd01860f3aaa8c89d0e51238643a88e0a91f160ca47554f8b06331a91fc71105d248fa9d2d3a50b9555363688350aa9703540699060aa93038406b8edeaa8f1fe43db554599e6182c6705543825e0d22aa0c22d053154fe44e88faaa7b069c0de553b84d20752a9cc37d06e20dec56c5537825a046a78dc0e71e3554d6354866aaa530e94a9454d585ca5352a99c205264554c63e387dcaa5f0b9c1b68352aa5b01b416f5527a646549aa95cbd519b606ec58b55298e2254820a9c3c502a5549e43f855aa81b50341b455258e121de2a91c67d0ec95486194951f85ca0c82a8ec23707120da2a8dc371241554661e58790aa2f1a2c3b654e98dfe53a2a8ac6a90e3a10b42fe551383761bec2e65511877e228aa87c64b06b154261e09508aa1b1b443be550b86ea2352a84c6a30ef5541e38088d0aa0b0ed41168358aa0708cc13f550184660afaa7fc2330cd553f606c8096a9f706ec18154db8cfa536aa7cc6af078a1e5aa7bc1d1062d53d61c2927aa9e70baca06927aa4670dec91954f1842a0b7aa77c3310e5553b61af86eea9d7077c9a754e98ebe204c3bc54d78df219fca6b54e78cfa31daa72c7130f25538e38a8604a9c31a8492054df83a20c62a6ec1d10bb9536e33f8b02a9b31c3c0ef88f5268b4d1418f54d786fe1d9aa6ac5b70e1e2342a69c3b118c54b2635292c8a9a3181c2ff54cf88a6113c63554cd81561a9414c54cb83be4442a64c66904fd4c863889320a98f0ba41a954c58262046aa61c3031037206c36c54c188aa16b299cc21103e523ae30385dc82a71abc11e88ea82a3054c0a88365267152fe3258572a97b0b1c1f454bb89fe144aa5cd2910add52de0998348a96b103c28854b3814a057aa58c06d09f152be1758312a95b1c6c3cb427584ea19aaa55c12d022952a63ec87b4a94f0744a52c6870bc5528e22c9480a9431a2c917549f86de08a41aa549d8d6219aaa4dc89d105552661ae83cea92f04d42b35495846e0da2a49c2eb0ddd52463d788ff0ef1523e37f86f1242d523633b86f70ebd522e11b927a8487090412192e2a91304cc03954718e2a51c2a43c459258d521631293568ed74b1c32a876aa9071c64353878ea9031a340528494a8ff19fc1be8760a42f485c2b5863d0c861d7c409877485670acc335547da756172aa3dc6070e8551e630384190bf951c631285fd0c06193c35592eb28e207b2a3bc8130ec151d60d781d2a8e71a3c335547183561772a37c2e706ea519aa36c3f5085d51ae2809469882a145a998c2ed2662145aa33c761267e0d4aa32c6a70e3218142fe9463842618d2204c84d10861022a30c4ff0ddd517e10981eca8bb2114206545b88b615aaa2cc407106a017aa2bc6f30b95515644b88d6a8a71a0c2ed5451810a0312a27c7ad11b1513607f944b825e0452a24c21f0c5d511e379860b0e515116901944384360d02a20c2bf058208ec0f8543f847a0da2a1cd4390add50f60dd929c819b0214066543ba7e245a2a1cd2910ecd50de22f92c6a86b0e341e552db8d0a4b6aa19c085266950c604280c6a85f1abca16c7130f1d50ae22c8578a8531a0c9a654278d5e23a2a12c6af0f29508e33e875ea6af1a149ab54218de2507e33e857b27be4a443af541d90c2222aa0ac6ad11d150462978566a7e71a249a653df89fa15ec9eec44f0ad54ed610e862ea74f114c2b5539f81fe04529bbc44f0add4d5e20a85daa6670874319531d8e264c0e356878e90bf217c4388520819703a406552c9844a22da269c65d09a54b0e1fa8432a553182c393529d8df64f7294cc03527694a2e3a693a690631d4c418485d889a217291fc74d247d48ae3a6922aa43b0124a085219803e4dda31dc2c9259118e631d8638a4171d3490c52058e9e482a47bc70d266523ae3ab931c91cb19c496148e38e9e505246ec74f27e5236e3ac93de91ab1d4c90e48d3809a4e7a2b6c74f0ad908be01c822e919b1d4c9ab48cb8e9a4812464c12f0681230634c92a8917f012c94548bd8d1a4a72459c3af2531228e3a7930286ab1d4c1aa45cb8b6a172a2f4c5b70bd106fe01c81be838300e40e041bd8072) (q (ReplayFast.packedGroup 6 0x481c95d55dd85de0c4aaedc685091e125c2ed80f10c5601caaecc28304fe071c11c8032abaf140428955d58c12172aae9c8b50d79574637c83750ec1573e9668774a9bb1a1ca6e54f38eb653caae6d2cd0d75572e0bc938aab9313c427c80eb09b5571e39a86eeaa6b10cc21792732a69571609787392b870464a7fc10302021bbaa71c4550d6253fa3eac8550fa9126631794e30c69124624c865509211fbe07087ef09d157061768340ab7f179c0f155bd805200c420b80a72b770724adcc6870bb956de07087eb10ce06742748161093655baadac0d9006a048408787dd0f8e4c8cad9c00501250d1e0978211068d56c601a80dd0f5556be2e98487082d56b632b86690929569e09980e72ab1136639e834a89a7134c26c4d958d4e1e5a3f8cd950fe11f2e20388350f95568e319959f80e2159aacdc06d0acd565e30684f8aa5b01c4a96558d8d5a19aaac5c2df043608743a5558184360b7aabfc7c5012555f636f8512aaef1abc1e48794aaeb193c32e8494a9ff1a34a7f5573906a1f82aaac83707d5480635c9200a4df01bc27b508f81fe4e2a842c43d0f71420e07b84f6a0a348cc9828ee58ce21be41bd87609cc71a2c3b8460d8906122c33545d9843e1d0431a452b8ace1c54377414f8a1e1bba04ac05900b6560404a905b029e03dc07480ef210e3b947318439087e01dc84290832aea3d84845852b08ee024c3e287c10fb64dec08480af01f6058408b8fb4829f025482d9581029e420c2218437087e423c8429087043a495401e85d909ee12ec25e84b3092e195c936868d0bee0b0c16d45d9829e420c21f84f9210d053e04a905b2b0201040a790870872111c842908f043a49520a7c041012a416cac0814f043a567c039414fa4de053c234809520b60104ac0804f00e60854823820f20a2069c10d906d0bb2398c847805b00b201747b082fd2b16043c30687d70fba1efc3e381e301260a1403a80771dca12f4064414f812a416c0209581009e01cc10a9047041e41440d3821b20da0fd420b85c52b1902560a790850872421c04a8e63086e420c844c4891b2f03c427c4d958f7e078a0a7c0951cc617640a790892aee053c84495812ae6159a3fec0e52aa917ce07884f68bb336546cb908f24de111c2219087210603c424483f5082e13cc25d84b32afe101603f80a6812b1014823803f058a560404a802d004203ec2ec821900e617cc77280eb210e10fc84185d72b46091c0ea45f3804200fcac0821900e603ec017808f015203e42f99085086e420c2eb957d082d17ce282814f211256046ca8d970a560864016802f086617cc2b386250dde0bbc0eb45d9812a03ec013802d005e3d842029047007e053c844958100b601646ca8d97211e49bc2238443210e420c08487d726f61ff477280770a5655f4acb92c328da105c123824d0d52126c25985d920ee02c4335828506c209123fec027004203ac25e80c900e651b494286ab03d214d42ff4095812a49bcac0852b02323ed2295c14f2ae6422204ac405208e08640a790892b0236546cb8095210a10dc841850f0bae14ac37781af2b36075a295c7350c621c742b34095829e4224ac080950e6a14d42b34095880a411cac0814f211236546cb95a705ee56b484180950a5656bc377452b809e1bb4295940f0c4a159a04ac405208e0864ac0803f24aa10fc84380eb1dca1ff47b095a503aa17942fb824720a2422c23c9595012956be20290472b370c34185959aab5b013c10c8f61007e053c844805b00b236546cb850f0bae0fd4377810f035e1f740ea80330f8e091cad5c0750121569e20290470432053c8448d951b2e569c841850f0bae1bbcad4c1af03ad569e20290470432560401f9255087e421c0758ee50ffa075c0e9824700ee053c844958100b202443e0937b1f6a14dc08b8161015e159c24d862508691ff603b8405208e053c844805900ba36546cb8031034a06ac0d790510dde0a34295908b086611e42f280930ffa078aacdd07707c241b23efc5d70c6910162028f608f93016c02c805d037a1fe43ef87c92b0f042c0068090880b569cacd824b2b02561caca8405210a10dc84195592b3f012c7da559580b6016400780132b291016acd95a72b02013c12595872ab2420c0a7908900b610143ee959e880b016402e87c70fee025c20281beab0f016c02e8213043e414483681a705fa043cac381bcab4f092c02d805900ba423c937844321060fd47b095a70f8a024404b800d001e11a408484170fba17143fb81beab4f053c8448f612b02016c3ed810901f63ed4ad0c5370231566e12595a1211e49bc2238443210e420c0758ee500ee0fd40a790892b3617147da84170a6e13bca3655a580de18baad0c24b2b42003403b8ee501d6421cad1c05b00b23d84845810908ee1f743e38096ab4301bc125814f2112560402d80591ec202443e287db2b3f043c17b82fd20da56763a08346ab37016402e9597002606fc3fa95998f8a0242acbc05b00b23d84acac0912a6204220a7c14f1f69564e08286eeab2306b40ea558f897a423607584f4829f10ec84284412106053c961853d261d025602c805d051a01dc0f180950ffb1f0c3fe414f88764214224908f0be617bc22290870882420c1fa95850f2e013cac0814f211a556431487a32121423622290870876421425e8ee5085a) (ReplayFast.packedGroup 6 0x107e1f985e7083d5aee0c49450ad7313fc2a756b7807a03b403944b7896e130c335484d90862132b5ac6ad0f2d5ace1b6839d11a95ac61e481ecad5f1bc43b056ad8b4653e2b55c3a104521ddaa0ac5a328295aa638583a706524d6c95d44cd8722398a263c4c7099a19aa157c2a3055e19aa12dc18702350946128863f04b54de60ce93790aad4e6e09281092736155ab53c1f9034e0702b52c4cb28615a8e27f855f0a29000e427932300061072b50c08705460322b4fc19d24fa0422b4ec4cb28d95a6e15381ef00520322b4cd69707ba37da6e8d6991ba20f9c6f2569987c60f946e6569787c60f646f353b7810a4b62703d3b71c0d5a56024806105860b7ab49c3a1074e2fda6d8cdb11b5a379417f8d58a76f0f8c6f64db787c635626d5cdab276e36da009c01303795a463ee8108ad1f039403e80c4ad1b00fc01e8280ad1716f42e19562ad1305fc1614db19b62357417c8d529b630bec17e8db0ad0f0c5c1a14dab840a07fc6d55547aa8e070a9b4c1a726d120ce3ed8832ad075a0c3da56858f721ed43e295878fb2561ab41c7d9021d359e07482ab05bd329e32c866109a2329c6b34ddb808634e26e4c07d019136e66dc8ddb03f637226dcc20903fe36e2653c5bf1ad6358c6ab8d550d72358425085e7194d5a06037806d0695573633795cc97cb2f7c3058be4acff220c2ae567d86622e62b3dd67919b2186467156798c16183c66d5677a46e2052b3ac0471b0159c6260956eacdf4fcc938566b8b7a16fca2493b51e7157162df85c10a5e10ca9e2c70f074623d40ef93c4906b36dc6b582fd1bd9103602f8835081956866f683e71bb5550e2de85bf142a28443048a1aa71b07c415d53818b1a2a42943c593191149663b9939127193ce66d38df107ce377a77fc5bd0b7e28fe038862e939b051c0a1803293230e6c9df93b307d917ee34a86ff2575156e2c18c4080ab015476d453da50e155a1a3c64f0cae0afa02acd4b1a92011c0228f331dfe14f42fb85fb00aa1d0c3a285372b8901566a48d4b008a3bfc0238f330a7a17eca7f8055135a3ce202ac9910b8a27340228eff068e3c5c6a48d4b008e3ccc29e85fb29fe17dc7a085e500aa014c392862310d221fc2ad9677023126464e680451dfe0d1c78b80471e6614f42fb8f4125023bdc51f89911e71294e0d982f4947f011477f8d491a96011c799853d0bf653fc4d64a1fa50259a43a5c6870bb514f60228eff008e3ccc6a58d490e9607c401681b30a7a496408c49918e4a264417e8ec2935b04c4ad0474b808e3ccc038874b1e7214dc219802f02311d2e0228eff04223c5c1098f41139a1544392874b13220ca44d649cd808a3bfc0238f331a963524b3a966f0a7e14dc29e8f3905c606cc1758a1f03e207d41098211284e3d0478b8725135a27345298a3f0e160ecc192938125e5287e0238f332cde011477f85371e7259d42fb8f412a86084478b8725143d550e0238f33008a3bfc2fb8f412cde14fca4196711a92352c29e85371e7259d4aa183491dda3c5cb3587251e5626b41d38a52ace335246a580471e6659bc29e8537025a550c776566f808a3bfc0238f332cde59c4097813124b23c5c79c85f70e4a3d02b37c2f7000e0144b3896771d8659bc43d5671808a3bfc0238f331a963524b38567780a20154098855d1e7159d617b80451dfe011c799800700a2352c6a487211d86042c3f088830ab649dcb38812f02621d2a2adc0471e66014402a851b0a6e156c79c567389fe141408c5671823200bca7f85fb086559ae096817902360454080853d8a7a150c3775543808a3bfcb3880471e6606cc0f8966b2ce6550c78b567387ce0f74787927f1e5559c610782111e1e0f9c78b566f8fb2042a92cc07124b159b610881f0acd717dc2fd8742acd306ac0e95667841e0874301566583ae4a0410c85feacc70bc41208368acc31814a2f85fcacbf178c10c85daacbb1a1420885e2acb71a3414055e78de6579ab2cc0ef01ee124ab2bc7330ddd59560768494aca7039ca28565189fa15cab27c70b25755936a3b8774903706ec40d48f78b6e23dab25c12d022d59269488570ac8f1ab42d482dcac8b51fc96792dc8f7b0b9438887bcac6b10b4a8a96350a9e18149c58213005a07b2b21c5990f2d59063cc93f2ac7f4184b1ed08707b641bab1dc12f023558e644b88e6ac6f23bc45a86baac6b10b438e8544a7a31c249e856338d0e09fab18c6190e4d49962df9264aaf708d411c957aac5f4d1c48092baac5b0e9c95d562b8c121a4c96e5629abca1c9ab13c72728aa17a2b12c2ef062d588e95d864506a15886394961f913a231ab0ec2cd04a54f2619b93c8ac371c742fe52dd8cea4b72b0cc47104ad585ea9f92ba90375574172881aac2b08640ed56138a06105ab08c695074255aab07c6250e91583643084aaac171b2c36286c9104221c41908523064e15443a3560989ba1b0ab03c33107364efcb02d3b307d1580e16683e8ac0308a41a855ff8c0e0b1435e55fd835607b2afdc21f0691573634a86ff0c32573495d52278d1a489aafcc45908c6105aafbc403092d57d61df816aaba7574c47e55f383a21a1c13d55f191362312aa8d55111f557be30c85cd2bca1ca2af6c4152bd7146428b95e989fe159aaf3c6190b95579644d88d8a8fb51f446f55e3826a578607a81a2abbf)))) (q (q (ReplayFast.packedGroup 6 0x178cb2f81d28bdb22a42f653158d624c52be6c3a72c9d5f2e1d6858b0ef1516e9e884fd0b06516c47c57c98de65ecca4d94c6af8f4b74be2d2e711855f0e11682e92f83077cbdfc31f052e5ef6408882284934eac45a85cd04921af2bddc6070d7949ee11e927aaf7302e426957b78e16481c91b92bb0c8a4ceabdad3db11ce48dc90386f70cee519c1aa86d10c8a4aeabd9c61929712a7e34c8a9eaf632734286c50d08c615e2bd7c459014a5dee3468496a9731c14bbd548d889e15eca5c948caf5b5a1c18857ab80620ff4bc353418ec24cfc9a057a9aba61bfc1f097a78c325546aa885faacef087c31a55d38d2a19bc2fd86192ba54f261b681bb2c0259dc9e457a586da19bcbce87b32c015e8e34a8379059a5aa2bd0c379058e08949fb579f86e208b49ed933f26755e760dd82292c395e6e1b8876111ce48dc1d0870b26761914bca565d91ce1914b2e565b8b161dec3bc86450c861b3c418532f85964cbaa84d21f10265422ab1c68d2cb6558c13f5439889e15eca1c5621ac421af2a9fd53f0bf55e661bf82250592487c9fb9797901623cabcad4772575542eae8933f2a15580617383732c015e4e19587050e51565e07895968a5716fc29555618b7e5582a06c75b281905463ad8150af0b1994bc2577d8ce25df29bcc12926f15a5603296948007011c001569f82425a7aa07c04f281d2176339885cac5f1c2cb17577986da5de2b12c38f2c4921162248844aeab0344baa573f81b25cfa646c67119192a7e3388a9ead570dbcb5555698ab63122320c6412ad118ee34c863aaf130ba4bc457878d4e5e1ab27c6952c9d5d5e0919756a6df012c9b756bf81ae5afa20fc443083d17c610985f0ad3703a4b4d5699864e5a62bc8c121021155c60689570ab4f087cad355bf83fe56faa23c701288d5dbe077976eae170864b85575d84325d72bc7c3930ee15b3610b96cc8fbf08643ef559d843e5672b84c2132e115ab638d96acaa7b07e4a9e55e78cde579a917c683245d5a960c596a491ef1a7447b55cb8202572aabcc0d12af154ee10a953aaa97035caa5554981c65522a6dc67129b553862c994e091a7083c46948b38ea622cabb4c0e52ed157f610695fc80ab010c02a4dc981ca37226cac7191b295e363448770a51306ac9445275807e49d2bc5c6b101860b0ab17c3b32c5e4a6abc4c22907660d42bc3c7192cc15e16083808d02a95e0e1b682cb2ef15e061bd82cb279e3b92ba0c2ef2e815dfe0a08456aefb51dcb27577b86621ca29e4c6f527915de61ce96052d655dde1ca876c833f06840cf8072acbb48dc1a8562583a222f4b2e8239046a589401957758b0e15babb9c6370c7e559a9acc21b26b15dc620b802b014d5dbe10a826905c15db610e86348ab3233c40f831e8aab155402d8558aed712e421a576980fa55bc35880c4ad4303a406496a101115d9e07584c12ecb062ca1857638caa135abb0c6b109a95d7e10d952d06915d762eb81d6908b082c09587b8880f00ec42287b90016101abadc0e928a15d6632f866909b55656aca87c8aeaf0bf4087575588f255c2ba9d4650c595d46327865f04f506fe02d8059037d5d3e02080f1091201ccba6c025082d5d2e39d8634ae4703c4b915749843a4d22ba3c08d011619aaba2c0f509f15d0e2f784bb08615d061768032ae7f12940b29570ae7b03d40af573b80620752846c4c1211911ee33e844f0af611ea9b7c12d26dd524e3ad9492ac0f1abc1e48790a4cf0dbcb03521da4ce32ce0a2814125b1325615780e924393236166947f154b4b3c35f4a9f85961af2549c6df0e8d0b061608a9f1526160455242c1858232342c48cb28583163c2c28c9485730b0432f82b885331a6414c57398d061dc2b9bc9010ef55cd647c9221298d5cce9a8862e91ff164447f5731839206daaeac66f2ba95cbe0739430abeb141c2cc857891ff5444afa87e511fd5cb633895d0ae57193c3cb572982ea15e2b93c1bb21715c962d08792ae471224053572181f60422b8fc07100de068aac9c42f2d8e10ca083c1072b255c7623b971980ee5c62b8dc62d244b1a14912571981a2024a132c2650cd55bde25096f683c3069c0f05717807610fc9915679acf2338ab38c1912ce15c5625e842e90ab215402f5713856219aab88d3230fda06723e5c73129fd0a0e23a87cb2dfd09e613c865705055c3e3f4819cae1b04d4b5b45f18be218cab85c5d70c61567609b959c909b1084426840aae1317dc0f85707826e0d22b82c1370acd5c0e0e9874b03ad5c060bf81a2adff037423a8092adfb11dc04956fb82de0452b7cc71b0b465ad2b7bc43908395bd609a96f381ce068ab78c13503455bbe1088340addb05bc08d56eb82ea068ab74c07701a202bab73d4ff022d5b96a588566a7cb1bbc18593e4adc704dc93056e1830653123cac6ad0f2942160239084adbf00640108072adbb06bc17a56db802e007c039430b86161bbab6cc1872d89561e3e19586adaf11e404956d580da57a2b69c06d00de0c241a056d187ee105ab67c3f328b106fe02e824b2b2a06fc3fa87f70f8a1f74048800d02115b3618581d6ad97087c31856c987ea4b0c21796c78d5217fa041c081010619aab62c53329895b0e3dc800702115b062eb8416ad7f12940b280ae9dc3038406b8ee0ad7b0a4c0565669841a59a23ddc0370f75) (q (ReplayFast.packedGroup 6 0x481c91b9622b2ab160c54b5953892a31a2ca8c61919b1653e33788b6b29b057c03f8154b297074cbeb569b841e5a6aca4c3b52a15651e2de92750621651663d8c9f09be33b2c9ed93d176163d638d960731e9650e09f98f4b2830e84414593fabea1974c75568d8cd2118c232968d006564f65ea84df177164ee38d86eeb1eb63d492f98eab2735aac401593783720c0ac88c3370dfe6442c96c681325964d618686eeb2674884c4c8344b2631e943c9592f807e0c5ac96c6a1089a55aac95c7710caa57d2c94c39b185952f63579642a60b4c14a5e59278b3a5ad2c92d2372c01590e38d9642b2470eacaa259218dc21e5ac8fc8f1284522362db869f03be2232c8ec7a30edd646e0ac8194b233030c15c59178b2232b2c8ad8d5162e0b1c5be590bb2162ea41bd8c568c831d3c320579baee65e6a95cc6752571639e3a9922131cd15b62c194910ad9551635192baa70355146745287a50e16449c05287a50e2a5ac89c3ad150164461bc92048c9320ac32446418c821b6446893470c9323ecb1146418c921902c7dd8fb18b2643e1d58b50b207640cc86d90d0b26162c647590d99a21624650590b86e20db45ec59099e4205948405907b20e2f641bc8b1ab20f0dec1be8adeb20b056c24a5393a72637cac81cab11542161c54859018b0e30eac7fc67f06fa5e52c7ed0af231e0f9c8b358fb87420e745c158f986de2c6a98bc7570d5e4c5ac7bc4592be963d638d85990f25496e3ab86af24b563ce2ce9302b1e3169c3c958ef85b2459ac76c13d0b5963ae2cc88e8b1d30d8433558e7b132233ac72c39f2a5d638e1cf8350b1c31c6c2d382dcb1bf0e7c1aa58dd96e2636e1758385318952f61be94bcb1b308cc98558d7871e08dc90e88bd038e5dfac6ac2cd05962b2ac69c3c931a316a4b5a58cdb19a6172c67d7f52cc16336a4d94eeb1970b1cbbc58c987364f22afbc08f2bed631ec158496b15f0cdcc5758c5878a50fac61c6a70bf9630616597fab1531c6c35798a8b17f0cdc5ea58bd8d06178ac5dc5a70f2d62e61e498b78b523652c59c2cb316562d619b9782b153169cc5458b38d321afac58c041007e178ac57c3792bdd62b638d8544acfb0cdcb3e58ab8d5e62a61e48796a9df1c14a7758a78142057ac52d809074a628e3c48ff8b143116424a55078b6e541aa5ec3a32979627e09e83d2a47b0824b88463986e21d341cd82e90e2218e491e8760b13b48dcc4c55278892549ac4dd7410ddd626632486d506a1625e34680a5312b55741f481b9058a09f23f7c4450fdd624e9ba8092b123111c3dc588f844a5872c46c6070806176ac45c44709d162261949602b10f1c542fe5885814a0b62c41c6e10e91620634285dcb0ff4cfca3f587d889a22dac3dc6a5116d61e61948304b0ef01340278604986319a413e45df8bbe258259cc69318612b8e59c82c715c52c3e58782c716e953361d494cca6eb4dd427445eb8d26183c38085eaac0751fc9829602b0eb513c77245df8d0e177ac39c7cd015d61c693e819cb0df183c3808728b0db1a142ef586b87525e02b01c37d2c05225e44b86bc8c77077431d58698d2e1af2c1fc5b7307d4f1e0178031278d619e23284632e8200cc0e38310b0cb12947815863873a08b41aa5861a77e526ca5c585f871e0294ad6930ab0bb0e6ca6357cf8a0e1bba208c03108225f3ac2dc5710c960d52c26c69730996166358845f0cd5615e344978eb0ab0f841f3907eb0a71ac4268585180e218d2c27c0ef2fd557be33a81bb0c3257bc2e686d12781613626f86bab097579cc24d5f10d7558161b796052c014a969528494b08f088c99d5845a4065ffac21c39d225d60e634c8811116a2304c1c92dcb0831a4c307961eb07f1c34468583d905a60ee40888b5052e1af4c1cc1dd29a160de11682cb2c0a0d42c1ac6a70e3217fac19c78902ca44dac18c7531112223c46893470c920d62c17c1c904f560b6b02933ab05719543348280b0530b349335827847607ac0db5825807e00f413c58238fd60672c10c1dd0bfd607e26b844b116d11ae23586beb03b05947824c818ce619bc640581b88aa1252c0cc02f02a9605e0838154b02b01c403682d6b02703bc05358118d0222dac07c21b05ad119e1fb8466b01b0f8cc05d00d02ca3b32c04d7dd1f614eee0ee93baafbb40040b28ecaa9170e0ca4553198d2e4c62becc1651d9144a619881df2fb9343e037806d069130c630786bc97db343c5f683291861343e19897d89a1344a4a258ff09a0f0de419b911c99fb343c67e860b1a0d123630c8d08890b1214246866aabdf19bcaf75807a2da447c1f2906cb00b207446b58038cde1864af395f10d796006327865d091d5ffe10d8348affb100c24757fb8d321af2bfcc6252fef1c542ff527b878649ea435c05f10d613a2bf0c607037217725c6cb8d2fc22ca2bfac04f085600cab93c3792e4d5fce93a82bb05865fc610a97d0afdf18246864897912e230abf6c2bb05721ac4a1857eb843a0b825c6c2cd058e2e32bf4c60f19f55f9e35581eb036e58542ff408d811a01fc24a57e5809601240ca57e381ee0b82bf0c2cb15a94cd615d933505855f7eb2f86330bb55f7638086930c1e17aca2a8728afb719d412b561fa5ba587ca5c57d9866e2e82bebc6330bb95f56343826726661772be9c3dd1eb95f4607482e0af9f) (ReplayFast.packedGroup 6 0x23f4a8683508bdb17b42934abb8c122aeabdac3a12f69690634a877ab47f0b2414c5a3db1e633329a0c22906ee4d02d1dc60911ed68e6a96934ab46f16149ef59db8c12676ad1ac4292cc15e6e385979aa60b4c14a3f5a33843218d2b1ac6a92c6968c61f086bcac7319c42f596390ebd2d9e34b869916cd68be96692bab45b23bcd15c8b5153d340630786091a0160be11a982eb4530b2c98c5a2788be16742bc5a258e2e1d22d11c40f2f5d688625f866ab02f5d1cc0b5a1f81e60b82d0ec0ff343702140aa5a198b264c1ad0bc3370dea1ca2981c7130f324c0a2cfc45f0b3e4b1ad0ac5a92639684e1669318b4231c2498d541f8b02507ad07c6ff0ee958b6385962cb41b13fc2af8548b417134426a80c30b5d682623a8250b40f1c4c3cb5a0590c212c29b4c1f926d1680e03b80acb40303a416f59ff8236045438b94fea8fb010402480e926b1511ea23860b28f95f8637a8817113a5574bf0979287170e2c73159fd874a29c2cfdc3df22f967de07782e090370de440d577f8d1a08dc1c488bd014a10540e4977f092d6656a6b837f0376665447659f1b13e5472ceac585283d668e1c294aea93b08f4a4e591f8f5e647ac9bc4fd0b024e9ac66c441088a11eaac0c4150a3155ee45a882c9a23584c28c4b2b871e529ccf894f7082655ea36ccb2b06620e6c1a686d9079a66bc39095811a22528416c8b8d223e44bc1c98342ab030dac198839b069a1b641e699af0e426744688cb910f3a34448be82cb1a1e56048a358c986e267eac3fd87f277d5f2622788b68db31b64595c3710de20ba41cd99fd335e33ba58fc4fd0c71295e95b96690bfd1b66be486d9335e295c37a99f717d5295ebe486d914ae2cacc66836b335e0cc439098c93052675458f58c9b35e0ba467f8b2917d661849df860710564adc40b993694af6324cd7982914ae2ba2be4d9af294233d252bc39b06da5f2236cca570db22cac1c998cc965766bc688982916556336cd798cd305233fcb9c8d10b19b2cacb9c8b1e8db31b6427d98cc8db31bcc2da99af05d21d4c38288cf0db223649a397b3277e2ca2c66c6f3335e1c14cd198cd06de2ca252bd9af05d21d4c38282332942344452a8a5733e234142da86f32f66236446784fb334567f63389466b3f748843d6933b0c7e1d82c66c5130aa26332cfcc3930edd67dec148ae8a8330ee4a0c47f183f21fc2cb5c5bd32d5651e375994688231a1420858598eb26162c78c71b31e132063388c80aa2719eca8955a78092569ab66c1af2d9967d692a80730092134acf9c06f09f167c6343838f294e074414094f70826026cba059efa9422c72c64d9af17d6632459446798c1619e4a2353c18cf6544c0dd93c0b347144c28b85513345579633d860b2a265794a2359ed8e421e8acf5c36b2f196606174998127a567a632788e8a53f08b494f93d2aeef1a2cbbb58c38e32630aa61c5b52985679e26e84948f271e3c92f8792b3cb08ec1e54bdf8c1e182c5ef5403abea48a4a0159e38d0662c2cf0c06b007e01a41a48318b3bf1ecc1a859dd818648e2cedc6930d7567663ab871b0dde153c93c99d7826253fc08a59d58f4650a2a61c1bb2985674e91099b1845a0d4298cc673263166b638e99acb35f66c4cd759b7a58e19543b859b38cd266ca33cd5e50cf166becdb83b3335e17ec67659b1b3621dccce8c7213239673e1b68302b36f0dc4cdb59cd87ea105aa87d22108b6543acd7c8fb10420ecc174988d8e0a66bab44c1812d1157fe34a86baa7974f2c9854325808a0c9223ec6bb311a11f2af9d4dd2bfe57caa87d50f0ae55d760d5975cb0fb19f4c3e59cb820e0bd2ce4c4170a2d671e32e8496b38b1d4c351822d116d5e4e37a9792b3871d4c1148675116d58c637996308c93227432459c18806145a33cc6f30cf21732cd9c6b13365596e22487b8a8335064911965ab37f4d1c480882f0f5e13f42c1877d337b190c2b959bba50a1452cdcc669057966de38286f12f3566d630788f68fe3069c3f881c0b367030c15e59b186d61c141d982e90c922084cd7c331064165d6cba882cb35b10b42a759a78452669acd5c6a10b0e1df2bcdc2e907665e6acd4c2330579669e34a962eb34b1c7435585fe84d70974135866aac6708dcb1959a3880658a2a8fc32b2a3d6686bb9979482a315dc0a8599fa94e2bd2ccec8250641095611282c904a9586e355961ab337183c5545999aa162f6ac25c61930955df634a977cb0431a9c38c9820b32f08d4bae5995902e0c0acc9caf5243e2ea2cc8c3f52ec1663e338875eb31b13dcaba598b8ce60b242358254b313109c20059878d2a1a8464d5985808200f424b58cf8e3a633acc1c2292c5d66060ef882b10420c7aa3cc44d0d7651e4255597f80de02dca20597da9fe04722f6c5ed10e565ee15c8213288165e60978118b2ef08b4cad583fb07e23b2b14c6192c52579acbac753045260462269810b2e7084c0f9523b8c96191c91d8358b2e30ec41749830b2df183c2f4596da46a4f42cb5c5bf0c5a38aa403c80727ed227e44f8306b2d30ee4b005567876e1a8c1169566b2cf15fc3bc59658cea19cc580596381861ac498a8669057d658605482c2b2bf48dc44c5643ac861974afa4f1982ca3c62caed2212c01656e352844d25cd61ee229987ab2b31e443c986ad0b59655e32f827eac47))) (q (ReplayFast.packedGroup 6 0x33c41cf920d105a22d4404815318aa0dbc1148ceb0cea670cb0e92dd0b6a06e430392b719b954264668cf102a63154675877129420e4c58c8bd7059a6054a849604ac4b1a5c34c8693193a2dfcc5c8ce4a67f08a433a97c6a47f1ecc1ab48cd94422874b96923f18f2233437c86f717ae33743428415244a145c0e5850525c6115c04e8496919b2334614532d8ea61d8447788e7313a691a466c8cd155a5cb491f8c7902a6315458f8cb9315213fc5bf979f28d23372466c15318aa0e7cb96923f18f20dc44668b191c162f5c17386f92a5e519c4158677102e337491281b9350123360a98c55073e5cb491f8c7906e208a433f949f119a20b466e8809244a06e4b0e8ceaa47f054c62a83710af619f42279a6b0f5e054c62a923f155a15bc2b8932d0d921b5c1cc9466a47f48fc2bd867d02a6315436586f90dee2f5c66e9a7f163208a4c0a8351268e23cc3b2523f8af619f40a98c5506e21d743b388e7246e48fc36b84fd1972169c38d98a932622dfc1cc99b0a47f19f40a98c5506e215ec3b388e7246e48fc65c98a916fe4f4c614523f82a63154c0a923f1851382e1c7816134d61ebc0a98c5514422874bc6962519e2337433b86f731be0dc4666933f16fe33ac3d2929b1c161d5cd2c94e31939637ea51838f014a575c0af94970ac2578299fc38f2f1a33c450e8a212c4a33740a98c55045a0dc499f98deb51f23cc9ed5a8d8ba2212447693dab51704fc5565a898b7e16f43185a7182a631541149a71105a4d1c91b8809116a240441b9a7d19e633ac1cf836f059a19d412983e903720c9cc2b839318f20c44d0986ed344e3272d3ec15318aa0ee4d3e8593350f164464e922919716a161c9991cae5b4a6c675556584520ddc1d08827904e5cb43659564ae5b4aec3628826a53733cc614815318aa0dc40a98c550d2a1c2c1d992bb11f21eb4b968bd724426a1458c8671071e23f445a929b27b6088caf98cdcb50b0ddcbc45a738766593ad35c82f02a63154d399a6b163169ced398cf111e233ac0a98c5506e24f6c66e972d17ae69fe5108a1d165569eea508b18b4f319c43b05a73a94220bc58c9a7182a63154d35d3bf18514c3e987852287f718141fd842eb4c71a0c3d2581582a631541cd8c28b01f0ebc9e981df27720a5abd5c21903a9577e1c687a4a19f1b14aef4153b4e669ec0a98b19219e0e141c68bd719e21be467595092c054cb6d3c871b3489433ebd590cf19e669ec0a98b1919d60b34c078bd706f244bc996950922d9603e0a98b1919d60b34d3d98db29ea0b6432b912f06fa69aabd5c145028204f48678cf30ea269ec0a98b19144228741ae8363078a30a45bf8225058e33ac16c8675302a603c1bc837d17ae33c4c2b8c79089e223467286a70e32493cbd5803334c65eb2c0acb19302a0de45eb9833862e0c4c10b94b6b02b60540d1812d1fc5603e58c8b7f058e2ab4d38980f28a25d6cc0ac06d022a3f8ac07d80f28960454c0a940930663c0ac07da7f1fee343cc078fe2b4ff60343c49010b4e32c645bf82c720b2605408a8fb2aa130ca46145477a5da0b62867d0cf0b1669c2867da7f350e054c58c8cf10282051486783632a122f5cd42837d28ed6a165108a1d0dee337418b81cb350a00caa3bc153163233c433f9a7b28ed54260a98b1919e219fcd3d837f2a116a1e0a98b1919e219fcd3d836b070a2f5ca84c6f928ef51dcd3e50cf82a62c64d3f8cf10cfe05140a08a21143a598c019950905d62f5c867837f0df21044a1c8c78aa13288450e8141028a598c0199509350b4b8cd41c4130a2d5426d3f8cf1027a542455650cf99ba598cd3d815316322f5c0ec837f0376433aa84d43f16fe598c0a98b192a12557c5eb5a81aaba30a2d3fc38d0ee66472d3ec8a3185166f6903930909fa160ccde93d0a54f1a749535a7b98520e94d38c13d155923ae3b488eb0d795936383964ca42f13f42c18709242d5dd6229977482a70e240a99a7117ae30a41a18329294233c43cf837b22e969e62bf85892d6a32720a9c15334ef52843d2415382a61dbc678415382a62dfc614813d155a0e94d388bd706525e046755a7587465e02d39c149199969c65108a1d028a0e0c17599a3062e071c0e692e334df5c1c2895a6d80fe00cad35c77119e15246a48856eaf9f1d64be75a6986de0d42cd0c6d70d9e1b241b8965d87425dcccd0965d0ec1699e1d88c28b4cb00fc18a5a6383961ea693a810bb46617fa028c7db0f5201440855a618b4e697e3d29482b4b70cc4337861934b54da60229368aa0b1d4ca825a5d8f4a5052c63c68d318d69661b88453073e1624d2c9466919b0ddc466933fa67e4f6aa82c58908a6691c416888b34b25412d2dc2cb0d325882d2cc6d70ae5589e381841b0d3a589ad2bd08b215b42bc3c490aca59316d496459778ea665dad2ac1ad04895cbe8a885c9218d54fe0b8972ea62b1bfca9f5297a52e4c52b18c3b906ee5e52a9fd53f2c61589e3059626b4a71a5437f88ef11da239c45a889d240e1af439483db0bf568c645a9a30b4a31bfcd2852c98cf64b22d28c37127b6239c90383a10ef155361d388a290270e84aa6477b90261dead27c225068969369798c50aa9b1dec3bc86452a99692e16282beb4931684c555a47845a61ead22c585197160c6c188572b487161c983550d8e9e1a8422688b7105a) (q (ReplayFast.packedGroup 6 0x7d44b883cd1b8216f40ef8cfb2f3e50026ddc329148f06ec6d649718b7e170c14281f50dc625c46dd8dc107a60d740b98dbf07c6362a4b8c2850b7e25c40ef8a471965500662881df16b14e06387869f075e5f0a70cd3811c551b8e3719a310dd259bc70c83430e7e144a70cda310dc616f42e09857082d372ed438e1899d3372c6cc46e3a8024874d3e86dd0dd61b8c2df87a11c564e042af940f19d15006d3e87a11c5650049c05a8b8dd2144ad43ce1f0bce371a6e5cd8b0bce368a4dac9b51c5533a67158dcb1c36179c674566d826e1cfc1a4521d8b7e170cb364a49932e0df41b8921c936b372c2f38e1a92e326d452481df12e16a0639f8342b4ff052c0a692d8b17333fcc5c8beab4fb16f42df9448969f05f49254a6b969e0e9453552d38b8617044b78b4f12e20e6c9698b58b4f7202c12c595faa26657cb0053818b7a16fc9c058df8b7a170cc6f5a7186da319ad35c37b06e22ebab65c5bd0b7e5b2a90ec6590cc219445d78999243a2ba2d33d39919e96966331865102b609f2d29c6eb062a0e5ad22c453348937a66dd85e71bd1693e2af8432b47b122420b5a318dd2145ad07c5bf0b8214dc21957ef8aa21452682d7ef1a09670e2de85bf33854e669cc8cd0b3bf170c2e089ccb3872f8c3048be886070b9c1ba8302b37f05e40d1598984264ba2cc2c5bd0b7e5692681c5bf1a056606ad08da2afd30e346284d0b8dd60c52681cd030c3218246854d038b7a16fcbf48d029bbf1ae46ef4d939ba2364c6c783e11b1965862de85c304ce637e10a81d4b17306ec594589d84520b9c1f383dd33be4fda40cc2e70df608a40dd93f710320c0ac4dc00d2f214ede07f93b6b0e716f42df82130c5d53cec9794f29f233e447bf828f1d85619e8268e69049641a2c0ac67f2d5d603e1d582cb228d5d8ebb19166af7b457c878824b1d395d8e8e183df215d5cb605c97b901ea0652b46c64f2ec55a1e16382cd12cd58262af8742a91f0dc43b251e989fa523a79dd1f31e76128c8f451e39e6e12a48f154e1a3ee47ac2518f3ea83b5f8447d53438e36141c4fa47e588be1f92987c6ad08aa136a957c71b09fe27d2954c70125514aae3509a0ea54f1a9c38c9876a5371bc433886950dfe4a6c95383d507ae5882953d29b0de219c434a86ff0bf65544d1888fca53719c43789a532d5d3ade33f9a4e9d0726b429b802f085d39ce7398e83042207b275aceb7250a3ad2920c225268527d6025804f0a9d27ce4fa89f3006548be1e38c529c1705246294cf380ee61ca678c477094a55c2456c3e507be467a412c6a505d20e6c38881df02da229445692210f6220949e992af255533ae33486573309339622a840f33110a769a797bd053933760c2908e999b0774cb04cb9825e096a64ec3a12c010a6eb5987b32f410a5614d864505291566194855898f30c849a383e306a5315634f980e98531a8c4134b7f8e1266fa58cc34322f92ab62bd9422919b114cc9b941d09611f9635684da86b3160c27e99bf2a1e0d6447c86450ef905b638692a682a7054c3d2816c88cb1d6433084653135054e4668ccd02a62f5c2668b1934e26a2a0a9d81534f62ab43f28c7902a63154b008373105a202445a8ceb16fe5e7466e4b7f82a6315411488cd199a116434482cd2c3a095c0dc808f256e12543039608955b2ab458c867519d52ab69178cdd0cde33aa3f2d81534f62334666815318aa58044169347116a24043f28cf319d6684c64e8a1d88be167496347e5919a3334d3e9a8a82db2334666815318aa627455698b902da33c4bbb94291632337433d87e50df658040dd882d27561744459c403275d1f960b68cf133f22f5a0b6ca1d16fe62745568c2902a6315411698b9119a3334d3587e5116620b49a38811120232e46798e0b193a02ac352829d03be3394a41857f02d932e64668ccd0d465384d439240943b5cb4c4e8aad143a2c644668ccd0d5e30a4c758cb91c1632742c78a2102a631543889a6b10ea61fc364930e94431b7c2ba878e943b23346668a2117ae2874675929b1c17689c36f9a3c9443627455698b9119a33340a98c5505ce0dd4b96835331ea20ac6148cb91042637a50ecc9d143a28844668ccd0286051cc4e8aad1c1631e4b438ceb09e24a6c26f95f525fe40b2b43c38f0caa118cb4698672e82071cb4358df8e220ca419058b982a6699c62a53418cfe4d02c4ec8cd027e3332b12c70f330154262df871d085a1aa4cd686ef0c0a53fc52940bf88c202fc26d48cd919a33c4d3d8ceb02a63154114950919e6233467886750f460dbcc6f9610aa132334678815318aa542434586830d122c6466e8ceb18f216d4227989d31725892c4ec8cd19e254243448c79089e1a0c66e85b519d61a2c58c815318aa6274b12caad2c4a30a4ce1882d277d6276c4e8c9d2df20e640a98c55119a33c4a84868319ba33ac3458b1906de168c114865102c2483441684ff116a58accec842d19c962764668cf12a121a2463c844f0d0633742da815318aa1a2c58c822919d619b43a98697068a2314d2c8cb934fe62745565a7fb1522dfc1649318b4b354244668cf10d0633742da868918f2054c62a87530d162c641148ceb0b02217420c841b28ca3392d22c5890add653e2da994eb1bf113c9f98c78b17332e427e9a6b0f5e69142b9589d82a631541b78229119a) (ReplayFast.packedGroup 6 0x61cc6a4956f1b9205f415d42d7b4620b5c42087c092ab19bcc254841b462210496747cf8f9e068a420c0f5093613da3e0c5bf09364a146cc84a91b421ba428996d91ae10b5e37482d70f8236646b89a0f0a251f06d1885bd0b821f046fb841708d22104693957102c203d46c0812d0345210607a8041009e353c3e7c13912a91f069679a308dc71f1c048460b8f8e5c6216bda311b3e1f0416b86e30cc2106432c80a909aa198c2df860b1c221f3c5c38dcb1b8e0b0c1498b628f9f384470f80a90cb2198c2de85bf1bae0afc1478b6116c618245b2460b8cc2196405484d50c1604cc33085bd0ca217043e7460b8cc216f432885c10c1604d43e7c417092a03b4cdf8d828c1737ac70f86dd0b7a16fc70e87490e4a32a43058ca48dc71ba42de85c101ea105c23486e32ae2058469446e3815237dc20c86dd0cb2198437487cf2e5205bc0ba817309b634ac3cb86e28f9f03d46a742d785ae034406a88411bee33a469042d78b7a170420b846905ae1f143e89719108203d46fb8ce91a421f3c05981611a9f1ba4694c1a31a3704d428947cf850a0a34cc48d1e85af16f42e0841708d20b5c0b095711a350b5e3ed85bd0dd2198c32885c319d20b5c0068077108237dc0ac85131a2e09fc67d810d2f5636c216bc2d70b7a170420b846901621f3c3e180931a3721046fb87db0b7a16fc31794490432348c68e97571a2d21060ab8d2885af16f42e08417050a66244208dc7051a375c10e86610ca21254076948105ad33a62de85bf2769210607a8eff03451f062de85bf0b82366c6fb84171a3611a401a807701a2024cab887c50f8205849bd80b1050a2104cc48d8b051a4ed46c648419082010c6d1843d1a9e35c46748d8f0246082c3dc4ce9a43a368c21e841919d2108c28d963a9b3f4b4c92c8d9ea5a768c426e92cea4b3137421c9a3124b24b3e0ab86610b7a19442e08495082d496692c80d71a3601dc23b9892a4b336b46b84e199c56377c7124df78b7a1704d1e46e38dc61b7437485bf250a153c92c4df1825a5bb26d6c04b01fe36b26f4c73b0c59379eac180909bcb36ec0a94dc1999231d42bd8ce69b7f1d142b34dbb8b7a16fcb3d4dad8b86170401e9a6c8f93083c15392e8801f00dc12580912b0e24ac00787c90f69364e10490849a1711dc04b4d0381d2086c1704cfb843e1d04d444c6782ee068a5acc0e103392cfe0748a8585565aea538c04503fe1ed2535d5391741291e079812d337d26662de85bf0c59265e13682d892e31baccb083132d15255609d92d892435a5cb4c8de48c17182c0a946e3933230b44b883990dc616fc2e18b3f132e29ac523892103e22e1c03780710346364c1d28a8514e269644aa492192e20e6432c8663167e265c53582c316b2266461686e3074a24845388329276e35e25acc6590cc62ba6024804d0585291e32c86630b7e4924b4582ba932f25c4616813d167e0e649698999132e1b8c32c86630b7e0e6c5d78c6706f60ca46f28a4715d20aec9249a58967f30b41d18970933330b44b883a3133225c49698a6a964b157c3a44999932e25c41cc86590cc616fc4cc924905761e8467d4ae98b7a317c4cb8c670dee19dc2df8c51058a318c30486930d7a4b3cd3c4a85874a0e6c5424a4795fa16f462f86e30b8607645238bae932f52845748b59072652845748b59185a25c42de85c303b2265c592838d1a052c961d18b3e932f2ba461689710dc61bac6858997175e2c94cfe4d0b8b8652842de81d915d2340c4aac971185a1b8c1d28d0b1b762554530895334fd342e2de8a39164a2ada681cc2d0dc616f462f8dbb15f92d66616897107321b8c33186eb0b7a170c1b48c5f15fa0e8c5ac8d0303b236ec5d74d038cb2198c37599470622637c15d4ae9b25225c66168ae912e233ee37185bd0b7e2f8c3168e1897c71b742de85bf276a1d125c3c5bf0b86083c0f84b25b4fe013432c866307864d84d3f4a498dee61fa4ccc6e31a1525c652489990cb2198c4b88be3170e2c941e78cfb03120af267dc6e30b7e4924d2c9a5297c72f8c592cb2513320e145ed4be392e22c945f199c317d5265ed32899697c71b8c3758be306292fa60878047087a52a25f1c6630cb216fc92482bd057606241e74b878cb2198c15d98731c252c9637183291be22ba652487a092e325c44cc8ae9164a0e1456a85bd170e1b8c2e181d91b762cfa592cae907122662574c97114922e442de8b870dee266437183cd16b2379c1948b3f30fe0e3c56a4a4993320e4ccf785bd29421b8c2e181d914922f6c6dd85bd29421b8c2e181d91b5a62e41668dcd15d21b8c6f385bf0b860b346e688d30b7a33ec36e85c11bda37a46819a4f0e912ba6cc297ea949326642df8a4906522fa2524d4a10b7a0ca41c68ae8933326645248df695d32ebc5748be3277e20b45f588b52c5529263718a491b7e2c949eb8cb2964b1b8c5928a49132e32ca6dfcd7d030a0f3a524c04b1af9266637185bd1b7e29247c68db1133129266df8a49294237044cb8ae906de32cc5d74dc186f20db44a98cb315f929265248a5517de0db46598c6694930dec5244dbf8dc62c96375831292e316fc2e1828503ea25c41e68dc103be50046df8df706e20dbc68694a1164936fe2df85c3050a07d44b883cd1b82077c3718de706522fa46df83931a1936fe2df85c3050a))))) (q (q (q (ReplayFast.packedGroup 6 0x37dc12d8b8705ae04849388469033a058430a87d90afa04243e080fb2896346230ac00f05ae0484d189a8b09da37dc12d8b87106a18c430380370b7a16fc3e4921d1b7221043da843d1c361cfc0a9861f0c2a336241ac63134626a2c2df897c8f93003c16b812134626a2c2768df704b62e1c0ce81610c6200dc2df87c90abe4b0ca6296751af2082c1f387b5087a374a3e4cde50c611f0612d800f19523482318c00f3516096c0cb85bd0b7e18c43e08de91e711f06318800f04b65682318c00f34626a2c2768df704b62e1c16b812124e211a467d8d2d0afa1fa45b0819c8afb1f0c3ec8d2a89db68c493886610ca2125431888350f82096c276820b04123732276c2d7346215f4007865124e2198424a812104b611a427687c88f8319443189a3124e2198424a87c1106b36b46c247c18f826a2c09b865104b618c42be9a3124e2198424a800f05ae048423480410146498469c84ed89da36b46bb44ed806e111c35c84ed10ce1f6cb6147c18f8218c46f28e1e8f9368c432892710cc212546d68d828f836a2c39f8e250b7e68c4d45855f2586194439f813704b618c49388661092a01044cc8ce3014649844da4631b516003c0cb85bd0b7e18b439d966a8afb096c00780e101be375a16bc25b34626a2c00785bf1aae0b5c961855f0afa5b2c318457db4626a2c2df82d72586157c0a98dbb1ad50b5ed189a8b24e211a40078d651ac20b5c6b1825b1aae037c21c87c109da2194448857d0eba1944330849500820f9c1ef8d591abe35bc09b8c670e7e1e74051878924c2329a3e0c25b3516355c2de85bf0d7235bc6f48d6a85af003c12d9a8b1aae0b5c6b58cfb0c630f9c6ac42d784b6355c32c86630b7e18c46ac921d05ae355407585e7057a34c41468b7a8c63096c6ab83e7001d0b5ed188df700820b5c6988049276e353216bda31351604dc02092611aaa179c68b825b1aae49c423486590cc616fc0549719051a0af43e289650ffe01ccadf8217034e354a12dda31351649c402086610ca218c424a80f719d2096c6b58d371ac20b5c10581ff1ab25b8c6aa42d7801e096cd1882d71ab2049c3188d1701b200d432892710cc212546748d6b01ee11a484287c507ba5c646af8a851a610b5e3189a313516096c32892710cc2125407b804126b2012c6a6425bb4626a2c32892710cc218c424a8ce9001e1bac2df825b01b2034c6968d150f821f24a3e8d271a3e25c418a8d230bce347417e8bd284b7003c0909a313516194493886610c62125467480f700820b5c3e287db021e0bdcb45825b106a3614025935884b7096c3289a3124e2198431890830929096ed189a8b05ae1f143ed8d37001e048408480fb0f861fa40ce8661008219642e185c12a8636ec0198153010a157c2b284db04b6234c6994d37b4626a2c67485bf2586683c2af8de51b090b5ed189a8b0c6216fc69d8d3705ae349c4bed2c30abe379216bcd3b12fa003c0909a310ca249c43308631092a33a423480412e32024c03a8005001a1eec16b804b01fe4b6216bc5bf05ae1f046994d3bb46249c43188ce908d2010469697191a8e01249db8d849a6f011c0078121006e1944d189a8b24e21984318849501ee11a4020843d12fa1ed43dd87d9001a043c04982f71a325a2c0258d1d26b25d5c691497d8ca268c4d4592710cc218c424a80f70082082c10281ff12fa348cb718d1e92fb68c49388ce908d2003cb8c94fd048e637c6d587c91a6d234e00780d3024200dcd1892710c6233a423485bf0b86058c68c82d71b0a35fcb8c88d30f8629c46ba463182b603bc2e185bd2a7668c46fb9a8b0082196433086eb062e34ec318947d26b2012c02784d51b0636046998d731afa128c17f897c924310e499146dd887a4c8a318da31001e37dc31880e10db918c6d188d3b001e04842e185bd2a7636c408787d90fb637dc2df892111a61b749da86308dbb37ac1f18dfe8c63003c7039a310c6249c4234844714e21b74adb8dda9a7768c4d4580ef001e01046ae8d4d00964d646db4d398b7a170c6dc953b1b5534d60b0944c9a57626c0494841a43a2102694c21f2ab1346e22284e926ce155a654c3e71a452e1e06f80d91a412d860b0944d1b09210602380451b851f3e37994468dbb16fc2e187b51b5624844698dd08c6300dc01c8d5285af361421e8d80801f003c5c382d73462210431880410dba013c3e748418dd2346a36ec8410c6201043e746318b7a17045b0400fb4620b5c0078b8719526a2c6748d3b18ce34f42e085bd082e196433186eb0b7e04d439d8d310dba18c4b8582131a6e0c5415e82fd034605cc69c8d3d1a820a2c18e8b2c99532e1c0739a8b026a32960b881a298cf1cf4b654b87b4620b5c5c38d34801f0b5c0078da6970f010402493b71ae12d8636e84169333377c71546dd8cc2194407a9654801f68c402085bf351604d400792cf01ea1b742af92c310821f3a36ed2cf01ea04d4a4b81a31a921b7437485bf02fe05dc2a787c1897a4a12007d271026a196433086510b7e003c4cc87c1092a157c07692c309aa5c04268400f99f633a46fb80f5026a198c37585bd0ca216fc31781f704320c5413e800f18ce361a007cd311a2a34f469d8d3702465d5c17e80db2a62003a420c5bf009201346a18d471a72179c50a47c18ca249c433084950cb2198c2de85bf276a) (q (ReplayFast.packedGroup 6 0xe3427649478d3260f2450c6fb29f513b61c887130f32678c3ba806b27c613b41e5973289db0e443cc871300d601a41a0874727c6006c00c82f533c6685431783910e261e643aa8775003600742df86a729065984294842e88e31dd41168229124511be276917305fe3e0a1c8c29b145907960f28f2f1e621284796429b8eea019c03582df132627dc1c8834d1a860a6c16583ab0eea019c03582df1326678c35184710ee600fc02083cd217644f423788c31142251c6a38970914319bc2e498c088df0e446a186a3240e5aac45043919a860a6c16583ab0eea019c03582df13261a8c2388773007e010423789b1072225f449983cd133642ec89e92f90b924b7a237c77500ce01ac16f899313ee24fc2378379130511be14d86751a860894165877500ce01ac16f89930d461d3c01e803f008225d485c8e772262373c4c481bb0b925f1c225846f12f21a2424b498993260a6ccf1847113125e8c4b84975932611c44ba898b071a25f24bac9751325262e14d86751a860894165877500ce01ac16f89930d461d3c01e803f00824ef40dd88032e5e39ac85e844b0ed211bc24b89da85371dd4033806b05be264ccf18d430d461d3c01e803f008228c414d89c913624b844c5894906f2089433d93bd03765a1cb978e6b217a42e4401876908de112c24b89e28537264ccf18a310eea019c03582df1a8635244c5829b13ee25226a4c9931a861a8c1c88949134e351e1b799829a5719bc1d586a3265e4b34979499393261dd4033803f00d634ac16f8a13218d34ae2388a4b0596350a4c9c4711496350c1658a1308e2292c6a1877500ce00fc020806b05be0eac7bf8d47132634ac17f82fd12a20fa44df883d146e22d4337972f1a3d351e3ba806700d60b7c6a184711496603c3b993c3079934ae50984711496350c351874f0eea019c01e804100d6091c112867503760b6c51b91511d0237746148d33118a279c2378344985300fc02098b10bc219b4bdd4b8788ee452a509c7730f412806173956687231dd4033806b07220b7cc1249f7872a6092276c2f909d924be01f804130d922863ba892f124522661b8864d876e30a2238cd1508e2010450b96a30a2e1404695864d257e2802238c9db008211c42bf94871a565a8c68a4471808200f424884dd142e19c468a96a3113257fc30384709133285c46192070c9b68444fb447180823454b518067142e00f424884f708aa125c327849b007e48945c38069003211c45078609142617f492b84bd1cde43cc86f8ef32eaa058408b8fd288e3285c3ae877300ce283c30485c9142617f492b80410f42476a236c37f0cfa16d40dd8471243611b4a6b88ef1012351c45b446d88da11e4d3d864c88e30dfc33e889911422124973880b11da096423894d6925f4be44974d4788de09626a1c77512b930a61168c289a830ddc4134d3d85ca27a269dc4a92ae134e64a899e3128d34de1d382cd26b65f32699c03f00821a142f14d3189ba57fa68fc6950d793476903881493f71a5496e49bf807e0104a5247758eea267c4df99e3141d26fe3ba8d1d1a3e292c50789bf0e16345402096a3007e16f42f092250bc618944fd89e30ca628ec1d3837d0d3663fccc18d230df22724504898b05d61404ae385149a3b34746988a0e9a3b26fc01f80411a3a2a12698c041007e178c343893e9a3f00fc0208a310bc61a1c4a44a858d2a4b7496697cc8eeb1dd44cf80411a2a5a8c4df870b0a2e14046958a8511f2347a542c0410a2e1bb427d89bf0e1616d43a78a85144a1bdc9ed88cf06d60b94c978982950b116c0208d150a2e140450089bf2d4634ac27d8a8513b634b622785728eeb26fc4cf870b1a2a0104b5188e7240e285c34a8775275e34ae4fb8583140125d61c689749a4f262430c898a9a47113c2bd945a9a3f1de41d3899e9a3b181c2f08a0e950b019c01e80410d1212444dac9b5092d26fe4df8a2c93d316d49bf49bf93d224444df8069008262a42b38518937f1c4c5428d1d2c0e634cc558799144a28042bf80412d46347c09e89be9a4319b433b8671316228c268fc06709ee00f40208d1f0922276a68fc67d0af6523c473930927be27da68ec9e91221346633887649a2f19f4a1c49aba0860bfc835497392e6263c19489aa93d327a468ac069008257aa67dc39702bd25ce198833712e533a60209a6519531bb428b4ca78b320552633c4ff0a2d2e1e0208b618dbe145a4f4c06900ce058438989e925da068c1e294f9047a0104357803d00d614640af873b07120b84bf682bf248e5a94c614a8580824eba4f4c041275e058400c801702a9273e346827c936b115427b49b1870e4f524d1c0c32eb25e2a4bec9c533c6273a4b8c9a333c626c24b2c6770cfe251a469c07701a2379cd0148038b6a4b9c40193f68e5b513c39648918862153a420c1592f1a1e82403d51306e6201a41ac23305c1200602680490cd2197416147c98f92162c2c989e88f9324342c3890e8f835c6425193748c630a9c16f461f854e083cd0046158cfe58c2276c2fd1f1107960f291d10946472a0f2c4a9094a472202bc1a700b2015c40087f911260794b53832b0c450b5e38582e906b1096e0c782ab018904261f9841c801f003c16b8121006e096cd18927108d213b46fb8b870c6220d408487e90fd615f46908d931a4d04260079a3109da) (ReplayFast.packedGroup 6 0xb7c00d801d002e00f4499401b803a006c1ce83a31335006e034877512e60e4400e801b00d6124c4e286f703da272434c96450c0e60d40f2449380d20894163897306fa124c26c93db1461136600b88e711e648dc41f835107d20b8c1939a64892708944b9837d0cfe005c24996030ec20c9c4739a65246e0b8c1a8449392e60df400b86cb306e0a6e1938ce880d30a6c1ce8068853700fc02085e10c0e34cc11282c712e60df433f801d0e9a27244db86991852591446286c70f5a201475b96190ec901a64b9837d00d20a6cc3f89a6853700fc02085e10c0e25cc36586f13362054c41686251152269c47a8a3a80d300fc02085e10c0e0b1c4b9837d0d3230a4b2288c50d96674a01ec38f304900769e1801680331dd4b4389751291005e2768775003601ac14d80690926181c00b8a4b13ce24bc51b8609129a290a00bc06913b600f449f877512ba1d3401e84930c0e24bc4b2898306fe005cbcc8a0e802f08942498607125e1dd4033806b05be005c48880c91306006400d801d007e27cc51886a52d0e06ec4018eef08a602ac504813f1231124e0348983007e350c24989e3007a25249de92251461124e6a18069130613b401f830113ce00f44a893bd244a28da01ec77500ce01ac16f8911007a00fc020868d04fa19a427b8492860368b477242919e1a45141499100850f0a1c7a042898c9e1e42143d1c70526446a0f2c9c70c122712034c91113da0a1c3ba89670d2e260c276896d0df2137c0348c8d124501a63ba828712ce137c34b84ed12da19f42268067122211a427a829b1306006c01f806b03ca15fc034829111de218445a84ab0d7610643038289318607bc4b185e7216901a614d8983007e010403590dd1f260bf48bf83010bbe01a49a889bf0c5d01a6034806b09b1177e14d87750082244400d806b23a625343ba801b003a010403581ef0862258c88985e723910c06020878923a907963ba828712ce137c033891108d213d44c18069007e010403581e521ba3e4c17e834122fd079614d81e50eea0a1c4b384df0d2e13b44b6867d00ce244423484f51306006c035829111de22d435d860712990a4633e86f90ec21d7c23c895285131dd401f80410c0e17242ef41e58eea0a1c4b384df0d2e13b44b6867d13061be4033891108d213d400b80c9007a006c00e803f008201ac0f7843112c60794148828909523a6c7cd90ed222e11e418042898eea0a1c4b384df0d2e13b44b6867d13061be4033891108d213d400b80c9007e3bc475c82891df60c0617f87670bce58da148c4ed0eea25b433e86f9007a00fc74a8f9521ca11e417f876711de22d44df86bb0b922582143c2871316019c3ba806b123a0b6c488846909ea005c0648983007a0c041648291049625bc71a43018d020894033877500d6247416d86a5089a244423484f5130613b401f8dd91ef242fc6ea830105fe0d14c0888c511de1afc3b08a4a850f24742768949050e25424c5c4df142d25be3ba803d003600fc7228e6d1cf60bf41468e72923b247450b429189da292c33e89830df21d343528067122211a427a829b002e1dd4064803d007e01046d990dd1de239b405584791232508c47788e730fa65dc14889c9078e436248ec067122211a427a829b002e1dd406484ed003600fc03584df050e25bc6d98db51de202ac48e898b21b25ac485a82df051a42fa4c5c673051e0a4498c995b118525be4b7877500ce01ac16f82cb1ef125be4c1877500ce01ac17e896f05be0b2c892496f92de13b43ba806900ce01ac16f834b059626fc8af8a370e7a17248ae496f8eea019c020806b05be0b2c8a5428789be19cc033891108d213d44c1803f00821d3437c82870ec21d7c4a9847921ba0bfc7c94953807a00fc72282ff1cd90a2601e80411e5e11e471a428789be19cc352844d00ce244423484f50536005c3ba80c9003601ac47788e710c222d435f86bb0c0e0a242568d450832656cc61828703de3bea144c4df0ce61dd400d806b05120a34cad81ed1b892446488829b8536293c2768a550eea25bc4c18ee511de22d454f860700ce01ac16f803f0082254c2f08a3892a70a6c3ba896f09da295477288e7246e5acc4e988ef101200f401f97a1131e254a488c77513162444165895c932719c4ca4498f871209e24c5c911058a1dd401e803f131e5a1c4a482791316260c2768a4b0eea259c01e803f2a1619b433e827d19d6278a4c7c77512ce0e8c4d3498b871227224c4c1631f5d25f6b05882a922324444b9c4ed144924464c1837b142e3b94479883f12220fa4194899e922325cc389839931a21dd44ae83a9122125ce035806906961dd403382df09da25cc3d2912c929b07b4c1a4929ac0206ec91b929c89db1dd4033806b05be1dd44949687129a13b401e803f12f344ec740824f218d24a6276803d007e09e44a484ed007a00fc13c877512462534165913b1efe431c17f99f912512536276839133c61d743ba806900ce00f401f806b0f32678431a82df069609e44bc894d1a72248c4948949066e0b2c30c912a92f3678c1c8879909da678401f877500ce01ac16f968712f228d4b93898e92f313b403583910f32678c31a877500ce0b7ccf0968712f201a41a58d071a4d25e601e803f218a39fc127913889db0e4c27649758eea5a1c165892292e308b462a44ed9a2a))) (q (ReplayFast.packedGroup 6 0x2caa6b9c01733e9054600b81509ae3005cc6b4d6f802e5fd26b5c0172f61359600b936e9ac7005cba04d61802e4d624e6c0171399357e00b97489abb005caec4243802e090a6acc0172bb5355e00b95609aab005ca064d53802e4cc26a7c017280d0ffe00b83fe9a9b005c9b84d49802e4dca6a3c01725ed115e00b84569a8b005c9714d43802e4982019c017006501ce00b8072970f350c5c3915b08ea45325c3c479170d350e73e8e7b08e639e269cce8d0496435a699c7573275349e37486df0dca65f2659c017070632cc175875b0782668c91885130dde1ce410b97069a431decd3c41ef8d5e1a9c0f74d15802e4d22684cedb02c63f12028c03700a11f2602387c88afb03642be446d8e9a11b2683c2eb29e533ae1b7989c919b160446643598e120d62674c03926d133963799626991b1d44d234c558df26652516c67b145925b6023896c817f169405f491989be2462614c75b293920661b9881886071be41814b4f81ce2d3a1fdc65d07f52d9e2c29320953f1bc4b1c4a95875e58924e9c6f313a525660758958821310dc084476785d61d9a12dc37d302907e6074825a83c307e40f04a558a1233923f2c59d0fc9293e34a8b6694970344d014a4382e2594a51dc599268528e6325998a946f05846844a3584765f9a518c6f52bdd28b61b6979c944b1c74b1a4a1785ce673a507c6f32c5128263a8987a93ef1bd4c5749f38cea58724f6c6f32f51279e37f955093a71bfcbd349a78de65eca4c8c3a72f6d2486330978491cb0134b4a48e386de264246ec017043a4dca459d6bf26fa258200dc475080e1f1404980050022006a3e4c0e112411df63be9091216205a4776477d8efa47140b18f3e8efb059c0b28f2a8c7f42041ee91748c2b1eb491082e72ba218fc1a843c1802e0e0c0a29231038e4b8a04fc687082a48940e48517002e105428292e308ae027c24b438b8e125972124ca1b0f9228bc1c5804f0092134c2d7891508be135435486910cbe5d84031806100ca0f044fc895f142a1c2447188fd11f24eac45a87ad0efa28a4338876106d618549b586090b9a347c12481b9058a5d444a146158ce205244e186153292250caf989868efb27e447188fd27561c243be8a11137e5ce44c3836b140226c23bec8b32ba90f063e4838b009e012426985af08be13543548a150d961f24517838b009e012426985af122a117cbb089f912be238c1e088fb104253ac4d0438b93a61f24517891513be286c9148a050092013c4db84d30afe1a541c586b12ec220041cc88dd142a1c1c3be88e509fe28a44d389e38f464d3246ec71d30ed0e2e00b9229140a008400f802312be0e2c50a86a9319d0e2e1e086730d2a113c3a785b711ba23f447299c5116e28a44e182250716250a4edc38d2e71274e3e4804f0092115426a86a9136e123c2019761145e134c2bf89151436257c50a83c111ba23f49d5806300c2019427f92db134e4dacaf3815293931e8c4e3c4ff0abe144a4e2c04f00961c5c2af92ca936f193c32a84d48f931f24517498b82c63eea3e4c7c913e2262c4db85b2937f1a0cbc749b78a0e269c0a989a1335e26c60a489c2934f013c025855f0e2e152a4cdc129024e1caa4c5c9150b26262c2c98061003e01244d38f35290e277c23b8e37014e056c0a494a11e3e270c1b88a288f9316c451787c913e2266c4d3c04f0096267e81084a32051266e024804b1dad263e03180610345262e02780491e75260e26784c90cd525d6097811502361504a7f4973892a03ac27b496f81d251440638455055d25b621e849292d73e8c7d487251f09213e7448ea70e4a3a7a3e9c7d3109e02bc008841c92cf0fcc21b840a92cb00d406e87b692c710fc01d80e1024e1ed24b0c1650339257601a80d10f55256625e80c692af0cdc087495381b2038474e495189fe1c5c9d6494d80de18ca453c7030d2e106c30785e9114e12aa4a4c0170dbe1d0c549821f291124fe00b92032e9102fe00b86b10e3a10b430299dd017e07ac97b940b0226153a499c58d0b262a52497c3e707ba44fa491c43f088e4732296c1310a5a159a48ec697116a218426f9478863f2274410870506565e4c18f860730412466226869709552446042921891eb1c5cb0448a18cea623a403c6fb06e608a440393c107b6657a401c22906de638a3bac2e5065622823b3c38306211d7e2ef909107b641d22efc3e733f513d65588a7b07662a02276c12f33fd13660c2944c892700e4a994471825a0e4607f96fa870f137c61d429b8c0e18243a1871518a10a061c3923083cb20bc9a387af11e615c431e876480d709e413f81ad03ad01a698492372485019e00b807326b208743a24041802e03dcba493590e8900fe00b804b274100f629b89ad005e10ca00ec017062657743769330803700ec23a843f28b10066327865f0501005e00e80170eea00fc020801b12b2255c01e89610bc2529c0348019124625ac4b393bf0c4a20b44b188b50d2630a201ec01d0eea006c4ac895712e6005c033806b0dee0b7cc3f803d124501a64b98069003a1dd400d895906e2005c01f80410bc6529c336801908e21364b574069803a1dd400d89590736255a00dc973002e010400d8069059600644d394a72f3e28c2034c39d12e60dc411680171a4213643b086cb336248dc41b829b07d1006e3ba806700d6) (q (ReplayFast.packedGroup 6 0x1d242b2855f24e31f2c08c5261a11e52ec97f5259830a4bfa92ac99924aa41cc8b9c3e522e549564cc98549c2b1d242b2855f0231384e3c7818d02aa0f2c042808b057937be3d287a32e561dc2592c04f164a057a6f6c53f02392c96376807f0a2e0fd46b14999b346266492a8dec93330f6c1f08def133205648074999858a04b492c899902f21c4c592811a9bdf668c6f78e13203205cc1e74e139c2605e41e74e13825a3854709816f33fd496609687571c2605bc08d81150e360bbca30499982f204b44cc8115072657724ccc757025a05e408d81150e3669749a987a529fe26648fc4defb34637bc1e781790f4640fa6f7c7a3238d37b66f68def22f6400c0968179079e046c08a871b29fd49561eb815922e5490e08a811b33fe0bbc2828d330f45356622b8d58a46348343e24e799cf22f6a883c5370262159a882c7570eaa1e827afc3e11ebd44061349812a1f3440487c820903f6441287cd10121f207fc895510183fa082c1039100a0a7441c0fd912ca09f07fc105904ea027414c0fe9072850710fc03b828292c7010c72a90132032405403b820b2dfe1f0c4b1522b8c1a029a90ec66b0aee605a90cc10f2ae6259a693c53b1a4d48361059890a3b31c742a5472d8de20dec19b872d2d5d47562278830952b302454a832917712a5664c8c3b16be2a5460451d38a3e128464451cda496068c09a8746a2ff45fc8e68ea308e63a4a8e6c47508ee47628e5c06f068147260db8d44a2ff475474e847923e9452e3c781810f2144f6a7084a509423cca6ffc7991bfd446e71c84a31d31445e1018207218d444e21f801a92f325e469cd4171a7143ce3a9822d0d325f14c5947b384520dbc9df87b313e5374e1168dd2a1db103c019429d83be163c20d829ca1cb18b494297dea1bf104c2f050dd8dc21d143158072a1b34c2491b94bf2419433ea419351031a0f2a85ec4572589350611988238b7a1a1c33546a58452350214ec0ab0d4a4d3c14e88230c96681200bc049002d42ee39c96cd029d42d639c814ea0db085413382e0a08f06b40e950438dda1442330c6610cb21352810c08501160afa7e9c0372d093e6e2eb973b2d813e562eb96cd28c10aa60d582a9009a175c93a826b08ae5b4228ac42f28da140c28a4f93a9fe592a1c5c2e706da1be41c54effab36525c6a749499292144a46ac39d06da2352561c0291dfd0ef656183bc9ec306cc0f84f3b8496234a79cc123024e3d0a79ad97f09f13cc60d986049d2b3a545864f2f8e161c1c3848c1495c32b045708ad7152a2b621dec3bd15f93cb6222855c9e1b03a40394e779cee2ac465e858519a138f67868e4501c238f2786c0dd01b23d8a122c1b5048a3bfe01382f49c4b1aa47124efba4466902779c04d042601ca778c6bf259a4af2777c18909ad3ade0d781d89d3f0b9c494c37312512d8e34c86970d262d8a74ac583161539fe32a864f0092013c26d4e799796160c5e04e779cee645c5504e778b166552739cb7d09be2d7a737c4df16112ba627a83b915d1093e12785c91625225e44b85e89cdb1c5cd064e6b98a638de1c38c3495d7030c1a34ae9985a0ec462c4ad58cae193c57443bd958a0ef45754ac395862b52715c67b2879389638a862514ad387e9c8938e9c3b41b482382fd1ec12bce0118244805f00bc01882f4856b0ad49ff866a95ab2bcc1d78ad495870edc1d98ac29c371be41ba979a9c230bb40ea4e079aa60c5a6ffc1590edd0d5611683b706a91196173836d06a1118e23184649bef1d743d24debac1a222a6f4d73534e5379e3899a489bbf01b41a04ddd874a0b943a884fd119e207ca904ddba41e526ca97480785ce201a28ec703255a2274a8385e90a3a1c9a6ecc6f3109222742e6872903720c9c1884dd786561c143954dd38d324b9a235c69504520b341d0836f2d56369cab588c308d526461d3870b06e20ba44c897731ba3239ca474dcd859a19c434a8d1f2c8a433c4614dcb8e264d4431787449b8f086410f83149b8b1c246094a41b0ee29026e1c19f314e01ca6ddc55f02a5014611a97308017086c10b82788013002c0048007000a0144acc4db9806a036c9914db78ce622d423588b690bb16dc20d885c8c2b0dd430a4b5d859a0b1c5ae4db58b7a1bba6d9c18126951f3606887cd149536c638593ed064e0c826d6c7150c4a1d126d5c6d706a5369e1148695059a64e4bed4d9f873a367a6d1c44f155a15ecb244da1845a0dc434c82cb0ce260ec41688ef33621b2cd3c4d9f86e24cb26cdc083014d23561f693b311a93666ae484d099d70e0c17594f68beb17d49244a178df606ec6758819142e0f7cc9288149b2719c43b288e7246e618a6c7d2c309a9363616497fa9b171d44be44d87814a60aca404d85805a074a12ac67504a9360e2bd95229afb19dc6be4d81806a00e416682509aff085c1a0476386e20e8495d88f924421eb43b186cb24552516286846492630e74c1b49278e26581a44fd9b92ec1174601c8037124e251449886fb05ce227c2e8430784520b9c01a8039006e32741d0882d1056202440b8259060e1b14bb945d1807200ec37d85d09afb1bdc2e84255806a00e412a485f806206b4242841689571c3420d869d0b02114c27e885f0955005e00b935c9af3005ccef4465802e11920cfc017033d35de00b92549aeb005cbbf4b2b802e) (ReplayFast.packedGroup 6 0x4b66760810f0fba1fdc7e182091c9a3eac12581c29e8b05f41de830f072649bc7a28137002e13dc07890ab25be4b647e292e325c24b4a971c2f70242043c3ee90ab019e06fc81f52e1938e343a0dfc0370412015436e932321d63a6430d81bea5bf04dc92e52d99a1e1cfc7ad525d9ec6271c1a44f4589e211a41de82f70a26146428284ff21121204243946d09ee25cc03680cf02324974289850509fe01b408c8f4302fa0e3caeb85130a0a13fc28c946d00da04641878f59019e13fc1628f450b5a16ac0c698c331aa1abccbf52cb9d8200dc10492ca9e9f048484c810f059a0b3c0b087dd02aa1f1c3fb8075038602447274f459c923d147ab8f4f1d5225b43f689609caf037c0908e57021e0b343ee8ea70f8e53f2969d46d085e0ff428b525d806e49741048e571d82043c3ee92cb8dba3ee272bc209006e048408782cd0fba1f1c36e94fd1cad49767e18121021e0b343ee87c729fa3972928c12f1ec5479e1668b12a1571cfc3d250a18412015436e93230892479a84cc12130e2043a84ac04302ca4c8c224902ea077059481d50559ac600cc0d583169f2f05947ab4e5b80ee059472d4ee7b40e1e92760c1251f7939260948f529c0f058c7a64d39889210f47cb4b8d9d8201dc72443bd82fa0b140078ee7026603d4420904920aa13e49ab924b027604e41de84ff138e0d2403282171c0d0ef607a84f7058a13e4925817302ea1e540998d43323204fc0b8813d08aa525c19e80731aee39fcbac84db092e4c2c32d90bb171a34e474a83bd2389415682480f50266575c289957d0a321bb428284ff09f20c5c6a184f726ae121c10b96c92db601cc024802303aa4c3413f815502ea5d62492c2cd05962492824c0f50266412427c908926ae029428b86ed062e557c10b80232e19412628985190dda140c2448317082e085ca6e96db2e45210607a924b09f213dcc2b884102e605d43d286ad340d3b9e0be815f01e23b9c09b8da509f21bb49ab80a5062e557c10b802300e53c6e85983e5236d3b9e0af807f0a261464376850309125c8ca7b84169dbb1d5c9384e3984962c4a4ccc7c72b5605524a7c185271505f671c8159129e05f44cc86b922de0c4c8c68db91c720f5c8bc95cb1ff938e64cc86b902fa253c7c08037231a082417b906f2826048408787dd0fb21fa436e91851c720e4c0ce8161253a3ff271ccb2506251b7602386dc929f253c0ac801c9aa328443048a14929f05f417b92cb129e41d47c280df0242043c3ee87c7059a056c74494fd012211a403b84f901d63c5a58ac121021e1f6401b80df041211243da82cd1281253e0be92cb071e0e4c3d08db90f4a15944e3800f0eae1c4c6a8810713323b74166894f04120bdc71c8941006e1e843d28121021e1f743ec93230fd2184430d819d162a2c4c0b0947126ae4a74577958f31493b7608c8f489c73003c3d087570f4a1c4c0838e389cc3003c3ab8713020e140446d8147344e13c427b80611aa538e69698fb09aa31d5c00790890a2e1bb491583148dc70494224810f1fa61f7400286e2929f037c06d8e6082fb253c6a8812305ee043c3ee87c713321ae40be8e39026a0b3416883db07c2055c0ac91971d1605cc04881a300ee3c6a71cc94f0a261bb40ac831282fb253c6a8812305ee043c3ee87c70fae4dec07a801d02ba3b74773813509f213dc0d184690936058416682cb05a20f6c04b80b31d1e05f471c4ee7929e00741c780f513321ad435c85132afa14643a486ed080613e418a84f726ae49d4b638955859a2c4c304895516453b764a7801d071e0e4c07a8db90f4a1e8409a871325b136763e58e14929f354409182f7021e1f743fb87c707ce266435c800f129e49448508d9d1b723b740af8e650726036c3d287a10e260b34048809724ba11e482490950a1e64d276ec6b902b64b826dcc5132afa1d2437687a507260c4a4a7cd5102460bdc08787d710960f9c4cc92cb07260e3c82a82d105ee048c08787dd129e1f1c76e85050a1e36e473490af213211e496f4db985ee048c08787dd0f8e082496982cd1c9a024404b800500ee11a46dc84f9088603ac7734edd82460bdc08787dd0f8e3b7473482cd0122025c03b8469213a3bb276ec00f02460bdc08787dd0fee1f1c3d287a10e2615944e38757326a3d8c1668e4d0122025c03b925d08d23b7484ec0eb09f1253e104957d0e921e9473490ab08921c946dc82cd129d4156965838f0726003c84480f10a2e1b9437686df0a0613fc27c84f7062a4d5c24d922b24ea1e8482a95932132107c84e52e187c241e296fc2cd012d3d8e07f81189aa335440ac8f62a5b3068c27b98d331a93d8e6a889990d7200741f08f869b7f615ca5097392ee1007618986ed0a2604d437080f5034613e427b817302ea04ecbc698d1003a1e844fa8dbe9aa30f9c4cc8f650d723d8c96583931aa214147a192d38f4a1e843898e14a45703c427c84f726ae0274356922b035a351403281d49aa30f9c4cc8f650d723d8c96583930f421e943898d51001e1bbc1778e151e854b3e1778517001e121cba38d52a5970c4c3768da4a53b003c3d287a10e261d242b289c70eae5b9a08bc7cb022d498650e8154a4ab4e2c2894da582be422428b49999332369483983df22f6400c0c292609b4b49541c98999058a66041f38fc31b4a42cc3d287a10e26)))) (q (q (ReplayFast.packedGroup 6 0x3976a348e5d1aa5395e3ef8e5706294096b898498a01f01846b14fd3a8d2027472ec0651f2218ba72bce570c5a39743194e578d56395a7b7c2ef28d2354c03286349ea73c6c0e195dd1ede15949f681191ea53e8e01298770cbe4c2cce44f53a00a0f848084f3f858a3d4a141d1db23d63cfc8fb8ea507e60a0a7c8c6ab30ed3e261e6875e9edf0c6479d80129ecb387c2d593f09ea750247a7c3e507c241d279dc7df0a2d3c6e0e18f1b15272a4c2894f1b8026144c37683150fbe1462739d18d07ce429272ec0650826358a72bc6e130ee358c1fa841328c61812685ce1f27e1070e00981c30e7a266400981c31cae004c68581c29caf1764b9c90aa9a171cf41de472fae8e35120e1c1c30726004c125872e97d319a49fe48698ba61a3a397c1c3071e63540e18be9061a21a43ab801313321cbc0be85050a061ba41c783930c0e0b143578d6d059a250c6858e218baa072c04480329adb49d431292489a172c4c9458b1a97d34c4c18a4b2382423b02582c2cd1285022611f8089057921a60e183930f41070e009831306321bb40e146e39ce62d6a06ac0d51dd10ef628985190dda1f7c18b409d85de1bb404e8d52849b18cc953807284971cec3d241c38a26145c39d87de82fb003c377410d8872479204bc4ff0231004e0be81c30266004c0ac81570496025c35c83912059025e17b8ea71f52036c8fc91ff236e11dc12680970f8a1f6c086903f01f65bea125c1c302ae05640be813300260ef412586e30e7e42ac3d1985729425ce435c82cd162618643048b051646396481384793186673480e46e390d2092c35c81c302fa04cc1de815702b2004c168820905ee2fa481286e31cb12fa672c824d201121a612586b9038605f409983bd00263d42125c1c302fa04cc1de815702b2004c685824b2156615ca50900f206e397423b824d1601092e0be80130386342c4348133077a055c0ac82f704961f743e380e3201e39741268be8877b37c41de89c70eaa1e92685c1331c420ef48154869826635b47ac83bd801e05bc92141c380260ef492980df02fa0b1417b8f1b1a161ae41048f9f1d3a048408787dd0fee057c18790f12f7a070c00488689a17494c17b8d0b061e395a78dc013077a056c6854e5781be3a9c7d48121059a0b3c0048fd32b2a43da685cf1b24a526661c987a4877b26641de817d02be0e4c8554be99cba342c81b4b15842e0c5a4ccc07f077a05f439f87a530ae528468780a6877b0ef4aeb801305ee144c0af8505071e0e1479d8be924a62c5406f8ea71f52395c12581610fba0b344cc4be99e7605f41de815f070a0e4c28984ff0a0a1464aeb8013058a0bdc3d2833d067e02e45f48f459f861ae47dd4be99e8a1ae47a88be9203d02e6027946d00e603e404280b902a93d1606f8f592132092c0b082cd0fba05543e380750122397279dc51309fe49440be4f1b9e361ae41f291ac962b1ae47cf8b1523e1395e06f90991f510ef60ad807f0a26140c28283bd1cae1ae428984ff002605f49288f3a97d300dc10480df02422fa272bc0130a2613fcabe85192d9205f417b92511cad3cee7dd83e520113a4e0c59a1a9caf3f0c72b8037049604843ee82cf07ca46ac3e491a49caf0f947c443bd809a4152009c3bd02b2004a5a7d8d10b522d3c98744bb821e0494819424b821e049481841bf8496025a009c17d077a0e4c25d90ab037e004c7e248698c363f4a009c86902fa0ef41c984bb215606fc7b2830f058a0bdc79d90b304123bb48268e6930ce035403b80910f8a1f6c3fa8013021921a60be83bd072612ec85581bf10d23f120dfc17d077a0e4c7a284bb026e42ac18782f701be395c7a78f53006e048408787dd037e03ac00b84bd1ede07dc36e90229c7313f48ea41bf9ea60bdc090810f0fba00dc7a78e5701be05f41de83931e8a12ec8558309061e0e3c007903f041206fc02a93230886186c7c884ef1a1e1ce47d185e11d2638e48714fa3829e673432985dc9f2313e49ab91e69edf0bdc090810f0fba1f1c27c84691d4e43dc12594fc9ea7395c0be83bd072612ec8558f5a9e9f056c1de4e5782fa0ef41c984bb21560c3c17b88691e76395c090810f0fb21fa406f84d92db20f7c8e289611e553cee09b8017067a14b40c180ff24a9395e16284d92db23dbc7618e4b0efa3e4479d4869809604dc078908900e6145c19e852c89773d140be83bd061e0bdc97084bb019e13bc72b88691e863f0c760810f0fba4b2c28c92d90b8a6732434c86905ee395c7a284bb09de033c1de92e12bae05f418783850a2614642818505082e17147a7486982fa0ef41878f451cae4b8425d80eb1eb2082472484ef019e0c241c7839305ee144cabe85190dca140c27f84170b8a21a47258fa31ede015401a84490496551a434c5dd0caa193c2e28f59041239243d087a50e424284ae4940f0bca3d4c224862310d24d8a850c5dd058a1e241a398d49caf12ec036806f24ba05f2579c0431d9d12ee0be8f45077a4b8497195d7070a0e3c1c984f908aa144c007957d0a321b942438af31eb63f1427c84550dca2bcc27f850308d20bdc25d84bd1cad12ee17b8121021e1f7406f803709f240fc8509257097654d4ac9981724d60652579c7a10f4a1ab419e833f0cd6605cba3807331a62bca971c12f2ce6144a970d0890a314b7e06a80db1c61) (q (ReplayFast.packedGroup 6 0x2662eb831505de0464312862b1ec20bb496186c31ac643742f7823f013202d41e782b90586273449f86b11cee16bc8fb91fd29c23a943be8477150d1b0e03082e11fe917be09d8d62877b144c37683150a32175cbd581ad0052371c31792750a065b0428286e52afa02243a395d703e20e4ccd189c7001e1e84353860528da49cca9a848702aa62dc2d48eee83e30c6418986ed05da145c2eb97aa811302241c783bd158e07c2044c6eb09fe141404482d90bde004c36199791fe91b0e4cc872e8d831b0c31b86c08e5f1bac27f85ef2e0a0ef2375c5ef043e69ba2f7c089001e004c17b81f107260b6437586e50dda140c2828dc7062a1f7c31a86330b8a17540e588690f3a44b47bf91510246043c3ee884712ce456402785ef0e5d21a695386a70e5f5d1c01946eb811207c416c83933346004c28985170fbe0c54370886900de01c43d285670dd6068c70989488dd701c4289856703e20e4c3d280650a2e1f7c18a82ef3346004c39786eb0c5a104c6b1813b27163fd2375c5170fbe0c5417685132f0e14bc375472f8f4a1cba375c5170fbe0c5417699a30c4e5e1c6ca99cd0dd60f2a434c513011207c416c83933346004c31987a510d2525c4a4935134c20f2a4a4c7a5079a63ec8a348698f4a0b64867872f879a02e6896906907ba451a044c0b901121bb46e386350c661cbcb8383148e5f17540e5872e811302e456385170fbe0c640ac85170fbe0c5418c8e57334625240388213043a4084044813b24bd022637086e70726145c00780891cba21a24a4c7df062a1b9c72b800f0c6a18cc2e986ab2e8d07c618983190dda3cea05cc5130a321bb43ef8dc70c6a18cc2e98d7280270b1400981f1043e356439b874101721ba61c785130a321bb42818505062e53dcb60862f014a4c2c346865f30ee357205cc0b931a9070e16682cb159102e60f88d5900261d042898505067e271c08c80b90a32569c28186ed2bae1cdc10f8327038667e416286e92c265b04312831725860dac1c289492c0e1abca178791239a16b41cc80f509aa19a415e81dd032e40dc33882cd07d620ec41c88210f5a1d843658aef269e2c2a4a4d2c3129247342d780f509a63c6a4a4d2c3034213e49238f1b336640ca374c5190a261bb420a862f0d563e444a496b701ea56b415e9275249902e671086ed03e2004c6ac87410a323e4cc6a8d29070a07c40098d590e8214645f48e2109fe141428186e90dca575c39b833f043e070c16296070d5e50bc7b785ad1fa602e4c0b8e93136d3f4e0ad8d289edf56bcc0b4d2983e2004c6ac87410a32388437486ed0dca0cfc10f885f1ede24946944be99c421bb40f880131ab21d0428c8be91f270e3ca7b815f014a584a5f4cbe931a93dbe0af831701463e6a5f4c1c333f207c46ac80130e82388428c8505067e13fc08c86e90dda1b94aeb8737043e0b1442f830f1ede3e4c961862f2b023f4c78d86b11eca682c5f48d289fa7181c16284dd09f213c407586b132f60e6481c8fd3206f0b3458d4fd38ce24e6434a95ff1e5e68ba7c9c5030dda3e44c138d7300e63514ad780b501f13dbe37286ed0dd21d0428c815b10bd3c6e2d58e1f2079217e0af83170bae5124aaf86ab10bd38860f880131ab21d042894d6d87ea673431284309ab3356428c801303e259dc2e983bd071e087c31987df1ada63546b9c6ed304e1cba6b6c5131ab3004c0f88ac7826e57ea0f8c1c300263c6c0f886e50dda1b7c37485030a0a13fc280850f062a0c4c6e3838f1ede15946ac815d1ada249403980f522fe12445634d6d858a35cc8e68f9300c2039c73986af1ada0af471095909ce739dc2d7903c9ae72c140cf4d5983e21bb4189838f31aa3c6c7b7856503e21bb4189838f0026371c18a850f0a02141437486e533460b146b9815b02aa0214014801f2db603e4bd58d590baa13c435897469ae7070c78d8f6f03e21bb41898565071e004c6e383150a1e0b140ad813b1ae6018405b8d45035a072c0d582bd0d5656926b9c2c51de601cc024802305725eac0c685d5136a12446b98e72936b26d427c4f6f83e213fc78d949703e21bb418a80131b8e18d40e585d50c660c4c1c786e90dca668c0e1872f124a3514ba386a71f111cbe37486df0dca1aac7c8872e9a170c546858f9b1ea7194c33284949cc34f6c37b93a49c2750548a59a610b4e63c432790e502f2153a0f8cf5302b207c25aec6ad342a54620f8cf53071e07c4c6a4ac796ba0b2c56346eb82763dba0f8ce13038640dc3578f5300263c6c9f6856533f24e4c68586eb0e6a07c41c782c50a2e39744348f1b00261cd40e186af27260e3ccd1981731e63984739c2cd1ce639bc5804e5d85de3f4c72e801f047e021496782bd01f23bca81bc1c303e2668c81b4f65817603e2709c1f11ea6004c0e182c51c263d9281bc3cf0ebd384e17786eb0dc21b9c1c799a333f2145c72b9021079e497c70988692e8d384ea3486350426051c7095021810a40842f882b89ecb004c79d83149a171cd46e3852b1b6a18ba0f8cf53071e004c78d99a3038667e4162800f0a2e04fc09d81391cae15949f687352c0e4e4cae38e5d10d207c4ce696d11a1601bc10984f91eca40cec8c95532ec1342e9c9862f0d561814335926b0ebd07c617693ed058a1894315841303e2358c0248061057213e40c68d731a15) (ReplayFast.packedGroup 6 0x3c1a0eac60f32a102d618c83130dda0bb428b81d526ae104c8078d4e81330224aeb85132afa1bb428280990e921d0c19e833f016a0e4c1c2830f0f4207fc02480851d2605546a281893156681c6ca81f30cbe06da0ffc2f7002602242898505013255f43a48743067a0cfc27f8119016a0e4c3d0815b064e07fc7d78f470e5e211c3c4879283ff022404c957d0e921d0c19e833f016a0e1418783930f42056c16c97e305c2033c28984ff0a0a55f43a4833f02321c8428c95d705ee08fc3fb80370d5e0a143a4833f02321c8417b81212132043c0b087dd0fb2055449087e900ea1574d0384d7054a51b4418903b12c242540ff8fdc8abb16b424d855c847f144c27f85052afa1d2419f81191e861abc28984ff0a0a55f43a4833f02321d0c39085190806575c3f08155124201d44279a0709ae0a94a368603047e3d447cb8eb51d76474c75f484f8a2613fcaeb87890b5a126c42747e18a2613fcabe851902c2634ca36823e8abb24fc8518ec1021e1f5c3f0937b110602c42ae8eea927f048408787d70fba4dec3e380b110e338bc76896fd1da9213e7a1884f10bf381c754484f9c9206743f3937b015e3aa23fbd0a31d82043c3ee87e10f8e220c2ae90a71dd6399cb8e909e847f39240ce87e90fd61f0c43e8f591a7215747cc8fa11c8e5c7475d40998a261bb4044801305ee02641a4839309761e948348f7f22d6048408781530fba2e2c30c87f7061e084411f90c6908f1cbc305c7371d9112ee10a821b06290d2658a8312813302240098099108e12ec0a98349171512ee04c8089108e02d41c2851309fe1b94abe85192bae003c16c97e305c203a403080cf01de12ec35796070f1e1e44c0b85ad054a5b244db44bb82a613fcaeb96731ce6140c37682f702c204ec6a2823b10be06dc18781cb109e25ac20b84bb213211a43ee860b1dd9217e0d58349062902d628986ed0a32057c18b829f00fe02d2423c0990112004c17b9203023e45847bf916b1fea1124087812f0fc22e2cb3f40998112266404c472f8242043c93e872e90633b1c76c896d1d9d20a6087896d0fb91e4ebec8a368e6f26247f2472f833a1bae06c80d31c651ba67be8e411d5e34ec7bb46c39ee25f4c7ba40998a261bb428c815f062e01fc04c80b5053f008c030955f26ae353a05ac50300e6351405181cb082d02660af851900da36fc3d24089802602244e38099071e0a7c0af8df1016a1d0439d873529be0c6418982190dda18bc36188dd1fe91b0e1c780611f463e4416f40b5871e0a7c0af85130a3255f405a86ed082a371c18994490dd21cf46a680f31f22562a14fc38f014a028405a87410aca537c18c831304321bb40f8c0732e9a145a05ac5130a321bb428196c1062d0266044801301321cf410f833f0e82146405a95a7343e271c28985050232146437682f71e1e3dfc25d87dd0f8e055c9268e811f3611a4b8c40b58112271c04c833f0e82144c28281190e7a004c7fa82d901120264009873d067e1d0428c89c70a26141408c8ff508061bb437284fb2bae67e439b83270c0e003c42f836b070a02d4a1796070d5e15fc3c89817073219b42e981f118ae333c1f490d9106d07c67308c23189e0ba439740b585ee022404c873d043e1d04aeb85190a26271c37686e5001e217c1c282e101d2033c05a83cf053d02d604480990e82144c37686e50a32003c42f821f05c2018439e833f2bae14144e38119070a0c3c1b599f90e6e0c9c303813b1a8a609c11d93b5281e06dcac08f1b054a5cb42bf80b5163633d469b8c2a816b02d40f883bd874264a20f8d1c310524e6205acc5915ea2a145fb409983e2056404483bd0aca1cec4e380130132371c10e82ef0d85026604483bd0aca1cec4e38013016a145c282809905b21b0e08c8ff4813302241de8565013202d428b86ed062a5eac0118073035a00a493a85010a0a18bc39a873b03e20e4c1b599a3138e181c35586052fe60464969839901760af4bb797e3092245fc0aa960720721b0c6428c051636669c61c46c38a2e1404376928b2732373458940b5877a02242b2873b138e003c009850f0d860bbc08c80b505b23fd205ac089138e004c00783bd0aca143c36182ef023207c417682e30dce026431787350e7615441c9836b3346181c17b86ab1f2201cc05a86eb0f264d444188e5d0d1e5b44ce6902490630e642bf8f910d56100c15082a50c0a487420c83f50cda27344238cdf18ae0d4c416882b275622d443885cb0d7a1b2436286450c8614844188cb0908f3984397cc4f184632d41a9897d28cd1bae1e780b9019e5f8c074829f2bf235ac4e699910b650a7e2d78e7721621df484c8fa6816b18bc35580b5081e0fd41fb868f093219ac14f8ff48d871cecae383151bc25dbcbf18d0a813302241de87350e76271c00986250c56026416c85c5001e0bdc6f0912d1efe048c08787dd0fee211c361851722a21bb44b3940f22b11b0e6f085c505ee175c0a790c71ec208feb5391028133022431586250b8a0ef439a873b3346271c007801305ee026428b86e50dda140c2828501281e0c542ea81cb047e17beb0386af302d08fe05a8e770b5e46447d391eb23b6048c90c40b5816a04ec01940b580961b0a04cc0890c560ef42b2873b3346271c00780130826174c20a85d7062a1b9c177811901321abcba386c31ac5))) (q (ReplayFast.packedGroup 6 0x3a04855929d1ca10ace002806500de01c418682b306921bb417781a309f204ec6a9430d80e20264002801305660d2437683910a260c3428b433d842a086c18c430d8dda1b84038806f00ca0bdc0d1816102ea04ec6b183f50a9e159c19e8319042a39441868f791ef611dc374430d89763b241868fea8977043c1fbc1231fc10c363eb87dd26f61f1cb7484df2e310ace0ac8004853f1f743e38f0f22be5c748b341c5a5a6630a05ac4e709c631a204ed049003902660ab800480eb01d406c80e11cf501d672f80dd20c100160448075013a057c1c98005010a02c404c86dd00263fd41c980b100ca003c3d090ab220a252437682ef05da0c346a98d630a2e088486f83f707ea1a3cc6181f50d5e0aca058c065001e0b6410a84bb0dce1bb41778d531ac6145c86f83f70d1e0aba002c075013a057c00280b5016201c404c801305ee0a7c7b189c7133102d604e8099000a01d405a815f00260bdc497829e816b027405b800501fe057c03a809901120b6410d84bb0dc202d470a8944800b027403a8099002600140e28ff500ea0014058c2d9016212ea39bcd47247102c6373806f00ca13e493786b1016107160af839300de0194044800f00260bdc27c89990f4242ac93789c70e621d5c35680b109760c54377820d038a60d46a2893f12211bae3758edf01a2397a058c6ed259d001604e8075013202240098005016102de5438cb1190902c6038806f00ca3fd425d86e100ce3d6c7e289531871001604e815f0726026400982f70f4242ac00281ff1e8e3ebc39b8789158d0016007809d02be0e4c3d08757013226643988107138e42ac1c2807501120b6410a820f09760a1437685172d9202c43c480b71c7a001205bc09d01120bdc05b816110622a1c84c483192da21c476240b7813a057c1c2808900260bdc4718121016e2a1c08787dd0f8e211c41848e391c62e3458a8ee8971b32c45c68ec49963037406b8e3081630a1404e808905ee1f340588a8712d9321673280d11dd12a1e06c80e101a638d24b6ce4d01a2037477448e39502297c4718a7a92d744941ee914092930e4c03289992156441439883150dde07146a2409d80ea056c04e492f872601c400789990f42271c76e40b7a13203840698ed0816b38544cc409d80de01941a4809d1a9d01d604c8013016a057c03a80b70dba5f447fa46dd810a01241c280ff2dc25b640c1853912d502de024815f0726004c4cc90ab0f42271c2b296e100e603a47d782f70026271cb708565002e012403980cf01d23d1c01b800f0eae1cc4083808502be0e14090810f0fba02dc84c816124c2033205bc0e9019e003c3ab8107138e02140af83850112004c05b8f6502aa25b496988db0f12630c7b090f909261f2449791228927457436e915280eb02d40af8089002601d454389491fea0b840678fc51eb60bdc090810f0fba00dc02a903f205a111c991820b200a0c3c2494c39806e015417b8121021e1f74816903f088e4c8c1059845200925265438075016a0264044801305ee04c414f82d905c2033c4a288f51ec52516b6c81310096441c2b384d30a72509c4a28949214a42c473490af1dda64346784949adb20bdc4a4909917d3058484749499f4e3b0c7258fa512923e7a543c075016a0264bf182f700260a7c0098ff4946f126c278429fadb20a7c7bf4075816a057c1c9809900260bdc4cc90ab0f42271c2b28f63150e01d40ff8a371592259a51bc2f7127f1e2451b86c280eb2a1c04480b502be0e4c04c90ab1332271c2b287a10e623d8c1c282f705b20b8414280cf00ea1f34058c0b11d8a24fc7268fbf3012048c08787dd0f8e5c747dd47cd9e86213c75487930f9a38ec7aa89491ead1f363e68e4480eb0a140078757020e1e2400280751d8a21c458a8b8d808600dc7268fc31f7e3ec4b8e812324612c564c5908690e33eec02180371c9a3f0c7d88a4b024648343e8407585ee048408787dd0f8e4264423887102c2003c3ab8107138e01d40aa850126aa64d4969883090bf3c4c1ee8f24908f058c80b8e552e3a4052002cf43050a271c3c9885f000a379c9aa8a7b15024b4c548839b1d651fde7c083dd1f1d00160ce87e70fd21fac9bd87c30fee01d40028001171a05542d492d3108e06743f3937b0f9a02cc72284a31c852a1e05a815f072602648558999138e15943d08f6300260bdcbf18f47146e1e2454380cf15933ebc563c121021e1f643f48ec912c23fc2543c4f91aee4c3c27b4a378e6e3eba4c4d12b07ba45124becfe107ba3f9239bc72f0e6e3c041ee8f0492db02140248385001e041c4b5c155128b14044a2857892cf3dec7bc8e411eba3abc7be894988ee5cfa249c0550242043c81f87dd0f8e40b422384931ce23bdcb8e90f4927f3eec441ce4d1f7e33c47e040b1806e048484c810f30121f5c3ee937b01623b447178ed51db211dc10584472b6902c6021903b1cb6059410580b120521384991484f9f2e3aa2423ceb1241a3ae23fbc0ad1c5a3ae4b7e8ebc8f27049c7a441958792065214fd0691e1e45a40b2872e816b026414f80b5026e08fa14fc15b013202d409b801301121e4ccfb82f7053e1f860ff90691efe3fd4b6c84d90efa426214fcda501e21bb414f8072816b02240ad80b48f27056cb3680b48abb566c6a7423f8092039403940b580fe02d20ffd54b2a92) (q (ReplayFast.packedGroup 6 0x1f1e02380451fb1139e273860906f6339a273c37b19bd0976026820f00e502663cc85650e621cfc2af873b013209747a18f49167e0f747a6425d8162083c10a8005053e139c12e87c702b62cfc4a9843f088e10e447290e12d9243a24a9c95305fa0f747e6495381c200dc8018e531fae3ffc53884770af91f1e4a98fc905fe3fda12ec0e1006e03a4087825d0fb9139e4cc84e70f8e3ec44b6c2fd1f551f1e14f8037021e1f6472680dd0f8d139e14f983502b625b4273499989ba425c22384392d92426a4b6c9ab12c70bec17e904489cf00dc08787d909ce1f1e7e18a711f59139e00284e717a62ec49ab80a517a2641c304907e81331e6439f873b000a02643e3896302be211c7a187931332275c4b680391d52010c3dc87c51eaa5c7471d49d793ae3e0c1028f6693af080c1058f6c9333111c7ac496d9ed63ab471f8043006a4e5cb8e4963800a25247a18f4907c63d2a3e3c0d701c23aaa04cc4dd0f321594398873f0e76001414f80990f8e057c05b8b8d108e1f6e3ed84471faa239617e90028fb71f6c44b9003040a3f2244bc20304163f523edc0370fb60bf47ff8ecb1ca65c740219396908f085413381d305b20e5cb34823b0d5e0d7416147db806e393c7638fd108ee010c2be87b48f8f0a7c3cc976f12921f1c3ed81f103ee211c223846f219a0bec86a41f1aede03bc007875733ee4a8c039826104e20294adc86af11ca19ac0f883c9078a1404490484792a600dc42387b90fd6067444b87891fee0f647fc495385f60bf47e54897b01a5f72423c043144e0dec76647db9f563ec417c8fb28f8f035c77080e105f63b8a04cc73f053e13743cc85650abe1cec002809902be02dc5c6836b021e1f743e3803709ba26145ec90990ce21f6c991971709ca111c7308bb126ae2f423edc7db108e3b2c1ee820b1e511f6e3c4835d2fba0e5c101820b04ce40ec77a4099853e043c3ee8037000a03bc4a48953013209761628987130a2f645e080730ce207dc10793230f9260d42238bd30d261c3444b4099853e001404c87db09ca111c5d8907f014a641a04cc1f7013209724a9c00501ae03842738ee3320e02945d8494984da0b64cfb83970d5e083c11e83c505852516b1d912c927f51743e2492f8f421e9438984f10d5a13e4037809d0b525ac4b6495c892235b6c0aa48e39a12406a438cd2f11a6352a420c1d5207d20c62ee96d08fc3673424c47db898a1f5e0218ec48dcf1ab4c689816898b00dcb414391810a06240aa41d583aa054a19ec29311a50ace03b96be853f048c0908fb08507058c4b18ff884bb413c80940bd87c63dca058c0491e1902860fb90f90133013403940899e723ec200ec4c53185004e52f8aaf15022a9c5248a7a800b0224002838f002602840588099003a002c42080bd2afa097205ec13301ea35dc00b81a309ee35946a187db02ea05ccbac978b05bd02c60508089000a53741c780b10a26146437386ed0a060d2418b8313026602f212ec743296d02f605e985f082d02f61c7934b04ba05cc6e188e52aea105a058c0a1026a004c05880bd05060acc740833d053e49747fa429f8142068c0738005071e577408a829e867b004c0588283014205bc7fa42b382ae0282141c0bd0162028409a8089000a53741c780f305be4d2c6bb8233056605c40ba8173027e134cabb8dc3004a2394aba84170a2e45fc14184ff2722275a159c38f014a09a41c840bd814200141c781cd067a055c13c40b1814204d4044800529ba0e3ca50801305ee1e943d090ab0162271c3988313063237c437681cd0a2e02f4c2f99cd082e630c0128f6100e643e407382b31ca102f609a80f305be35249a5825d0d5e0134b4498aa8143022400294dd071e057c05280a10dce13e405e46e7814a08fe6888512817b02f4002838f02be0284052808929ba02c43eb839104d208fc09b86e68faf00141c7808900260bdc0e68349067a2c94834915f218e45647bf916b0242038441440bd800a0e3c0af80a1014a0224a6e801305ee02c405e839104d21f84373c005071e004c25dd0692276124e1f1912c87230c5c18c86ed026e07c205ec2f7039a0cf43f0831881630284052838f29421e94855856506260c6437681cd03e102763d087a50e26634204cc15d0139001600280990112004c05880bd2afa0e443a180e702a62e2c92581771fe90e4605e80050132039c0448db902e2492a05ec005026a02640738ca48163001404c80e701120b6490182e1067a0e4c05880bd26950ace37380d181a200d425d87dd0f8e3b2436e8469339a20c489281230925026604c80050566687c1c88d6500261f6c47180f50112004c17b84f909ee11a44388f0f1efe5c64a9887d691c703d4044801309f213dc7408871b0ae55f46dc87a10266492c6bb8b4e8fb703d409a84f909ee068c234849b02c23944ab88ec8872300141599a1f0132004c1c8851309fe37c47288f470026144c27f8df11d920bdc00988710fad0e46002813507221f6a068c0d101ba3c1a3edc013000a0accd0f87db1fe90a7e0098f7f05ee0a7c25d47db800a004c04c82b3343e1f6c17b966d11c61b9e7bc8f7b0dce3aba471c0050566687c0098ec9000a687c00982f7097621c63ee87c71fd620c6b8e8fee8fb704d41c88e508faf043c0928fec8dcf11dc36ed7190f8a1f6c25d8f46861b) (ReplayFast.packedGroup 6 0x18d40ad9739049502f600787572ee2174c05e8d9a86b700bc2878009000a0d6c077959b02b610fc00480052d0225f221fc71b0f12153cce697390f490d6e2878027804e1e9214fcfb107b63ed206ac7570f060d6c37740bd8efe1a9c35687852b4643942a7402f801200bc3d294a1080a01bc04ac63502b65ce2017d0891e8a00ba013d4a1001e1d5c0538d4f25065dc40138081071a1da495b866b0efe5b74377409181c60352017c0091f5e1e94a5080ef309e1e94bb794a1256e5dc2004c0050e76157c39f8799001200bc14f80bd087e1f14048809507ce3fec2608443200513062348e531ffe1e4c01d4095812a3ec2203c4430b9224fc0df409588d210fc7db84072126110c93984970d1a0f6cc2a82b50129101e7268fbf1e7200ee20384c100750246002873b0e7e002414f80bd0f8a00bc21f80910b851f161048201040e07c486640918e7e1cec04887c508860f9c80147d7ae0600c40d595928f8b0f9c7fd40918f8a13e427880eb09361f5c1f38ecb008602443c9c1210f251f5e1f38e528f8b0f9c80186b91ff91b0e35c91808b870a7c39d8fb70b86110c7e145c38e761cfc01780bd087e00248548e4d1f623f0c35c8fbb09f213c4075849b0fae3b1479c8090807700ec3dc87c508f25b5c0089458812301dc01a87b912a61f141648090887f037c06d8e4c817b0a7c01780090f321cfc39d8005017a11a40af843f1fc202647d781271e8e00dc7288ff31fce15f422184070f6a13063e295b2887f124406786eb09ee26d426184c10d1a681c15ac35d072d02f6004873f1fc2002401782b5053e1e64398873f0e76001404c8faf024e02847f584f109f201bc07580bd087e091c7288ff31fde3f9c76484790886010c94c40bd9f5e02f40938ff31fce3b247f1844300860bec262443f8d5a02847f5839706c20d74b5a82bf0972630c0f986c3006e10fc7288fef1fce3fa43e384792d9d10fe21f914f086e455a21fc443087a4522050c0a10036394204cc1f10131006e00d8fe6853f00bc00487990e621cfc2af873b0eae0014007815f029e0d7c08383970b860a7c3fb88e5087e5b74adc443f882e5b440158031087e3ff23fbc00502be0d7cb6e815f06be1e6400283970fee56e420b96d1005600c421f83e71f751fde35c83e71f850a7e0028009005e1cc43ab800f029e057c1af81070f320e5c14f85c3adba1a3413e823505e90a7e14f873b0e6200240178757001e053c0af835f0f3200141cb81070abe5b743cc95b9082e5b4401580311fd610fe278892f24c10ad606784f900e90a7e39d873f0e6200240178757001e053c0af835f0f3200141cb8faf020e13747f0829f26ae56b4346948104fa06bc7c68456853f1e643988757001e053c1af83970e62003c3ab8107029e5b7409380e10e7656e4ce68fc71fe63d1c4148fe885073adc0ec85c30ddd07c60fb8a1f21f1028621f8447229d0266101820b218900be00485650e7e1cec3fb809912c600bc7a483e71e8d00be0178fe102b60f947fb402f87ce0a7c3ab8517001e07c407884f909ee11a4052848b0d5a48ac4cc815b01420a0c1f182b5217244c4021802e93331ab4078875701a6056c15ac3dd07c644bc7818189056a5aea4b1c73f1f6202643fb80090e76258c7ae815b1ebd258e7d787570a2e003c4b18fbb01e226624b1c0051f7603c427c80a502b6258c1668ade933313e4052922a8133002439f873b013225767f088e58d72400a3fbc0090e7e1cec84487f71ffa217e42f815b1fc21ae48b9485fa0ae1ae483947f7a11202647dd81f182b60f8c1f391328133056c04c81f1050761541f1913883e31ae41f18fe281333ebc35c8fc280131e642b2800501321fdc00481f10e6215943cc87f70e7e1d5c42f8ffd0a2e003c08386ed0a060a0c0af485f8eae003c0af814f06be0e5c12f826f13323ff20f8c73b0e6215943cc87f70e7e217c077825d0a2e1bb403f81f100ca275a42fd0891ff91fdebb782150162211c0af440d95860552017c0390b92110c206400991ca02643cc85650e621cfc2af873b0eae0014007895d02be041c01785170bc21bb42818501050600247e74283a67a03dc4da825d0cae1a340db97e3072e01940a280328013080c0938283048e409c80e8f5120563964221847905fa03640049298850712440af8757000a0b64347839706c204f41ae94f90b5a260c05b87f705fa4264141885e805f1cc4007875712ba041c0af88e5024e02643cc85650abe1cec002814f06be0e5cadc825f04de26644d5802f1f9e057c002839704de55d4a519481011a055452480cf14e1292622a875714925a8405b8a71a03e3d44815882985fa20a2524c2d307922004039402f805e105a4aec5650e621cec077825d00fe07c4032895d0a2e1bb44ebcd45036e08d411d82d892bb056c472809921120f8c804495392ba4decabc48e5800a026447287990aca057c4a982150162211a4a9c9530e7e3ec24a9c00f0f321594398855f0e76275c28b85e10a06254c026820f1a2a3eea4a9d8352b26254a4ebc757029e0d7c1cb825f04de26647dd49abb39a0fd4a9a499981ee1d5c99e84f709025632472c5650e761d5c077976f04ba60d42b280ef04ba1cec39f87310abe239428b85e10dda503c7d889539f863d0c7d58fb71f5a3ee42e482fd0bce2f72472d0891f75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e255acab505922c4c30c8ae4956b2cd430c8b3a929f003c3ab878329fe253a4dac497091e028c27b44ab977a2f9c5e784ab1791217e2af8009014304c47b140958df269e2017d0cb1f020bfc8b74027808e01140218ef8801300140048095004e04dc10b834a804f00143ab8009004e0254017878110be02843d2499980522662050cca9001e057c3c287810f121d5ca5086270ed20e342949669098e0284969860490bf143c007815f15761bba06ac26705b100be01780950012001406a87a50c4f52840ed851700e257a206ac02f012a002406a8d951176514c3d244c790be514a06ac009012a00bc06a87830f0e009c3ab800502be003c1ae87a529421da428b81072e8e14040aa83c90c4d035610a89b52daa145a017c0950012001428780d5005e131c2b3807134ee076a263c027012a00243ef800502be2ad406a850f005e1054b7284c6957f38dc1ce86e29577041c0d7835f05e90356013815f001e143c04a8757000a1e0c06a814f020e5b7255ac00f0eae41b4133821501d259a40e982d928ea08ec357814f0f060b0a14fc2111ec1025600280090686025203ac075053d283e1ee83e3232d26d63d294a105c1025604a802702bd225e0238af28e5f14bcacd92568dcf294c18e46c39cde2bb205bd93d1c6e1b8c1738699045a1af4abd8356812b02dc3c287810f12009c00487a50ed20e344da85e3038a225c04a446793120f7c1f3917a838b18d4ba980712821025600480b70f121e043d28769071a0254050ca1d0eae003c3734095804e283c05b80090f121e043c287a50ed20e344da85e3004e02dc04a807500121d5c002800f195214a405087c5038a1cbc233807503aa1b0a507c0b700121e943b480270f121e043c2838d136a52843ab8a0e956749bcbf14a0fa406003c65485290acd26d6a508757000a143c00786ef020e5d1c4da959b0ace01c49018a0f28da13dc55986352b46104c798886895671d5c00781072e8e26d4a3692b7318602540078107150e6284ad68e93057e0754c6a8988950f170420b4a0f8eae287437349b58b4e329a203c479080d02de0028009068602da361c3e70d86444c743497d801e5b44a39495d824e394c7e48ffb2006093c7fb48e596c253e23e6d08720de0f5483c446788ce239204cc7c50131119e093895c807711e401d407581be01d214fc07501c6036c73240b7801202dc3e684671b2a18b414f81d513120f7c80c496787be287a44bc5172daa26d214fc009016e1f3414f4883806e00e401a8e3e8fb72a9c3378a0f1cc22afa14fc29f1f5d1f363d294a1032b480c0ca4579805660620cac2d90d5e1e5c38d8566816f119c01380090f9a09140ca86350c5a5d4c0378071043a16fc2b384ff335a10ac27b8757004e1e0c12294a10f0e057c28b8769082e15e4c0b846902c20624c5588830f26635405b472f87ce3ff205bc883016e259c0ce8e510afa1fa2122c38d02bd06563e694a10f061e1c233802700121d5c0af800f0ed2041cba38195048a145c28096d502aa0624c5589b5016e0254c6a80a18f263fac05088971fc109160ca800f0eae5d1c08383990aa20014287814f0af205540c498ab048a170417a866b082e06cc2409835143e02543c980b712ce2b240ea87db205515e6afc8578832b003c3ab8b3f05b20a840ca866b302e1404a4396d10a2d131e263872f07be3d12397c97d1f5d131e2638fe488cf119c6ca80090e5e143c01787cd2b464ada3e6c0090f491cbe6ca85e10bc6568c32794ac898f406435c901488cf1e0c2de80090eae001423387a513b61a0c2f1814f0366672a233c00908ce698c2f144678f061e1c2de80090eae0014209814f020a1e94a5092b70d065d1c233807100c615849018633006618140da946d098e0af4313d8d502a659f47f044678f0e16f401387570012057c3d286832e8e4adca508783029e04141b184130a1e0e6491285c50aa200142b389f52d7200cc0da866b0e5e189ccd68d7708ce04fca1a82850f9a2a1c0a9967d1fc20b3457a8aef15be1c146ed4a8781d26024538d67d02a51f362f287cd09e213045388fea8f9b13c416280e90f9a29c47fe8fcf1fb60bf43f84a719c6e054c53d926714bd1cbe3ab866b0ace5d1c94293332806501426382bd02aa05844418551143e259c3978153066e3f82441cfbb11063b1250fc2cd05962b045668ad1158a1c046ed4923943e2ad43078ab28c4310e449146118c3618843088cf68bb7176c2f087d7136d0c7680a8ffd063a3f6a4c5ca8913162a82524d68f0b52372250fc6191575275ec099101294926660168154931715ec55749638a0a1404ca648e5824e3ff22e0c5c1278d009e01380090f4a52840ad85172f1a23924a9d2030acd24fe06f969e8d871b0c890492facd21d2c94048e5adaa353a42fc6330c5a0864c5e48299da2262c80a47f78d5a135c269845d0865170e254918483ff037c0ff454f9b2a10fe357944086b754e457340bd855e0b62013c027001202f2048c09103fd02f63d2815b2f1902567a28fae804f0024d3b8026805f5be438d8d95087d009e007850f0012009cacd8d3300de0d6c01780050f4a5a0404a80bc89830b3452f40bd8f4a0014a3a871b21124adcce6854f0f120b141f383df10be45e2013c50f0012001405e8026887f4a142a7435b8a1e00241ad80bd00de) (q (ReplayFast.packedGroup 6 0x1c6c27f800503464d2c3d2806f01ea039ca5097392f1a1dc4c958d330a2e18d40ed96d1339a105c32784032d72630c26a85790f1248441a3809716c6184418e8bd70d6a600c5cd401b81160014004813510be006cc1a966931861a9c2df81a10442068c07680f500c237fc398824b02ba1d5c9698a1d04ee12442f0868f302e06541e28135034603d40768491269600bc0da81a5834a2b6c1be8bb4805f635409a81a301da03d49a58b87005d09de00d8009026a217cc61822125a610a439885bf0eae06840d18107000a60d4030814f036600cc0a28ac283a754e41b68c5d2e4e2bea017c135034603b4073934b061a1f1c36e8f028037002409a81a10442068c07680e701ea01840378dff0e62022c42f824b02ba1d5c002802f0922006c3568a1d0fee176c3c4868f032906d6c6a8b86834b0dec1bc8b06832b145c0078ca9302e090c1b4401b886a006a068c6af0579006e09a81a301ea03b4037934b000a145c28285010b5a034447281f321f2255409a81a301ea03b424880cf2696188437182cb061a3d1c1fb801a81a312440aa802903a606547f581a507c23ff2017c009026a068411081a301ce03d403787310116217c3ab80050a1e4b0c00786ef28ea00bc35684d5136e1154418402f8342002409a82212696217c3ab87310a1e003c37781a300de00140ae824b0116041c7b0947501ce03d40308dff0aa203441b181452cc6052415c803321be103c0da802f063a402423784aa836b1b8cc9e840731aa08942e286c281a304d49a587570e62143c00786ef034601bc7b090f928ea041c07680e701ea37fc17a81b504ee11a49ab9575057a0342273d009005e29aa13bc50f001e1bbc17a81b50a5a06542ee802f0c9e0af41e586e714d640220bdcd4709a9034609a81a301da039c07a934b02f61ad418680d104ed05eec6a817b09ce1f1a0cad93d1c6e0db40ca87c7a172447417e8f72810f00a4043938c8117002409a81a12de6022a3bfcbd90f8e2ec2045c009026a217c12581a10eae0014007877f34ee1cc40d1934b00de018407a80ed04f2041c04587d72e0626dc0d6827e8f8f054c5e5942117811dfe00794a1048e002409a885f049606840ae8757000a69dc39892d303464d2c9a9806f00c203b413c877f020e022c654892f2e0607c446d87c7005216b40aa88e5129a25567f58ffd07c240224a6d353026a217c371993d0c4204d40d180ed019e4d2c165830d170e4a6419a8fe0811709e40a795a9035e1a1c2098033011609fa35ac2cd05962b02308c611158e1ad44aa477fa6ae520424883fd2b52053a0d0c00902ea0682237c37d15ad101ec9e86e30d32101c16585c488db0a0cb6e8db4880f1b0c6118c2b08da2ffa13bc6dd1d5d099613b8264834300242038731034205ccb5a43fd8caa30c20d0c4070e62157c39d8757000a068435398c305ba10bc1fe85c083430024203846f0e6237fc2af815d04961dfc0ab8173027a068427b8797315615440029575027e25348049539164e12ac7bc82fb22491dfe1258407001211bc39881730f2e193c32f815704fd171619483a3223d11be2038731315600240d082d905be0854125817308dd14b62878a8688df1e5c0ab8018880f1e9411084ff0e360574b5c824b2e725e3417cd9cd0a2d092e0ac80088443525c00441a59d1646ac86891a1235244cc06d840682f7431489c82f9225505760ae96c502f5067e5ef861917b9065635c846e82f70574004817b0e7637fc94e417b801204d40ae81a30eae441cacd96d50a7205ecae5800f029e145a0bdc7970cb267620aec04b001204d40cb8757000a05840d0817702f605e46ca81950e76131c125856711ba3bcc126862d0a5a528429c811331525be40fb926f0b8a16f491289db2e721bbc0ae82f5034a067cc6a90fd158e45047838e7b217e0a4c9af4195801205ec0bc8757032a1cc4d0386591b39067ec9e8e6b0dc60b2c46a4195801205ec0bc87a529420654002800f033e1e5c38d9496833f05ec0bc8d95009604d43ab877f0d5e04f4a7f811909fe34cc0cf96dd256a08824b3c1b7080100260029a81001110060198d450801253e4a782912c7d253e1cb894db27a39ac37182cb06da610a42fc73b0acd0a46507917907b245ba04bc2b903aa1b8cc6a829080130024b6c8009129e025a374d63f0c4f189c4b544c78e7622ea04bcd95012e00240988757000a1ba4263855f340e1964938462787ce0f7c8bc44c78f4a131c31346e9801204c4287800f0dd2046c29b99d88dd3003c2878097001204c400280ff027a3d8cb6e8d32805f2b340178f8705fa4342308d18b21de0bf47ce40978c222d84007800902621d5c28b94ff012d184642f8009026215444a78d95159252840ca85670a725be43cb8def0d5e0e343088607129a18b427b922506d60014374993d1312259cb1e498992d64182374d8d5158e659405b4611871a04c42b385390f2e1abc3ab96f9220e52840ca8d950a1e154495b836b0cba193c00794ff000a056c2e0841708d266344b9806f019e04540b081f321f2009c56886110dd2287c16683db15c11ba64c490668c23184455a86e9098a0484091905695a30754568896713112b4670e906707b641ca566c02f05f60be47b4446f88de4352564c85f0f492b1e7bc912505fa42fa55dc6712c6e0252246cd01091a) (ReplayFast.packedGroup 6 0x124c7e240f9a8123d3c7fa405180a20a743c98009000a08ec07c8b8d27e6057467d40f98eae0a74028823b000a1c4c07c85750a2e14b438980d101f21674969829d0f1a1d5c007810700a208ec00288db14a618142ba851702be1e4cb6c857f001250a4d4185d3072e4874119823518ba273207cc05102be1c4c0688757001e041c14e823b000a1e341cc85650f261d0430396d900120e4418e8579302e18943148417011603e4137835b22fe40145d883291802657c5f8435ba2fe401456d832915d908ee1ae815e80a30a743c987130eae01445c681b525b60574ad683630e2603443ab800f020e15946d98dff0f1a1d04b6c96f50b8a01bc0ac800514a656a415e98d501cf1f141ad8fe280a30a7400785651b6637fc3c980d10e2600243ab8051254e1894314807301ce08ec00293d90a5a32a446d85ad0bde24bc347423b81a2014431486250e261d5c14e800f020e1e34002823b0aea236c0a4851714a61f8211dc29d1bfe065c3c98713001216b45ae8005001e1c4c3ab8363029e0e648bf8bb117fe414463d40518e261d5c14e800f020e15946d9878d0f26002402893d92dea17140378005063a08ec46d431d834a16b2028c71301a21d5c14e800f020e15946d98dff0f1a1e4cb6c800914860c742d68159034a1714037806100a256920d2c579302e10cc4db4051800a003c3ab8363028a053c0f9819500a245fc0d298d51fc50c76389800f11b60d8c1e5429d8aca1e4c06887410e260024cac879115ca193c32f86af269a0024b6c85750a2e16749a8831d0f8e057c1b58607205a001414e431d8b3a5b642e2934b00de56940ac8005029207cc2eb827f157e0c742734abf8dc62afcc8382cb225d2c960a682f100651e4e3898009031a1e44327934d2aea03440ba96d926a2581c2d48607027a00140af836b205a0a76371885f327a0c0463d428387760a7213dd9072811034600487130f26034403f828318621d5c007810704f61e340ad8c8502aa258c00288db0a2e121617a99e5090909ee3898757001e041c00487450aca1e4c9ab93f301a201fc1418c312db265643c88b2511b6193c32f86af2ed226ac85d806702b609ec64b86dd05e2004e4718012992f24947fa4c3984e249a23c9c0090e260a0c068815b00fe30c43ab800f020e1e4c6428155000a258c46d93e31872145a642c7130eae1d141b183650dde00149f18065042e08448e447938e261d5c007810700120a0c06899590aea167446d85170f8e00143c98c3980de56f417a4793800a002438993e081a30024389828301a22b945c68c310eae4fcc0da815d0e8a0d8c0af8309072d03460688c3102bd034600487130e8a159461c828318621d5c1ae8005001e041c3c9859d11b65b4c52983cb28860bd4a1880d08f271c4c2b2878d0b5a0e44490857902aa13540149593086649fc3c990ce987330c40af80090e261d14193828332b21e4432c88db0b3a1abcb6c835f061230e262ec9c3205a1d4c642428398ba00240c687130f22062cb03816118625b643ab8c97027a4fcc0ad80a530020b642878091106263547bf9357000a0a0c0e9d09903a63f8a64bcc5d001206343898ae4990b1b8c50a822d13be27c442e89f898bb002438987452c0e16a409e8005064e0024b6c8c39a05a1b8c71b9783327930c60048713000a171460ac06f27c52f7e07780a505c12f7631982192e3510fe9a8843e976b06c40f64b9b9cbe55c476f4b8d88b25302091c12320092e2e22a976096c71d5c5f182e129c6496c2d64afb95f645aa249c75f092650225a7c3dd22592cee2eb8dca966b037c96f4b25b0022d843c84b158d1a09fa583d03f1fea1ae48164afba206179c8ac4af38d1a08d413e41ff8c9e671a048c1ff01212b96aba879095c307f48854ad7b336054a568d1b71f52464c17d877e959b0ca4bbc4ac987c6463a563c1530c1e31d255ac9df145215ec502406781de4a8c032806681970aac0654a959e7e12ea548ce811d4e1ae474e4a8780c6159a535cf7f1f521ae47cf4a1fa3ea459c35c91fe941f5cbc8b549898dde1d1418493e292d716fc2de862f1c31255623682191b0925360748066922324447fa479381f21e4c6a18744925f1ab43898233057a4f8c1a092772ec20ff49408dad249124467e283e720092396314807290bf137c54a4831a4a641a23ebd03b1db11f360c294c484770bd47b0823b05791f1e0a498ec8f8b074c3e347939de60adc07c4087810e031a2bec57d2e1d1b9e1ed905886330c6418940d18476034236ec45721da10020dac00f03690c6670883188d871c0c38287011829198e13082710bf119860e380328c432a2426f8a908c23418c83d83e120e1178615282de8bb7057c2e2c1352dd507be0d581ee8a1b09bc947409981321f1485b8205225512ae10e80b0892b5714330446f88aa5dea148c2910f9906b693784f709e217cc030868d04f209d413f8497035a053c20781d705de3572214c757078e14b2203c20f1ec10fde01481d6868f1404286948733910c3664b84df18e509de328866304fd09d632a94c88497193ccab41959a8a0652044c7930111088637c8bd683b3098c13a41b5829e12420d0d52d0acd05763468494805f0874be8401b835a0762004c0053502006c2af824b034205740048135005d0656d41803281175b7c488402f801e))) (q (ReplayFast.packedGroup 6 0x7602880132db20024acd959f003a525c2b38137014a056c17080f8803b004c007959b03920144b6c96e5080a08ec3c6801d0aee050c1228009160d091603f82611871007602880132b36002420296e52db21d5c122801d318660d43318b06848b004c11d875700a201fc543959b080a1e2c0a880050012056c3b7857f034b5c140d24151801e041c0a8423b80a2004cacd840502ae00240ad96e5150e0724b6c824504ee167411d4277b2b21b845b094950af2105a122c1570ede01fcadc815104d2050c50f88e3131507260288013001205d40e493f30ace04dc0ad80a5000a254c13d41c9802600240c69351150e567cacd85a100a201fc2bf815b080a1dbc09c800502a24a540d2c1d515a10546adc81c903290146009800900a205440d28bdd26a22f74bb3818b092209142878363249d06960a8801300a25d9c24893572d3a630cb6c800910810546028801300121d5c0a881a517ba525c2df93510d4e1c640af835d048a1cbc0e28605000a51ac13b9669244909165ee87190d4e16fc3ab81c50d0a6284c0b41a5802601440a896d900121d5c2a881a5048a525c397959b02be630c9f9800f000a13dc356859d053a1e2c1ae82b508de0e5a15ac487302d0a761b593f30f221bf45b0840311c6248c3ed424580a2004ca4b815f02a200245c693f3000a057415a81a500260024b6c9351108106969ab805082a3014400996d9001206349a895a3012f4d5c420405180265b94b6c800900a252844a99429038a2c1a028c2450f16004cacf81512dca00243ab829d0b3a014459f839112d6041a028c29d00265b9424a859d00a209143c6878b012e00140a8875702be0e5c0d281c504ef1a1cc0b41a5adb2004c02896e500120544002815f072e0a7424a9705048a1e3404b8757034a007413b41a5892a16743c6878b0eae069214ec013000a5c1402882450f1a025c543959b02a25b6400487570b5a15dc6bc85db072e09de2868910848b0144009800926a2568c04b80052b360544b7296d926a2057c1cb82450d5a16743c8857916c2105cbea8b06848b50c411dc8e30c4240b2028c01300a1025e009959f2dca00242d4818d02ea062c9a895a304765284b828953285210fc0f980970dd108ee00980090b420014b6c857f2e0a40140a983370efd07662968516835b39a4857847721490546009959f02a2001494a415180265b94028800902be0d741c4935112a6568c5488831143e189c2338477158d0146acd85c48027014400480130be668542ce87130d5a1e443ab800f1b2e122cacb8365302d03465c08b710af62d6a028c1ad00a2004c38980090eae03440ec878d047609142ba859d0a2e13c427b926f001e4b4c243806109320544935921c848b002400981ad0e820144b6c824527b2001414e8159072e4fcc99e8910848b004c06880090e2606b40ec82771bfe09141e5427781a216b4009805104ee00141cb829dae7a176a13bc051047600243898013035a03440ec878d0eae0d741b284b5001e19ac14e868e8477004c11d85750b3a51a4278423b802601440d68713001203440ec85ad096a50a431597e30eae1e343a085652db208ec045800501ea0e5c07c423b8b7a0d94335868509f203d411d41d9a6a265643c8859d09e213dc0ff84152b4903460d6874100261c4c00485a9031a13c493793510f22372c93680d0835b002400981ad03b209dc14ec4ef0bb509de9a9815e83b31c4c27c806f000a4f8a0d6c1ad00260024389805106ba00141cb93f3053906b60d6801300121c4c3a285650eae65643c885750b3a196437784f109ee49bc0ff95c100c2103c4e641ad8026002438987450aca1d5c2d4818d09e213dc93793510f220184bb58659020e06b4ae0813b0db906b632c90b503fd014602887410026002418781ad267a03dc10e8b6305bd06b6004801300a21d04389875704ee15d42ce85770a2e13c4937800f090e105420781071b9606b4317878d03b22bcc43442778012004c0288741061e1c4c3ab85ad0d5a12e425a831d04f209dc10c835b27b24ac4afe849886b7041cc0b8155000a1a1c1fb431d801201443a096d902b22442187c7130b520634278926f0f22372c34680d18cba10544da405180121c4c3a285650026014406880f72106086c16f96db2dbe16749ec815481a3003c004871300261d14028875701a209e4005830f0a1e15d42d6846f2e7a13e2187d3e50e890346004871300261d5c06885750b3a49bc4c440d180260024389874500a203441ae87570f1a605c002868d053b305427c40d18eae65643c885750b3a193c32f86590dde145c278908304fa1054b6640518e261d142d4818d09e2420c93787910d1a092c32f827d061e4f8a009c7570e260344028829d0026056c3c6831d02ae01fc3a096d90012003c083835b02aa00144b188db0a2e1214c0980f886b71c4c068800900a2056c18e856502ae1d049ec806731aa12ea009c31d00a20a742b2815701a21d0438996d9001265643c8859d0aee193c3579769269a019c0ad87c7000a253c96d8012863b00240688051053a0c743c685650e261d5c007835b00ce09c413093d924390d6e068800900a2056c0ab87412db203e218ec5650e821c4ccac87910aea1abc033851702b65d4410c8b3a853b15943898009031a03443a096d902ea581c028806702b6) (q (ReplayFast.packedGroup 6 0xf42497c2ab247124461cb831d07a11cb6cee86b7a5fa0f3231ac5a72905189e6a3985285630ac45da45dba4ea0e3c9404485890a3a9a1adce992ae23cca17cd39d09a506b60d685750abe3794cb540ed81da3f120e9d5752bda18d431682130c0903b6076903c835b06b409881d3273d06b60ac835b1222157c17c892f02b60014ace857531fa15442ba959d0c0e40b42ed81ad0d6e41a22edc55102a61cb44909229282a189c1f385da92430cdcc9e472d9d1244b423b86b78d6e054c63d872d17610be61ad89110abe15d4a1489210c6a18b4109871d269a193c17c860486b724442af8575125e4fcc002815b09fe12441ad8415072e18b438e84e6925f2444490c575160d24462af857503a6578c49084f900de001494a89109243157c4978921126713fca34492f8abe15d427f9469125e54544204923924640fa497c0050abe15d427b968112212486316863524de084c97848b381a62582434c0dd2225217e07088b2908f1a54690477f88721dfa3afc1210ebd20c6c058fb283eb4ce40fa482382962c922f0c20f0bc106fe06d81be8fb719dc73047d78cea3632235c67308d50c1e1bc83068f9b161c49947c786e25ed23e2c183343908360908e4883df08340f7447d8ce611f23e0c69930751e4e2d295088f1b190c51c477f81ba1f023afc0d919e51cbe3468d708ddf328426f8c7c8ca70ee432946eb82ca3b5219ec33d228d19967a08ea7050e234a331c5b1320638a232cc3a3073a29ca0f8c1f12285194e77d835283e3607482d41d38abe074c0f8462b8db230aa313cdbb34ce4a6c63d45ef8cb6199426d45df8ca6199424b45db88ee3a022ebc5a711d1171638d98ba8b8308640db41f183e2060c0b8857503121d7c7fa41f182b607c217cc4ff05f1124e29c85c083e305642ba81f10936058448881850ebe124a0f8c1590aea17140b085d7030a14dc0f8846909e206840d685df0925175e2ba89108b8b15d40ba96d9122112560c280b98ebe02e20f8c75f092a2d3c8a3409983e202622bbc5a509a515d62af850f80121e8a273c75b29d912ee4b68f4289731a341fe8496892b3b7c832905f09522e6a249d12d20d2049c11d8e811e1e33cc8344485aae23d0223aceed2ae239a2239d1f7240245a2233d8490b9910fe74a8b1c87ef0fdc8f98ea108ea475a219ccb52a9e3382214d2bd259a347a202cc7d18de160c63643f787ee3a442398e9a87ef11dc23c91d086b71a3424895ad0fbe09f218ec2d505a601ca0fad5fd03ea0bb4188430f809a06cc36e41cf839e56e214ecc490af6315a127d5cf0d7d03e633786751625024622a95751b1e1242033c2151f1a345200ed165003a39f2028ce5f2082417482c824f20cd004e050806700260144048959f17bd004e00480130122019c02880ef2906568c03f8405220256e442040ed82ca3b6a033c00900260144389942f012254b403340918012014407680912b3e056c14e40ed81da0024009931d0be60142076c00900a20244583815b0e8203e2048c09100a203b4b7841a1a27a478ca7040e787c2464a048c0510012004cabb81a10122621407340918122074e002834281cf00241878a9502b60142048c1a10012004cabb8051310a004c0048051263a17cc0098009285a1c4cabb80510eae024432e864f29ca0f1c0d09801269a02940ad98d50e824b6c287800512aa039a048c00914d60c3c41880132aee014498e8dc9012250b432c865d0c9e53941e38713034205843ab9801269a4b6c0a7874502b65b34052800531aa074a14ed7071529068614e800900260c3c02880050686056cabb81a115290c3e0ab8050853b004c004942d0cb21c4c3ab931d00a20a74083807f0aca55dca7280670cba197c3279483086a056c002830f0e822a52187c71327f21d149f184292672085c0328ca912cd0a76004801302e65392028c0a100a109ee06c809280a30a74028827b0012567cb838910856b1f5c7e1429d84f6014400480132906567c0d08953284a0aaca50800502be211c13797d72b46210213dc051292d09163388aa534f107160e28fae84772cd437541c5afb23fc20d2c121024e3e120c5d3b92a8101460098009285a4c74028818b034a057a0c5c0090026520c389931d285a01443ab818b0cba193c4da998d082a5b4cad28744834b55d407a998c831719640a781fe80a300140c58013001250b432794e50f9a01449a6942f263a1974a41843502be03341ae92c709e240e4816898b1c6e64f4371913d1326327a0c5c013001250b4a7287cd00a20564327934d0aca197c9a5827f320e4042028c01300124c74a72817303121f34a41942f086a057c1e3836b09e2520c816885f227a31a200ed1352186093c8a640138012004c028801d034a062cab784cb09925d9cb6c92db038a630c42041a58026014400e818b2ade002452484cb0992167407297690afe1d5c0ad84050ede00141198823038a630c0d2401d8012004c00e823b00a2003c12280a5000a2f7435387572b3e07145c68685244a09de823866a848b003c0048013003a08ec028807f0eae0914c09933304c25db49a886a70e32208c2bb892113ae0d8c0a7424580260024a4b805100fe0914053815b1a1e2a52122c013003a01440ad807f001e1d5c54381c52b461a1c38c8107305e065211dc18d26a2568a0e4cd63062d) (ReplayFast.packedGroup 6 0x33b427e85830d2a4f4447c845b0ac234b463d4561a9660014c83453188a6221ccd54433831a522a19fc7af0ae501fe28986ed0a0a140c0af831700fe198216bc3a717e9074e0e98531067e32ec16b8c56867f15d42b08433067e0a722b0da67067f144c0af86ed01460c4c1a4833f00e510ce2cb99411cee144c09d86ed0f8e351418b81cb0865074e0e985318b2e1e848d941d38f42165c2988c4118b2315c5d48c49053a158437c91b50b56074c1d5884718a5074e7068b5129c6074ccde88e68a6314c465d8bd9199e33d417383a106b114c684091af0b7a387c24d85308b7b650465e8cd117b613f437c86391859165e2cb85bd0f4242bc8fe83d90b5e06348e145978b7e165c62b45bf86e232ec16bcccf19ea0e8416b8c2a8aeb1e7c2df8575235d175e0028c528aeb1e7c2ba8e1f093614c484045bf82a6143c37883710b2e310462c9217189116f62b083712711165e1be837115ea52cc14e4575a36a16bc0c390108a6314c42b0d56918b114c673b81290a623c843e290108a63034c45987e726f64ea48088185233d143e3158c56899f3164261c6d91859124e6708c4f335e308a242ccef18a666bc6134475b2023122187cced199615ec63b4307905a4eacce0921a85f31bfc1d082e70c92483a151c7a528ed0a7614e8c3484bf408c81f85e71fbd074ecc98c56839f405c0b18ed4836b0cc45fb41ada68e5cda0d2c049009e134a0aec3c731e105461ce99b0827318943a540d58cf63a7a064c6a10d0208a4b00950d268e1b34a0d4027804e19440d680c90726035409c850f269904e6a5092030f32510c5f140d5804e0324328855f13c5032601385bd0b7e157c3d281d532d50306cf4934c804f06b401383950abe143c9f9942909fe145c20b976d05b26734b0d8393071a1d542498840817b28ac4de893d060e260205bd7192b06292a020c0491299009e0d680b7026a010406496f90f42009c298852f0ac2001405e804901d2133c26480b104ba085406a82a301820c741cb875b02820d7c0db814f080102f602080270b2e14cc06496f90f4206b405b813511c602f44c5903881ab03a402482d9125e1432013c04101925be43d081ad016e04d40138561000a035402480e90162097410a80852eb60a8c18e839702820d7c0db8627084e00ca06ac55f035a134c3be8537085a4ccc56b903e819306b405b8041004e03242d18561000a092412f40c9835a02dc02080270abe158400287a5282a11d415584d3009e097a05bc041035a02dc06180e905be083c97882d90712087406496f9013a157c0e781b4819306b402080b70186157c3d294150d6d02de02085a5004e02dc0ac82f8816f01040138577085a14d429b804f035a04ec2af80050aea4ccc09c903f1b1205440ea4041835a009c02085330abe1584002932b0f4a02dc05ec15b0a5e14c4299855f0ac2009c05e95ed03a617f442040b7a00a40b44908152808300142af87a5004e06b4162836b008250cc064942711d2520c4a480d505b21974999838902ba56e464081d5016e47e2064c1ad008204d42af8561000a4cac3d28027034a09246dd825f0efa1884064918c84bf0d7448841a5835a010409a855f0ac2001499587a509fe50ac3318dbb32064644064877d061e11d2064c33714dd01062af8561035a001499587a509fe009c020871b0bae62a4c7886350cba0b644cb815d019206946dd40c981d203240c7802b112101062af8561035a001499587a5004e010409e813b072e36ec12f81a5834a4014490902c834b04f40d682c50a6e06140d2413985b20f0c1cb4041800a15840d6815b02b204f409d8139072e010412fc04901d20c7406440418abe06b42b095ed2eda11a43d28027008214d438e81a104bd010601381610abe1e942b084ff035a27d4020831d0d6e4e7223ac2d907120f42187c2ab01da14e4ceb4135826a4d2a150c6af047a101c16141a5b1e20dac0d281a1071e32846048bb90d2a5aa20dad8fb03aa471a0d2c1a119422c2461d99a7181102f632e864f3209025e33892d11a31019e338888480833d4caba84690abe06d40e99357061e17fc0d080bc804f06b4841933d08aa009c34480412df24fcc2af87a280831d540d282a1055a19aa013c4752bc606b484180972df21e84013933d01ee0104bb388e30abe158412e92f10bc101060d69083267a11d4af180972df21e84013845501ee121402484bd098618c4020933326ae15840028a552d72097403386db0dc23254286865705b20e5c0db80c1028200ca020c7170ac60102318c71d25e2599c3184485adf21e8422a81ad11c612142af85e1a6664d5c4914485885a1aa426d4475835a420c04b8027267a11542d2991b097a130c06182d92d721b6c2864097812e00243d0435b9f7e1bac81a4097835a420c99e80f70bc24bc4013855f2666025a137c671154a346212fc16102b602f60ea8484804f06b499e908308aa14cc29b80270eaa1a241ca82d9017a48e20d2c39505b1009e8478159035a4cf484184550a6e14cccee82d90712097c052826f048e058439696f90f4204c40258d15042a07dc07b825d1abe358424d8469125e12dc013866508ea0d6c44181a5087a5c44c7d80d91d1d24be6b08da91c2e37ca396c5370a6606b499e908308aa24bc16c872d0eae50543c3850c8e5b24bc16c83890e5a)))) (q (q (ReplayFast.packedGroup 6 0x340e0079492896f003c25b42af801e0aba083c00f020d1f2e00787ca8617003c1854d01801e518267ec00f29fd33ee0079534829f003c0a7460d801e183246dc00f11b533e600792c499ef003c934466b801e19aa679c00f0eb64fb42768e6c90d70384435406986e201a2678c3bf2c9d17b636b85ec990f058c7fc414dacc60532547cc870b222a3a666c3a531192a7e2c5856a94c7298c666451d8de2663c476889d0e9a1a4c307851d153d1dee34a877b1a3133363808ccc80d301a46e8416b874a05aa666c69332dd32c68178fbd02ca3b4a653c33102a52c9600782eb2cae52ba572cf2f25752b5e5728b2494a70db456b45bf8b0616fa351c6a314a50ede35183b6957f1a8c55f41e586e20792652c5032969325e1b8994085f30db417c4c8d8d323232494c36f1b4d07a635581e88ad715ec95f931b0d8a113c367991f0ad5007613c801c80a309e4028467b8cf624a264ac7111bb9255e1b88d928bdb1c342f6440d8242255a082c10508191a9633f86a4991b0e749494ae7aa72555c5734c85843218ba44fc6b1113d099603084f8810709940414c5da92e575a2eed8a10bba105a497c92f02a530e62248441230122b645690529863092c13c82752562075a60aca7b074629a226acb8d09a914a629494ba821b111c222810c8c4318845554c01804e004a13fc279332e09fa0a6c14d00652f9637f96170e5517262e48cda97c75a8c6b6895097bf32344164ae184162b82591c75b31d108361068b229047208c6aa4bdd9cd60e842194529801e14a229ac53527992c8e5918f42978f540494482b897370824a934b63984a309c6958c228ac7158c0394b5d874e1c2c9c1962c969f054c5ed8b99335e2ea25a0c3a1321d2b8ecdd98ac8d6b1ad45714b3bad464a144a84b359cda1e92592cb9506622f1a583cbe502a52bce0378dde80d71a340354277ac2a0864342827695db1684abb8de70f492ba62d48795813a1e52572c329066e305a12cc1bb0cf6096255ec70f0d3e2af24dec2e5065226f256bc6ff066e0b9c1d096232aa92a1e1d58a87241255121dbc3b7035a66c2548c60715212b4637a8dd684e71054912827308dd18a6314874888cf19bc23345bf89fa16fa563c60f06620e8c89486cb29b12afe1d59545251a4ec255ec1df07460b9419497be95771bc49824aa58e2234f2548d35709191a762bf93de82db1a7420d8861115212c4666816c919b16043a8869d11992a1e1d5932894e715cc91a930694d7037443542578cea0b24112825694cb08a41168ace94c75154c374a5bac221afc047844b33cd294e11683b72ad528aea968d5e891b123467e49a3a70e4fbc68649818e1230620f4c1e90c525fda4acc39b12b11c9e3268b448bd71bc439345e98d26183c2f585e903ba10644d149598de228aa466c41b0b6e13f49d388cd1302222c05482231152256416141e5b3420e840f2920b2522273251cc82d02a128ae1748a2a92a718944a99470945b1aac0f58604862306e41884a2bb192207cc464a1f873a36824fac6f53081278ecba93be93af2474445493185d20cc4498431f85ca0c7a4e6cdab30b51476c37831b0a3926f638881df07464d140b649b589f6144a4cbc32934e9264e35497f693131ebc47895229303114c950993692db1be468b496b8c0e10a24b3cd1d2a992476339891c92c706e491249618de2054a4acc1dd02d925569ed87610cfe2c4a4a9d46d0e95253e37c86f717a1253638a960e92931a5455d492fad26133a491c581193518fe31f919e8483090417881b692430a3c14990fe92231b843a248e9b1f6467a0eac15303aa59e2456c1fd040e440a286c50d1a0522466a285128cb31964532839b14c5221e1d4839f074a2d02442d4b12bc1210652e839b14b51fbea5891cb09f101b603684f68b8359a42e047cf92b200acb8a47c58ce2539a373c1650ebd074e0e990770dce41aa3bec8ad22760f648a3472da36a0f948b446ef9a8a52d401946eba50e32f4558858f1941073e0e78fbe8db32c047378b168d6f30d463e99af17fd1996574991318b1198e2439a208cc319dc37b9a8c8ca31f3c62845118dbe144231ac689314118ae31586348c931ac46a04635984e534c55e462b984e0ecc31546318c1e31422e0d047057901ee21e91dc80f301ec03c88b68933170424c462b877e2a0a041c66b010669522fec6f129d101fed4585fd00fd189eb9c823e8bfb5ce42f3d78d047d178691f8a2c8b7f1a54cb685728b7b6734ae4459785ce0db4c73407fabae01fa21fc6710d2a5592219c6ef19dd101637c946687af1be442343d58cfe5592187c6df0e8508d611a803283a7074c1eb83d520ad074ec0383e120b501fe0e9807f0f4242bc8d98405061e47f42d791b3320e0f9493d98ee880b1e848d9843f080a16bc21983d907ca0f8c8e19167231e0f0c2b0d52d288510168d991fd1cee387c20283d907ca0f8c8e19167231e0f0ca96821b28864cf405892a319d6134cce6917e887f47ec0948469087e47f42d785ab02c2126c97784bf0fde47d221fc68d046e46cc3ad8e1f07ca0f8ca71926522ce463ca96975f043602c4ac592a309de0242187c43f06fa4e2203fc1d300fe1e8409e8e770b5e46d203fc5610b2e52ccd33830f00fe0dec34a8bb11782348c5e5459786fa641c2bac005162d158665d8ccf19ea) (q (ReplayFast.packedGroup 6 0xcf47878ff50722458429e85c30a7514f62238443087a457c8a89159097a0fd429b842e8a77036488180452e210e4609484492e210cf606c9103008a45ac03b82932d7a1f443ff81e30bca2bec7fa803d22c204a4b2d417180de01c46a19103042e05840b8815702e605647878e8112f20cf217fcff51efe03fc0cb82ff262614ec78783910a7a3a04b47956f02b650fca1b994c8a7b0ac48b391610a763c3c09480d90afa11a423b909d22bd14ee28c916122d204a415880d311665a7c3f3800d26f602bc24d84a922b252eca3642ffa2c204a41588f7f0a7a3c3c069969f05fe3fd4006915f030e217c8b442ff827a14ec7bf815b227604ec158909905ee0bfc86392630eda642a29dce810a76458409482b122ce03640ce87e90f86457cb8e8f0f0a7b060c7fa453ba2c204a41588e8101b23dfc2be84691fea061c0c191691e1e28dc37342b19fea05845f482b122d205940b38f0f228e0e4607f944b032e2a541ae95d707210ac65f491610efe146c29f91591efe00dc29d843b008e170c158853c8a77038406c80d322be3a04b388f0e856305845f4877f0a76150407f8de103ee34d489688ad0416445c8b5811502fa1d1c2f887dd06c60ac469c85d530a11f760cb80b88f83110421d915122b20fd4ac2440da6461f7420693648eff058497f45c382423dfa240c4811e2a462425191868903120478884a11e25120625285c28583267c76b4135a76a620a014cd75071208dc45e930d042a02943ad80290902365c28c4029871204f498680a50052556c0af4029814a366c3e08029046e0e2409e81410d1a35d467b8d1d261a1d6c4b79663117a06bc0a48135171a2a3c538815f148e401209ac0a5092211a40af81352afa52ec160874728da29c43bf4d9ba9420e243e0930d2cc608dc45e8215014a366c16f80f302bd1dfe8c48e851e2a1dfc8c34d9b878a1e82160c57f02be04d4a5d957d0f1e0b026cbcd4902bd364e80283e3202135d632e83890f82598c6ba94809b1f0ab416f4d75a61a0ab41c48237117a085407b82de8f8308dc1c480a51aea558a164c22505921f02043c087288136361ae900a9b13073c1b2808a9b0b157cd124d798d5e1e426bbcc270736314a391c3210e46148a510c6ad1442689a69eccfd2715266e9f38d3c8677266c19d83ea9ad3129437348eb8cfe23acbcb8252824b1c846dd8717024a2a3c2aaccfd17c6512cc4141258e4236ec3ac87570e2e146cc818e270aaa21ec3ec8be31ad21d240929721289535ce67e811c9ab3163c5af4d2989fe34a24e6d6f907321ab433898e116a2523c1b888e7261248dc4e6451d96d64f7cd1b84fd0afe29a45a3851d1bee1c4cb238b510c721be40028b328a3b2d1cd0a948302a614745bd4d238e26236c1b1813f0795062e1ce818b02a1300e1cc839d0f221abc5344b4f8e2e348a51cd237073e36ac86c4813a46e481c1b88587102528261b8822d1b3e1b1c3658a09147114be38b862528e214bc3a1492f800a2b7a394c00517711ade37b9a7885f30be42cd44878cea0b3440488b5090d166e4e381528a1f1d4c94f44c38376434217cc5a709861adc2d3859b0b4a143c0b086ff18061ca45dc83a105f11ca6601851b0afe66bc390834d169e306c49784530e51300e3909a848e534aac47d889d11fa218435086ff066e294c601872897cb19ccc2646b78b4e0d3426799af0b4a3024cd784ff0b36169c2bf834d255630ac60d92bf0d6e51a4d2884928a1f169c1a686f10a1e1bd439085a7069a2d3c379834d137e124a394cbe51ab21ca2601c0d301c212ba581c36d15ff0e846f44a8b934e2c4a4f4cbff294231b463b8a8b13b627a427e800517625e8c0a48afe93d331b43848c771ae24af447d89e915b700145d849e985ca1d3c4f497a31625171e2e388d0951730d44da8d7118da1c2456d8d73099a2c0c545877896072c0c47c9221180535ce4da8d7118da1c2463885830ef223e491084cd1606300e9df8c029517164409f8a8a95b730d400289b5936a31b46b88bb30e124af447c9221293e528456d49b59ae2528463b8c6d0e124af447c92212c022c0217cc2f90aa20b9c1b686f5136a19026b8c3a707420eb45f8813d14e918de37c82e506f60ca46b887610c6e2d726b8c3bf0e1623b441095209adb04740808d6c951f1c5c68048b98b6a186445c4a8d857263ea475c67f0ec1121e4f981b911d508e60a19a23046b08e411a4481890e120433547cd8b0a163c64842c185822a3c16087cd0b06162c5464d6dac760c4a6b0c5b50df632526aec3a5161d356622493788e4f0dc439342d787420b5a064c373019119a6111865f0cd24bec14c4d55af9a2fd26a9c1212e212c3e382951e8387070c587485d8b0221726a6c8890e26582a66bcb770596335a6a5d45101d92a3e3e68a8e86131c5c3a383091a4509de1f18b5c801f003c13b4b23801e2c8a29ac00f0a691436007850c8cc7003c3314d41801e595a041c00f0105139e00784e69a7b003cb7349ab801e26aa69dc00f2b8534e6007921c9a67003c85e4117801e045a697c00f21750aa600782a89a5b003c7ca44ed801e13b24bac00f12e925be007896e9307003c4c14c29801e30a2135c00f04d534a60078d329a47003cbe74d21801e605a68ec00f25dd345e00797469a23003c98b4d0b801e538a684c00f30b1) (ReplayFast.packedGroup 6 0x154c14c894492df16a404ed5770792027214cc2cb0531025e04b82c50b5225bc1e480c315d6153c975991892df025c16589290aa60dc44b785a90d5a1d5c4c785970a39263e3568d23340d14765ad8b7101a2273468c92910a3925be04b82cb0aa624a45748399128b2d1c0a982e906e219c43789466812f16a404b879587321e5204bc9290aa60dc404b894511e620fc1f486ad0b520a640a98331066e25bc0028b2c92df16a43d29576928b19c41b896af02a50a661b886710ea61a64116839d0531025e2a9892906e219c43a985a90d5a681c1cc80970d3208b414cc2990ec21b1c365818b02a202a441688b5116e62cc22592d4853308b434c875311de239c40888b5246e0a64c59989901521374c0f40979252154c4a285a90d5a681c1cc8713315625bc4c784bd0e92181c04b8a1d01a1025e1b88d19012e239c3228693246e4cec5a4498f8d5a1d5c2cb496f86e20c9c1f4883924421eb4a8d49458b521ab4d0383990e2662ac1b88671143e5fe4312894526ae0c9c10883e92d6220e40d987ad11b60344a47459788aa00143bf896e8aa716a44c785530e2662ac5c04553931e16a43d2957717010cee2cb883911b20fac1f4833b15a20b3c16885532e21263e142892918562e0400282cb159a2f624c4c6f50de600145f049799ac605f2237c0a508dd25de024804f034a4c3c132496fa6ae003c91241f583ea43ea4a2c7132a2a004c3a44929800a245462b89150b5225144949a5f18a124a648a8bf7128a24a40a949458b521c4c5fb8ba93156265c5a849298c1e2ea4c3a97928bd317a495688c7018624a459c8223349524a62db86930c1e17a445292ad068a231c2259296922b0f1c5744913b00a54a2464c697089a137c2574125824a39b2412da6b34e11f76d358bee8f9b26541b889768f83117ca1b87592f5e528c11c86628f6f1694346845514aa19ac59a811304691dfe052841508dd1df65d68b3d17422f245de882517cd1db61b5951732151d06d1b857b13110cfe229833e8d931a5433a82cd04525aac1b789291186296a19fc37114720e7c473951b34f220bc364833e8dcf5e34b9c84168183030433dc0092975191e103820b0d7917c684387892149175619b95e4884f0e941cd8a8285130a249a643c3938e6472184c55f061105363c992f12a2a0bb4a2f414b818616941e1814b2cc605342138736890f089424345bf8f9a32da27ad4ab2a6e1c6c67e44c19a7a14e4a6244bd8abe004a24ac6af263e0f14773437f9556125425e837f1502130455887130f32528400284f52852297c53780d5154d1306260849506fe2a041d08695257623e491085412942297a2a0c3a1293d13062a08ab1092a2aac34a837f150216fc52f84c104520dbc23589290cea5aacb088a89011e230c2258689254916fea5084948a831bf427a86d1092a12f41bf8a810f325284cfc942914be29bc33d8aa689eb12f424a837f150213d43cc8c02897b12541bf8a8102a6528452f8aab305229ea24acaab000a29bc1bf8a81155e3b94473923706ea617453d437f922a052455084bd14de0dfca50838900522abc5448aab14f60dec4cb8ee512da29a4473857f2622481cbe68ab086ff12f4537854102a61bd452f834314f62aacbd189f730822ac45538aa90e32276c1bf84950f4a0a8c0ac80b88a83297c53d84bd14de05245508541152e2aacbd18ab10e2616fc557838d0b871e643b745bf94f65e8c558871109fa0ca417287510df2580c7728c1511da239ca7c88d1261215fc2bec6472ca1150639084bd028a05043ad891509fe1c5c5478dbb09ce0d8c17886ef14de297c1bc8a7b06522aac26097a315625be431084f122de5114899453d8afe33cc73b437f955629ec25e8a6f02a60cac0a28141122a2abc24a837f012a598c51888ed1a8a00cc553889d08265fbc568453b889e16fa25ec005155512565578495000a29bc1cc837b097a2ac41e28a7b132e29a225ed77d14f5125637c800514dd11de0b0898e86732c9c05742ff80c213e412442b180963b6a0d3c2df015d05c63a085668257111409587b6815f02bc0d39068815f05c41589161211e3fd2006c7e726f602bc006969e85630bfc158877c85ff0bfc26c8ff485ff0ac40cb8a9485633dfc24a81531fea056c74080d9006a0bfc0b885c30562244c2be909922ce11dc8af87c126f25c4428d8339128912562a881711bc23fd4abe89c713350bfe2a882fe8813136454a417182e23fd219ec51f26f105c60b881831e1d05c619e8f7f08121fa43e187e726f63fd48a3813f027a069c83480d302c21df40ad91671d0201dc5258093073a05c423499f9053910260d3906902423fd40c3840882e3069c0b888c90171107e09796ee881322cc8b443f38fce22ca0d3c4711fe905c67fa8171064e11c424a4171a25a05c483483f322be038410f81a70a76085c863803900de01c46a19103008a07dc0b085c326461fb45ac43f3834e17cc8968217043e069c8448a0f22a214ec8b5806f00e2350c881849b09f211a425e915907e6102420f44bda25a087c0d3821700de05840b890690a76431c01c80711a86440c02281f7097a3c3c06985c32e2114ee8b584470886457c8449150834f44b40d3833d830a3fd20d3c17120d23a0406c8217218e00e403780711a86440c0d38045043e45ac0fb8161228e))) (q (ReplayFast.packedGroup 6 0x12041cc82f5254e0194124863307464a9c0268049135e0a1c4d242498732012438987910d5a09241dd899d01560ac2124c3990e261e4409e86ad254e245c486890703be0922240c39905ea257c1eac80115aa344217ac2f512be0e744e1439593e20dfc2d481a4850f183c143434b92b603d44e542f587321d5c030804d0092019415c880115aa1abc41a866a85bb1f944f842c18742270a126d1c1094646ea124c0490562013c0269115094644620fac049009e0ac4025902d0946408a0d3ca0b13ca4afc99b87790dfa2902053d6a72b120782012c0250eba029c3d041898e0e1a6c99b876313764afc4dc40a783120184027804900ca4a9c3c480a70b421f942cc8a1b13e20dfc4fc8a150582106c26f814913be270ca51839f05c2250c166913e814f06243c28789004a029c0d3806300c2068c3ae8049009627140fa8ab5039e0dfa0fac04f009213542d641a7831200942d389a1254e285450289f909fa1d3450d8005130e3b9437c82e5307d029e6fb8025849200945144023871a07b43aa802100460bd429440258e420624030804d003e0094024806505ba069ccf692a70f1252840f681f505c2029c20b82b9124a2e1c49b897b13ee27820d3c7210f46615c344818905ba1c840318061009a012403292a70f1209340d3834b29420b8415c89251aa22684198912a85bb67b49538a3d0e4252840f681f5129626342ea8a32849328a450d82dd145e09244f883d509be277c34492c12942270c36489428493013c02489b70ee2012402789b7145e0e4c1c683950492270c4a1857708d61b244da43d5a9420184032894305c20f52230c9c50b5d0f56025831f859a3faa16ec79902a50b0603180610092012c0b081a310510a5eb5588c313f50626024804f09a627c40c48297009e01240258a05147627e409f837f0b1e0b0214bc189009e012c14b858105ba27e214bc189254e013c50a92af13f2106c14b91df13be137c50d42dd8e365ae214bd2a7142a114cb28888b115223dc303829726ae284214bd2a7142a68ec50d418983121e82109c7151f2107d634181a780460194a5081ed329506260f68189034e261a0f6d4a1004600941c989bf0dce32a4aaf41b3925a0b344c641a793420bdc031804f00920194194834109010626024804f09a627c20a6c5b125e216ba07ac06100ca0a1416581a6819f1a841ea40bb832625d204ec599290e1c6c3ac855f11b6155473640998ed61404004851280a312f438987990e8d00b6c8491b4802f545497882130e3a1aa4c3b84ff335a04c4039801709a65ee405d8a24802f13fccd681312a2a1c74354987725e2084c03984ef002e57242f7845d08c213040be8cfd12f200cc1788792803b04f401680830d1216a400e930300a20dac0a9809d30ae2c5c6298d7717aa4efc9e4882b2fc2336a028c02d2f1a020a016c02d00a2007409e8c5306de2c5a016c09931a61c64016933d0a39014600e80cf00a248bcc5b405185b2033c0418051003a027409e8c5116aa2bdc11281df157a2eac1c981f4819f02741cd85a901064c0c028801d02a62994198982c813316a4041930300a2007404e86ad0eae62a438d98e102a6026409f801d2df20e6435698e13152014404e875716aa312c57b8c37044a1d4422786811a5213fc446814d18a102661989267159e4e045908d0109fe0532028c2c5322a00b62d483c90186153ccf99962803b16a400e94152df213fc38d8009030a152200ec01d005a0b74c5b85a901064c0cb46978f06860f242a9402d85ba0624c5b401d8b520a5c16e808309f203d4981801d0c0e343c06784dd316e0f2416c8399013a0584c8a81530d8200144638a71063e3dc484c9056803b16a40419303052e0b74a4184f91a1e03c407a80cf00de52c4c5b83c905b21c6400986ad0eae17fcc6195fd176a07b425985f9256e00b40d987690b7a0464bd68099322a29c400e8051224e448473a895d187200ea16ec2970d5a0b741e4851d267a3cd228ec0c30b521fda16ec6ad0b520a5c009851d05ba001428885e92d69147632a80832f1e14742f4c5a901064c0c1a1855385b2645453881851fc1147600985a92afa5ad216ed2c31b310a5e14b871b002655f214bc09d0a3a1ab404186890eae115433582230b520b74b5a98d30732154c14b98290bd20de4c2b8b2e8bd360a419882cd07d220f441d8809113a27cc4d381b9244a2d4a2a9c5a92d6a0e6404198d30d5a0b7428e8757013a1a2422a866b0446615c14b8ac5158211944158597113a2a2a14bd9eb158e0b2c34c8331044624c41f48c51107a204445a8669052e13740ee94d10d8114762d480832606054a14cc39b2c09027604e8c27010616a4c6987130e321bf41e486ad027a2fdc0a98c250ea652842f4867515dd02762d4808326060a6404e8b4b02a62e7c19b813d17f2632ca508af0813b0a6404185a9260604f45a38bf7013a054a14cc005184d0276c5a8b98810716a404e809719da245404b8c53012e245414c813f184e332cbcf837127a64d1c47980831196548c66d8c770efe2c5a041d79f0af631dc356875708aa020c66d4299812e2df2041c685082a48940418496812f16a435687571252154c1b88097053225bc3ca931d12ee263c5a38b7916e2147437b8b1f30fe2dac3db8aca8f2b25142d48794928b25bc35685a91252) (q (ReplayFast.packedGroup 6 0x480c3c5808683b314043ab84690e260d1c3cc99f928520764aeb4347829a315a18acc570132382a0a6c13f0eae0eec1e095d709820dfc0a9814d0b32159c09b8bf7036a0e94c519004829b1404aeb92c7029a0d1c0d182ed03961c6cb82831487830f0409f837e87830eec3ae815317522fdcc85921311da20846ae43bb8cfa1d7450e813f013a31041bf85d732162ea437c876111da2084a948bf6872b0b3416043778d5268d21b2c9e918f9067e0cf8bd686ab0e7c1f5434b93d2320a18ec36b090d0a5e34a829685ff0ddc11488ea85eb185440f42dfa9162c6216ec6710de266d420d88a5255a298c3d688c734f20f8459c42db8f32249a160c2d9015d005e2168016857b111422491e0837f455487381bf1d2d06ce09881b2822f04c408b42b985d20d4215bc2cb015d007e00f87c08297007c0a54029803e00a2158c01f0ddd08e600f8238846b007c11a417b803e05ea143c01f11c9099600f882284bf007c2b1424f803e28aa124c01f112101fe00f807e8487007c18e41c9803e0722109c01f0801065600f819483eb007c36e41ed803e34ca0f2c01f0781074600f8cb28367007c68a409f803e027a05fc01f017d069600f88dc8347007c23141a1803e1cba0c6c01f1655053600f8d6a81eb007c6af40cf803e341a05bc01f0485029e00f95588117007c6ab4073803e0ffa032c01f1a91018e00f8d4680c3007c22b404f803e3512019c01f0065013600f80728097007c9789515085a0adc0f5873b0a8a142c39b40498d2a093a012c66f33b5008e34486c880431cb4858401f809a008c025806303da029c05b8773004a01840278021003e012403284f70f42115404582df05c208cc35892390342063467b408b88aa02bc045838f014a4c34a81834a8117022c61489cb059a24d2026c0230096018c0f680a7016e1dcc012804d0092019432786570d1a1e84bf180af057a022a031c9870096270c031802500c24b0434484f8814f26c455a4063816e012c3b9802500c2013c026804900ca13e427b87a108aa018cbf180af01160ae4358923927fa15fc1b289d10366272a045c92512960b1c4b44063816e1dcc3d0802500c213dc27c804b00ca018c04586b105be4c340d280ae81171154027804919f2136c4e889cb01ea31442bf86f90d2a19c4b26406388aa02dc01284dd009e01343548cf90c0227444e580f50c0e2522025c0b7004a0184027804d00920e8402589872a5e4d1c48092f3142a13e427b84550d52181426d86fd32cd012e012804b00c6615c1324063816e0e84011804f009228a464b857f1286033c35289f10d2250dc26d84551569012e0318023016e325c3e3857f099a012c55a92271421018e26680051499012e0128061290e50dc2794023809604f409f80b7004628144e181e51451008e025813d027e02dc0118a05138627e41d082128047029c025802500c2169427980232f19012e02580a70afe02dc3b9806300c2013403281a30116243c0a68917266e23e4980845b123e15bc1c6844f2f1a242a0d1c57f016e052448483a1192e247c0d193471202690448d41a3aa5e527c48284cd1205012e031806102c2068c0b080b70ee6012402581d102920f3c0e741d182c2029c031806100ca022c032806102c2012c03180491b121d6c05b8773004a16c425f84b5207219ac17f86890f41029e05381d1009601241ad41d188ee029e0318061014e07440fa8173034507d6025901683a302dc0e8813d058107461d38906814f0dfc09e89c3027e5f941cc80a7016e28149a38901105e1ebc0268b7f2eea27e44f892f125e62852053d7e5073202dc02580a703a240d405b858713e239fca97978f130d07461cc81e5136666bc1098a51138a07d2053c0b7009a54bca4f897f127613341c78a0d06e21f1c4c883552212281c05381d121a5084e384856c83eb07944fe40b7816e28ba0d3d95d118902de05b802500c2013c010801f009213dc4bb87e50b52055205bc0b700ca069c030802509f213dc3568d1d05b625dc2d487890092018c02581a3322a182c1bf41a7878a0f5207ac7cd01ea0db44e841a593960b2c4ad41a1809a012403282b9058608ccbf140f586f61f3205bca2f254e1d5c012806100ca02dc0d086ad09f24fcc52280f51499068603084f7004902de0128061016e13da0c4c7130e8502de9538a150eae013c02480650d5a1f9450280b7272a286c07ac5970c5e097a05bc04b207100961248a2f009e01241438189171627c40c480250492286c1dd81a1014a01240278287171611a407a80b705610686030806505c22c1405740b783420e542d88161016d062601281f503125ddc5144189850e0eec1248a1b0eba19c455a82f513e2069435882dd0afe0e642fe877b034e0dc41098461027a06246284287804a0a1c50d43bb804a286c07a804f00920bd44f8845f2ec2257a0fac02514360124030804f009a019417080af124a0b3444f81f512710e56027804922363a720d9c061009a012403282e1015e0ae40d9839906f60f5a16ec04f00922004bb04249804a0bd41ca824900c60184027804900ca058416e808a85eb00940fa425f809e0134025825e84930bd41ea895f254e285417a89a104920134a6542f593424a9c1e282f5147a25a40ef804d00963f7a17ac3c5050f03d44af4249890209241d189a88493) (ReplayFast.packedGroup 6 0xd601a8d2500be364401f8de300fa07e4134403580be37f401a8d3f0073060c97f40359b22356c07f811d02c21d7c24d84a328da37ea00ac05f1b2200fc6f18dfd046216ec2dc81310072381410e84ab014e34fc07780431a4a00d403b8065023203ec00a8d5a80cb16e428d85330a6e380c6fd82b30faa5bda01cc13101c208c42dd85b90416111c01c8daf042a013405880ef1a7e349402180352b6201dc13787a701f6046201cc20b007209bc050405f807e378c2db85b500be38040d28065054a381457082151b7a36bc02b94c502f205dc6ad8df51a7e0bf414987f080af00e42db85b504da09bc02b885280bf03cc096803f1bc637f411885bb0b6e111412e804d1b7a07dc10e8215008a38146d7834f007222bc44a889300be1efc4b280d703c6349469f828500fa05dc062403f8436115c01f446188e2364222bc0ef1a4a03a469f80f31b2237f46ad8d691c06344c0c38974885b05849bc440b81ee00fa1c7c5bb0b6a0bf40e0434f8b6e16d4392820b0892188a155c5b90b6a102a152c20f00c909be29b8dfb008e08c4136843d10a909b62dc85b70a3614dc6fd843d084109a61ee8df4846308c46c881211ab508c62388d7a83c30eb41d28c2c831b181c31d40b5a94209a405a8c9b18ee09b45ea81e10462063437b8cda83c302d41368bd5071e528427887a103c109b605a8c77027a314c64d82690f8a528437c95d111ce481c1188cef330e58b46134231b1522bb465b941f199502d6162813d04d208c43e2826d18d21a5c13788ef116a02d435f426f812a2b6a05ac0b518d2138434b813d186a27644ee82310f8a05845ff839b069e20e430a8ada84db0b1409e826904621f14a50816104da27ac61d89ef04de23bc47388f3116a4c2491b883f054a02d427282ab069e0e6c604434f87d20fb409386472e210aae34a869308663264c5483c915da3654644869d191d0a9635f864526763022137c0950e5109b6162869709be4c6413788c50af61eb404a8005027e2f2a134c13d294213c41628c7b19da315cca28c9f263219cc3a98697089a231c46288c310b609b47118269068a0dac1a781e107924702136cced18f61e843d2871331522bb4c558cbb199e15fc27e89190832106c0028ce717b251c466f8aa5185509a616294a119da4c64461885b027a315c0b08285048e46b4136842d01520aac46491c10afe0e84abb8cf483c304f4a508161058a07848d6823118f633b467a8c9f26321a5446192072c5a30aa118d4a132160dc42eb41e1850a091c1628e6b08662f74ca299870f8a0dc4413919f04620a94155910d1e42234c06b8e8d015a09a43e890d70fea1ffc0f096a92a7910b674e88d31e6d0a0e141858f083617b2200d34d28521a2c58943ff8d2658821f5c0e10942000a1edc6f507420cdc4f343d7874208a41b7992c87ab0ed422985892a0a1b4c36386cd0daa60c21e0c6ad1a390eee41287dc84a70f6c129434787360ca4c4a431581fa15c200ac0152d210a762c2965083b3059478e41b58d2e22e20d6c50505e605f20a6c38d2f1904e622a8c28818f162c1bf40c1b2d20ee40d640bb88aa49b43354087827202ec357875718ae1e640a98c5301821e0406394a1000a021c57a8ba913ee313c3418d20818f02ec234813918ae03043c0857f0f32054c62986af315216a46208c3b1cd652840028703089a031c57a8ba9114e237cd0b89f718a2181c52b8c4e81831e640a98c5317ee03040a683c91b2a52840028c5115ea27d45d4414d98821e640a981b518a60dfc04c800518924bfc1a18585200104e63ab8139188262a438d837f17ee0534378808718922ab447688211a020b8c666414d8272166c62041398eba04e40a9808718920764a108581010630ea09cc13906fe314c0a68087189105363ae8741000a642a09ccc530e2619f43ae86af08d20f246f380833156312414e8c3b0afe2334c9b89d718a102ee0a687132c0e0dfc05d941518821abc0a6942d01761674624813918a62fdc6278d61000a2ea209cc6af029a50b405d859d282a1c4c3c883990afe581c3ab8139068e1d0c2e98d2082730dfc18a8607027231446208c490e261d4427e8c5307820eec5fb43c1b46e50a462b43bb8d26222c44488b52c16535496e999f17510d1e0098c52862b1c4c3a194530e960c5209cc7130c4a04e43a19453062b004c5418c4318c2312c57b837d0e8102ee043814d062a314435787130f22581ca16875708d216b429784ff27da157c05d91d9339a5a8a18ac6af029a50b438987912c0e1d5c2f283150b5a13fc9f6855f0176152c94296a2862b0c5435798eb18810c560a687132c0e146c2f287130eae35cc21a8c3b0836408a0a6c14d18ae054ca50942933f22bd46278ba913ee314a0a6c75d010e31240a9831518ae30ec378941f02990c560a98c571892020c0a681d98de267541bf414d83b205343b78c5683b33104c7a98a9029a315c1c98105820a34a20a6c1530eba11a43788c41315263d4a0a829d18920dfc61d942311ce4c24d2240c78ce622d448e86313099021e234814d062a076462b85992942021c1c98eff2bad021e2cc80870f021d5c280817d143a04fc6b98ac3068614042898c5d0026566c5418c27194e031cc524087a942166450e8501027e1abc3ab94290a26145c96985672b3e566c29697533186))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2c2389081000e46bc0948035008e46d40018f21005a00344594003800600e2008c00708e2420407080d901a646b47468f21213a122428c40078142000e00b851908e2420400b91af0a3600d40018469000e46b4244815e800f04a40708d1a8007000c8d3854308e2420400b91af0252146c7068cfd002246b4222855710f621f43ec87eb088a11c484080e102523e2cbc88b59000e0584a2580648023000c8d383f508e2420400b91af0252011c8da958f1e420fcc02391b508e24204016837f1e42034c00191a70a86146c01a937b0ff602cc2ca82850ee6061413288e8800711c48408017235e04a4023851b006a106421d855710f221ec42587c3021210748d18011008646b401e800312a2054a01ed08108d2122413d8e8c8007010c8d6851b002e46bc21d803508e24204094855710f2212c20e83f10212468c211887f007a000c06f80d901a644ec746803f1e4100f60fb8617007a102c8db80af2d82080486b40438a3600d400b91af087611c48408129008e46d42ab88791096108c2f2887f10a2106493c8e0d01c20fac27581f70c2646dc5478632802f11c4840805308e2420400b91ad01c2016429b91a70a72146c706804319fa060c9c54043806a11c48408047236a3c8401687d30fda22ca00bc55f026211c4840804700aa010c06f80d901a6017489d8e8d1e42005c07a803f236e00540ea405588e2014c84040438a6e469c28d80550262010a02cc537234e14e4098851b1c1a016402d8439086e46b48d1814f0202010c9c5405588e2420402391b506fe64240b3919f167e1022021c161006a11c4840819d0fce1fb49bd81850306467c79087d3016610f414791b701ea44ea01ac0350086126c02391b501fe060c79084a5235a01b408c4043a5fe00d624d84712102011c8da803506fe64240b3919f0196102201ac49b008e13fc02a803529062b8a01ac11102c2146c238908100aa46bc01a8057235900d60b0849b08e2420402391b500ba010c9bc91a7089200d421891b70bee03d40c28183027a2a348cf405580aa060c790405f983631241d98cd080bb383406f80d901a644ec7468f21213a3724241848b055d015e070844526f1015602391b5093612a474191a6808f11c402f8cb9008d014e0908f8a808f011c8d3805f210201748ba81272db246bc02b805509960644b4e87cf2ade468c8d68e8d00ee014c4344055808e469cb6c91af00ae420402e805500ed011eb6c91af08764204023805f00ba32e403bcf8b00ca46ba038c247072900f68ba820300790196840803722ea0f9c89d8129081a45d40fe8203221a435c0d5927f0c7d00f601e90d680bf017c299853f234e420402e91751f1646bc21d90810252146c03b405f8a6646bc29f91a70876420428d805d085a513202ec0e101b2034c8d68e8d2ce23c8202bc445006a56148d6404388760cf201fc7fd01ca38341308271096e13ca01ed1751c1a07f4103820b221a44ec8db975d2bba0aa201ac43b0882469c1fa91a2802b1a1420a965f26ae115424b932701e218cc02685650a3100066bd8471002a061c70181831a7e00046fc80351c0211046c882310556210c3f488b2806b04c47b180011bf216e42db85b50a3614dc6fd84371099005600a908f1c0100560008df904621104155884310f6155c28d92fe800300f46ad8037002a373c0008dfd01c608c4238944d211e4bfc6c88de31c02146c1038445006a220443f87f911261f24991838f069e37ec0228daf1c0a36f40d59708807b00546e78471030a015c6c8400188c200047008d130982356c01e8dfb002a373c06f80011c0208c40b0819d0fce212c09885b90b6e5a7c07d81192db2060c28d8e031a7e12a4212403d800238040988d13135a14dc01e8103020214aa000c0151b9e11c46c8807d00024e7c097805e800300047028449002a373c1048161007e11c46c880df00e237ec1fa805d022201340758d3f00860e4202ec2312e2a34fc0219710800311c46c880151b9e344c02e80011b7a01946fd807d00e2081c1008de31b5e04bc2fa8d2d1a7501f601b8d5a80e3011c06f82310b7216dc3d5884b0842147c701819300ad01961fa97432b5e01c2000c1fb000101760b080151b9e11c46c880df0462344c02e843b1bf60fd4ba195af00e236f403287bf274501c6b8485f70362501433540658b7616dc038403f802a373c2388d91007e0194702821f00bd01c60f1828b051a37d40c78d3e80cb07dc22480011b7a084402fc3e71bc500060b080df0462000469f818f00af0f7c6fa4001808a16ec2db828d03c61efc3ff87ab0fa20004056403f80e24e7a00ac015007e378c02f8d91025a359407a81f7042a38146d780571c020d3c45887f3071e356a02bc12d1a26015c08c94970f96382202fc015032e42240af405781ee04c40d980f504ba07dc10a8e051b7a015c6d7403f8436102a01ac2310aad00566fe803f1bc6017c00a8e01088a00d428d80651b2237f4700844501c238046c882310b7216dc2ab937910f20584425939f084201c46fd83dd1bda37d47018d6702ca34fa03bc0370aae4e6c43d887f000e1f649918333021d019628d8e0101f64e6c6ad403581fe00d469f80431ab600dc02f8d911bfa0054700844501c200fc6f18231023a0584c1182311a2621143dc8e05040607f46d782a91b79) (q (ReplayFast.packedGroup 6 0x35dc20d9176833b0b3433a9829036a309207ecb7116be2df45b58b5b10ba2dea07dc0f9010a0584a50813f127a25045868b17316a2b2cc548b0b033a2bba03ed225082201f207cc08502c21bd40e186ff066e03e4173836d14a60e84b118641102a20dc18283e901fa24fa07cd4a101f207dc07d81c281f31c8499280f90386082423a820706f22fdc249954d0d065072104c1c332222d4419b80f9010a08245fb956905ca02fc628869b16b908260e18bf705ca0e9caa688fb10426232103c1c332222d4419b80f9010a3124af28c51041202fc2ad820717ed08260e180f918922fdcc80820786f2259c3ba41c38e424c9426740f9827e021639080f90a02021428982f7066e050c0a48343079e19949c58ff881f303e439080850f4503e6103836b010a0dfc39082f729424c94a1481e301f2338458e89f7038503e61bf9419075a313c07c8c52840f6744042c72105ee528404298bf162e0de4103838d13b61dc4bc6952b19b6193c63b867919c60d0c38c87a92191081e04294a1162e0de41bf8c5305ce0e7c9e4880319b620ac34197e1184d02161038085041207f4aeb94bb0a261464abe850304161e24a148416841716b4356838d0eaa65643b48d20841307f41038626810b081c0fe808502b2189a042c0850d0602660fe823e810b02640fe94a106fe1d543b8934d071a2664abe82491a420214357878731aa0b64099420783fa52841bf87550d12575cbc693f3071a081c0ac89992afa0924690808d010a1abc3568787156663540994207af1a0e340fe93f32bae1a243aa87810f0a3482101c4ff0a2607f660080090edd07ee1b68354826304c47d841f98e0206d20fbc721264907c61d0960483d705245a841e3998e054ca508b0d13ee332a0c3c751030d070e0a98c63073e2fac5948cff2792318a0d5c3a101a903e60d589ed01f1070616c81c3015d06f616c82b6836b183c1ff41b3b26623120d4c40309ba579caf886c082570e8434a956d0eee58441f683e91186114c32381270d7a1afc30d886a804711ac01189e881f32c4c07c86f30c3217440d983ad0bf6574cae6931513a623f447c82d1059e0cdc9d5922115b224ac2e6812b0ff208bc0de81a906a106ce52c83db14b906c6cd2961b03d635ba0d6c1c104a106ae16689f70c32574c14b83ad14d9069617286f50ea21c1427e8b0f103e116c2be88ce83430ed420d80ab1e45067e1cf97a482d70ba41d284fd0b0a543c3f1816a80331abca788018821718b438c810a833b1bd41b6870506620e6c27e833a832745c43c4916c8323021c5a8418f85da071cbd6418785d20ec427e923b053a13f4cb8418396ca2e240bcc453083616046f5965082ef197c0f7969b04f905c6193836b07c6074a071ca7906622a6a02dc0e300b5057e35792b282af074cc0383d907be4472099c1f1026605a40b38ede82673c2c0b190648263321c7654021ad1e5d6c010412f8de61c14d2d4129a9de23845b341238e2a180a090c13702e1046639e9886821319cc22681b48207486cafb82588203054c07dcaef335e2bd207bc6b11a2d03be0ad836881cf520405283fc81cb083406b82b5038a32c410484490989038e4908efd05163c2a06dd78d082d034eb318c308077055c010c149027a039411b82792c66528458a80cb0076034c06d827504961e84071802081cb5284065803b0f4214f2071d5e32dea135a06dd90301b61e8400180e7015d036e3ad96cd0e7e1ce42ec8d2f06d205f41cc84fb09e211cc1fb8c7118d6533c5398c8281a7034c06d8133001607441a040db846e58cc13c80d32d9a0da401d80cb09b239b403f40d38076032ca5087a1152500ee06994af04f258ccd1980cb046e52843ce80af00060394370836901a62c5413a824b2c6609e41f08e890f3a02bc06d800307c23e1454a817301c64a04456847107a6048ccd4953f231e00ec8c199cd09a2578cabe403b888600ea073c3e123210396b1982790496034ca579281021618b406594a101ca1e74071800281cb09e4b19824b01a652bc940810b0196528424680e5015b0dec05640d384f2002c06594a10f3a034c073871d296e052409e80ee81a758cc11b8b150196002c13c96cd06d2136406980e681df39dc01040e78eb60d0c0f2830a81a71c7cb838547339a1442065c0d30dbe1c4c38d80cb292e144a072c19f160d038e07380ae8197034c389824b01961c6c92c8783078e4c440718d0f1a960dfa071c0d30496032c3c18a9481a7092ca50878f0f4a092c3c780d30eb6032c1b18d41078e057c92581e515e5035e4278f4281a7092c06583630626092c11b82792c6609d4a508b1501960d8c1e393112bfa1d6c0af847114862214b8f814909ae035c3c78a8f01a61d240a784bd184e16fc1fb8c7f176631c46b08c6c81af18844c5902681a71cec3f0851881976484a4a40c59956328cbcf8c0a816716d437d82e50ab102c61268f2a815b1e6c00140a7882a1a1496d80a18be6125a03ed66900b9003e22a9357244a09cc00786a9002901de16c833880cb0e5c573800280bb10bc302405ba21e450c1468f2680b31d4c6e940558b120cfa029c75b1649011e22a866280871bcc954403f8eba642a01ec03106ed00e63ab84f4806b10ec15e402d8eb606b200bc1a1005100461e282a0801b15940264007828a00ca001d0110022) (ReplayFast.packedGroup 6 0xe940438bf081275ce41cc801b01260dfc1cf83ad01f203f42e187712f1a398c219864f0cae13c4bf9814915fa317c1bc84c281fb02141cf83a502922fea07cc149175103762e1866481270dfc1cf83a903d501fe0f0837e808b109c613401b808a052400d8ba9008a05242eb40458b3e48a40228a1d29420dfc58b8aef163a2c2c1748aff11fe1a5413b4045943a48a400d8045004600145ed4045803648a42cf837f073e0dbc0a4804517d60e4c1e78d6d200d0116914859f06fe01142c88cb6808b0dbc07c8c268037167c1bf80cf02920bdc07e814929420114629801b162e065c1cf82e7045269a491b883703f60ca4613401b819e024c914804508be0db4173839f00360d2c344807f045269a441693ab1012040c66d407fa942011458b401b873e0db406e80cf012648a40a4859f008a1d5400d819d1a121da403f8117079e401a0cec39f05ce0db4a5083d114ca0d4441693ab1012336c58b8a172436096423c908a80370e7c173836d29420bdc111801b06a220b49d5880919b62c5c1b68a17243609640dd8479209503760678093029252842cf804528521dbc1b58c5306fe33bc58b8cdb01ba067436f830681bb33bc58b81ab19b5033e0428152808b28742cf9229008a033c0a494a1010a0bdc06e8153163a067c07e8ce081bb033ca508a61045202140a982e706da052417b80fd0bc22ada067d4a100460b9c1b6837f1616164432940938f322882022c1490b3e024c0228085035a05245a882cb29420b64057879918b101165a886990596528416c82f70eba1dcc1d583d1015e1e8c0678379008a44bc18e8e2511fa6932049c0dd02925284042809315fa2be43cc859d285d024e0a48085012606b650e8c64812706d404940dd829203740c6d7a317ed03760a480cfa9422bd2049c14918b1023e1cc90af2ec60f74bff918e80e303344714045819e06b402280dd03e20a140388d2b0ed231d436497e8808b07c4067836b035a011438586d1050a01c411283ab01ba1da4047882d34d207da047c0450dfa024c11283ab0cea1a543a78809116a653c16482572572112c354808f09ba654a022c3ab0d2a4aec55f88fd008a202412a809307560b3433a8695257610a4543920511fa187430d8127101222d412b8a6b25710376067836b03e234ac34a80dd185e5e8ccc18be7070a314206ec28500e21e941b5809307561a5438a80dd031a1aa4c1c88fd2c5a260495e418d81260eac2da82cd0cea1a543a78c0d2f465f3438599831a6e2ef447e88fb08522afc61f831b1a06202427d85c71141037614280710f4a0dac1d582cd0cea0634606870b1a6e037421441ad819e0dac0f880931a560eac2da82cd0d2a1d3c23581ad11fa58b495e870903ee30bc6068c19031b4bc40c6951483ef0e345fb41ad844a20246db8256819f07c4049828500e2089469585b50cea1a543b981ad0f46033c4fd92b90c0e07dc0fc846b040e54545b18c512f465f345e988fd05d6362c5a78cc8840f11ac33a869518120e1cbd197cd177223f41758d8b169e323a0fcc1f1019e07dc4fd8607012607e4a8a978d18d107e60f88d2b2f1a31d20fbc1f70756081c0fc8900840f1a54b168dc5257907e64fd8607050a01c43b987a301260eac40587b1268e5e8446081dd0a82264cbfb8c3b1772197c175989f06d107de69583ab0b6a19d434a8ae51e5e23f447c9215101248840fb97a10a8206e4628828117a507de3c6978d13d1033e1d588c3101a23040ee9207257a1c2436286952c5a07c446288052f425aac4638849050a01c43b987a3012619d406781f71811033e1d588c3240e4af437e86952c5a07c446288052f425aac69582850ee62b946288b9d313e033a0fbc99325e2181c39e8b9517e617341758310835b0a145098070812708941d585b50cea1a543a78093316623144618345240e2034d2084a7347d024e11283ab0b6a19d434a874f012623f4d20849d094a0d1440792408127089440892c9093e68fa03cc675059a1c2c1d384290d2a5f3447e88b52572111c480883f11f6208440497a306fa5df403c8d811a6e0fb4365822b044e0cbc19680e1064a1ed43e187f3012606b20f8cc232f4600145e841e3859a0a5c0f8802301bb181c1938d8480f30b3433a86950e9e2a1469b97cd0e160e9c19788fd11f65e5440488b510421b1c3658d812fb64ae419280dd1b6e01e4906957e83870ca414c41b58f32091c17b82cd015e480ca218050833b0b9c1dc835281fb1a0c9a694a10eaa14040a195d70e621cec23692b681f30eccbc4922311450216042813d066e03ec07c82f7010a1bd462994a1003a2bd461d82cd0cea27dc34b81f9189e3144353871914ae181cb0f8bf681f70cdc07c808501f6091c07e98a9322a5de49338b4681fb0214390813f066e03ec1b982e70ea61bd407e93f3033a070c0f181d5036a201c166867503f233620e1d22526ae10542638518833b03f417b808501f203ec123801d0d4e1c6403e819c81fb0bdc07c80fb048e0dcc11482e70dea03f43538719033a295c303986118261c0cd0b88d924420d5a0cec0850e4204fc19b80fb06e60b9c3a981e3033a06d637a8cb719b61c0c27e94c2833b03ec4fb9829184503f607c808501f6091c00e82f70e4210d409f833704521d4c1a686f5319603f41e483430d8606746718c9b196e))) (q (ReplayFast.packedGroup 6 0x37e0078bce81bb003c60240db801e2b4a06ac00f1621033e0078b1a8193003c34740c1801e2e1205ecd7f2dde06da04cc0df00f648f2042c2f30065020e39f95d680ff003c3d0407b888e112403d4077801e63e2032cd8d039d01460028023801e019200ec00f0105006e00787a100ed003e00d800f29422c5a00dc01d010a054c4e3801a803b5284007892e8037007400794a11615003e00e800f0036014400280231989014600e800f003601fc028409397be054203fc0c917b5014665e8023138e0302011c9c933f1006e00e801b004613fc38d805130ae001405e978f137e340c62d89c718ce2fe43368403339a5194198865080a3007400d80230212054c042820317a9008e01181090046037402889db03fa0e342f34023b0ae00141c98c430b860bacc19809880370074011801b00fe615c4df8099292e08fa03fc0cf178101460a980851789006e1a684ff0e360144c2b83932f1e26fc2898c670c9e673406d801b0b4e171466e96b88037006c2bc4051803a008c1a6801b020a054c04294a13152024c9338b9880471c8405e89c70e261e6414483992852008c1668051064e2f0440c8cb4804703f45e2400f801e1dcc00e802307260f0c65b40238ee6008c03f89c7196d01fe992819680470e845ea8c9d10562084613870b2a41003e00e800500fe003c011808503c6054a03fc0050ee64c944e38bc12f46304a011c0050ee601fa007c77300460b3433a801b0eaa2ea45e5898504520dbc235961108a604ac5d88bb917a2003cbc640c1a64a030205ec3930b86054a04cd4a1072626fc6a7959b047d01fea508c5915ea2ea40c68c528047528405e401d8a36006c0ab801d0726615c00285c306ca332c677844f0b06309caa688f908b6594200ec1570a36528400d801d004601fc58e8af5161a2c5c0a6853b06c901fe0118157003a05c400d837900fe332c6298cef0ea213f41c689db0e12000466d8103184d01fe0ab817106f2008c00e851b00360b3433a807f01321c2434a92bd085223f448093ab101222d441f8d8125720fa41f6833501c2035462489c12ad213f4906853b10ce14c4c4540d5859a0de44ed814d03e20d940dd9a09243502661bc801b19a231643a884fd071a276c0008ce1185a1c44081407f803a05c404c8c59027a01fa04cd7a3075a0dfc09e8bf68047055c00e83bd02ae00740b894a10036008c58b8ccb19de2dfcb00402382ae05c400e851b0132008c064409985ce528400d8b1d06b22c3200ec17129421c4c3cc85c327e64d34a14828906d6193c3368399285a15fc084819f06fe007416d80d50132336a06ad4a1003616d406a8b0915962c3458b8aef08a61a5c287419f8e261e6414483990b860daca1494a10036067c2008b0d1ac22bba084c5c3071a1e64a1493f32942314c0848c4f03fa0a6a0cfc01b045203546638e3918e505c65ea817103fa1e649f99429047d05c600d8bcb17aa528456f851b17b6008c5d4814d0a762ec20abc153010a52840ab800515be05c41c6819730522e620b8c153010a055c002978d2e7264745e88171113a269c5cc417182a6021400d8bcb1762113ca508adf1112231cd098bb9003a0a741bf415782a61c0c04294a100362f54665839330ae5e3c4df875109fa647463b866d19b6113c0ab88890ae616042c28c9b003a0dfa0abc1530de616d4a5088d105c60c5c6ec92750c0e60d40ea41038df6206a07dc1d302ae05c41ee83e7225d03e61e3949481bb2e940428c44803704fc00d40c999de0b340e18c2c81832ebc0428c648127033c35a401b8192024cc7b96410d1203e4aeb87710d12528400d959f2b3614049f98517082a103cba584f703b6056c2ee40938192006c344877102b618d426e8149294203e404980c117b633bc62c8b1d19421a5c06e40c18192006c344877102b618d426e8149294203e41bf998701f6040c6298b171936164c06040fb97522b7c3648bd481930524a5080f901f603245ea8ba917622b7c2358bda819303ec0a494a10036032458b8c7719de314c1eb8c9a8193006c04994a10292032407d810318b231f458e8ca12c0255ecd09410382920dfc049801b0d2a040c95c88c3240e5aacd0c8c3a82070524a508af516062bba07dc0f9020603ec0a9808517a903ee081814901f203ec0cbc153010a2ea207dc10301f2024c00d8753032e0dbc11482cd0cea054c07d8bb917621a5c98c844d0365065e08194a101f2065a0ced1f30f1246f20cbc15301f62b7a081c149294203e40498799327e040c08bc0132bad04265d48c35189e2bd49de81908207314c3cc9429162e2f5407ec7130f32035466d40c98292528407c8093003664f473586d901fa0214173960102a648dc06487990e2650a4715830d19b50326a50801b0db2024c07c993d029239ac04281530866271cb00934712021bac4f49a410192549464540f981f20e4ccdb40f981f26a1400d80f9138e16ca07ece6b06de1b6207cc0f90f3267e207cc0f9137e0e4ca50971f296e0c6207cc59929420e4cc2b855d2bad03760d392b881270374332839901261e6438982888127024c1c9837f01ba0e7c1d28b93010a2fea06ec38d0127024c0a480dc8127024cbc69a85137e0524a50801b01f2188432c884101fa021c53f40fd8ea60e6c1148c27184629f453b810914e903e60a4839f110e) (q (ReplayFast.packedGroup 6 0x1c6c10d814b04d24bb40b7414b843615d4011403f961a00fc0a4814b002e2bbc1e58acb06fe2bd411693d312b220b40a988110e26649cc8a94cd1611052e00b80670a0e166438d94bd051250ac577839915ea2c04174867d2bea068c08ec40515bd019e1bf8b0b15de019c2ba8ade80cf54a440f87ad1dca2c5a01fc13f1619005e1bd8017007e0acc5d8403f86fa00fc2ba8066818f15ec586403f807e0744033c67d00ce031c00b82ad007e0dec1b58bd7057a1bc4a1188e7240e2f6c5e586ff23d248b4c9197cb17822ee4599814b06fd031e063819d04a9031e00b837b018e04745d88067007e010c128857f06f62f5c37882ad002e0af4a1188e726124ddc5e5411d80ce031c538839900ce0dec0638bd70de20ab400b82bd038e047436786d7039a508c476882106422e620e6c37b002e2ec208ec06706f62f5c37880170239071e1bd80c7055a2f2a08ecda31761031e01f804303ca340a00bc03f06d6031c08e823729161a340a08017117a0514985865d039a071c019825b0086363c68183f92cb1047615780c7818e00fa033c2b3007e019c063c02904a9019e15982ad007e0dec09e811d057a0b04063806705722eca160c37b055a0acc5e542bd976215ec5e5411d8566047215cc56b17a90aa62b093ec84b70baca4582a933e104761bd811d17b5067601f804306fa340c0f28574823b00fc09e82b304aa00fc0a0819d138e04720cec36b06f600fc159814100520ab45e5837f17320e9415c8bb10af6010c010857f033a695c3f7908d07c6629412d4021a62200841ad42b997320dfc02188852956067498882b5b47200ea0cecbb10af615fc0ce993d0b462f04d1b99d51112405c3c4960a833b06748fa42b3807e0744157c37d0ae90ab60a4803e84b72b24857403f807e0dc4629403f800a00fa129c3cb2df1092e002802883fb000c80387892019077e90f88ef11da239c4048817246e094cb0041d985b205ba0d0d1b120f65a3c0ec418382c24e7c8034179875e251c15c416d937a31420a6c18316d9043655c81791531038e6258caf15462dd464881a119a501ee0718aa280330064125400b8712522c00580d2806b043403d803523dd04a6099837e81c732bc5ba8c910506334a021c0430aa255f2062ca712009010e0a6812f0e26054c06286fd0086073c19883a516ce04a443b86cb3339010e062812f0b0a1c4c0a987190dfa1bc4a108129184a2ffc0b685eb0086181c071416d818a1c4c0a9812f0b0a5084378812917fe1c6461284fd0dfa236446b87ad10da096c2908aef08360f04604414d8e3205340a48cc8829b05b40a68a1d03e10536097871302a6031437e86f103fa0cc41d2814d29de235c40e832303be2874c6e8bca83fb287460d416d8e26054c062816d039e302416e8c2682db05b415681fc82db0314097871302a61bf40f8818d0b1e0a0c20d8ce502e2149410a86af078a08f4439946b02da11340cb42ad825e0e9438981530662031437e86f10e56235c40e886d064662340ef86d70a46636c6ac41fd8dfa03143898153025e05340a48bca829b244c907412f827a0dfa071d3571845031638d80c5161604f437080e30f065472071c71302a61c6c6098331018a2c2c38c837f074a0b7c1e28b6b196e0cc4563812f029a32fcbc08ceb1785031609e82af0e261c6c07180c5064e668c56b40c58e36067c38c87130e3607f460b8cc116de0e941638225018907f638d86f103fa2d0c1d482ac83fb1bc438d930516d5038e0fe8a7914ce2a6c0718aba855f1c4c38d86e1078a63141c2813d06862b5c97f871b18260dfc1d28ff8855b51fc1be82c7279d0a0e0ef869f05050aae079958a8553005c156930c84a708a433f837b04a60c0a152c2e530f1031606286cb26090a8e70f80130309087610e800280ef01dc0d341859996248c65b416fb22a02ba088c22b0581039e34b93ab116a173435d98690372137416280e681eb10ac8ec408f99b62c5c62a81f680af058481c808f02de1c5c3a380570e86044407a80af215e13641ef91c280af42bc8fd851b00ae47d20b7c16f2071023e81c808f030a470a047c11102de023a007c00f16c907260e581c882f7152c0bd85ac818b1a7c38797c0801f003c06240ad801e02b2150c00f1b810a6e00789888533003c1dd4097801e025a14bc00f0ef90a3600789a28513003c24a4281801e335a13dc00f15d909de0078a9084e7003c6824271801e2d5a137c00f328909b6007990a84d3003c15140d1801e0342132c00f12f9098600790aa84b3003cd2e4257801e698212ac00f320d09460079930849b003c640423f801e2fb2118c00f171d08be00793f48457003c5934227801e4fea111c00f27d1087e0079384843b003c3cf421b801e1e9210ac00f19bd08460078bfc8417003c6104209801e3062103c00f16ed080e0078b3c83fb003c54e41fb801e30fa0fcc00f177907de0078cec83e3003c66741eb801e289a0f1c00f144507860078c4683b7003c5d641d5801e31320e9c00f19a9073e0078c2a8387003c5ec41b7801e339a0dac00f19e906ce0078b4c835b003c60641ab801e30ca0d3c00f18ad067e0078cba832f003c63d418d801e327a0b8c00f1701055e0078b90829b003c661412b801e3432084c00f1925041600783968207003c5d040fd801e2fba070c00f1791) (ReplayFast.packedGroup 6 0x53c05580cd1e2d053e0c6986b177103d612d802881e30a140de40d3a916034a05bc0170489028e00b92f4811f0af40e1407d8de20a6a036c50901e901861e2815e80b7005c35b4053802e3462026c11d31e9012e1b68346808b1c5c025401d808609a200ac04518a6005402680f1003a05840fb875b05d60e14cd18349062e000cb3681b904361ccc0298a8f09da00b428180b7028a53d401981c900b6028c28c8cff11de100c9d58d7c80b70e64026801d00fa07f42c28cb6802b007400a83a5184d00565ea804d008a07dc37c806111da205c036805b11e620fc4739309113a23bc42c801d00fa314c50c8c2706520b94aae82a524660fa40cc819b0402005463b844f062a1eecc6694ef0b35005600a8029011d01b60fb86f900fa15ec63b8c53002a00a4613952b2ab9018602681f700da1d8202dc1f70df2013403e8c53184e016c0308029155a31da02dc01d11da2084a948cb6808b01f400e834d009a05840fb8c27008a531c9a3806d11e601a402d857b002a31da0a6d6632f0e10ac0a0800681e3309c00e807d0b1603c4a88801511f21eb402dc1f700b6336a078c01d00fa162c0fb9511257e31da075c74d243e1ef447340a380fa07dc9ed8d8301d50076051837f01e262a45be837f027a0dfc078801d18a601f40fb806d1412326a078c37f01e2054c09e848482970e2403f807a81e3271c051c0a306fd03ae641801519fd028e03e81f7196e01b427e80a318ee15ec0758cef0b064f743d788f102a903ae0fb807d014631dc2bd8cb709fa15a400e818527ba1ebc47881f700fa15ec0368154814732dc0fb801519b61bdc09e8c53184e01f458f81f680fb028c6298c2700fa054c4ac81f680fb01f4051c149199501f6629807d196e07dc00b8c2701d61c4c66588db01e20bb417780a3008a07dc0a394c7032a4d1cd478cda81e32f546138711065207dc61382e90146011417a832081d7028c315807d079e029e03f92ff2035028e09f8cca810301fc001407d9996309c0a4807d0102086cca1408180fa04fc50e809c80fb01fc0fb8017000601f41a68e0a80fb33bc0fb848518a6054c70d830917a901b60fb86770f8a005466d406183ee1d844aa801529b5013600b81f6802b027c9ab8015009a489410c841500c201b432e851911761cec00680a30922420c07585c103b101b600a80a680c30054499804d00c219740534061882a2d8403e4015809a48949ab8219082a1a1422a801502964b6c24b94690d52411c372860c809b48940e593570432105434294690a321b94282804f00c24b6c24b80f10102003402688bb24ca01b20a5c77f014d04861c482b4823b010c97640e9a266619489b40b181d202c478f8163233503a683b8ee302d241f2058c1671e3101c6418980905f6035a020c041138e1c4c3c886ad1af24d4408e80af2a5a420c21a8121055603a40388c8916d604f4058839d188101c61bf811b00e1048602089c7002632da08ec041138e32dc02089c70e2635e41658b6a81d303a4ac54041a6a2010467189c700261c4ca3d9351008206dc67189c700261c4c3c886ad023a19740a59725024268ac445414b938e4d4402087130f221ab464c811d1af20dfc05583a91e5622fc80d412199323324c9b82a10e8e029ca248742808304744e387130f221ab434894e50afe35e49a8804103ee0634009841b024246ec0c4860711ee22ac9568863118e1f5c067814d0d7a18f4258829302950536356864f05160a3c88a8f33149205da09bc609042904864e387130f221ab49a884348083271c38987910d5a4d4421a8137023a1c4c3c886ad0082326c002816e80830104a72857f026e1c3420d88f7115621d428984fb0a4d010609b811d138e1c4c3c886ad1af24d440098c9b083646ec8f6812126da01040a5d973222904de08e89c70e261e4435693510c0e053420d84352376052c3a280130eae1c4c35684350c9e04dc0209115053e07bc0a785e321d617248e7404185160a4c05780411e6505be1808bb882ab005c3b2414d8c0e326c0098188823b271c08e80130e2635e43c8864f0cba05c49a88b7b0d5a2d7c0a588f7114a226ca72857f083622ac431891916b61a4433892ad118e1aec26e814d014e2de20a6c6f72ffa57520a5c607031104763898d7916f904360cf818d050606da077ce1f0b564642072c6f703760bfa071c13d0045031e06380ce81430e14579408d843602ba03dc0170005016e00b93da801f005cd3c400ba90e681c35787132d6a03343488757020e365459d808d09ba4d4c841806d24de028420a974f250a18bc0058013054607cc613805b029a01ea005cb3b0236033444b823b290e04a43a4800b06820bdc00280e501c60434007400b80166452050c7132d6a3654d038757020e023432e864f0141023632e864f091e521c32f864f250a55d4046815503ea0bc4077400f801e30f2063c0c7160104061c2800280cf04741bf8067163a005c0a5816f043a0e14080416f89fe1c5c2af8d032bae2bd4a0c8b0c82972c7456f863715dd0476033875706fe052c54782e302de005c58b8af50ce200141cf811c82df0dfc57783a50e3613fc681801702de5ab427383c501f6480c0c140fb85120f140af953f2eca2bcc07d416f802e0dfc0a58aef074a1d5c54782d902de64541b1912e82df1c6c27f84e68297)))) (q (q (ReplayFast.packedGroup 6 0x4541c49a3900725d6c0b8807b002e1e24418400b8042001c02782d8800f0f140038389027a008400e802124064d2c08e821b001600541e2800718020dac357814900861d6c00880350caa00ec286802c8077005400580210292047410d83c5000e0dac6009203267a4d2c0088043006a195414485ad047a1abc161820f01560b840508748806b1d6c376811b051216b411e83c51852260c03998db017a0dfc0988065011e0ca401a401182920a242d680212406047410d800b002a0f140038c0100861d6c6819443005a00440648c2901ee11740be802f85e20212008c0430eb636d44a68010805b00bc3a440218292008409783c5000e0e24016800b002a00ec03082cd25fe2bbc06383a5202d00ee016802105120f140368021025e0f14016800b2d5a4bfc7f78035074a3f9201acbff183615ec0e74021805a0dfc01a8389000e00e400580d1005a00840018789019604840d04021806a0e240038039001603440168047007615fc090802109b2184201dc389000e050401690ad007652ac3c49038808f00e400580d1006a0f941c48007005a02bc3c4837f22c6032c090968f20c6059478440358072002c016801500de03440b8837f168e2b2c00b83a5226a00ac1c28b32805b0584097400b802a002c10d811d04960b64c6a808c80170524005813d00e25ab435692ff002a004c1e280070512010cc6d8d1d047a04e434297f309361c84234875b002a00b40ac835f02b60514106851911060ac40238a3504820244a0781e70c3e02ec03a803500c60c7c274886710ca21f43e18f2d037e40c435c9085040a4302038c00b0d5a347409e803906fe00540028171168e2b2c59983a50055002e0058071025e058401c80150eb6092c00282d931aa0d740668363151e49642d681c526a609540748b5e801704bc0b080610b5a002a038c3c5051204f4036c5ad00c3013c030801d938e0072031c067019d018603080630239018609e806d2df20184278804f00721b8c03786e9011a010404180d122b501b609e804f2e3e687c4e3821b011a04740374061808601843c88063938e086a030d6f9009e1abc16c865d0c9e001c1c2815902b604f4cc6897300de2bcc09487850171013e1c480078072010cb31812f02c2001c11b948b292a0bcc0a480710f221e5c027821b0afe022403080a900c616b4c9e80fb28660b4c16a82c3028a097c203803303620a1c036873d025a0a42031c0a9007204bc003948b02921d6c0218071009e1e5c2bf8089292a0bccb3180630c92070c5e58bb1291a2f42055c2a724ee5d82030c039025e001ca458149008601c402787970afe0224bb3933d00c102a60218039025e0524038879104361c843cb857f002a02a40f88c1b13fe280c00b8095074a0ca40c988ed11e6414439e8261104220fc0cc819b233a4664a948b9b07d102a600a8039025e001ca4581490eb6010c038804f0f221e5c2bf808904365254179823702c2598c05481cf074a0ca40a280ab266a16b427880fb04de101c8bc8d6f023102ae2d180630c92067c6b082148153005c37c8095000225b44798bff107e0e941948c9507d231b416296f901f50226599817116e22d6c00b896c80e31abc3568171168e2dc45af801700f60e942c48785233500ae37c9888800f01c4c6282f32cc6001cb318071318a1abc179811d043608f43ad802b0066005425e904308260ac4132407185b204bc0b0803900de01c489783a5168d01c601c8015002e036c1bc8005040501be00a822b059a019a027d663292a0bcc0f64039827a0dfc01c828505b201bca458029267a158409e975b2a5a050408a9a390712010c098882900e2013c06283a90305013e14280ab00de00e416c8389027a013c3c2948b0ac2598ca8e8141043600542d1806300264ac409a4071ad6a0314058406f802a0014142803905b204f4bad80ab0f1268e4a968141022a0e241bf82470ac220c41a6808900e2035c0a78833021d013e0a09663028a00cc0a48043007a05342d64039802a0b2c097816100de00e4027835d015604bc07c804f00de0a143c48161024202a2037c0ab009e1e2407c812f02c20a1403781c506ba5a3c06580a984aa3f8a037c12f02c202ac021875b002a19ec6b9404f825e0584076804f0266182c69392ff273e51340a280ff0086139c05582850086598c0a6803304363854b518413147d013e07c812f02c202ac14280430eb60054054968f028a050406694512df21ab4b5a84cb099201bc009810d2cc6034c0198213009e07d4209826506ce05f2086c145002a1a64aef836106be2c8c57985190cda09243a485d30c0e126435e81dd118620341d4829481db0a14521812f02c202ac021801502920024238814502820564b3193130a32013c0198369081e0fd432f974502f61e5a055c0ed290602ac98e8041078e05541bf81cf167604320aac01500f60e2407840f9800a0052076c015000a02ac1428015056e01041e3952d273e0d740018561200a0b64021801500524cf481680c50b46004c3a340c5b27a005c19481ce815703b400a80ab050a04f41a182cb015e54b408d80c481db005407882eb0086340c0558015050a0e0c0c780f925fe01cc1bf814901da1ab415b875b2ebe09ac3b340ed8b5a033415a80ec829f005c1c040ab802a0014142815d282a00541a1837f14e2) (q (ReplayFast.packedGroup 6 0x13c40c68e0f0d2e278c00280cf046602d415d914100ca1ba4b7785f10e7a047c8df85150131011e0e781a705962b3402a401f839e01b400f81a7008e0dfc04b817107920e6c035404780da007c1bf809704de13c40d38699089e19cc711800504da143a00fc44f034e0ec4388801f030e054c6a6829c808b011c278826f008a01b4339805d00ea01c41bf83cb009a0e940d38e0f21e605c2038c04502e2069c1658071039e01cc9c08257036d01d6226844f021101ce023826f008a13c402e807300da19cc0d3818d02e2073c0f882e9059600142b0826d1baa024a039c5a70eae12f45478be33105017609f83cb2c85013610580750359011e022809704a5011600280713152011c12c85a32df20e64a0a804506fe01b4043821f038606dc02798e50e1e01744154047b152011c2cc804d024a086a023c06d010e62a40e7818d06fe01c40f88073000a0ba41cd844d008e6394415882f10421ebc2b986cf064101d610883d5036501ce2c481f080e3073c194805480db065c038806d18f901c600a8007186a01c402782e906fe0e7c338801700e6519a038c13f00e201dc00788e7246e001c61a800500ea5acc5ad4077800e30d437c800500eb2cc415e895680e301c4039c6f915b501c6c548c6d04f6001c61a8c6f163e2ffa037c3b1202901b600a8d7100de0dfc09e806c80df01b40a4806f348223e43d68005032e3b945d8406f8b1631ba036cbff186a065c07c8e1b176101ae278826f238101960bf8181057d018e03198f7022e0052031ca1d002a018c002993c80c704fc00a826f0ce2001c71b82f706ea018c00588e7246e61740274063802a12f4aeb40618356082c104853b01b9017641083208017002c3b04059873e51ba02ac0050385011e02381c2809f0dfc00a8007039e03e45fb8b99073e19c4024c6f928dd011e5e58055177100ce26e94a3327900c637c8b98805304dc0db401f8b0a13f438182e9030e0ec4a87881f10de1c8a00ec71900b9006607c800d802a0e24003800d015a001c0da8029032e00a4006814902a61bfc34a80070f4619cc0f8844f00320e6495d88fb113a685c37f8141071208dc3ad86070c32183c10a81b70d0e1d2cadd8413011600cc111826f013601241629632803307c437f86f5000e04f41bf822f039e0cac1df81a513ce4714a48819f0c0e183c2d89515054100360e18389043601ea004c0a5003e0024201846f21061242004c031003e0b1400c836b0052013c33780090c0e1f6c0ed80fd0742347c21488c70d8a21242e54009808e007c00482d305aa0034018801d00fe1d0a004c01f003a011c02c8061001215843a240598062007c162801906d600a402780a50d1a181c12794810896606c527805880c3011c00f801d0ac21d2202cc66f0b6a1f6c35e81db040601644614031808e12f4014809f138e144c27d81c31752253c5cc86391781007e00f801d00320dac027866f008e027c052868d00c208cc0f486ab04fa075cad481b90bb600c451685ff0c0e018c20186610b9e212446380650eae3d4c69880fc80cb2a3c67d4063814a11bc2ef8a8f00b9018600f801d00320dac023804f013e029434680610bb6098c03181ff08de125c2ef96650c0a0fec0d7853527d5018e0dc84030cc2080c16580af0012018c03286072fee048c32d8a8f1355019633785cf2be26302031d5a92d9a18a2030c0a500c1007e00e80a5003e018625c89cf081e199c08382348013002403f401f803206e41b58047009e007c25e8519080619840e1401f808e007404f8c8500c2007c03f830e80c33214289801f8aca01fc6bf8744803b00a402380a50d1a1c4c38a801d058a018409f948708b208e4a51801f0286051c67b83cf2ece09f45e386b280c355f402387170e2600a403f801d058a1b6c00c873902b23e2473c8d0b0b5650ea00ec01902b2011c38a8713003200a402780a5048e01fc05782672afa159439c8735048663ec1e6924522223a3c8be9091238e436c09380d90c3633a200cc029008e006403f876d0005006604f80a50e2612f400c801d04f201ac10b8748803352cc25e87130eae00a4052868d01e60064aeb8d2102e605d4d03404f813e2f42023c09f17a2027c5eb807d005218643378061008e013c0dc85cd1092231c0318bd70436000c14c8b4113d9018e01480a50d1a540c10d82c50006347c14c40618cde2f5c30c809f00fa02941b5806328ae173420181b9092212e426e82c50d82231c462889d0f5a0182031c36b0cde186442493ab11da237c030c7612972040a027c66f17ae186404f807d014a1a3402381b92502173442488c7009e1374a408491303609d43ef82c5306a2ce4c348bba809f2f5c30c866f0372173442488c72502119c01286c10d221a64162810b31b260d459b40478c32029413c98c71b0e0b140d440438df6085201dc03b04e604ac07e93c5035500ee16580398d2a3cbc7784035848e0b3405792030046001ca218035073204f40ac837f273e0eb41d2900511c62e8c1ee97f1097500d612382cd015e038c011800724064e7c01a9499203500d612382cd015e038c901939f2886364c9a58fc4805b01fc0284021845605c406781a700ee073c11689710cea05e40db401d8d1a029413f93ca80232fd45cb838b1821002e3788220800f04f41bf800b0042001ca9682d90282) (ReplayFast.packedGroup 6 0x10d420a9753232500760008007003e003c00880130436329409f8227000a008c35783c9034e073c0e1819f03e20e6c194871109fa009ca42801d042a0774059402784da067c0c6821b086a06dc20d919522ee041439e809f005246e2011c00f000205c2008c001315205c2007c00500020b2c00780070042070a007c00f00220a14002800100fe006c01182cb015e0a1400282a8804700340d34011801e04fc1658285000a000403f801b002262d4bbc832727da054a008c39d01fa07e406f80113485003e013800f059600140008037027a0a1414b81fb0046084201bc28d050a0d3414b836d159a28040d54027801e0014000800705960a14010829680472b340b681e08043069c56681ce801f003c14280010046001c00f87190d4e008416580050002002456681a68047003c1d18285000a008c10d8a71068603c48be800d0799008e00783a305960a1400280010e2a01fc00d80af12a615843a2860700460ca409f80ee804703f407080090e120934214400f850a00140008209035a040c00781ab25ae23f447c88b5244268a4b59806d042203d400d400f80020014003801f00261a9c108800f03ba329400e4011873a08b447e88f9116a4884d14846500b9003e116839d191a203c910846503850006002800f002e00fcd3c813d11ce481c01397cd000204fc338801131f6690c3938d548023005c01f9a79001e239c90380272f9a04f4008881317ed0046011805b00da005c01f9a7911de19c400788e7240e009cbe6809f1846039c3038619027e000409e80371aaa004460f99a50e3a0be402b8e6c80b704fc007803f004e005cd3c88e7240e5f349728c1a80af044c20f8e14806f005cd3c88e7240e5f3401b8c511026307201bc01734f2239c9038671266e028c2c3805e804f008c02d802702c2005c000803f34f223b440b88f3107e003c34b867111de22d435e80b709c2138c98c806d027a029434684dd2b5a30b415283292aba012c01b83ef040a27546a9402780b600fc011813f0002334400b9a7911e620fc47688170596009c2bd806d027a02943468b8318b208cc0258c2c804f04fc0008cd1001e005c01f9a7911ce4c24c9b807f010232f4013805680b700045ed4023827a0004011403f800204f401f802c804701fc011403f801e00fc00080050df2016c02ec00900d9016e9728bda807f1be437b800f000204fc0b08cd1000a00fc5d38b972f9a23f445a805b15ba684c03c405b8002052a01fc6f70df200145e689610d961b1434b80170ce2226421f83a1104e588c56e92bd0c96215c46180090d0e23f4036886109be11f446984af095a15fc2c6841912a22efa007c001027e005c0078cd10d2a01fc040803f0d8a1be4002803515ba0e240048ba7011e1d8a01fc05d0002005c040807f027e003c668867134f223bc4738811240e5f3401f804703824af442380a307121c2402d806525e207745a28c8d1aa90196ab4889916d100fe09f8001001e334402e803f000204fc0078cd1027a0b5a01fc01734f2239c90397cd257a1c2401f80bf1821017609f8001001e334400b805d34f2239c90397cd180d017637c8005176d016e5b9864d18a1011e09e8b40807f005c338977d01463072007c005027a000400b800f18b22ea404a88e7240e5f345fb400f8002005c040807f0ce20d340078005006a008c01f98fb008e1934ccc404796662e0c70d8b46807f058414280c3004a01b42bd815b1e7a234c7514025850a02944388d0a801f00145dc8017012a239c91b80012a5e0e841cd8c0e800304fc00b8007012e0014000800f177230ec37c809505ce239c91b815116be62a46448b1f1811003e04b8c8e80030014003813f002e003c000803f11da239c4798025102e48dc41f806d014a1a345e58c490df20b9c0a88b710466012c60d403f9dca2f2a012c00711de23b445a8821263268a4162819117962dc435783c9315208cc60d82bb195a0e6c02340018d2e001c00b874d020a00fc00082cd1796312437c921f03be0394114964511de06e466398110c0e6204036400f8d2e0014003874d08a60094772805300b6003c2bd86c700da2ea45e8809f26ae2b7c303933e804b114c34b8005000e005c338874d11de00940828001116e01740328a0904522b2a032cb51044a2bd202ec67108a61a5c3a688b7000e62a402e8af51752310437c84fd01d62fda02ec22916162b7c27e86f90c722bba012c8ef004a01b4052805c804b091c45a886110b2114c34b867102c2137cd148be50af611ec23f86070806234c25784ad0afe1064c6180250d5e0f240329576804b2dec012874b16f1017600280090d1a23cc41f88e7246e23b440b8007002e19c403598a900b901ae00280090df21a34479883f11da205c003867100d631045048b6b0466012c609406b91ce4c2422985812ca1017602e8b4714122fda032da070435017637c899716a2611c02540478e224eea022c1b5003f007c09f81a7039e01140cf801f00c60dfc02e84f1031a163c03292ff008e01ba032d2ff2051017650e801e809b01bc81480478f1240b200fc1f1008a007c0cf85850b020dfc04b818c803f01140cf81cf00da011c0c8801f008a086c174871109fa01b422781710736013414e816b2a1e223c40f8c78809b0e6c35781eb03c61c4c009806d06fe025c1e498ab04de))) (q (ReplayFast.packedGroup 5 0x23a005c00500020dfc003800d0c6e000c004800d000e19c4000837f19e223e43d680170016271c003800106fe00340078773079e18dc00192ff09e200cc0378ba8801f00041bf8007075a1dcc1e79229014d0036003800d000a069c0e18b03039d00360a4800106fe001c00688f9244200140018773001e004408198e5042203d40304011800a003c0e1800106fe001c00688fb104254a40cf400f801e001c3b9800300020dfc00280df04162c0c0ea801905ca003447d8821075a01fc6d8400f801e0154000837f000e003447d882100060eb43b9801900fe073c1728db0801f0014003800106fe09b4a0c81a6801b5f340e740038006003c06740038006001412a4003800e1dcc006807f0202000a007c001000e019c00b8773000a01fc001400d800e1dcc0164007800a00041bf800d009e0e9400780070ce2012400080110ce2013c1bf895917ae004c04780691795004e1bf8a1d00c602742788bb925fe2f042c7804c8023013c1bf800900ce4d043d98963129d001e006800f000e0114000804f06fe0e940e1832906da5e0cc72882b246e205c41b817107d20b34067868d014a08cc04f80430095003e0068007034e0004027800f00da2ea400b837f074a1be47728997065200ac47688f316a2019c40b883f0466625a007c001009e06444cb8ba8801b06d4003800106fe19c45ed8c590df20162003c001000e003400b807f0102000c1c48066801b001c0da4003806a000a000c00f012e00040da809700fe0004009811100220014006877f049605c410a81a704da19bc351400d8026011c04b807f00020444002806d0ce6070c0b882cb015e54b40e7802128861c2c00699f112d62442009c001012e01fc00e813d034e0014000801b027a01141368aff039d004604b813f000a0044009807f003b04f402840138c86192c000801b00da113c00980de8037091c061809702c201fc0124013827a025c0008cd103aa0db4b17820a8023190c31e864b012e04fc0028001002201b422784510502081c06f8cd10756004c06a801b03aa0db4173977911aa1ddc1db818b024e217c2a6401b8276025c09f8001040e0a04cf8820b0dc200bc55e803d03a5004e00097a30415004604b80010036112c31e8097000a0004125877f00125204138807f09ba13bc0088013059605c2009c4dd015e54b4127825d132623d401c803b02ad0046321863d0c96004435f88c5244211940d34011859608c40ab95cd0181003e0008005001e06d40e7813d034e09b457f400f801e000400e80110e32581c0b84011803a003c008800102e2004c0008007003e00141e496070082144413b823f0686) (q (ReplayFast.packedGroup 2 0x6004800b00020dfc00380050b261644604922918250016002800b001a005c000837f000e0eb4018884680130014005800d002e000c000837f000e0eb40078009108e162c60d40098df20022007c00b000e0034000837f00da2a7c60d400b801a000c000837f000e18dc67888f90f5a014c00580050012) (ReplayFast.packedGroup 0 0xa8007001a000400187730295)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40222 : (runProg 6 (evenMask 217) (s40222,get4 s40222 0) p40222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40222 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z7245 u11 11),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),(R (R Z4622 u48 48) u112 112),(R Z7852 u64 64),(R u4 Z982 4)⟩,⟨Z1706,(R Z5448 u91 91),Z1706,Z1706⟩,⟨Z2662,Z6549,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R Z7452 u64 64),(R u65 Z207 65)⟩,⟨Z1127,(R (R Z4972 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1951,Z5696,Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R Z6828 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z7576,(R u65 Z427 65)⟩,⟨Z1308,(R (R Z5131 u48 48) u112 112),Z1308,Z1308⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5860,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3001 57),Z6971,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z741,(R (R Z4285 u48 48) u112 112),Z7710,Z741⟩,⟨(R Z1525 u14 14),(R (R Z5296 u48 48) u112 112),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2412,(R Z6206 u11 11),Z2412,Z2412⟩,⟨Z3243,(R Z7122 u74 74),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7275 u11 11),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z4664 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1789,(R Z5486 u91 91),Z1789,Z1789⟩,⟨Z2683,Z6668,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z268 78),Z3783,(R Z7475 u110 110),(R u78 Z268 78)⟩,⟨Z1157,(R (R Z5029 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1982,(R (R Z5737 u48 48) u112 112),Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R Z6878 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4118,Z7635,(R u4 Z557 4)⟩,⟨(R Z1364 u11 11),(R Z5183 u120 120),(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2210,Z5982,Z2210,Z2210⟩,⟨Z3052,(R Z7000 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u78 Z786 78),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7742,(R u78 Z786 78)⟩,⟨(R u32 Z1557 32),(R Z5325 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2443,Z6338,Z2443,Z2443⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7163 u74 74) u110 110),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,Z7399,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4700,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R (R Z5552 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z6736 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z323,Z3823,Z7507,Z323⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨Z2012,Z5808,Z2012,Z2012⟩,⟨(R Z2884 u64 64),(R Z6899 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z4163 u48 48) u112 112),Z7654,(R u78 (R u77 Z631 77) 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2234,Z6066,Z2234,Z2234⟩,⟨Z3098,(R Z7036 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z888,(R (R Z4395 u48 48) u112 112),(R Z7786 u64 64),Z888⟩,⟨Z1573,(R (R Z5383 u48 48) u112 112),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6414,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z7199 u11 11),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,Z7428,(R u68 Z160 68)⟩,⟨Z1105,Z4920,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z5582 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z6782,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3863,Z7544,(R u4 Z352 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5083,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2036,(R (R Z5842 u48 48) u112 112),Z2036,Z2036⟩,⟨(R u121 Z2938 121),Z6935,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z705,Z4230,(R Z7681 u64 64),Z705⟩,⟨(R u77 Z1481 77),Z5262,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u106 Z2272 106),(R Z6142 u74 74),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3180 u64 64),(R Z7073 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z938,Z4492,Z7821,Z938⟩,⟨(R u32 Z1617 32),Z5406,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2610 u122 122),(R Z6492 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3420,(R Z7227 u11 11),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3531,(R Z7251 u11 11),(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R Z4634 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1735,Z1735⟩,⟨Z2667,(R Z6565 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z3737,Z7456,(R u65 Z214 65)⟩,⟨Z1132,(R (R Z4995 u48 48) u112 112),Z1132,Z1132⟩,⟨Z1963,(R (R Z5718 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R Z6838 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4068,(R Z7593 u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨Z1315,(R (R Z5141 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),(R Z6978 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u77 Z745 77),Z4290,Z7720,(R u77 Z745 77)⟩,⟨(R u78 Z1534 78),(R Z5303 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2416,(R (R Z6232 u11 11) u64 64),Z2416,Z2416⟩,⟨Z3247,(R Z7135 u74 74),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7280 u11 11),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R (R Z4668 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1803,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1803,Z1803⟩,⟨Z2701,(R Z6708 u64 64),Z2701,Z2701⟩⟩,⟨⟨Z281,Z3789,Z7481,Z281⟩,⟨Z1162,(R (R Z5037 u48 48) u112 112),Z1162,Z1162⟩,⟨Z1995,Z5744,Z1995,Z1995⟩,⟨(R u117 Z2844 117),(R (R Z6884 u11 11) u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4126,Z7640,(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),(R Z5189 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2216,Z6006,Z2216,Z2216⟩,⟨(R Z3074 u64 64),Z7007,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4356 u91 91) u120 120),(R Z7755 u110 110),(R u1 Z819 1)⟩,⟨(R u32 Z1561 32),(R (R Z5333 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2447,(R Z6348 u64 64),Z2447,Z2447⟩,⟨Z3321,(R (R Z7172 u64 64) u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,Z7405,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,Z4708,Z1087,Z1087⟩,⟨(R u4 Z1838 4),(R (R Z5559 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6746 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z330,Z3829,Z7512,Z330⟩,⟨Z1186,Z5065,Z1186,Z1186⟩,⟨Z2018,(R (R Z5818 u48 48) u112 112),Z2018,Z2018⟩,⟨(R u57 Z2917 57),(R Z6905 u11 11),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4174 u120 120),Z7660,(R u78 (R u77 Z635 77) 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5217 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2238,(R Z6098 u64 64),Z2238,Z2238⟩,⟨(R Z3102 u122 122),(R (R Z7042 u11 11) u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z897,(R Z4406 u120 120),Z7797,Z897⟩,⟨Z1599,Z5388,Z1599,Z1599⟩,⟨Z2576,Z6442,Z2576,Z2576⟩,⟨Z3378,(R Z7204 u11 11),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3692,(R Z7433 u64 64),(R u68 Z165 68)⟩,⟨Z1114,(R (R Z4930 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1924,(R (R Z5656 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z6792 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3874,Z7550,(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),Z5087,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u48 48),(R (R Z5846 u48 48) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z725,(R Z4240 u120 120),(R Z7686 u64 64),Z725⟩,⟨Z1495,Z5277,Z1495,Z1495⟩,⟨Z2295,(R Z6160 u74 74),Z2295,Z2295⟩,⟨Z3199,(R Z7089 u74 74),Z3199,Z3199⟩⟩,⟨⟨Z950,Z4524,(R Z7827 u110 110),Z950⟩,⟨(R (R u32 Z1628 32) u64 64),Z5411,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2634,Z6506,Z2634,Z2634⟩,⟨Z3470,(R Z7231 u11 11),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R (R Z7256 u11 11) u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z4652 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1744,(R Z5473 u91 91),Z1744,Z1744⟩,⟨Z2672,Z6578,Z2672,Z2672⟩⟩,⟨⟨(R Z249 u14 14),Z3743,(R Z7460 u64 64),(R Z249 u14 14)⟩,⟨Z1143,(R (R Z5005 u48 48) u112 112),Z1143,Z1143⟩,⟨(R Z1972 u110 110),(R Z5728 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2806,Z6860,Z2806,Z2806⟩⟩,⟨⟨Z526,(R (R Z4094 u48 48) u112 112),(R Z7604 u64 64),Z526⟩,⟨(R Z1336 u122 122),Z5170,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5871 u120 120),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z3015 57),Z6985,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z749,Z4303,(R Z7731 u64 64),Z749⟩,⟨Z1544,Z5312,Z1544,Z1544⟩,⟨Z2420,Z6309,Z2420,Z2420⟩,⟨Z3259,(R (R Z7144 u64 64) u74 74),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R Z7285 u11 11),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R Z4678 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1814 u100 100),(R Z5506 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2716 u100 100),Z6716,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨Z304,Z3794,(R Z7487 u64 64),Z304⟩,⟨Z1166,(R (R Z5041 u48 48) u112 112),Z1166,Z1166⟩,⟨Z2003,Z5794,Z2003,Z2003⟩,⟨(R u117 Z2848 117),(R Z6890 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4133,Z7644,(R u68 Z581 68)⟩,⟨(R u32 Z1401 32),Z5196,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2221,(R Z6030 u74 74),Z2221,Z2221⟩,⟨Z3084,Z7013,Z3084,Z3084⟩⟩,⟨⟨(R u65 Z849 65),(R Z4362 u91 91),(R Z7763 u110 110),(R u65 Z849 65)⟩,⟨Z1565,(R (R Z5356 u48 48) u112 112),Z1565,Z1565⟩,⟨(R Z2451 u112 112),Z6362,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3339,(R Z7191 u11 11),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3647,Z7414,(R u4 Z145 4)⟩,⟨Z1097,Z4724,Z1097,Z1097⟩,⟨(R u53 Z1881 53),(R (R Z5567 u48 48) u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2738 117),(R Z6752 u11 11),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,Z7525,(R u4 Z335 4)⟩,⟨(R u32 Z1202 32),Z5070,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2024,(R (R Z5822 u48 48) u112 112),Z2024,Z2024⟩,⟨(R u57 Z2922 57),(R Z6911 u11 11),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u77 Z644 77),Z4182,(R Z7666 u64 64),(R u77 Z644 77)⟩,⟨Z1469,(R (R Z5228 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2242,(R Z6112 u74 74),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7047 u11 11) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z908,Z4416,Z7805,Z908⟩,⟨(R Z1603 u96 96),(R (R Z5397 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2585,Z6454,Z2585,Z2585⟩,⟨Z3385,(R (R Z7211 u11 11) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R Z7440 u110 110),(R u68 Z171 68)⟩,⟨Z1118,Z4951,Z1118,Z1118⟩,⟨Z1933,(R Z5683 u120 120),Z1933,Z1933⟩,⟨(R u53 Z2755 53),(R Z6805 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3878,(R Z7556 u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5098 u91 91) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R Z5850 u48 48) u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2947 57),Z6953,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z733 77),Z4252,Z7694,(R u77 Z733 77)⟩,⟨(R u32 Z1504 32),(R (R Z5285 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2320 u13 13),(R Z6174 u11 11),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7107 u74 74),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4528 u48 48) u112 112),(R Z7836 u64 64),(R Z967 u91 91)⟩,⟨Z1659,(R Z5419 u91 91),Z1659,Z1659⟩,⟨Z2646,(R Z6530 u64 64),Z2646,Z2646⟩,⟨Z3488,(R Z7235 u11 11),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7263 u11 11),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,(R Z5479 u91 91),Z1765,Z1765⟩,⟨Z2677,Z6630,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z256 78),Z3775,(R Z7467 u64 64),(R u78 Z256 78)⟩,⟨Z1153,(R Z5025 u120 120),Z1153,Z1153⟩,⟨(R Z1976 u110 110),(R (R Z5733 u48 48) u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2810 53),(R Z6868 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4106 u120 120),(R Z7622 u64 64),(R Z543 u91 91)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5175 u48 48) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z5962 u11 11),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3036 121),Z6992,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u32 Z764 32),Z4312,Z7736,(R u32 Z764 32)⟩,⟨Z1553,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1553,Z1553⟩,⟨Z2439,Z6322,Z2439,Z2439⟩,⟨Z3291,(R Z7158 u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R (R (R Z7289 u11 11) u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),Z4690,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z5530,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R Z6730 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z316,Z3801,Z7502,Z316⟩,⟨Z1176,(R Z5047 u120 120),Z1176,Z1176⟩,⟨Z2008,(R (R Z5799 u48 48) u112 112),Z2008,Z2008⟩,⟨Z2878,(R Z6895 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z4148,Z7650,(R u78 (R u77 Z626 77) 78)⟩,⟨Z1409,(R Z5204 u120 120),Z1409,Z1409⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨Z3088,(R Z7030 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z864,Z4376,Z7780,Z864⟩,⟨Z1569,(R (R Z5366 u48 48) u112 112),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6402,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7195 u11 11),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,Z7424,(R u4 Z154 4)⟩,⟨Z1101,Z4905,Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R (R Z5571 u48 48) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),(R Z6758 u11 11),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3859,Z7533,(R u4 Z345 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5074,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2028,(R (R Z5838 u48 48) u112 112),Z2028,Z2028⟩,⟨(R u57 Z2929 57),(R Z6915 u11 11),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4198,(R Z7672 u64 64),(R u78 (R u77 Z681 77) 78)⟩,⟨(R Z1473 u13 13),Z5234,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6126 u74 74),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7051 u11 11) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z915,(R (R Z4485 u48 48) u112 112),(R (R Z7814 u64 64) u110 110),Z915⟩,⟨(R u32 Z1609 32),(R (R Z5401 u48 48) u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2605,Z6471,Z2605,Z2605⟩,⟨Z3413,(R Z7220 u11 11),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3725,Z7447,(R u1 Z181 1)⟩,⟨Z1123,(R Z4957 u91 91),Z1123,Z1123⟩,⟨Z1942,(R (R Z5690 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z6821,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,Z3882,Z7567,Z384⟩,⟨Z1299,Z5112,Z1299,Z1299⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5855,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z6964,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,Z4266,Z7699,Z737⟩,⟨(R u32 Z1511 32),(R (R Z5292 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2342 u110 110),(R Z6190 u11 11),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7112 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4596 u48 48) u112 112),(R Z7842 u64 64),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),(R (R Z5427 u91 91) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6537,Z2658,Z2658⟩,⟨Z3495,(R Z7239 u11 11),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,(R Z7246 u11 11),(R u1 Z7 1)⟩,⟨(R u4 Z984 4),(R (R Z4623 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,(R (R Z5450 u91 91) u120 120),Z1712,Z1712⟩,⟨Z2663,Z6557,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),Z3732,Z7453,(R u65 Z208 65)⟩,⟨Z1128,(R Z4975 u120 120),Z1128,Z1128⟩,⟨Z1954,(R Z5704 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2784 117),Z6833,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4052,(R Z7577 u64 64),(R u65 Z428 65)⟩,⟨Z1310,(R Z5134 u120 120),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5861,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3002 57),Z6972,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u77 Z742 77),(R (R Z4286 u48 48) u112 112),(R Z7711 u64 64),(R u77 Z742 77)⟩,⟨Z1531,(R (R Z5297 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2413,(R Z6210 u11 11),Z2413,Z2413⟩,⟨Z3244,(R Z7126 u74 74),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,(R (R Z7277 u11 11) u64 64),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4665 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1790,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1790,Z1790⟩,⟨Z2690,(R Z6669 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u78 Z269 78),Z3784,Z7477,(R u78 Z269 78)⟩,⟨Z1158,(R Z5032 u120 120),Z1158,Z1158⟩,⟨Z1984,(R Z5739 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2821 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4122,Z7636,(R u4 Z560 4)⟩,⟨(R Z1366 u11 11),Z5184,(R Z1366 u11 11),(R Z1366 u11 11)⟩,⟨(R Z2212 u11 11),Z5986,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3068,Z7002,Z3068,Z3068⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4346 u91 91),(R Z7747 u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1558 32),(R Z5326 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2444,Z6342,Z2444,Z2444⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z7166 u64 64) u74 74),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,Z7400,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z4702,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5555 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z6741 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z327,Z3826,(R Z7508 u110 110),Z327⟩,⟨Z1181,(R Z5058 u91 91),Z1181,Z1181⟩,⟨Z2013,Z5809,Z2013,Z2013⟩,⟨(R Z2885 u64 64),(R (R Z6900 u64 64) u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R (R Z4164 u48 48) u112 112),Z7657,(R u78 (R u77 Z632 77) 78)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5213 u91 91),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R Z3099 u122 122),(R (R Z7038 u11 11) u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z890,(R (R Z4396 u48 48) u112 112),(R (R Z7793 u64 64) u110 110),Z890⟩,⟨Z1593,Z5385,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R Z7200 u11 11),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R Z7430 u110 110),(R u68 Z161 68)⟩,⟨Z1107,(R Z4922 u91 91),Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R Z5583 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2748 117),Z6784,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3866,(R Z7545 u64 64),(R u4 Z353 4)⟩,⟨Z1235,(R Z5084 u120 120),Z1235,Z1235⟩,⟨Z2040,(R (R (R Z5843 u48 48) u112 112) u120 120),Z2040,Z2040⟩,⟨(R u121 Z2939 121),Z6936,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,Z4234,(R Z7682 u110 110),Z713⟩,⟨(R u77 Z1485 77),Z5263,(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2278,(R Z6146 u74 74),Z2278,Z2278⟩,⟨(R Z3181 u64 64),(R Z7076 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z940,(R Z4498 u120 120),(R Z7822 u64 64),Z940⟩,⟨(R u32 Z1618 32),Z5407,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2611 u122 122),Z6493,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3462,(R Z7228 u11 11),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,(R (R Z7253 u11 11) u110 110),(R u1 Z11 1)⟩,⟨(R u4 Z990 4),Z4640,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1736 u42 42),(R (R Z5460 u91 91) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,(R Z6566 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3738,(R Z7457 u110 110),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1134,(R Z4998 u120 120),Z1134,Z1134⟩,⟨Z1966,(R Z5721 u120 120),Z1966,Z1966⟩,⟨(R u117 Z2788 117),Z6842,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4076,Z7595,(R Z464 u42 42)⟩,⟨Z1316,(R (R Z5158 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z5867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),Z6979,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u77 Z746 77),(R Z4298 u120 120),Z7721,(R u77 Z746 77)⟩,⟨Z1535,(R Z5308 u120 120),Z1535,Z1535⟩,⟨Z2417,Z6298,Z2417,Z2417⟩,⟨Z3256,(R (R Z7136 u64 64) u74 74),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R Z7281 u11 11),(R u65 Z30 65)⟩,⟨(R u53 Z1033 53),(R (R Z4669 u48 48) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1805,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1805,Z1805⟩,⟨Z2707,(R Z6710 u64 64),Z2707,Z2707⟩⟩,⟨⟨Z301,Z3791,(R Z7482 u64 64),Z301⟩,⟨Z1163,(R (R (R Z5038 u48 48) u112 112) u120 120),Z1163,Z1163⟩,⟨Z1998,(R Z5748 u120 120),Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R Z6886 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4127,Z7641,(R u4 Z566 4)⟩,⟨Z1398,Z5192,Z1398,Z1398⟩,⟨Z2217,Z6018,Z2217,Z2217⟩,⟨(R Z3075 u64 64),(R Z7008 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4358 u91 91),Z7757,(R u65 Z840 65)⟩,⟨(R u32 Z1562 32),(R Z5336 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2448 u112 112),Z6350,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3323,(R Z7188 u11 11),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,(R Z7407 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R Z4714 u120 120),Z1088,Z1088⟩,⟨Z1871,(R Z5562 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R (R Z6747 u64 64) u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z332,Z3830,Z7516,Z332⟩,⟨(R u32 Z1191 32),(R (R Z5066 u48 48) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2021,(R (R (R Z5819 u48 48) u112 112) u120 120),Z2021,Z2021⟩,⟨(R u57 Z2918 57),(R Z6906 u11 11),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u77 Z637 77),(R Z4176 u120 120),Z7661,(R u77 Z637 77)⟩,⟨(R Z1446 u96 96),(R (R Z5218 u91 91) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2239,(R Z6100 u64 64),Z2239,Z2239⟩,⟨(R Z3104 u122 122),(R (R Z7043 u11 11) u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z899,(R Z4408 u120 120),Z7800,Z899⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5390 u48 48) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,(R Z6446 u64 64),Z2581,Z2581⟩,⟨Z3380,(R Z7205 u11 11),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,Z7434,(R u68 Z166 68)⟩,⟨Z1115,Z4936,Z1115,Z1115⟩,⟨Z1928,(R Z5659 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2752 117),Z6794,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,(R Z7551 u64 64),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5088 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u48 48),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2943 121),Z6941,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z728 u11 11) u13 13),Z4242,(R Z7687 u64 64),(R (R Z728 u11 11) u13 13)⟩,⟨Z1500,(R (R Z5278 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2316,(R Z6162 u74 74),Z2316,Z2316⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7091 u74 74) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z956,(R (R Z4525 u48 48) u112 112),(R Z7831 u64 64),Z956⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5414 u120 120),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2635,Z6510,Z2635,Z2635⟩,⟨Z3471,(R Z7232 u11 11),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R Z7257 u11 11),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z4654 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z1746 106),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2673,Z6594,Z2673,Z2673⟩⟩,⟨⟨(R Z250 u14 14),Z3750,Z7461,(R Z250 u14 14)⟩,⟨Z1146,Z5011,Z1146,Z1146⟩,⟨Z1973,Z5730,Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R Z6862 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z532,(R (R Z4095 u48 48) u112 112),Z7606,Z532⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5172 u48 48) u112 112),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z5914,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3026 121),Z6986,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z750,Z4306,(R Z7732 u64 64),Z750⟩,⟨(R u78 Z1545 78),(R Z5313 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2421,Z6310,Z2421,Z2421⟩,⟨Z3260,(R Z7146 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R (R Z7286 u11 11) u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z4680 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1815 u100 100),(R Z5508 u91 91),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2717 u100 100) u120 120),Z6719,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨Z306,Z3797,(R Z7488 u64 64),Z306⟩,⟨Z1167,Z5042,Z1167,Z1167⟩,⟨Z2004,Z5795,Z2004,Z2004⟩,⟨(R Z2857 u120 120),(R Z6892 u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4134,Z7646,(R u68 Z589 68)⟩,⟨(R u32 Z1405 32),(R (R Z5201 u48 48) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2222,(R Z6034 u11 11),Z2222,Z2222⟩,⟨Z3085,(R Z7021 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z851 65),(R Z4364 u91 91),(R (R Z7765 u64 64) u110 110),(R u65 Z851 65)⟩,⟨Z1566,(R Z5359 u120 120),Z1566,Z1566⟩,⟨(R Z2452 u112 112),Z6377,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3341,(R Z7192 u11 11),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3649,Z7421,(R u4 Z146 4)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R Z6753 u11 11),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3841,(R Z7527 u110 110),(R u4 Z339 4)⟩,⟨Z1209,Z5071,Z1209,Z1209⟩,⟨Z2025,(R Z5828 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2926 57),(R Z6912 u11 11),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4186,Z7667,(R u77 Z645 77)⟩,⟨(R Z1470 u13 13),Z5229,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2250,(R Z6114 u74 74),Z2250,Z2250⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7048 u11 11) u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z911,Z4418,Z7806,Z911⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5398 u48 48) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2598,Z6466,Z2598,Z2598⟩,⟨Z3386,(R Z7212 u11 11),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3721,Z7442,(R (R u68 Z174 68) u100 100)⟩,⟨Z1119,(R Z4952 u91 91),Z1119,Z1119⟩,⟨Z1935,(R (R Z5687 u48 48) u112 112),Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z6812,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,(R Z7561 u110 110),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5101 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2078 u100 100) u112 112),(R (R Z5851 u48 48) u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2948 57),Z6956,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z734 77),(R Z4254 u91 91),Z7695,(R u77 Z734 77)⟩,⟨Z1505,Z5287,Z1505,Z1505⟩,⟨(R Z2321 u13 13),(R Z6178 u11 11),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3211,(R Z7108 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R Z968 u91 91),(R Z4538 u120 120),(R Z7837 u110 110),(R Z968 u91 91)⟩,⟨(R u1 Z1663 1),(R Z5422 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,(R Z6532 u64 64),Z2647,Z2647⟩,⟨Z3489,(R Z7236 u11 11),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R (R Z7264 u11 11) u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1782,Z1782⟩,⟨Z2678,(R Z6650 u64 64),Z2678,Z2678⟩⟩,⟨⟨(R u78 Z262 78),Z3776,Z7472,(R u78 Z262 78)⟩,⟨Z1154,Z5026,Z1154,Z1154⟩,⟨Z1977,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z6871,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4108 u120 120),(R Z7632 u64 64),(R Z544 u91 91)⟩,⟨Z1343,(R (R Z5176 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6995,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4314 u91 91),Z7738,(R u32 Z766 32)⟩,⟨(R u32 Z1554 32),(R Z5321 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2440,Z6326,Z2440,Z2440⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7160 u74 74),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3616,(R Z7290 u11 11),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4694 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R (R Z5535 u48 48) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),(R (R Z6731 u11 11) u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,Z3803,Z7503,Z317⟩,⟨Z1177,Z5048,Z1177,Z1177⟩,⟨Z2009,(R (R Z5800 u48 48) u112 112),Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R Z6896 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z4160,(R Z7651 u64 64),(R u78 (R u77 Z627 77) 78)⟩,⟨(R u32 Z1413 32),Z5205,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2228,Z6054,Z2228,Z2228⟩,⟨Z3095,(R Z7031 u110 110),Z3095,Z3095⟩⟩,⟨⟨Z882,Z4392,(R Z7781 u64 64),Z882⟩,⟨Z1570,Z5368,Z1570,Z1570⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6406,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z7196 u11 11),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3680,Z7425,(R u4 Z156 4)⟩,⟨Z1102,(R Z4906 u91 91),Z1102,Z1102⟩,⟨(R u117 Z1907 117),(R Z5573 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),(R Z6761 u11 11),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R Z7538 u64 64),(R u4 Z346 4)⟩,⟨(R Z1231 u120 120),Z5076,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2029,(R (R (R Z5839 u48 48) u112 112) u120 120),Z2029,Z2029⟩,⟨(R u121 Z2935 121),(R (R Z6916 u11 11) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4200,(R Z7674 u110 110),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1474,(R (R Z5251 u48 48) u112 112),Z1474,Z1474⟩,⟨(R Z2266 u42 42),(R Z6129 u74 74),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7052 u11 11) u64 64) u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z916,(R (R Z4486 u48 48) u112 112),(R Z7816 u64 64),Z916⟩,⟨(R u32 Z1611 32),(R (R Z5402 u48 48) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2607 u122 122),Z6486,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3415,(R Z7221 u11 11),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3726,(R Z7449 u110 110),(R u1 Z182 1)⟩,⟨Z1124,(R (R (R Z4959 u48 48) u91 91) u112 112),Z1124,Z1124⟩,⟨Z1945,(R (R Z5691 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z6823,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z3883,Z7568,Z387⟩,⟨Z1300,Z5113,Z1300,Z1300⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z6965,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z738,Z4268,Z7703,Z738⟩,⟨(R u32 Z1513 32),(R (R Z5293 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2356,(R Z6193 u11 11),Z2356,Z2356⟩,⟨(R Z3235 u64 64),(R (R Z7114 u74 74) u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4606 u120 120),(R (R Z7845 u64 64) u110 110),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),(R Z5428 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6541,Z2659,Z2659⟩,⟨Z3498,(R Z7240 u11 11),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,(R (R Z7247 u11 11) u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R (R Z4624 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1724,(R Z5452 u91 91),Z1724,Z1724⟩,⟨Z2665,Z6561,Z2665,Z2665⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3733,Z7454,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1129,Z4978,Z1129,Z1129⟩,⟨Z1957,Z5707,Z1957,Z1957⟩,⟨(R u117 Z2785 117),Z6836,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4060,Z7586,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1311,Z5135,Z1311,Z1311⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5862,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3003 57),Z6973,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u77 Z743 77),(R (R Z4287 u48 48) u112 112),Z7712,(R u77 Z743 77)⟩,⟨(R u78 Z1532 78),Z5301,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2414,(R Z6226 u11 11),Z2414,Z2414⟩,⟨Z3245,(R (R Z7127 u64 64) u74 74),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7278 u11 11),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z4666 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1791,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1791,Z1791⟩,⟨Z2694,(R Z6670 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u78 Z274 78),Z3786,(R Z7478 u64 64),(R u78 Z274 78)⟩,⟨Z1160,Z5035,Z1160,Z1160⟩,⟨Z1986,Z5740,Z1986,Z1986⟩,⟨(R u53 Z2822 53),(R Z6882 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4124,Z7637,(R u4 Z561 4)⟩,⟨(R Z1367 u11 11),Z5186,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R Z2214 u11 11),Z5989,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3072,Z7003,Z3072,Z3072⟩⟩,⟨⟨Z811,(R Z4352 u91 91),Z7752,Z811⟩,⟨(R u32 Z1559 32),Z5331,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2445,Z6344,Z2445,Z2445⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z7169 u64 64) u74 74) u110 110),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3635,Z7401,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z4704,Z1070,Z1070⟩,⟨(R u4 Z1836 4),Z5556,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z6742 u74 74),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z328,Z3827,Z7510,Z328⟩,⟨Z1182,Z5059,Z1182,Z1182⟩,⟨Z2014,(R Z5813 u120 120),Z2014,Z2014⟩,⟨(R u57 Z2914 57),(R Z6902 u11 11),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4165,Z7658,(R u78 (R u77 Z633 77) 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5214 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2236,Z6077,Z2236,Z2236⟩,⟨(R Z3100 u122 122),(R (R Z7039 u11 11) u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z892,Z4398,(R Z7795 u64 64),Z892⟩,⟨Z1594,(R Z5386 u120 120),Z1594,Z1594⟩,⟨Z2560,Z6425,Z2560,Z2560⟩,⟨Z3375,(R (R Z7201 u11 11) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,Z7431,(R u68 Z162 68)⟩,⟨Z1108,Z4923,Z1108,Z1108⟩,⟨(R u117 Z1917 117),Z5585,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2749 117),Z6787,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3868,Z7546,(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),Z5085,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,(R (R Z5844 u48 48) u112 112),Z2042,Z2042⟩,⟨(R u121 Z2940 121),Z6937,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z714,Z4236,(R Z7683 u110 110),Z714⟩,⟨(R u77 Z1487 77),(R Z5264 u120 120),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u106 Z2284 106),(R (R Z6154 u74 74) u110 110),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3182 u64 64),(R (R Z7081 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z941,Z4504,Z7825,Z941⟩,⟨(R u32 Z1620 32),(R Z5408 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,Z6494,Z2613,Z2613⟩,⟨Z3465,(R Z7229 u11 11),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R Z7254 u11 11),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4644,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1738 u42 42),(R Z5462 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2669,(R Z6568 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3739,Z7458,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1135,Z5003,Z1135,Z1135⟩,⟨Z1969,Z5724,Z1969,Z1969⟩,⟨(R u117 Z2789 117),(R Z6847 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4080,(R Z7596 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1319,(R (R Z5165 u48 48) u112 112),Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z5868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3013 57),Z6980,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u77 Z747 77),(R Z4300 u120 120),(R Z7722 u64 64),(R u77 Z747 77)⟩,⟨(R u78 Z1536 78),(R Z5309 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2418,Z6302,Z2418,Z2418⟩,⟨Z3257,(R Z7138 u74 74),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R (R Z7282 u11 11) u64 64),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R (R Z4670 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1808,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1808,Z1808⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6713 u74 74),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z302,Z3792,(R Z7483 u110 110),Z302⟩,⟨Z1164,(R (R Z5039 u48 48) u112 112),Z1164,Z1164⟩,⟨Z2000,(R (R Z5789 u48 48) u112 112),Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R Z6887 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4128,(R Z7642 u64 64),(R u68 Z577 68)⟩,⟨(R u32 Z1399 32),(R Z5193 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨(R Z3078 u64 64),Z7009,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4359 u91 91),(R Z7758 u64 64),(R u65 Z843 65)⟩,⟨(R u32 Z1563 32),Z5338,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2449 u112 112),Z6358,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3331,(R Z7189 u11 11),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R Z7410 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R Z4716 u120 120),Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z5564,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z6749 u11 11),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z333,Z3833,Z7520,Z333⟩,⟨(R u32 Z1197 32),Z5068,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,(R (R Z5820 u48 48) u112 112),Z2022,Z2022⟩,⟨(R u57 Z2920 57),(R Z6907 u11 11),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 Z639 77),Z4178,(R Z7663 u110 110),(R u77 Z639 77)⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨Z2240,(R (R Z6102 u11 11) u74 74),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7044 u11 11) u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z901,Z4411,Z7801,Z901⟩,⟨(R (R Z1601 u91 91) u96 96),Z5391,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2582,Z6450,Z2582,Z2582⟩,⟨Z3382,(R Z7206 u11 11),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3716,Z7435,(R u68 Z168 68)⟩,⟨Z1116,Z4938,Z1116,Z1116⟩,⟨Z1929,(R (R Z5673 u48 48) u112 112),Z1929,Z1929⟩,⟨Z2753,Z6800,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3876,Z7554,(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R Z5090 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u48 48),(R (R (R Z5848 u48 48) u112 112) u120 120),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2944 121),(R Z6945 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z731 u11 11) u13 13),Z4246,Z7688,(R (R Z731 u11 11) u13 13)⟩,⟨(R u32 Z1501 32),(R Z5281 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2318 u13 13),(R Z6164 u74 74),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R Z3206 u122 122),(R Z7093 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4526 u48 48) u112 112),(R Z7832 u64 64),(R Z964 u91 91)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5415,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3472,(R Z7233 u11 11),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R Z7259 u11 11),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R (R Z4656 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z1755 106),(R Z5476 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2674,Z6596,Z2674,Z2674⟩⟩,⟨⟨Z251,Z3756,Z7462,Z251⟩,⟨Z1150,Z5021,Z1150,Z1150⟩,⟨(R Z1974 u110 110),Z5731,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2808 53),Z6863,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4096 u48 48) u112 112),(R Z7617 u64 64),(R Z540 u91 91)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5173 u48 48) u112 112),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z5954,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z3027 121),Z6989,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z756,Z4308,Z7734,Z756⟩,⟨(R u78 Z1546 78),(R Z5318 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2426 u48 48),Z6314,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3261,(R Z7152 u74 74),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R (R Z7287 u11 11) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),Z4682,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1816 u100 100),(R (R Z5525 u48 48) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6725,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨Z310,Z3799,Z7495,Z310⟩,⟨Z1169,Z5044,Z1169,Z1169⟩,⟨Z2005,(R (R Z5796 u48 48) u112 112),Z2005,Z2005⟩,⟨Z2866,(R Z6893 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u68 Z590 68),Z4136,(R Z7648 u110 110),(R u68 Z590 68)⟩,⟨(R u32 Z1406 32),Z5202,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3086,Z7024,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z854 65),(R Z4368 u91 91),(R Z7767 u64 64),(R u65 Z854 65)⟩,⟨Z1567,Z5361,Z1567,Z1567⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6379,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7193 u11 11),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3651,(R Z7422 u64 64),(R u4 Z147 4)⟩,⟨Z1099,Z4730,Z1099,Z1099⟩,⟨(R u117 Z1900 117),(R (R Z5569 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z6755 u11 11),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3854,Z7529,(R u4 Z340 4)⟩,⟨Z1211,Z5072,Z1211,Z1211⟩,⟨Z2026,Z5830,Z2026,Z2026⟩,⟨(R u57 Z2927 57),(R (R Z6913 u11 11) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u77 Z651 77),Z4188,Z7668,(R u77 Z651 77)⟩,⟨(R Z1471 u13 13),(R Z5231 u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6118 u74 74),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7049 u11 11) u74 74) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z913,Z4419,(R Z7807 u64 64),Z913⟩,⟨(R u32 Z1607 32),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2599,Z6469,Z2599,Z2599⟩,⟨Z3390,(R Z7213 u11 11),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z175,Z3722,(R Z7443 u64 64),Z175⟩,⟨Z1120,(R Z4954 u91 91),Z1120,Z1120⟩,⟨Z1937,(R (R Z5688 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6818,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R (R Z7563 u64 64) u110 110),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R (R Z5108 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5852 u48 48) u112 112),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2950 57),Z6957,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z735 77),Z4258,(R Z7696 u64 64),(R u77 Z735 77)⟩,⟨Z1507,(R Z5288 u120 120),Z1507,Z1507⟩,⟨(R u77 Z2334 77),(R Z6182 u11 11),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R Z3232 u64 64),(R Z7109 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4540 u120 120),(R (R Z7839 u64 64) u110 110),(R Z969 u91 91)⟩,⟨(R u65 Z1689 65),(R Z5423 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,Z6533,Z2648,Z2648⟩,⟨Z3491,(R (R Z7237 u11 11) u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7266 u11 11),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z4662 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z5483 u91 91),Z1787,Z1787⟩,⟨Z2679,Z6654,Z2679,Z2679⟩⟩,⟨⟨(R u78 Z263 78),Z3778,(R Z7473 u64 64),(R u78 Z263 78)⟩,⟨Z1155,Z5027,Z1155,Z1155⟩,⟨Z1979,(R (R Z5735 u48 48) u112 112),Z1979,Z1979⟩,⟨(R u53 Z2818 53),(R Z6873 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4114,Z7633,(R Z545 u91 91)⟩,⟨Z1346,(R (R Z5177 u48 48) u112 112),Z1346,Z1346⟩,⟨Z2191,Z5974,Z2191,Z2191⟩,⟨(R u121 Z3039 121),(R Z6997 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4328 u91 91),Z7739,(R (R Z780 u14 14) u48 48)⟩,⟨(R u32 Z1555 32),(R Z5322 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2441,Z6328,Z2441,Z2441⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7161 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,(R (R Z7291 u11 11) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4696 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5538 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z6733 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z321,Z3806,Z7504,Z321⟩,⟨Z1178,(R Z5053 u120 120),Z1178,Z1178⟩,⟨Z2010,(R (R Z5801 u48 48) u112 112),Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R (R Z6897 u74 74) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z4161 u48 48) u112 112),Z7652,(R u78 (R u77 Z628 77) 78)⟩,⟨Z1435,Z5206,Z1435,Z1435⟩,⟨Z2230,Z6058,Z2230,Z2230⟩,⟨Z3096,(R (R Z7033 u64 64) u110 110),Z3096,Z3096⟩⟩,⟨⟨Z885,(R (R Z4393 u48 48) u112 112),(R Z7783 u110 110),Z885⟩,⟨Z1571,Z5371,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6409,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7197 u11 11),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3682,Z7426,(R u4 Z157 4)⟩,⟨Z1103,Z4907,Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z5575,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z6762 u11 11),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,Z7540,(R u4 Z347 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5080,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2030,(R (R Z5840 u48 48) u112 112),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6932,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4226 u48 48) u112 112),Z7676,(R u78 Z692 78)⟩,⟨(R u77 Z1476 77),(R Z5254 u120 120),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6130 u74 74),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3158,(R Z7070 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z917,(R (R Z4487 u48 48) u112 112),Z7818,Z917⟩,⟨(R u32 Z1612 32),Z5403,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2608 u122 122),(R Z6489 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3417,(R Z7224 u11 11),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3727,Z7450,(R u65 Z202 65)⟩,⟨Z1125,(R Z4963 u91 91),Z1125,Z1125⟩,⟨Z1947,(R (R Z5692 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u53 Z2761 53),(R Z6825 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3884,Z7572,(R u1 Z396 1)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z5858 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,Z6968,Z2999,Z2999⟩⟩,⟨⟨Z739,Z4272,(R Z7704 u64 64),Z739⟩,⟨(R u32 Z1515 32),(R (R (R Z5294 u48 48) u112 112) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6194 u11 11),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3237,(R Z7115 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z978 4),Z4616,(R (R Z7850 u64 64) u110 110),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),(R Z5429 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6545,Z2660,Z2660⟩,⟨Z3500,(R Z7242 u11 11),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R Z7248 u11 11),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z4628,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1734 u42 42),(R Z5456 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2666,Z6562,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3735,Z7455,(R u65 Z213 65)⟩,⟨Z1130,Z4991,Z1130,Z1130⟩,⟨Z1962,Z5717,Z1962,Z1962⟩,⟨(R u117 Z2786 117),Z6837,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4064 u91 91),(R Z7587 u64 64),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1313,Z5136,Z1313,Z1313⟩,⟨(R u121 Z2121 121),(R Z5864 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3010 57),Z6976,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u77 Z744 77),(R (R Z4288 u48 48) u112 112),Z7715,(R u77 Z744 77)⟩,⟨Z1533,Z5302,Z1533,Z1533⟩,⟨Z2415,(R (R Z6230 u11 11) u64 64),Z2415,Z2415⟩,⟨Z3246,(R Z7131 u74 74),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z7279 u11 11) u110 110),(R u65 Z28 65)⟩,⟨(R u53 Z1030 53),(R (R Z4667 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1802,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1802,Z1802⟩,⟨Z2696,Z6680,Z2696,Z2696⟩⟩,⟨⟨Z277,Z3787,(R Z7479 u110 110),Z277⟩,⟨Z1161,(R (R Z5036 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1992,(R Z5743 u120 120),Z1992,Z1992⟩,⟨(R u117 Z2843 117),(R Z6883 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4125,Z7638,(R u4 Z563 4)⟩,⟨Z1394,(R Z5188 u120 120),Z1394,Z1394⟩,⟨(R Z2215 u11 11),Z6002,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z3073 u64 64),Z7006,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4354 u91 91) u120 120),(R Z7753 u64 64),(R u1 Z814 1)⟩,⟨(R u32 Z1560 32),Z5332,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2446,(R Z6346 u64 64),Z2446,Z2446⟩,⟨Z3317,(R (R Z7171 u64 64) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3637,Z7402,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z4706,Z1076,Z1076⟩,⟨(R u4 Z1837 4),Z5557,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z6743 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z329,Z3828,(R Z7511 u64 64),Z329⟩,⟨(R u32 Z1184 32),Z5061,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,(R (R Z5817 u48 48) u112 112),Z2016,Z2016⟩,⟨(R u57 Z2916 57),(R Z6903 u11 11),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4166,(R Z7659 u64 64),(R u78 (R u77 Z634 77) 78)⟩,⟨(R Z1444 u91 91),(R (R (R Z5215 u48 48) u91 91) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2237,Z6094,Z2237,Z2237⟩,⟨(R Z3101 u122 122),(R (R Z7041 u11 11) u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z895,Z4402,(R Z7796 u64 64),Z895⟩,⟨Z1595,Z5387,Z1595,Z1595⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,⟨Z3376,(R Z7203 u11 11),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3691,Z7432,(R u68 Z164 68)⟩,⟨Z1113,Z4928,Z1113,Z1113⟩,⟨Z1919,Z5586,Z1919,Z1919⟩,⟨(R u117 Z2750 117),Z6788,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3873,Z7547,(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z5086,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2046,(R (R Z5845 u48 48) u112 112),Z2046,Z2046⟩,⟨(R u121 Z2941 121),Z6938,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z715,(R Z4238 u120 120),(R (R Z7684 u64 64) u110 110),Z715⟩,⟨(R u77 Z1490 77),Z5267,(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6158 u74 74),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3183,(R Z7084 u74 74),Z3183,Z3183⟩⟩,⟨⟨Z944,Z4506,(R Z7826 u64 64),Z944⟩,⟨(R u32 Z1623 32),Z5410,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,Z6498,Z2623,Z2623⟩,⟨Z3469,(R Z7230 u11 11),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3538,(R Z7255 u11 11),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z4650 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1743 106),(R Z5463 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,Z6577,Z2671,Z2671⟩⟩,⟨⟨Z228,Z3741,Z7459,Z228⟩,⟨Z1137,Z5004,Z1137,Z1137⟩,⟨(R Z1971 u110 110),(R (R Z5725 u48 48) u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2805 u120 120),(R Z6855 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4092,Z7602,(R (R Z466 u14 14) u42 42)⟩,⟨Z1325,(R Z5168 u120 120),Z1325,Z1325⟩,⟨(R u106 Z2164 106),(R Z5869 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3014 57),(R Z6981 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z748,Z4302,(R (R Z7729 u64 64) u110 110),Z748⟩,⟨(R u78 Z1543 78),Z5310,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2419,Z6306,Z2419,Z2419⟩,⟨Z3258,(R Z7139 u74 74),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7284 u11 11),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R (R Z4672 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1813 u100 100),(R Z5501 u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z6714 u11 11),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨Z303,Z3793,(R (R Z7485 u64 64) u110 110),Z303⟩,⟨Z1165,(R (R Z5040 u48 48) u112 112),Z1165,Z1165⟩,⟨Z2001,(R Z5792 u120 120),Z2001,Z2001⟩,⟨(R u117 Z2847 117),(R Z6889 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4130 u91 91),Z7643,(R u68 Z580 68)⟩,⟨(R u32 Z1400 32),Z5194,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2220,(R Z6028 u64 64),Z2220,Z2220⟩,⟨Z3083,Z7010,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z845 65),(R Z4360 u91 91),(R Z7762 u64 64),(R u65 Z845 65)⟩,⟨Z1564,Z5339,Z1564,Z1564⟩,⟨(R Z2450 u112 112),Z6361,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3337,(R Z7190 u11 11),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,Z7412,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R Z4718 u120 120),Z1093,Z1093⟩,⟨(R u53 Z1879 53),(R (R Z5566 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z6750 u11 11),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3835,Z7522,Z334⟩,⟨(R u32 Z1200 32),(R Z5069 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2023,(R (R Z5821 u48 48) u112 112),Z2023,Z2023⟩,⟨(R u57 Z2921 57),(R Z6910 u11 11),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u77 Z640 77),Z4179,Z7665,(R u77 Z640 77)⟩,⟨Z1449,(R Z5221 u91 91),Z1449,Z1449⟩,⟨Z2241,(R Z6110 u74 74),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7046 u11 11) u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z903,Z4414,(R Z7802 u64 64),Z903⟩,⟨(R (R Z1602 u91 91) u96 96),Z5395,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2583,Z6453,Z2583,Z2583⟩,⟨Z3384,(R Z7209 u11 11),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3718,Z7438,(R u68 Z169 68)⟩,⟨Z1117,(R (R Z4945 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1931,(R (R Z5680 u48 48) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2754 53),Z6803,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3877,Z7555,(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2060,(R (R (R Z5849 u48 48) u112 112) u120 120),Z2060,Z2060⟩,⟨(R (R u121 Z2945 121) u122 122),Z6947,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u77 Z732 77),Z4250,Z7691,(R u77 Z732 77)⟩,⟨(R u32 Z1502 32),Z5282,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2319 u13 13),(R (R Z6166 u64 64) u74 74),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7094 u64 64) u74 74),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z966,(R (R Z4527 u48 48) u112 112),Z7835,Z966⟩,⟨(R (R u32 Z1632 32) u64 64),Z5417,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2645,Z6528,Z2645,Z2645⟩,⟨Z3475,(R (R Z7234 u11 11) u110 110),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R (R Z7261 u11 11) u110 110),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1761 u100 100),(R Z5478 u91 91),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2675,(R Z6600 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R Z254 u14 14),Z3763,Z7466,(R Z254 u14 14)⟩,⟨Z1151,(R (R Z5022 u48 48) u112 112),Z1151,Z1151⟩,⟨(R Z1975 u110 110),(R (R Z5732 u48 48) u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2809 53),Z6864,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z541,Z4104,Z7620,Z541⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z5958 u74 74),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨(R u121 Z3028 121),(R Z6991 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z758,Z4310,Z7735,Z758⟩,⟨(R Z1548 u96 96),(R Z5319 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2438,Z6316,Z2438,Z2438⟩,⟨Z3263,(R Z7153 u74 74),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R (R Z7288 u11 11) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),Z4686,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R Z5528 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6728,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z315,Z3800,Z7501,Z315⟩,⟨Z1172,Z5046,Z1172,Z1172⟩,⟨Z2007,(R (R (R Z5798 u48 48) u112 112) u120 120),Z2007,Z2007⟩,⟨Z2875,(R Z6894 u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z592 68),Z4144,Z7649,(R u68 Z592 68)⟩,⟨(R u32 Z1407 32),Z5203,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨Z3087,(R Z7026 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z859,Z4374,(R Z7768 u64 64),Z859⟩,⟨Z1568,Z5365,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6394,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R Z7194 u11 11),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,Z7423,(R u4 Z153 4)⟩,⟨Z1100,Z4732,Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R (R Z5570 u48 48) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),(R Z6757 u11 11),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3858,(R Z7530 u64 64),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R Z5073 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2027,(R Z5833 u120 120),Z2027,Z2027⟩,⟨(R u57 Z2928 57),(R Z6914 u11 11),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4194 u91 91),Z7671,(R u78 (R u77 Z680 77) 78)⟩,⟨(R Z1472 u13 13),Z5233,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6122 u74 74),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7050 u11 11) u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z914,Z4484,(R Z7812 u110 110),Z914⟩,⟨(R u32 Z1608 32),(R (R Z5400 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2602,Z6470,Z2602,Z2602⟩,⟨Z3412,(R Z7216 u11 11),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3724,Z7444,(R u1 Z176 1)⟩,⟨Z1121,(R Z4955 u91 91),Z1121,Z1121⟩,⟨Z1939,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z6819,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R Z7566 u64 64),(R u68 Z379 68)⟩,⟨Z1288,(R Z5111 u120 120),Z1288,Z1288⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5854,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2951 57),(R Z6958 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z736,Z4260,Z7698,Z736⟩,⟨Z1509,Z5290,Z1509,Z1509⟩,⟨(R u77 Z2336 77),(R Z6186 u11 11),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R Z3233 u64 64),(R Z7111 u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4594 u48 48) u112 112),(R Z7841 u64 64),Z970⟩,⟨(R u65 Z1692 65),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z6534,Z2649,Z2649⟩,⟨Z3493,(R Z7238 u11 11),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7272 u11 11),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4663 u48 48) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R Z5485 u91 91),Z1788,Z1788⟩,⟨Z2680,Z6666,Z2680,Z2680⟩⟩,⟨⟨Z264,Z3780,Z7474,Z264⟩,⟨Z1156,Z5028,Z1156,Z1156⟩,⟨Z1981,(R (R Z5736 u48 48) u112 112),Z1981,Z1981⟩,⟨(R u53 Z2819 53),(R Z6877 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z546,Z4116,Z7634,Z546⟩,⟨Z1363,Z5182,Z1363,Z1363⟩,⟨Z2194,Z5978,Z2194,Z2194⟩,⟨(R Z3050 u91 91),Z6998,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z4342 u48 48) u91 91) u112 112),(R Z7740 u64 64),(R u78 Z785 78)⟩,⟨(R u32 Z1556 32),(R (R Z5323 u91 91) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2442,(R Z6334 u110 110),Z2442,Z2442⟩,⟨(R (R Z3313 u96 96) u112 112),(R (R Z7162 u64 64) u74 74),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,(R (R Z7292 u11 11) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4699,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z6734 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z322,Z3809,Z7506,Z322⟩,⟨Z1179,Z5054,Z1179,Z1179⟩,⟨Z2011,Z5802,Z2011,Z2011⟩,⟨(R Z2883 u64 64),(R Z6898 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R (R Z4162 u48 48) u112 112),Z7653,(R u78 (R u77 Z629 77) 78)⟩,⟨Z1436,Z5207,Z1436,Z1436⟩,⟨Z2233,Z6061,Z2233,Z2233⟩,⟨Z3097,(R Z7035 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z887,(R (R Z4394 u48 48) u112 112),Z7785,Z887⟩,⟨Z1572,Z5382,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6410,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,(R (R Z7198 u11 11) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,Z7427,(R u4 Z158 4)⟩,⟨Z1104,(R (R Z4914 u48 48) u112 112),Z1104,Z1104⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2745 117),Z6781,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3862,Z7543,(R u4 Z351 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5081 u48 48) u112 112),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2033,(R (R Z5841 u48 48) u112 112),Z2033,Z2033⟩,⟨(R u121 Z2937 121),Z6934,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z4228 u48 48) u112 112),(R Z7677 u64 64),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u77 Z1479 77),(R (R Z5261 u48 48) u112 112),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u106 Z2271 106),(R Z6134 u74 74),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3179 u64 64),(R Z7072 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z935,(R (R Z4488 u48 48) u112 112),Z7820,Z935⟩,⟨(R u32 Z1614 32),(R Z5404 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2609,(R Z6490 u64 64),Z2609,Z2609⟩,⟨Z3418,(R (R Z7226 u11 11) u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z3729,Z7451,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1126,Z4967,Z1126,Z1126⟩,⟨Z1948,(R Z5694 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2762 53),Z6827,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3885,Z7575,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1305,Z5130,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5859 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3000 57),(R Z6970 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z740,Z4284,Z7706,Z740⟩,⟨Z1518,(R (R Z5295 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2401,(R Z6198 u11 11),Z2401,Z2401⟩,⟨Z3242,(R (R Z7117 u64 64) u74 74),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4621 u48 48) u112 112),(R (R Z7851 u64 64) u110 110),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2661,Z6546,Z2661,Z2661⟩,⟨Z3501,(R (R Z7244 u11 11) u110 110),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40222 ok40222)
