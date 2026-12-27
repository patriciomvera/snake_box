import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32314 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 918836583665713180) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 139646433362016) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 8560145015501272629268) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 98959536390151) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 139646433361948) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104534031) (lf 1022431474957811738) (lf 52232104534031) (lf 52232104534031)) (node (lf 2007219) (lf 855787294433984550) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 981883683739484212) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 837768493180338228) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962176198) (lf 1044959921408114758) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1148555359906676926) (lf 122060556173406) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1946329101) (lf 125353251864672) (lf 1946329101) (lf 1946329101)) (node (lf 138551150149804) (lf 9371981929517390020684) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 7010429358823966933006) (lf 843875) (lf 843875)) (lf 3457327))) (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1026932871938015260) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022435872064864268) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 990888685111476246) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 117656804573212) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 1144008871808450604) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 1022413883576811558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007269) (lf 7674701315354766327856) (lf 2007269) (lf 2007269))) (node (node (lf 810731505810817156) (lf 1135009369605242938) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 981883682330198068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844703002698) (lf 6493920523659648335884) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227913) (lf 990910679236673616) (lf 3227913) (lf 3227913))) (node (node (lf 122058542596238) (lf 139647037456480) (lf 122058542596238) (lf 122058542596238)) (node (lf 4228325425) (lf 138546787385422) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229092) (lf 990888684574605326) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 6443139100) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1044959917650018318) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 972880883940524058) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 139646903238684) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 9371972904725949218860) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 999895880944042032) (lf 6107586579) (lf 6107586579)) (node (lf 134155989614776) (lf 999920075367235632) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 5972893719) (lf 8926396494) (lf 5972893719) (lf 5972893719)) (node (lf 104465551376534) (lf 102262098214970) (lf 104465551376534) (lf 104465551376534)) (node (lf 9224362949183415074970) (lf 6493992581253686394892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 55528357437477) (lf 94563637493788) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 138546787385428) (lf 55531042054213) (lf 55531042054213)) (node (lf 1044962122311188646) (lf 6789077440436839301140) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3490125))) (node (node (node (lf 79791760605869320014184452) (lf 3441023) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 119854284357660) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1022407285433204758) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510795824) (lf 8560118002699601379364) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 401425) (lf 810743599364210734) (lf 401425) (lf 401425)) (node (lf 1466419) (lf 981880382318870574) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 124809469460574) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980549853) (lf 999920075904106552) (lf 16980549853) (lf 16980549853))) (node (node (lf 50031738724379) (lf 117654187327493) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 981896874993238092) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 8191183108030599725068) (lf 69825364451415) (lf 69825364451415)) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 1035923578652311580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1035947767908532314) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 7010555462912068419604) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 981886979388424220) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022398488668962828) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 8191291198819703324692) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 112155286536199) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349391) (lf 783720899605282860) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465358) (lf 1044959918455324698) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859795) (lf 990906278371524646) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1026919680013271092) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 981883680853704756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999917328870719638) (lf 1022439175163199568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195139) (lf 990910678028714046) (lf 3195139) (lf 3195139))) (node (node (lf 14966546583) (lf 126452763508832) (lf 14966546583) (lf 14966546583)) (node (lf 8523341871) (lf 7516880974) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 6124994650483552600078) (lf 1859779) (lf 1859779)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 3020251171) (lf 1144026463994478620) (lf 3020251171) (lf 3020251171)) (node (lf 5302214723) (lf 1022398488803180558) (lf 5302214723) (lf 5302214723)) (node (lf 7315497005) (lf 891816090379272214) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217805837) (lf 8926265372) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 1144008871808499756) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912656949392) (lf 936839988602601510) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443547829) (lf 7305793455477668479024) (lf 16443547829) (lf 16443547829))) (node (node (lf 1252013892092182534) (lf 981896877879017548) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 9002857885867424645268) (lf 98963563479092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825607806998102042) (lf 7674512144379207122956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 999920078051590232) (lf 3178765) (lf 3178765))) (node (node (lf 794653) (lf 125351842578439) (lf 794653) (lf 794653)) (node (lf 175926021652528) (lf 138546787516494) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892455) (lf 8191183109130111352846) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 138546787287068) (lf 1417261) (lf 1417261)) (node (lf 12248998395249496195084) (lf 1022413882368851988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 990906277566218266) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593105863934074886) (lf 810742499852582956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3288703017) (lf 810743596075876398) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 936849884207251512) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 936852088934760504) (lf 1007675) (lf 1007675))) (node (node (lf 466969) (lf 139646433083399) (lf 466969) (lf 466969)) (node (lf 12416622761) (lf 1144016568389894202) (lf 12416622761) (lf 12416622761)) (node (lf 14832845004) (lf 7674593209172499939340) (lf 14832845004) (lf 14832845004)) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 1026915279751708700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342723) (lf 138546787516500) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 6493947549655459119124) (lf 57731273498697) (lf 57731273498697)) (lf 3490127))) (node (node (node (lf 1646727) (lf 9059926021) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 126450683084828) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1022424877619511318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 7674701308757696561188) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 95666437783598) (lf 11879456911) (lf 11879456911)) (node (lf 3959840787) (lf 1144009971320127534) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1022435875420307518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980353213) (lf 936853188714823742) (lf 16980353213) (lf 16980353213))) (node (node (lf 10404368996933625331722) (lf 1035945570965700694) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9224227824150620029082) (lf 1144026463994495052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 120958896668684) (lf 140202699612375) (lf 140202699612375)) (lf 3211559)) (node (node (lf 88859811084653856798556166) (lf 837768490630152220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 963880284776317062) (lf 8486529214475047567450) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 892971) (lf 846777894947979284) (lf 892971) (lf 892971)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 102262098051100) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1022408384273760268) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 8560289130689348747284) (lf 1663147) (lf 1663147))) (node (node (lf 11476770955) (lf 9060335644) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 9371756731943835041836) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434573) (lf 1022424878559035428) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 990893084902883376) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 918836587491065914) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 981883680853753908) (lf 103915996995733) (lf 103915996995733)) (node (lf 103971162662587912732344344) (lf 1022439175700070488) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326211) (lf 8191246189211708604484) (lf 3326211) (lf 3326211))) (node (node (lf 12819030159) (lf 8926396512) (lf 12819030159) (lf 12819030159)) (node (lf 17114325179) (lf 1035945568885194830) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 846761401870663694) (lf 57731139018789) (lf 57731139018789)) (lf 3277113))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 6443089948) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 1022408384407977998) (lf 6107521035) (lf 6107521035)) (node (lf 16980484301) (lf 990906277297782806) (lf 16980484301) (lf 16980484301))) (node (node (lf 81000834017453136398098436) (lf 126450682527749) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 981879283209945132) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912656949392) (lf 103365904982064) (lf 114912656949392) (lf 114912656949392)) (node (lf 1684415537855905878) (lf 7674737344151785357360) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 1253527) (lf 1135019265209892940) (lf 1253527) (lf 1253527)) (node (lf 12819308711) (lf 9371981916323250487348) (lf 12819308711) (lf 12819308711)) (node (lf 121510733439131) (lf 846759202713157644) (lf 121510733439131) (lf 121510733439131)) (lf 3293453)) (node (node (lf 2617548835) (lf 138547391594608) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 117655261069396) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7674701296663068655630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293509))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1026938369496236060) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531337228) (lf 1022425976996937748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 7674593222366639472676) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187857) (lf 94566926155820) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 810743597954924590) (lf 97318524526761) (lf 97318524526761)) (node (lf 48933972254741) (lf 1044959920468590648) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 8191210153817619808312) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 119852807913479) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 981886980865081402) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 125906229436579) (lf 837765192095219740) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 9371927891819419615318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 990876590349172756) (lf 62129454227529) (lf 62129454227529)) (lf 3342673))) (node (node (node (lf 1646725) (lf 94566925828124) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 1035953265466703900) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 124809334931478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 990906278237306916) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1026916381478387758) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 1026916379263762478) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1022435875822960708) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544902529118) (lf 120959433932868) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14698111115) (lf 1144031962022789206) (lf 14698111115) (lf 14698111115)) (node (lf 103916399665325) (lf 963882476886474828) (lf 103916399665325) (lf 103916399665325)) (node (lf 139652943790294) (lf 990896381021896716) (lf 139652943790294) (lf 139652943790294)) (lf 3375405)) (node (node (lf 11745419427) (lf 963869282075574300) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 1035953265466703968) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811083) (lf 936852086518841364) (lf 811083) (lf 811083)) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 112155823800348) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1022421578413490188) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 846766899965755414) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 9060384796) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 9371864818334892130348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 936838890701586468) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852564565) (lf 936852088397889584) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 102263507648570) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 8043744285419708792884) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384969) (lf 6493893502061884063756) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 8560226106682844512324) (lf 3547567) (lf 3547567))) (node (node (lf 104463940632718) (lf 138547391594592) (lf 104463940632718) (lf 104463940632718)) (node (lf 1564847) (lf 119854284357710) (lf 1564847) (lf 1564847)) (node (lf 130307766132901) (lf 7674593210272011567118) (lf 130307766132901) (lf 130307766132901)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3391859) (lf 1155205) (lf 1155205)) (node (lf 11745468587) (lf 138546787237916) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 936826794463068174) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 846777895350632474) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 8926396444) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1035922479141093420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933443) (lf 1022431476434206768) (lf 5704933443) (lf 5704933443)) (node (lf 1908953) (lf 8191291214212866113584) (lf 1908953) (lf 1908953))) (node (node (lf 1761431) (lf 8926265422) (lf 1761431) (lf 1761431)) (node (lf 104465954128038) (lf 918836585008037946) (lf 104465954128038) (lf 104465954128038)) (node (lf 120410684874907) (lf 7010456379322219577356) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 8338730055520019054755) (lf 810742494416699420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1144034160575987796) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 7674728318260832927758) (lf 128108608413863) (lf 128108608413863)) (lf 3375437))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 1144031961552699420) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 124809334915092) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 7674638258362913259556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957263) (lf 1035922481221517356) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 95663954706478) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308434414017740820) (lf 124808529936464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208915598884980) (lf 990900782021263416) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14564139161) (lf 8926396500) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957843482) (lf 1135009369001033786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 846777894411108364) (lf 53332690001999) (lf 53332690001999)) (lf 3178785)) (node (node (lf 125906229502117) (lf 963865983540641820) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1135024762163822678) (lf 1630279) (lf 1630279)) (node (lf 15638257893) (lf 990882087907393556) (lf 15638257893) (lf 15638257893)) (lf 3490133))) (node (node (node (lf 1384601) (lf 95660598853639) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 126451354222620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784583) (lf 1022413882771505178) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 990888686185218086) (lf 679987) (lf 679987))) (node (node (lf 1812111379) (lf 837768495663366196) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1144009971320225838) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1022431477910601798) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457101795695841518534718) (lf 120960239239248) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 981886983751221386) (lf 1026940570868416602) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916332548268) (lf 1035940071327137868) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288977) (lf 990910674673270796) (lf 6510288977) (lf 6510288977)) (lf 3506477)) (node (node (lf 1384489) (lf 1035926877187244060) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 126451354222688) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 1044938477575929876) (lf 1958125) (lf 1958125)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 102259816349724) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1144052852273938528) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7674728321559367811092) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 98965106622492) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1144052852273938460) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 1022435873004388378) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 936852087726800934) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 98962489376773) (lf 14161191059) (lf 14161191059)) (node (lf 64324987297813) (lf 918833285265195060) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917878962176150) (lf 1022435876628267088) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089213) (lf 127558114312296) (lf 2089213) (lf 2089213))) (node (node (lf 1279038238836817932) (lf 125351037239303) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 1144026463994773580) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 7231790287708884205582) (lf 811075) (lf 811075)) (lf 3309873))) (node (node (node (lf 1335435) (lf 3391851) (lf 1335435) (lf 1335435)) (node (lf 8560118009301034123428) (lf 1035940071326973980) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996995) (lf 124809334849548) (lf 5167996995) (lf 5167996995)) (node (lf 7315693613) (lf 846777895082197014) (lf 7315693613) (lf 7315693613))) (node (node (lf 42333143932939) (lf 119855693643804) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510351) (lf 981879282807242796) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 124807187578918) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 7969849220534656024624) (lf 2007221) (lf 2007221))) (node (node (lf 98966046916740) (lf 112159112151116) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 9371927873127721943092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844703002650) (lf 846758103201513484) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260681) (lf 8191327260602071187536) (lf 3260681) (lf 3260681))) (node (node (lf 999903581216882830) (lf 1035953267547095140) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 516153) (lf 139646433230926) (lf 516153) (lf 516153)) (node (lf 8707908163813707907236) (lf 846777894545326094) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3375425))) (node (node (node (lf 122887) (lf 3252619) (lf 122887) (lf 122887)) (node (lf 12550791339) (lf 125351037141020) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 1022401787740766228) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 120958896783386) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961448974183116652550) (lf 139646432673799) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719405) (lf 1035922479812231212) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 1044959919931719728) (lf 14698602707) (lf 14698602707)) (node (lf 1024123) (lf 1044956071641022512) (lf 1024123) (lf 1024123))) (node (node (lf 204821) (lf 7516831751) (lf 204821) (lf 204821)) (node (lf 1515577) (lf 981886979388637242) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 846766899294666764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077)) (node (node (lf 55528894308389) (lf 963864884028997660) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 139646433230932) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 846759203250028564) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359055))) (node (node (node (lf 1187975) (lf 3473791) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 1135026961187029020) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 1022408384944848918) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488242360368) (lf 855787294299766820) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 663569) (lf 837765197128482862) (lf 663569) (lf 663569)) (node (lf 3959857203) (lf 95663954755630) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 127558584074344) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549821) (lf 1044956072177893432) (lf 16980549821) (lf 16980549821))) (node (node (lf 50031738707987) (lf 117656670437462) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916399648923) (lf 112156629123148) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 855787292689154060) (lf 69825364451407) (lf 69825364451407)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 95665028186140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848774) (lf 119854284406874) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 7674638249566820237332) (lf 909421) (lf 909421)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 102261024309276) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022399588180606988) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 990910675210141716) (lf 1859755) (lf 1859755))) (node (node (lf 2885804043) (lf 5234720773) (lf 2885804043) (lf 2885804043)) (node (lf 34637904994343) (lf 9371729710346070769708) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1022408385884373028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859763) (lf 8191291208715307974694) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1035926879268028468) (lf 12013756563) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 98962489589812) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1777753) (lf 999913474740699216) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 8191327250706466537534) (lf 3227907) (lf 3227907))) (node (node (lf 12819062927) (lf 126450683084807) (lf 12819062927) (lf 12819062927)) (node (lf 69823216705583) (lf 139646433132622) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 846759202847375374) (lf 1859747) (lf 1859747)) (lf 3506485))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 5637783580) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 1022399588314824718) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 936852086653059094) (lf 16980484325) (lf 16980484325))) (node (node (lf 80999653353768227677749252) (lf 6442680327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 8043744281021662281772) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912656949392) (lf 1022431475763118118) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800679) (lf 7674728336952530599984) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 112159112298572) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308723) (lf 1135006070466150452) (lf 12819308723) (lf 12819308723)) (node (lf 122610379350227) (lf 990873291277369356) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195149) (lf 1044957174105440350) (lf 3195149) (lf 3195149))) (node (node (lf 794649) (lf 1135032459349426276) (lf 794649) (lf 794649)) (node (lf 4765294659) (lf 139646433361998) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 855787292823371790) (lf 65427989127239) (lf 65427989127239)) (lf 3547567))) (node (node (node (lf 1171591) (lf 3219847) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 139646433132572) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827885064449117683724) (lf 124807187431444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 990910675612794906) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 837764097616855084) (lf 11745239183) (lf 11745239183)) (node (lf 7583703085) (lf 8043591159733843034158) (lf 7583703085) (lf 7583703085)) (node (lf 14698569875) (lf 1022431476971077688) (lf 14698569875) (lf 14698569875)) (node (lf 2072827) (lf 999902483718062136) (lf 2072827) (lf 2072827))) (node (node (lf 729113) (lf 117656670355540) (lf 729113) (lf 729113)) (node (lf 1515701) (lf 8043744288718243676218) (lf 1515701) (lf 1515701)) (node (lf 16913244378) (lf 990883186882166796) (lf 16913244378) (lf 16913244378)) (lf 3227927)) (node (node (lf 88255274414891845003001860) (lf 94565516541980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 139646433362004) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 846761402273316884) (lf 57731273498665) (lf 57731273498665)) (lf 3178833))) (node (node (node (lf 1187973) (lf 95666437472263) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 7516979228) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 1022425977131155478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 8560145024297365651492) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 963865986695086126) (lf 14026940559) (lf 14026940559)) (node (lf 1482931) (lf 963865984212058158) (lf 1482931) (lf 1482931)) (node (lf 103366625961301253300994070) (lf 1044959920871243838) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664395965) (lf 120959031279678) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 117656670568534) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 981896874993287244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070935) (lf 999902480765272076) (lf 14967070935) (lf 14967070935)) (lf 3227943)) (node (node (lf 10847144904496058220550) (lf 918833285130780700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035937878814244998) (lf 1035947768579670106) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909411) (lf 7010591491709087449108) (lf 909411) (lf 909411)) (lf 3293529)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1135009369000722460) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1022413881831981068) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624254603) (lf 5637373957) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743823) (lf 837764094328520748) (lf 34637770743823) (lf 34637770743823)) (node (lf 62128917192783) (lf 1022425978070679588) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566565) (lf 8191183127821809025072) (lf 8389566565) (lf 8389566565))) (node (node (lf 46732801122323) (lf 102263507501114) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 98962489638964) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 1044959922616074328) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 8560181070686570725444) (lf 3416479) (lf 3416479))) (node (node (lf 14966513807) (lf 7516979207) (lf 14966513807) (lf 14966513807)) (node (lf 12819325103) (lf 117655261069390) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280644) (lf 7674584203072756809742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881))) (node (node (node (lf 172037) (lf 3506545) (lf 172037) (lf 172037)) (node (lf 3154468875) (lf 125351037091868) (lf 3154468875) (lf 3154468875)) (node (lf 13758980291) (lf 1022413881966198798) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 846773497304055834) (lf 16980484269) (lf 16980484269))) (node (node (lf 112711552835723) (lf 126452763508764) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 981879284283686956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 124807187660848) (lf 1728595) (lf 1728595)) (node (lf 2007257) (lf 990900781484392496) (lf 2007257) (lf 2007257))) (node (node (lf 1237139) (lf 8926167118) (lf 1237139) (lf 1237139)) (node (lf 12819308695) (lf 1135006070466281524) (lf 12819308695) (lf 12819308695)) (node (lf 121510733373595) (lf 990874390789013516) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 11208532131) (lf 139646903238768) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 119853210615892) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 990896381156114446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3162439))) (node (node (node (lf 139271) (lf 3441021) (lf 139271) (lf 139271)) (node (lf 90673421184014633310388236) (lf 1035945568885194780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301387) (lf 936830092997951508) (lf 121510062301387) (lf 121510062301387)) (node (lf 139654017630382) (lf 6789194542823244169252) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1140973581) (lf 963864887183458348) (lf 1140973581) (lf 1140973581)) (node (lf 97318524526737) (lf 837765194645454894) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308436063486623812) (lf 124807321976894) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2072701) (lf 8560145035292481929272) (lf 2072701) (lf 2072701))) (node (node (lf 14563877015) (lf 8926265428) (lf 14563877015) (lf 14563877015)) (node (lf 32439015923739) (lf 1026922976333529146) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 990888684440387596) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 99517413531813) (lf 918829986595848220) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 1026938369496318038) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 8191048004439824875540) (lf 62129454227497) (lf 62129454227497)) (lf 3375445))) (node (node (node (lf 1253521) (lf 94567060045852) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 125351842578460) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1044959918186889238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 1044956070835716132) (lf 974899) (lf 974899))) (node (node (lf 936845489248256140) (lf 1035923580733145134) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1532083) (lf 1035923578652721198) (lf 1532083) (lf 1532083)) (node (lf 119311441748167) (lf 124809335308356) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 972886383780364358) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698373275) (lf 119855693693018) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 981896875395989580) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018385) (lf 8191210129628363997196) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 15503515811) (lf 981883680853491740) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 125351842578528) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 972880883537870868) (lf 811051) (lf 811051)) (lf 3440987)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 963882476215304220) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1022424876948422668) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 6494001593950499291158) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 117653515763717) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 94563637772332) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192777) (lf 1022435873675477028) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 972880885416919088) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840616371656237060) (lf 102263641866298) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025301) (lf 963869282746941492) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 7674485122781442850828) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 999920076709412932) (lf 3383707) (lf 3383707))) (node (node (lf 122056126677134) (lf 139646433230853) (lf 122056126677134) (lf 122056126677134)) (node (lf 17114325167) (lf 1144034160575987790) (lf 17114325167) (lf 17114325167)) (node (lf 128108474179749) (lf 990883187016384526) (lf 128108474179749) (lf 128108474179749)) (lf 3473723))) (node (node (node (lf 1220741) (lf 3424627) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 139646433083420) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 1022431474152505358) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 990893083426488346) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046280383705464964) (lf 9060614172) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 94565516967980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5704933395) (lf 936845487771353136) (lf 5704933395) (lf 5704933395)) (node (lf 1908921) (lf 8560226095687728234544) (lf 1908921) (lf 1908921))) (node (node (lf 1677910037) (lf 9060483150) (lf 1677910037) (lf 1677910037)) (node (lf 104465954128022) (lf 918836586081779770) (lf 104465954128022) (lf 104465954128022)) (node (lf 9224371956933029675210) (lf 7674539165976971395084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293455)) (node (node (lf 1351717) (lf 837764092583575580) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 125351037239380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 8191237152325639897102) (lf 131407143297191) (lf 131407143297191)) (lf 3391821))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 119853210615836) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 1022439171136667668) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 990888686051000356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 139277) (lf 94566926385196) (lf 139277) (lf 139277)) (node (lf 97318457409680) (lf 1035923578652573742) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486509076) (lf 114361826762832) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915598884972) (lf 990906279579484216) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269787) (lf 138547391594580) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 1144016568389992506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701911) (lf 7010591487311040937996) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 6641602578041397330052) (lf 981880382318559260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1144031961552781398) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 990883187419037716) (lf 15638257865) (lf 15638257865)) (lf 3408215))) (node (node (node (lf 1646745) (lf 95666571690012) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1135033558256893980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523106831) (lf 124807187480602) (lf 44535523106831) (lf 44535523106831)) (node (lf 111830139851395718072385586) (lf 8560081975002093977638) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 918833288956182580) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 8486529190285791756334) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022435875957178438) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114718431) (lf 999913479102775376) (lf 17114718431) (lf 17114718431))) (node (node (lf 1946378261) (lf 119855693824090) (lf 1946378261) (lf 1946378261)) (node (lf 138551150198964) (lf 112157703012428) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401457315920) (lf 999920072951316492) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861)) (node (node (lf 2751782949) (lf 98963563118620) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1135033558256894048) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7305766418486741418004) (lf 1941731) (lf 1941731)) (lf 3162463))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 102260219002908) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 9371981942711529554020) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 990899680093700116) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 102263507337244) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349415) (lf 783720898799976492) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929465414) (lf 124809334964250) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056403) (lf 990896382766727206) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 98964972765236) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 918833286473154612) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 972895731106496662) (lf 120960238510160) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2081020) (lf 990906279982137406) (lf 2081020) (lf 2081020))) (node (node (lf 10403111055) (lf 125353386082400) (lf 10403111055) (lf 10403111055)) (node (lf 4228341807) (lf 119852807913550) (lf 4228341807) (lf 4228341807)) (node (lf 1876195) (lf 990873291411587086) (lf 1876195) (lf 1876195)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3457387) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 112157702848540) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1022439170599796748) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 990893083158052886) (lf 8389501005) (lf 8389501005))) (node (node (lf 24740957921293) (lf 119855827861532) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155303) (lf 94564443127852) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 1022424878693253158) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 990896383437815856) (lf 16980549861) (lf 16980549861))) (node (node (lf 98966248267908) (lf 112159112200268) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002839869819446395028) (lf 1026919677798645812) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844702937114) (lf 7010429357724455305228) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293449) (lf 999920077514719312) (lf 3293449) (lf 3293449))) (node (node (lf 237593) (lf 1035953267681312868) (lf 237593) (lf 237593)) (node (lf 516145) (lf 126451354222670) (lf 516145) (lf 516145)) (node (lf 9003056068993060733092) (lf 7674674275065304383502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408193))) (node (node (node (lf 188423) (lf 3309943) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 126450682986524) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 1022407285298987028) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 999902481704796186) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961593089371192508422) (lf 139647037456412) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695688749) (lf 9371981911925203976236) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134467) (lf 124807187726392) (lf 14430134467) (lf 14430134467)) (node (lf 1040507) (lf 8560289146082511536176) (lf 1040507) (lf 1040507))) (node (node (lf 3825410069) (lf 138547391594574) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 102261024522298) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766861) (lf 7674584201973245181964) (lf 139103053766861) (lf 139103053766861)) (lf 3293461)) (node (node (lf 55528894341157) (lf 981879282806915100) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1144039658134208596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7969669061156398088212) (lf 1908841) (lf 1908841)) (lf 3440975))) (node (node (node (lf 1253511) (lf 3506559) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 1144034160575987740) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 1022413882503069718) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312604388730732592) (lf 120958896865316) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 918829990421299246) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 1035923578652622894) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 1022424880303865918) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484317) (lf 8560289150480558047288) (lf 16980484317) (lf 16980484317))) (node (node (lf 50031738707979) (lf 117656804655190) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916399583387) (lf 1026932871938031692) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364418639) (lf 936852085981970444) (lf 69825364418639) (lf 69825364418639)) (lf 3309861)) (node (node (lf 1368103) (lf 1135002771930857500) (lf 1368103) (lf 1368103)) (node (lf 118210990497987) (lf 1135026961187078234) (lf 118210990497987) (lf 118210990497987)) (node (lf 893027) (lf 990888684977258516) (lf 893027) (lf 893027)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1026922976333217820) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022401787203895308) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 999920073488187412) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 8926117916) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 810742497369554988) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1022413883442593828) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 846777896827027504) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 98964972896308) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 98963563331636) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 1044959922079203408) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 999920076306759742) (lf 3260675) (lf 3260675))) (node (node (lf 14966546575) (lf 126452897726560) (lf 14966546575) (lf 14966546575)) (node (lf 12819325103) (lf 981902372551442510) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7305586271203111387150) (lf 1876069) (lf 1876069)) (lf 3522869))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 117653516173340) (lf 3020251147) (lf 3020251147)) (node (lf 5302214667) (lf 1022401787338113038) (lf 5302214667) (lf 5302214667)) (node (lf 15906676941) (lf 972880883672088598) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 9060483100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 963864884700430380) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027423888) (lf 124809335062566) (lf 14027423888) (lf 14027423888)) (node (lf 8523800663) (lf 990899681972748336) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977019793414) (lf 1026932874152804428) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416606375) (lf 1144013269855109172) (lf 12416606375) (lf 12416606375)) (node (lf 122610379350219) (lf 8191020978444014092300) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 794641) (lf 126452763590758) (lf 794641) (lf 794641)) (node (lf 97322144410151951708749891) (lf 981902372551442516) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 936852086116188174) (lf 57731273252903) (lf 57731273252903)) (lf 3490115))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 981902372551442460) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 1022421578950361108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 999920073890840602) (lf 17114718439) (lf 17114718439))) (node (node (lf 11745222795) (lf 918828890909671468) (lf 11745222795) (lf 11745222795)) (node (lf 7583703081) (lf 810743596881182766) (lf 7583703081) (lf 7583703081)) (node (lf 981902380672499858) (lf 1022435875017654328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089211) (lf 7674701319752812838968) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 119852807913477) (lf 5973155865) (lf 5973155865)) (node (lf 1515689) (lf 963872581281824826) (lf 1515689) (lf 1515689)) (node (lf 138553297944780) (lf 846773496364531724) (lf 138553297944780) (lf 138553297944780)) (lf 3277079)) (node (node (lf 99517413499043) (lf 1144008871808172060) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 981902372954128470) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 7010456383720266088468) (lf 62129454243913) (lf 62129454243913)) (lf 3244369))) (node (node (node (lf 1253509) (lf 119855693643783) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 138546787385372) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707800064226900869260) (lf 1022431474689376278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 7674728330355460833316) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 981880385204600878) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 981880382721572910) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151126) (lf 1022425980218163268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9335178535360133824700) (lf 999903583498125374) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111123) (lf 117656804786262) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 112156629172300) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114587355) (lf 1044938477039058956) (lf 17114587355) (lf 17114587355)) (lf 3260711)) (node (node (lf 11745435815) (lf 98961281417244) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 1135026961187209306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 990893083023835156) (lf 909387) (lf 909387)) (lf 3342681)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 1144016568389681180) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1022418279878557708) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 846761402407534614) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 8926167068) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 837764095133827116) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 936838889090973732) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 8560118009296671146032) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 102263507550266) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 1035926877187506228) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 124809469722718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3449251) (lf 990906280384790596) (lf 3449251) (lf 3449251))) (node (node (lf 14966841495) (lf 9060614240) (lf 14966841495) (lf 14966841495)) (node (lf 140200551866543) (lf 1144031961552699470) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 8191093037137563779086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035))) (node (node (node (lf 303109) (lf 3539313) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 126450682937372) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 1022424877082640398) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 990888685379911706) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 126452897726492) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 9371927868729675431980) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1022424879364341808) (lf 5839167571) (lf 5839167571)) (node (lf 2007225) (lf 8560181059691454447664) (lf 2007225) (lf 2007225))) (node (node (lf 14429642899) (lf 117656670355534) (lf 14429642899) (lf 14429642899)) (node (lf 12416508055) (lf 1144013269855240244) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066907) (lf 6493947545257412608012) (lf 122610245066907) (lf 122610245066907)) (lf 3211535)) (node (node (lf 12013838499) (lf 139647037456496) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 119854284357716) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8191210130727875624974) (lf 131407277777095) (lf 131407277777095)) (lf 3260743))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 11068532859376786292748) (lf 117655261069340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 1022431474555158548) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913489) (lf 846773497975144484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 139279) (lf 94566926254124) (lf 139279) (lf 139279)) (node (lf 797232803100295312) (lf 918829986730311726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 124807724630084) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756268) (lf 7674728341350577111096) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 125353251864660) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751532957909034) (lf 1035930175722487866) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 8191147079233580695564) (lf 53332690034767) (lf 53332690034767)) (lf 3490077)) (node (node (lf 125905692598437) (lf 95662746484764) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 1035945568885276758) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13282128667113555558440) (lf 6493992585651732906004) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424597))) (node (node (node (lf 1384593) (lf 95660598853637) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 1135032458745249820) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232238784587) (lf 1022407285701640218) (lf 52232238784587) (lf 52232238784587)) (node (lf 811091) (lf 6789194543922755797030) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 95666438012974) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 95665028595758) (lf 1466531) (lf 1466531)) (node (lf 119311441748119) (lf 1022439174357893188) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 999907981544636486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120409073868947) (lf 119855827910746) (lf 120409073868947) (lf 120409073868947)) (node (lf 139100906021037) (lf 981896876469731404) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338137) (lf 990899679556829196) (lf 6510338137) (lf 6510338137)) (lf 3440941)) (node (node (lf 15503581351) (lf 98962489376796) (lf 15503581351) (lf 15503581351)) (node (lf 4899528773) (lf 1135032458745249888) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 120958896734228) (lf 614443) (lf 614443)) (lf 3473755)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 981896874993221660) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 1022425976460066828) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 6789194535126662774806) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 117656670355484) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 94564443078700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 124809335046180) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852433461) (lf 120958896963632) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 1026922978548154426) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 9371909858729212428340) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311374549144) (lf 990869992742436876) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 122058542629014) (lf 139646903238752) (lf 122058542629014) (lf 122058542629014)) (node (lf 2089151) (lf 125351037239374) (lf 2089151) (lf 2089151)) (node (lf 130307497435301) (lf 846773496498749454) (lf 130307497435301) (lf 130307497435301)) (lf 3506491))) (node (node (node (lf 1351813) (lf 3473779) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 117653516222492) (lf 12550774955) (lf 12550774955)) (node (lf 981896882577490058) (lf 1022435872199081998) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523751535) (lf 891816090647707674) (lf 8523751535) (lf 8523751535))) (node (node (lf 918828891447050372) (lf 138547525812252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 1135001672419639340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 1022435874480783408) (lf 6107619411) (lf 6107619411)) (node (lf 1777849) (lf 990910677089189936) (lf 1777849) (lf 1777849))) (node (node (lf 204823) (lf 125353251864654) (lf 204823) (lf 204823)) (node (lf 101167016493206) (lf 9371864826031473524794) (lf 101167016493206) (lf 101167016493206)) (node (lf 9224371956933029675162) (lf 990876589812301836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326223)) (node (node (lf 24741763391523) (lf 918828887084204060) (lf 24741763391523) (lf 24741763391523)) (node (lf 1613893) (lf 126450683084884) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999238) (lf 990906276760911886) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3440973))) (node (node (node (lf 598041) (lf 3383707) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 1026940568519524380) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1044959918052671508) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992464) (lf 8560081973902582349860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 1135001673023848492) (lf 3288473613) (lf 3288473613)) (node (lf 97318457376912) (lf 95665028448302) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 124809066807384) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 8191291218610912624696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50029725442067) (lf 139646903238740) (lf 50029725442067) (lf 50029725442067)) (node (lf 94905178124557991190806554) (lf 1135009369001164858) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 7674674273965792755724) (lf 69825498701903) (lf 69825498701903)) (lf 3244321)) (node (node (lf 8412490009117514285188) (lf 95663954444316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 1144031961552912470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 6789194534027151147028) (lf 15638241481) (lf 15638241481)) (lf 3424599))) (node (node (node (lf 1646761) (lf 98959536390149) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 1144040757645852700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61029271347279) (lf 1022424877887946778) (lf 61029271347279) (lf 61029271347279)) (node (lf 2007267) (lf 846777896155938854) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 98964972666932) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1135002771931398190) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 124809335324742) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114718399) (lf 120960776110168) (lf 17114718399) (lf 17114718399))) (node (node (lf 1946378253) (lf 1135026961791287386) (lf 1946378253) (lf 1946378253)) (node (lf 138551150198956) (lf 1135019264605683788) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 1044956069225103372) (lf 1859683) (lf 1859683)) (lf 3359023)) (node (node (lf 3288670247) (lf 1135006070465789980) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1144040757645852768) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 7674701299961603538964) (lf 2056429) (lf 2056429)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 963872580610506780) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 1022395190134030348) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 990906277163565076) (lf 1958059) (lf 1958059))) (node (node (lf 2885787659) (lf 102263641554972) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 8043564137036567134252) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364581849158054887438) (lf 1022439171539320858) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056371) (lf 7674728331454972461094) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 98962489376775) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 918833287546896436) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999917878962077846) (lf 124809335406672) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3162371) (lf 8191291221909447508030) (lf 3162371) (lf 3162371))) (node (node (lf 12819062935) (lf 126450683084805) (lf 12819062935) (lf 12819062935)) (node (lf 8523341883) (lf 6443139150) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 8191020979543525720078) (lf 1892579) (lf 1892579)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1135019264605519900) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 1044959917515800588) (lf 5167996939) (lf 5167996939)) (node (lf 8389500973) (lf 855787293360242710) (lf 8389500973) (lf 8389500973))) (node (node (lf 42333143965709) (lf 6442680325) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 94565516869676) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027423944) (lf 1022425978204897318) (lf 14027423944) (lf 14027423944)) (node (lf 16980549813) (lf 8191210149419573297200) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 963882479369502796) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1035926877187604532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 7231790286609372577804) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326217) (lf 1044956073788506192) (lf 3326217) (lf 3326217))) (node (node (lf 237585) (lf 125353251962980) (lf 237585) (lf 237585)) (node (lf 466993) (lf 1135033558256894030) (lf 466993) (lf 466993)) (node (lf 9003074083391570215076) (lf 990893082621181966) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473729))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 7516880924) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 1022408384810631188) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 990899680496353306) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 783720902088310828) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 1144008871808729132) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 1022424879901212728) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 855787295641944120) (lf 1007707) (lf 1007707))) (node (node (lf 5972893717) (lf 139646903238734) (lf 5972893717) (lf 5972893717)) (node (lf 1405154423310975000) (lf 102262098264122) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 138553297944780) (lf 8191093036038052151308) (lf 138553297944780) (lf 138553297944780)) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 94564442800156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1144040757645852756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 990874391325884436) (lf 62129454243941) (lf 62129454243941)) (lf 3457359))) (node (node (node (lf 1384583) (lf 3539327) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 125351037239324) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629901) (lf 124807187447830) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 999902482375884836) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 95666437734446) (lf 9731956877) (lf 9731956877)) (node (lf 3959840803) (lf 95665028497454) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 936853182742134846) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484285) (lf 882809993186279486) (lf 16980484285) (lf 16980484285))) (node (node (lf 10404224881745549475850) (lf 1026938371710943318) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224227824150620029098) (lf 112157702864972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357932668993614) (lf 972880883000999948) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3162407)) (node (node (lf 10846892702916925472774) (lf 1144009971319816220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023044291) (lf 1144034160576036954) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 8191147083631627206676) (lf 893003) (lf 893003)) (lf 3227993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 1035930175722176540) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022407284762116108) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 1044956069761974292) (lf 2056363) (lf 2056363))) (node (node (lf 10403029131) (lf 5234720775) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 810742498443296812) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 124807187562532) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126034062429536434) (lf 7674674293757002055728) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7748434236364146507923) (lf 1135006071070359604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1144013269854961716) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106603593) (lf 124809335472216) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 7674737355146901635140) (lf 3293443) (lf 3293443))) (node (node (lf 14966841499) (lf 7516979205) (lf 14966841499) (lf 14966841499)) (node (lf 1564859) (lf 117654187327566) (lf 1564859) (lf 1564859)) (node (lf 59930430971941) (lf 6493947546356924235790) (lf 59930430971941) (lf 59930430971941)) (lf 3178809))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 3154468899) (lf 119852807864348) (lf 3154468899) (lf 3154468899)) (node (lf 6107521091) (lf 1022407284896333838) (lf 6107521091) (lf 6107521091)) (node (lf 15906676909) (lf 999902481436360726) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017446539126980612) (lf 125353251864604) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 9371909854331165917228) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027391120) (lf 1044959919260631078) (lf 14027391120) (lf 14027391120)) (node (lf 7986798679) (lf 8560172052492199690288) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 112159112429644) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416606359) (lf 9371972909123995729972) (lf 12416606359) (lf 12416606359)) (node (lf 122610379350171) (lf 6493929530858903093260) (lf 122610379350171) (lf 122610379350171)) (lf 3260685)) (node (node (lf 1297089471120080912) (lf 1135033558861054054) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 13356277955) (lf 117654187327572) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 972880883135217678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 117654187327516) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1022424877485293588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911023) (lf 1044956070164627482) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 94566926106668) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 8486313017503677579310) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 46734814781461) (lf 124809335210040) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 990896383974686776) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 119855693643860) (lf 10268893333) (lf 10268893333)) (node (lf 1515673) (lf 981886979791339578) (lf 1515673) (lf 1515673)) (node (lf 16913244364) (lf 7305703363693911605260) (lf 16913244364) (lf 16913244364)) (lf 3326231)) (node (node (lf 125905692565667) (lf 810743593928343580) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 981902374027870294) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 7674539170375017906196) (lf 62129454243881) (lf 62129454243881)) (lf 3260753))) (node (node (node (lf 1384581) (lf 94560953008133) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 139646433230876) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132620) (lf 1022435872735952918) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7674737337554715590692) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 95666437881902) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 981880383795314734) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1022431477776384068) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2089087) (lf 1044939579771912254) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 1135024762768031830) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1144026463994544204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587351) (lf 7674701295563557027852) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 15503532199) (lf 98961684070428) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575462789254) (lf 1144034160576168026) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909355) (lf 855787293226024980) (lf 909355) (lf 909355)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 11879653541) (lf 112155421147164) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 124807187365900) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 6493992586751244533782) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 5637373959) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 918828888426643500) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1022431475628900388) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 855787295105073200) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 981886982274367546) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 1144013269855010868) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210304249880) (lf 127558584336488) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795))) (node (node (lf 14966841487) (lf 138546787385349) (lf 14966841487) (lf 14966841487)) (node (lf 17114325179) (lf 119853210615886) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076771388835266596) (lf 846767998940528654) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391803))) (node (node (node (lf 565253) (lf 3359091) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 7516831772) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 1022425976594284558) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413527748780) (lf 8191147086930162090010) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 774698310208405636) (lf 7516422149) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1026915279752134700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 936845486160740400) (lf 6107603027) (lf 6107603027)) (node (lf 16443449529) (lf 990906279042613296) (lf 16443449529) (lf 16443449529))) (node (node (lf 14429642899) (lf 119855693643854) (lf 14429642899) (lf 14429642899)) (node (lf 12819259559) (lf 918836583800078394) (lf 12819259559) (lf 12819259559)) (node (lf 122610245001371) (lf 846761401736445964) (lf 122610245001371) (lf 122610245001371)) (lf 3244303)) (node (node (lf 11476983971) (lf 783720896249823260) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1135026961187029076) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7305793436785970806798) (lf 131407277777063) (lf 131407277777063)) (lf 3342663))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 11068532857727317475340) (lf 1135024762163740700) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849541) (lf 1022435872601735188) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 7231916400593078714404) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473615) (lf 1026915281966759980) (lf 3288473615) (lf 3288473615)) (node (lf 97318457409704) (lf 918829987938271278) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974708232082422267924) (lf 124807858847814) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711436586065756268) (lf 990899682509619256) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877013) (lf 126452763508820) (lf 14563877013) (lf 14563877013)) (node (lf 11585104751532957909018) (lf 102262098362426) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 8560081960708442816524) (lf 69825498701915) (lf 69825498701915)) (lf 3522845)) (node (node (lf 125906229469349) (lf 95663149137948) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026932878649892996) (lf 117655261151318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282160193960214593576) (lf 846766899831537684) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3473749))) (node (node (node (lf 1646737) (lf 95666437472284) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1144039658134208540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 1022408385213284378) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 846773498109362214) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1135002772535476270) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1135002771931267118) (lf 1466515) (lf 1466515)) (node (lf 122610110881991) (lf 1044959921273897028) (lf 122610110881991) (lf 122610110881991)) (node (lf 14093884496544365527102) (lf 972891881338503248) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868939) (lf 1026940570734198874) (lf 120409073868939) (lf 120409073868939)) (node (lf 139100905971885) (lf 1026932871938179148) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338129) (lf 990906276626694156) (lf 6510338129) (lf 6510338129)) (lf 3457325)) (node (node (lf 8486285992611741450374) (lf 1026919677798285340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1144039658134208608) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 999902481302142996) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 112156629106716) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1022431474018287628) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 846773497035620374) (lf 8389501029) (lf 8389501029))) (node (node (lf 7453250302387237781643) (lf 117653515763719) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 94565516820524) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 1044959919126413348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2072821) (lf 999902483181191216) (lf 2072821) (lf 2072821))) (node (node (lf 83572884127876) (lf 102263507779642) (lf 83572884127876) (lf 83572884127876)) (node (lf 6936804533563976614036) (lf 981883681256456244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 999920076843630662) (lf 3211529) (lf 3211529))) (node (node (lf 122058542629006) (lf 139646433230855) (lf 122058542629006) (lf 122058542629006)) (node (lf 17114325167) (lf 7516979278) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 7674638246268285353998) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522875))) (node (node (node (lf 1613957) (lf 3506547) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 119852807913500) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 124809334865934) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 936852086921494554) (lf 7584211023) (lf 7584211023))) (node (node (lf 918828891648401540) (lf 139646432673797) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 1144008871808598060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 124809335144496) (lf 6107586627) (lf 6107586627)) (node (lf 15638143161) (lf 8191327243009885143088) (lf 15638143161) (lf 15638143161))) (node (node (lf 3825410071) (lf 126450682937351) (lf 3825410071) (lf 3825410071)) (node (lf 104465954029718) (lf 102261024473146) (lf 104465954029718) (lf 104465954029718)) (node (lf 9224371956933029609626) (lf 8191048000041778364428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 55528894275619) (lf 94563234840604) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 7516979284) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071984270166999206) (lf 6493929535256949604372) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457357))) (node (node (node (lf 598057) (lf 3408255) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 1035947767908483100) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 1022401787874983958) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488510992432) (lf 990893084097576996) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 1144008872278605868) (lf 5435957261) (lf 5435957261)) (node (lf 97318323159184) (lf 1144009971320078382) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 15235514556) (lf 52232775721031) (lf 52232775721031)) (node (lf 208915598835820) (lf 990910677626060856) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 50029725442059) (lf 981902375437156438) (lf 50029725442059) (lf 50029725442059)) (node (lf 105016045559987) (lf 1144016568390123578) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909938767) (lf 990893082486964236) (lf 52232909938767) (lf 52232909938767)) (lf 3277089)) (node (node (lf 8412526037914533249156) (lf 1026916379263352860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1026940568519573594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 846773496901402644) (lf 15638241449) (lf 15638241449)) (lf 3473751))) (node (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 138546787516444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 1022425977399590938) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 8560118003799113007142) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 963869285229969460) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 1144009971320356910) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1022439174492110918) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114587327) (lf 999917877149286488) (lf 17114587327) (lf 17114587327))) (node (node (lf 15944730714125) (lf 1144034161046044762) (lf 15944730714125) (lf 15944730714125)) (node (lf 1135011022429913260) (lf 1144026463994642508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 6051198666989325418510) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 3825541159) (lf 1144013269854748700) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 138546787516512) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 990896381558767636) (lf 1941707) (lf 1941707)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p32314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420e83e871e9f5303dc0954b959f52154c2aa855717293ea67d48ba30abe2f6a7d4c5610ac62e3a5e8cb970aca2f325cdcbd10ab22e6a5c6c55b0aba2e32395cfa90e554206026804f068120ee423883b0cf51d663ac873390921cca83fc8430eb91f7e35784e90fbe16ba83ec84b0e5541ee0ca833ca0f304e419e5077809a013c19e497992f225dc03f49859302261403f507580c20724839c0030e3d41c683887208fcf1f9c838c8430f9941be0ac807e8fef1ab42b084bd0a461fdc403879d10ca0d642f786f8a0db08ac1ac4f7d9e821a547be506b86b21e7c29450698406071a833c6cf0a7e18143805065a08e150430984cb099208fc11d802ca0c7189c36d506185f60be4803479f8f3e1eac3fc46f78d8e155c37b47dd908e1f7282fc8070f914176078807ea0b71eac3cf48199062206282cc2c305311bde1c386f690b7216c3ca86f38d8a1bcc3398354a0af3dcc42650558cbe0b0415b50538bfa17e41ce8700a0a312f42a98520a09f01f416f504d8c3a3f72825c85110011f0e42e87c29f9f16047e750498d56190c37850478c121a242a0504587b616ba7fbc8051fed410e2e3865ea08321743d1503f882a01fa79cc6d11e6e0db479c82f905f64032391c72300c13cde3688611048a091c79b47938ffa1e4a81ec4bd09d940ee098807e8e371c6c3b847f18fe21bc281cc17d04a9209631e86f08bef20942fb500b8da21a3417c82fb2016150a389c713109d40de24886609f870bcc7ec47f18d8e216c42f871b0e2621343f88fc30bce1b6a81ac2430c2540ce8038612a03f407c3ee503190ba1fba7fbc6c70a4a148c2f68ff6a05f1b1437b502d8da2091c0bb836c9eff191c37b48058d86216c42f871b0e2621343f88f7e8e2f1c5c4024f498da23d227f9c38f1fe540ae28684eca0531b44179838f06d1409e303902485b704e40ce42d785b601d416b50258da20e4438050238da205cc7f8502182720d0236ac6250da9407e42388608dab1b1436a8fd7203b1b1435586430de516ce2c085b2a037189436fc6950dbd406610a820f0b41405e2c3858b03ed208638d88210bed405638b87f6a027158c36290110daa213438d87ef10b63d7a808c5630856191c36286670cd61bc42568520a01f21443f8500d8876402e21c802ca01308f47e2c6d105e63f12803c437086600b2802c6f1095b12b43f85003813a0ee4086802ca0030dd431982789fff0a9416e4ffd8596197a7fdc5c70b613fe67ea88609fef19c43784ff58b12162c0164ff38da20bcc1b74ff1898615ac2a14fef8d5a15943784fed90aa1efe41887be9fd718742488421015211327f4c65f1fcf213c428882a9fcb3cf44144fe38c3a3f4432f877d10ba20a27c9c6351f253f8631e8fdf8d8a1bca7eec2cb0cc13f6e2c286a50c5616827ecc13906753f5e7d9885a9f971b147e54fd5908e205a7e9c231052d3f4611382c5052d208e41185f69f9f0f6c2d947df903220c43ef4fcd81da0b727e5c22707120b0c7e4c6f91f620a5a7e3c5f70fea20c44124fc5871e0d9a7e1c6c70a4219ac36c4fc18bd217d4330828909113efe25a84e89f7b130c2b581390a111bc636286f09f7714842268fb98fde21743dc4fb784620b1c14b4fb58fde3ece42e884c8f0320c43c04fb18f0220c44314723904e1c8a7d7c2f70d1e042419d4fad875e0faa7d5c04f0b6e0aa40fb4329807a083c0d981de863f0c7c3408328816f00e413580b69f53212c3ad4fa7898614f27d2c10302021a3a7d1c2ed06cd3e86175833a9f3f00ec35181249f3b13c43474f9b8076055403f4f99836607727cbc6a306453e56108820f04f13cc679883ef0812102c2344f938da208f4309411d81fe04727c8c0ff02aa04727c7c2390c6a10d43094f8d89fa1a3a7c5c40b095d3e26028840f00fd3e1e13582de9f0b09bc3b14f838c6a09e23b1c039016d000e42587628003002c001800100c20f7438e87b390921eca36ec71b109a1b727c0c6c30f2a1e7438d8717109a1fdc7bfc5230a4a19ac7bec5e70db93d3611e827f04f20db404780ed01711c560e287148bcb179436e884d0e361e5441b83550be619ea2f2c5e50bd219ec1aa883b108e1e623dec0fd02451c561e18699015215fc2cb880d0e2a1dd43de8f4d0bea113a7bdc0730a393de625a850d09d13dde0b6817100593dd626186cf0a8610e41f54f7390ba1e527b8c18506813dbe7ad857a895b1c4c42f44a7894e01dc2564f6d891e10842264f359e6a150a7a6c6291e993dae362838b0c9208c437b8f4f06b129e60d48a789e8f15fc34d86231e8d3da617683269ecf0674155819a9ecb14342bd459f8b0a167a7b1c74b10861cda7b0c6cf086a15027afc6c50c8e10ac37886710a411ea63658631086a1bb433f85408e331c643d44f5d85e61a3a7adcf3d0ffd3d661e5802c9eaf1a5c31386d69eab1b4417983669ea71ba43824f518d8a1bd437b86670bc61b5a7a7c85f0f2f21443cb4f4d8152095a7a5c2e306a93d26179824306cd3d1e0e285969e8b123c2bd4f438d8a1fbc3f8871b0e26213442f86d50bc61bc2411c85110453d0636384b70a413cfe161864907120ea437987a31e7b217442d4f3b8e2e219279cc5410d1a0db279bc5411e6b1324265802c9e67161c32781f50b853cc61da83f09e5f156421083db09093cb6039807905bd) (ReplayFast.packedGroup 6 0x3f8e21585209fa31f543f94fcb898614ea7e4c3c30b250d76118835c9f831c1c3884fbb884a3d027d9c03121293ea6361908a9baf0bf46eb4f878d9e41927bec6c920d53dd63258fc09ebf1b147e44f4d8d8e3eea7a5c6d11e99179636185e49e7f161486347df8b021f7a3fbc6c90fed3cd63618f7c9e630b147f14f2f8d9e3cd242ec6c51e7d21463579044909719247e5484980a23cc2423c0511ee921162b18f5e9087191479745b18b0216c2420c6d1212d20fe3648f4a907b01147d445af8b0216ba152c04f054920de3628fb290631b24836482f8d8e4142413c03520d1207e3619062902b19047e8480b81da3e1a1acc6c906b1164e2bf8592822f00cc08b41c9806a07220e5c0350395071e01a81c6878b00dc1e243c7806e0f1a057c031015d02ae01880aa815b00c405640b1806202c2095c045025504b6022812c8253011409440c38086030a063c043018d031602180c48193010c06441e9808e07a20f5c04703d5079e02381e6823700cc08d43df80920f7a1f0c04907c10f7602483dc87c701241f146f58d8a1bd23b9c8510ee51eee42887ba900f2144405472590ba1c923e7c85d10291c36413870c8f5f209c3d7476d904e1db2397c8270e5d1ce641387388f6b209c3e747ab904e1ed2385c8430e151dae421876a8e97210c3a5478d8f561e323bdc7ab0ef51d5e3d58756875b201c1d647e1900e1f823ecc8070fb11f0640387c08eab201c3aa45f7906217da406c831105d1e1e42387868fab211c3ea47fd908e20323d0c7a1103d1fb63d087ec8fa31e843e847b78f421eda358c7fd0d6120763fe881c8f071ff43c1476f8ffa1dba3b2c7fd0ec91c2642587088e0f212438347fb90921fea3b3c8490ecd1ac642286b08cf7210433d47ad907e19ea393c83d0cf51c9641b867a875b1eb41d640618e4e018238fc72500c11c7638f80608e231c74030400f8e22003a386c70d001d1c3e387800e8e171c2c00747098e12003a86bc3c30c421a6422780a104fe06ec2cb4ffb8c7616047fd4f7f8d8a3dfa1aac6c906a90d76364835c86af1b241ab435b8d920d6a36dc6c30db51be636286f88a4b1b1c29245298d8e14a2290c6c70a41148e36385228a4f1b1c29345958afe16522cbc57f0b2d1c563148714a19b014486650bf8b1242fa7d5c2111f5502de07680b6a033161480c4fad80a23eb2800c23d20013fbe3238fee9fe31b3c7f84fa78d9e3e9a7d1c6d11f453e661078f989f2300ec7c8411d8076047286ac08f1f0907de02781f687db01441f643f180a20fc21f5c05107d50fa602883e887df01441f747018d9a1c020eec03d03b914fe367853e8a7b1b3c29e436f8da20dba2a1c6cf0a8514ee367853a8a831b3c2a047a98a8a1ea205ec039017902e601c80b88373162c0dc43bb8b120eea091c03b0245047e01d811e819f012c06745c38b0e170a3dec03b0f7902ee01c80ba817f00e405f412180760482092c03b024916862c285a08b4b16142d245c18b0e17022dfc5870b7d16f62c385bc83b700f40ed41e3807a078a0efc03d03bd078601e81e087a300fc1e843cf807e0f3a1eac03f07a90f4e01f83d287af00fc1eb43678da20d9a1b4c6d106d10dae368836a86db1b441b64f578d863d5a2d1c5850b45169e2c285a68ddb1b2c376401d807a0072823c6cf208d405e02790168e0f1c1c00740998132184a869c3ed0b120edc34750d18d1e043c67450cf8c16091c122868f20f71314263802c99d3182c83d4c4d99d233946268119828e00dc08c507b8c12027c7fa4f3ba0f60ce22d8c6430b611f26362864709121be479d87c8a19b0ed41f5429f85420a7c19c50cb8c46071412850c985e60e3c81050c3a186014428350c78b16182c0ef827aa18b10842478488a1770d3c85d50c38a0e140c1db83eaa18335c40c08dfea17f103420983ba9a7b05ec0c08d3ca17b146c28250bb869a01fa6fdce0d030235ea00ec067003a077a6c0cd811bfa11ec6fd4e4787863814723817f1ae942e61a7813106751b7636186dca09708c4777c38b1ddd213e825884e9ddf19243cac6c31ddd1c6e38d8794a16f1a4c30f86d78d861b5a3c4c7890eef20c43bb50b588563d02859cc4b191e0c046624cff87b633fa820c03b007a1a8c7b4477da0821df236cc6c30db13d2e1188f4a84b7096c3094fb3897a15842914eef8dae216e7d9885a9dcf3b9c77747c790621f1a858c389070e238a773c5911dcd42be2b086f09a6f05ec0c08d368dbb1b743ca50ad90b242ae38c83a88233134408c50a989e61a3a853c1e5056d42860e290a0a14b1dc412850a3860a203e40788310f11428634d857f0c460b0c113859504a21dd640688470ee9426e351909a902f0b0c40b509f8d9208c41aa82990f021e6a84dc03b007a0bac84d509d90ba1df284dc34b064942660fd8caea107420c030509785460aac1b7509580c2420c0584dd7807600f408a83811bad424e7b987a2902f089c14b47ef8fde21743ff857a8f8b205c42387c4a1230bcc19c508f9062203a2d7c6430b5d1c86421872100c141c68388060a0e7018483981c6a11b0ca419e508b8d26187c2bf83250376165436b9089901a211c42942a5854a07da843c4f709f60682842c7e30e8f21243a3483990a220e433d507f835e41fc3a54119a10a04643f2874190961d02842c3ff0a2d)) (q (ReplayFast.packedGroup 6 0x1cc291bc39d0e0144d689a89df0d32275a89ad135246e273a89ad23f13ca18ac89a8691247a218c922880d136e07642d085c513c618f430d84990cb94916431880d226a18a44f182cb0c7a1264330524384560d52920c9e5247f1a544eb5135a26a217c91ec66713c618f437892398aba275291bc69d13ad44d64eb8797201e274c333866b0d221a5434c869d13ca277c4e78631246e15144ed85572472148489a859f0bce17b44db89e30b8a1bc4431880d1ff948de34886ed246e0dcc1bb89d1247708ac4db523993a61a544f286310d3a273c3b98797201e19ac2ab85210bea179c2f6923708ca274c34a89e50c621a744e7869913be199c34886e90de2278c431880d247226dc165865f0b8a16840dd8250a47307642d082810b8a0b0432f52378cda1a44376837313a20e1c1aa5235877a11c2911c2c1244548ae9158862a4670bb47b492318642055408f4807900e20aa917c62d08d211c42cf80ef0bbe177403f522d850209f40e6823f005948ae406865ea453186436d522786963e82912cfe50de1488e0dd8278a443055c28e513b8c5e44ea8a5c6d12295487e7f2865c94f329e45fc412f804e008409791a6a43b0a540f341098602071a083c109020e1a3a39ec7b70e79486e32782b6a433483c38844738bf21814236446b88e617fc235446788ce116c309521785f209141b65215856647e20f4c5ad03d1484e07192118eba06ba907c74702514836300861108dd482e0c080b0a41310642585207862e04828fbc6a90b4d1d3e3db874e8f07193438042cf8e3e1e0c1674761808e00d40d891f703d21d9c3b087110ba20722902c0f10961480e23084b0a40303bc25751ff80fa01e428e518180f246028fec129001a079a8fdc5f90c0a11ba8fcc63522b147de01a85cd0b8e41d28fac07d23e701d425751f181fa047a8f7d199023e1a8c7d251b98c3246e28f6c3fb0e4147ae07884af00fa0b728f4c6192279479e1758338a3cb193c0fa85bea3c717fc3088278a3c318cc35386ec88c711542318612a3bf051c07b91dd89ca04aa085c10b011e0d8c0bc51db82161a3a398c2eb0d1d017e0da81de80bb017402c805f038e1d943a2873123b3045c00380aaa3af03fc08f51d5865e1a3a8e9c59b07a5474622e83cea39f023c05c51cd8eca1d128e5c083018a02b439ad07d0e694726317861304c216828c7c117231e04aa8e3c2f70059031e04180c68ea303ec0b4812b0e961d42379cf3d1ee61bca3d2c7a50f461e5c79e86f2a38b1a2c19e51c38d9247042fb879b10c61bca8e0c66f0cee46fe7ef91bd9e9e0d528ddc21703bd46e67f486d6a36f08640ee51b58e9604aa81fc03f207d46ce25e84b5176d3bde77f85771ded46c63398354a35f022406251ad880634322ebc71f103a175a8d5c1a914ed2ee625e84b517711df63be83a8a3533af42bc8eb6a34f41ec28150f98d2e43e28d2c6ab203a3fe42d751a38d1a140a8d0c26703b9467e37086a507a611a28cec03f007211b28cdc6d105da1a8c1b6860b0d1d3d763688f5ca333055c0925197847a0daa8cac68106d9464e179917ea32312d426a518f8e821d228c6c115060d462e179833aa313081c39151878d2a43828c2c2f307220da28a7c621229d460e50888311395460603982dca2ff0e34121836ea2fb1094227517b822a13628bac72322e945e63248af4a2ef2ca45f981c5157545d63f48512a2e7433c1b3517183ea0d028b7c6710bda14828b6c34b22c93d4643288571ea12cee5a0848f167545ae039811e9ebf19247af5169838a1a6c2ca51678c9240ba8b2c2eb1f2d458e34a86d8a2c30bd40fb515f85d60d2c190515d847209f28adc2390575456611c8612a2af12342365155838a0c128a9c4b70a45454632883950e01453e1e18596a29b07641934b07960e123c586514b85da433c7d1514986c61a3a80fd01f2079438e35490e2a28f09fc23285a6a28b433c1b651438d52167a8a0c5f10a4144fe046802c8fef05843fb513d8d2e1b5a89dc1d90b4144e61768368a26f17142df4b67885610945b3513583b2169a899c6970db144c6392884ca25f1c8439b502b896a40aa896c61104f944ae03b83d0a25301cc258512785da0c8a892c2710c25448e0ec91218c5e169a88fc62d07a5447634a90951f6a3eea88dc2e306b5446611e8366a22f0bb43475071a0e2128288ad01510ca1bd2889c6930dad444611e8fa2a21f02443b14f35896e3cd2886c3b3079d441e36b8fd70de13d0e34e883a9e6b1a5479a8f430a42217c883510ba03e13b2400c8010ffe1c4c79e86d70bc61bc2884cf3d0a42441e2f686f0a20b1714881c3d90b79440680a8522a1ff3f5c36b50fd8c9e16f287dc1b503b543e608a84d90dae1f6442b50f7875e0fa287ac6210a1a1a6425a83c309a6111c3ebc7bf0fad43ce8078520879b18b41e6859ea1e320e442f50dd8c564372877c2210bc143b638f876f03cd13a627487dd0fe543ae0aa8120a1d3090c1b350e785c60d5a872cfa502413f263108fc8a1c7076419050e18c4e1b5a79ad00f0e263cd286fc3c30a1a12d434c84d2a1bb1a942cf50db884a20ba86cc593218f134c84bc7d91021425631286d6a1173ed436c4843891e210a832c62520ca41b67da86d6a0d7415c1ac50698f8e1fd2832c4bd20c710942905051842e078a822c21f0bc1) (ReplayFast.packedGroup 6 0x4f409547af8f5e1d32973c049008a31aa972c3a719694b8e34485870b120fac28252e18d16161c2c581f707360cea96fc4f923894b7668385791a1d33fe3458cfea5b716142c5821b03bd436631083c321b14b6624c83c319dd4b5e2a992d5897a148a28bc6e90a2d20762c2858907a51c7e40e871ea5a7161c2c484f707d94b4614682ce910721fc441807e90ef21dc43d807ea59f117420883d0a0ef1a2c83b52b380764aca966c68b0b0e162c19d833d073207da964cc9f18ba0c0466852c5870e4b1228bc51706ee4b2468b86b9258f4b1c68784190af2341a964c1a90b0a16242e292b525921af468785791a0e4aec9658c5909a233cc20883d2a597055409252bb8b0a161c95d8a46a59319f43608983199e46641328c5906023272963c5850b0e1aec8228982a58b18f4817886310be20343cb86610bd2185c50692c385c60d5295dca450b8e290a95ac5850b0e27ec4fc85c713ed174e42f879706ad15f62c2858700d2019c2f0451786ea0ddc95a86e90a2e16142c3857d2576260c16085d314d2299c5058a6b0d56190c1c3861724563f7a2e9c67d0ba61b0495781252583308c0c08c58a577145c95d52bfa55e1b0295ec2152389262e66883a7198515f62c3867d0b8a15f43608387131617242e992bb84d6260a945c5850b122fc620983d29307333c1d38cbe8ba7308c0c0817d18b24a2c64245c994d2171c53545178d761af468b857d070e145a2bec5850b0e2d545a985c716ad145e4c589830afa161c2e9898f16ae2ca45358bf905c61a6c0d281a70c8617242e585169317182434485850b0e2d4c5928a6717e2407442f879721ce056c0b0854117bd174e31e857d0b0e171c2e885d316aa261c5938a6905c61a6c0d281a70a2f1c8c3f48d0f0d8a145428b86ad096a43c47ef49838b0a161c4c1898b0b8e264a901c0ef240533fe09b833c895303bc254498d83ee0cf24b2c17102da3fd249dc6890b0e0134028898d0a12259467f893aa57308640ef52b789a22c4a5e8c6ef172a2f4295ad2b50e0629ba95ac70306ee16142c38b2d17fa2fdc3748c010b8e345c95781251786045462c52b381fe4ac60478ff4a55f16142c392ad80f601e42f052ab822a2f0a954c7f920b60d5a953c42b0a494a960b090e699ff159467f52a388324a8607884aea53f1a94376513b8d5244ea94ec5610aae2d325a5cb4b0ab62d3a94dc3f9075613441f085130f561fa294cc32925264a5e317859ea52b0ebc1e944ff89fe1a3a949c1b303b54a4607687629cef0a5473b436785f209141b3528f8b4e086c2cf4ad58932124c56a528d8c6a09fa945c15702394a2607680f108d94a1e35a868e8347013402581a2a50b05cc805817325060dba805c68d20154a0e3088245048e3cba927c3c3249d49f617985f083c708640f142ff85fe278a922d16313ad21462c0885085ff0bfc4f38391248a49f44ed868d05fe279c43b887b1e6e4a06380860702e60dba79bc68d0a5614d479b836ea4fb49f44ea855513b949f692284b305fe279c89a89d524fa49fe38189e4a4fb186493dc6d71f6a3f8a3f7c7ef1fc549ce38991e8a4d743847f38ffca48b49144f2861924d6276c93989d9097a27742a9924713a9491617f9244a4e70bfc4f3856f05fe279c93589db072244d4939870313aa27744f2842b0aaa124c30c86d710aa215c3e38717090a15ec1ec92798a1614023b0c2070ec149de2b48700a4eb3fd47ae526b85fe279c2b692750c0a49aa93ac2ff204a279a939c6390e011f3e3e7884ca4e32154406865ca017150c21d900a85ff0bfc4ee526f89861402936c4c9099605cc1b78245048e00b287fd0ff1fbd49ae0b98542a15f1ab485752698a6a3ce2931c421090917c681181730c220dba17fc63d24720bfc35586ad13c227642f891458dde1c122f8c2f30b0e21dc43d86d10d3e49a47ae90cf13b6498c80a8865205e0e0c1b7816f219207cc83d42ff8c7a48e4378885f0e2648a44f28863101a1efc93582ff13a6126430d866105820b2c4db8633047a09f40508f6d13a90bfe31e92390de2218c406885f201e1c4c91489e50d3e49ac43086c5226a21dc43d86d10c621bb44eb854513b612dc29085230be2056c41d82e106d20e0c17f850d228a2762935c375136e0b2c30e866109262752934c4c30b0e499e34f8f5ca4cb023c1b5526389663f8c4ea5261a0b6219c7ef525f83ee0ce292ec5c7068b18ec7fe42ff90ca1c5c42f8797201e21843ea89dd226a21e443a92630af649840d581ad0936497c92e89db068a12dc391852109aa148c3a985f50862044c17f835502cd498e91c89dca4c3273c432871710c21f544ee91350af612644e9854513b612dc26a811122d94976432871710be403c43087d510c6203431e86c513ba44d443c887524be276c2ab84b724ba15ec29084d5035606b424d85e70be210c421781130cbe20ec16682e51f81497e432871713ba15144e98499247215ea92ec8670e32219438b85570af6196c1d4525b82e640a292ccfdf0bde0d5292bc2cb04a1495608684cc9ffb18747fe525390421dc2928d08f0fe9493e2c98447249b1f04408524b8c7a0e1c8e15135a26a2772924c5d90d8149061ed8fef0aca218c3e38484a26b44d492052479fc6405442b86daa26b44d4922c70313cd48fe1ce8fa0a127424c1d4523d8d9a))) (q (q (ReplayFast.packedGroup 6 0x4622651c025019d31ee0ab811e98cf01dc7bd41cb83f606c40e54c4d812e0a8c0674517854e07dc01180ce88bb10448e8431b8112030a18bc31b25950076319858b0b0e1a2c3058517003a008422e8c7b189a03f4651831719ae09f4633833c99ff0e8c6694cd7989a18cc28b801d0042117463d860b19460c5c66b4ca384f209fc07680b8989b18cc28b801d0042117463d867d0d16313435e832298f7182c2c2858b267602e403a80ed03be09e2626c6330a2e313400e845d004218cc33e85170c1616142c380b900ee01d407685e11a2209e2626d16d2675117600e86330cfa145c38186ed1e96117462686bb0d7a4ce463d4c8f89ca31ca63dc60b04fe11942308c7b0b0a161c67193250b9131ee2c28c7b19c633546258115191e4c942c88bba98f719f434583270b0a328c62e9301188a313c2c88b24989b0414305868b0b0e162c33e8323267611942308c4d04f242cc6338c7b0d72312c651ccd519ba4c9495b4c7b8492328a633cf95054a0cea626c68b0cfa0c8c976445d81ea008400d86890c161a2c2c2858b0cfa4c6c087845d04fa09e42328c7b2672319c0ef92db00fa01e43608cff0a39117698d843f0c164ccc124922b0d761af40a8821d266e3134230845d01e209fc99d807f18f60bf41f98ce31f36311c60480470402036c7d94f9ba66e045c3a1872f1f36036c9054f9b98364aec6104c4da4561af435d931b0d1616142c3867d0492313417e832704ce3e6c99b93452602045c3a1872f2662307c2bc8c20989b1af435d931b0d16182c1b6933b0666119484c8c4d256a4c12915d31b0d1619f4191933b08ca118484c92b513ea48ac66886b926493d2e319867d0a2e1bb400e801b0c164ccc304868b0b0a162491892d90d7a2fc48cc81570642074c7a58461082e09f4944807e9e971a2c33e9199064218247a552d98cfa1b04962c34b259548c6304868b0b0a161c33e86bb255e049419081d30bc2106420a8f4b88da335e133932c803b18cc33e85170dda335c2a28f4b003a047c9579348803b18cc28b867d0dda335c2a28f4b22da182c9998585267600740598ff49f3717246714f4b8c164ccc301868b0cfa09e413f80ed08ca02cc7fa806900ce013c032933f05ba047c1938f4b072605e27a5c0ed263642644414cd78b0a16241ea8cd69a234ce43604cd78c6619f428b87030c164ccc37686090d124d0c96c8f9b1e9648c4977933b0d824ac42a18d1119ad48c633e92d91e964d2417e93409e97182c99986090d121a2c33e827904fe3d2c16092b10a861544962923102454b1634585850b0e19f4193931b25be338c2e48cd5268e29cc53b8a0d1442126496253478b22323a96fc585268d4b6630593330d1616142c3867d0d764abc08f832325b64cec13c90b32562411498d841913d627ec4fa89ef25b227da7cdc60b2666182434485850b1619f47cd934926820bf4977933b03be0ca436092b100fa01e42a192df0a394d26091811f062e055c360534199c64d0498d916d25694d0630593330d1616142c3867d0a5e4ac4985933b0b920c8c35e84a71a114c2604a8ff49f37182c2c3858b049209e413f80ed0172473c0468f9b1f2a0a949a4930926814d2617e812321664c2619a81989f370f647cd82fd0246129c6514f9b81da473c984858526823e6c901807b0696047c98d9347a56a27ac4f789f7078633da9a0c68b0cfa0c84091931b26813e6e345867d0d7a087420e8f9b26360c9c95a930513e917262e48a66a68b320c2bc8c80a34b29bc5338a690b924692958d30925614cee305933aa68718cc33e85170a921bb29a0d2b5245633423f7c4b70fdd4cfe0258063057e0b72626cb01165a0e1c626509984ce182c99986890d1642cc35d933f009e0cd484c533f84ce182c99982490d161a24651920300d23fd4099810ea67b035461d4c678d1619f419183430d76319a99dc27f265609f299cc34b25dd4aee26892baa63b04ec07b8128a61b20343fa5099821e3fd283ad31d19ee0ff46864c8b9916426464f4ca3a61a338c6478c4b19aa328c66c8c8b263a050c2c880470362038c83a53378296050c62b4c7b8c164ccc344868b0b0a19f402783291fea0c8c19a810e98cf4c346718cb3198a31ec6258cd504160384977814301f2100417e81170e861c8c023804519460cd4633533598f605f460b5333807a00e413f533181b64cbe04280aaa65b33141d38cb2a65716142c591baa653047c19151f186460cec0a7c14f23e14c9e0998ff4a64b33642bc8cdca647118405c53218b0a16249874c8b840e0804645531f806e00d4648531d880a10046775073836241ca98dcc4b02f631ea98cc15523ad4c5e2228fb2a62b036c0718c1ea6271c8438e872d23b31d048ec53118042047a987c46507a94c360198037189d4c2e60b818118954c2600c806301714c1e18b92eea60b34342bc8d12a607011c0218c30a5a7023406752d18cb64b42650cca1198607f46574ca1841608046504d11881a4b4a684cd111a0615d46844d118af215dc688530198ae15e462a52ff8e461d7c0d752fd8e9a04aa643c17b190d4bee0bd8c7ca5f305ec07c8118a5ef341c97ac65b197d4bce07f81228e571cac0d7522b8b0a161c4fd89f913ee27fc1d383a30c76407430b922aa5e3104440e52ef8b0a162c95c52ed8b0a4bae19491c4a5d3) (ReplayFast.packedGroup 6 0xe4c9ef54179a9a05f4719541580c21f4424f4aff9bca05ec71a4a8b95fe2a2c563471f880a1c7aa09c05107ce00b2a08c21303ed503e3028542a81b03bc9b8540b8c2e171c92e880722d15026246846aa80f07d490d5405843e0b7a57fc2cb05862bfaa01c09d011e11ba827c077209d50069fb868e9dbf3b7c6f684d11dad4ffe25b8526a7fb013402581a0a7f7053c7d053f981e20b7a9fbc3b909992a2e1638a8aa7e74a3c03e841527e54fd6840802ca03340640fb53f383b616827aacf550c0e1c029f8c61d04a94fbe235846f007e401a9f6c6c7096e20e29f5c2bf01d20b7a7acc1d11eb14a3e2d3928f03b54fa685784bd0ac243cc42f53e7a02a14929f2c08f01794f8e7fe9329904220a27b4c2ed265203fc7b491b706454ca6176923303ba01e410c9328a7c3171432f53df84863e8a9eec24103e206e281cc4350a7d4036311903885e31a34178900d0a8540e61619038a53b190494e53db8a7a14fc265843b00594f660f981b8a7af132421c853aa7ab10d47c953d3968e291c0b08bb4a7a30b0c9e7c2272195415632791e503ea171482a53c3909a17bc9e153cd847a3d529e5cf3323ca4ece20783e8a0870b1c821526585e60db28ddc635251a46ec13e5253858a089c92982549a8702a46a14091817a0244932538b844e0b147ab90cb270f1dec42c5057a27a415c41f524385c6490a8dac13b236948be350922ea2e71b448b951478c5a451a907c13f241d4cfe033933ea48f1554923519f8c62467a8e4c5852391433e36890cea1a701448694f4d884a3d329b0c6a927650536203814ca56318649c5529d8c324e1a83fc0fb20fd4a6e80b9360878f0fe41e3521981f648628edc13d23b52d2e94e8b4aa4d3051c94d412f80da04ba920c6472481470629592688bd717ac8e04f3f8bf63cfa798c6411e613e560a28f94a4570364915529381b24a4a905c401241547760a091dca39700e4958451781d2145a2c1c0d3239507a610081e88213081408443ad8b060eb29d8c0ed27614e8e10d93a2813f10dc04f533b84324cea998c17d2661481e0aa9206a52b0d2c8f348518c8a2142063c0d3018d468610b91a08b631aac2d8483d827620f22d7c6ab0b5d0a9610882a49017087440549d185fe27428f0c08d23c131360748c4c8813102494a52d381ce4b4a891c6a9224543de20490f69f5b10247d64f99807a3e62849c2c7212542b616390ad23d14f261c88f54a7230bc49c853c7830237a29d9c1d9224611949465261977e18645e0861d154a49849de8b44a4c32efc30c8bc10c362db49d98545176629042f385e30bd205849e38bc3070e49841ac86710f3a405429353c7977e18643818bc0a7672efc30c8bc127661c0c5e153b3977e18645e0861d154a3e6c589861717764a7c1ba8b4505c6186c5b685e30bd20e1c9db83550d5a416c5d788672765424e1c2909323a14f1682d88590db14f0e7b98354a783058429253bf829e0cf29dec37520114eee2b18524a4c30e1c0b0926106b14ee63cf835aa76f178c2f491bea76b15bc3c153b3970e40bc2b18bb3086a3f2a837c21d20dd4ec610b826705bd4ebe10b81da862f055418b5369879e4da41e953ad81de02fa18bc31706314eae03e807705b94ea602281410e41450e0ed914303b907261008591036207229d3c6a10b414e9607480cf189a02629d1c59b03bd0536106814d0e414e8608f812500424d0c0e98762a73f03b49b8539d81de11848e7536382ae4d8c08f539b803e0f3a9ccc5f90c0e09e29cbc3b1079d4e5607580cea727027404d8612a7230bbc016538f9e5e05d401651178da2445a9c6c421088d4e2e16590e127133f9c3305387858e197a9c2c5890b0e1a2428082bd88160faa15ac2bd0c0e0ad29c1c64105314e062c0863b10414dfe2ec91e4a53f18ac94f537d8c021bb29bdc867205d4dbe9b78468a6f3447c237537790aa423c2cb5375898615a429d53738d020cea9b8c08f0ec549b6346926c813f02cc11f809ea6df18d43b1846a8fbf0f6c2e387dea6db071472a4fcb8ad63f2a907c347241e1e3a38fc71f0ba94dae04180d301594da631685a084c30984309536786020d1a9b2c1b103cd4d8e00d801302ae105c03f522b811248aa90cc03101c604f490c472b8e5602b23adc75b035d4d5639187e90a2948660229218a64703bc99141078d66041a8edc17b035d0a069aa8116821b04348ed427784ee180414051df82f638ca095c4dd02551ebe3a783e0878f13441d591df0f5e0f1a9b0c2f70d1d4d7e297854aa6bb10541e9535b881e0fb29acc1db252e077a9abc46501714d56907873ea6a70ebc20483cea6a3104c28e534f81be1114056534d810a02b283fc13d20fe04aa9a5c08301a603129a4c08d01ce02e2195c32b0d1d4d1e07f8c7aa3db01248f653438026006c03f40198022006403f4f9f9f3e047a18ccfa5023d0c3618c830d0d1d476683e91d8a68304847cfcf9f1f494cee18681dea5db0c5487552df862a3e4296cc0910126184a8dac0f723694ade20b815309f21472949c47f0189474e20a91d2a463083c949522b88f60312905c3ab0b5a0f7a8f0c0e70ec512c620b84b0a3a30e1441f5099870e08ac3794f9b86ee4782151c2a3055e184a7cac0f90602045a7bdc76f03d53d2e03b807507a6344601581de99af00d40a08045080e)) (q (ReplayFast.packedGroup 6 0x55be1189556aadb10d42a28fcaa87b1084a1e556b8dd2056ca65556982e615ac80585f0906f1924256c837095a42baab3c63d215d55969c98178a2831b1c37888612282217aa22c22b0c3a5112ab1cf99067955863ba90caaabf07148b4880f06111c5654a87151671557621a85450a814fd631893f4a37f0e2c3248231237d3f46256852289ab13547e88520aab7030415f55599ee620229bad2770c0a4dd2aabc64b08422082a51c42b29450c1e3c58306aaab181c13e55538d1a471c21c8542aaa30f2c1dd547f8b0251fa2d9c6430b65553e1b492f31be93bbe11586271ddd55367a4836703ed41ae83586d883af1aa40eb8324a2630b8c898913caa97185c2fb5549a99a214a28bc2110a2d4fce9f994e900fd550eaa18b04aa8f130c09c856b0a05471e17a91c6aa8b130c36786e90dc645247d35543965212445854093817a4f940498540aa8342643b8553f943e0f0c53354cb8ad63e9a8c2c30f0d1d40b63cb94cb10453d5626185690a8505d6179902d230a0e440ba8f54aa7b3cf43b842f18ad6130c3678503030e0bc47f8553b807a00ec19346a78d4e1cc2a9cc65124ed54de7b99242aa6b0e24a965005a00a3eea8a6c62f2299075e0eb81d103ed54ce80a8fbaaa63540455d82c315e954be2b190b4a7eb151437651419076403c8a0467b8d8a19ea8cec631071e0bcc21a94b502e6151412382450a821324265919d27e9544636487972a213cd62b08f34a22b158488a8836aa5b19247ef500d844e4032a95ca6d216e299aa94c3991f41549e0e295258dd2376292cc2e106a917ce3cc85f28cf717ac33d883b20b617ce43092588bd717cc2f55523895a454aa8ed51d16b60e2456955218342067404a80cea78b4f1441f551fa5a6066aa8ec387070a2be2a8dc21105a9546636686512069545e36686511f1d54562b6944aa9ab53541b752818ada0e5c94055138ada48daa88d4cb1071543e58f94a7161554362b79024a33b01c403584af2339542e1e18b52aa130e74a83c56f0e0154163748ebcaa070e946f2550185960b1c54454ff86ea4f32a7ec18922e153ee0cc86ff03350a0607b813b050153e61908317064d53de9c99464a9eb0e747ec54f389263c8291ac0a1246953c632685bca2b318cc00e9158a83f0b1ca0f54ef88260f5aa24c651289153b6352862b0b4d53ae16394eaa89315bca2454eb8c821982a74c03f007a169aa73c555216953961ce81390ade0682a71c1b304f5538621a846ea8d708f4a5a51f78b02191421585f6826f04dc263810ea29b07648fb946b22991e363c688589c730e9c71c54df85e60e3c7f9816f210205ac7fa54b1a96250caa6ec2270586510a178c2f129b7182434754d9880e4d52a6bcff32052535611e8380a9a70e6482a5445a88a0d6a178c2ef05e1534625b81610a4d533634a86c32999533e0a4872aa99b12d4a2c54cb8be619dc1aa54c98b8a5302a63c7070e51531609381e50681530e0a79226a9831a8c1a586c0a97f0dbc1b582ed070152f6a4d8e90878b16441e2528f8d424a3aa5dc67f0d8149d6202872082eb05d429a9274a9730f0c9c654b782e60daaa5ac1731fe552ce2e283bd0b3d52c60ad8ff2a95f2b042e38ac48537011c021829aa95b1a0436054ab8c5a4e9aa54d44b15dd529e2af90b4a94b10842fb54a38c9617da897d1af029244baa50c22b059620c40be93f0a93f013c02885c2a927524c478476d83ce1db43a64ab395660b0c577549d884a113226cc3c309b1526e1d18ea4a933186436f5497836607daa4ac173204d524e31785a28e57021406d817d0e551fee019803709b11f2e31685a28acf159c3fd87caa04f0bcc8135491873a1e0a9e4c23d279144be202912ea91f0ecc8e954598b025162a46cfa502454f7617a93dc8f171f643c5509789224e322cbd0970b2d50ae34c861b28563f22a45c3c30d3215fc212861b211e1efc2fb8fc90caa111a8afc6a322bd52260b09484a90f0e648b85485870a08c41ac54838272066a81dc19f033a032c81d524da49a45f23d6c4d30fb21eb2a40c4c30d1d51fe3228820a8fb00ac1e5928ea8f70e64a035479a01e1e5ca3bc52728eb17d41ac545d8c7e5172a39c08f02f151c61e9846aa8df0e6419f546da3ca29f2a35c3bd02221362a34c1612865519e071907ea8cb04340bc54639bca509469554619bbe5094691545f9d3a50946b4545d89221972403c8070cb94ee69dc94329c7705ec71d545b870a3a5aa2cc6af1075515e3c0880d052e197c89bc1e5226d1d960f2834306711c3e3b2870ea8ab19342df545388260f3aa28c4b70856149aa27c5ff0c2209faa26c03d007209daa25c65128930e6c38045a18882198220ad1f70b4210541e754478c823ff28a6c6a92299511633b85f6a88702a43148254a8830e3c1b4543f9bea06046b4543d8c5217daa1dc21d05a950e611e82ed06e20db2888c371222150de2158528a06f18fc81b5283a506402c1b64f598d523d62813c391204e0dbaa1acde51c6a05fc6a954298d320f0ca149433896e50baa18c23d1fe5435e84787bf21ad50be2128526a85b4b6405c542b900e197aa14d2510b2d509e2e283430d81509607680bea84717e43028468a6fb4df41b65421a3260b5aa0fc6410cbd5076121839306d53d66316859f1eb21682a0dc38f1d2d3d261c68f48a833) (q (ReplayFast.packedGroup 6 0x42047e186b50d763d7486791731fe64b7c554816f20f627341c093d9022a3f6c3748ac51c1e2b1c2e38ac09087471c34747c590861f14428502390be403c85a4d49898606fa5afc06900ca14724dac421248126ce48d81a9110d2656326949e8b87193c0fa85c322b125b69eb8f7727b51e36899878d06111b566a48d6f0662357226dc4db0ab615845f144db97ae155c5e744bb844e416225cd28116be12e425d855109b6156c4c889952bf5136e4b5896d2bf512ee2a889b5136657ea25cd5f7204506fe02680510a11029e4ac8695125e1b544d640a3822a586c42b87550306028c05388530faa215484786950c4a0f0cad2914f21f2136c1038407037e12e425d814b1f81592617a868e96bf4a045af8b570aba2d02940c39d25011bae941900b0dd6536a940c55125022d5cb23c1a914214a060b992810d1a503ab22c6330dd9590e35183770645556e0f2955aa9fb0bcca7e9192ac83464c121864f03ea45c40c282beac7f3bc46fa84d11df958f642f87972c770e1c921471ba3a21c6c9e843df87be0182b1cc6490f2956463569590ac6f1a748c651958c660dd411e91950dd958d60ad84acac67079419f56318672061c19e558383ca554e40c8fcea0d310acadf90690915358e0c08d628bdf17bc37c5437897a50da423c8472b063fc421d9552ac5f40747fc85b0ac5b102c1f64fcf8d5e3f3aa6dc6cf29b6150ab15c4b50d5a19eab14c6ab0df1589e9218f4f2b0d3d0e25b8f42a8eb0e1c2b086ad097a0584294959128e9446e0b0911aaa970b1481b53e38afe552a36ec61d27c519de36e835a8bcb19d4334866f0cee1792228c0ef2411112622885e7089146f68e895bd283d1e563ca96270cda46f2b13cfdf0cce1e52889c6212225589680a88650ff2416c8d845c38b8616fc1da93b2ac47086c0ee42f985f209141b75621a5b202da2f6cf3d206212f42b085ed215d3f3e3228fceac3f10e41dd53bb88564eeab0ec69d022a0c22b0dc62522795616047802ca9031b3ca4053c38cf219c43358387276e56149e186d6ac3301aca905617833a02540d056158d4600f401d832497372e545cd54f98d4653e2b09c6a3246e180c91e550580ee548289bd5051d35205632086190dae21543c082c5102a44dc8dc4f83847a0dc47c1476b808e1daaa07d40f0e015846a27846cac1f19e4294560d8d7635b2b05c40f07d555be364956ea11342247e456098c2211a2b03c2251fe558165fe81a914f9580e2ac8a3aaa3703a4153951a908f551c7de840d108d58061c390fea113422480d5109a0624422affc63508d157f60f28fd2a2cf0e248b351b1870e46c2afdc38f250946462869190abf30e2c817424d8bea0932afbc611296946c681786f50bde46c2a62d4c509dd528e11894a2abeb12d4afa44d9896e1362773cee71cc557d628684d2a49b0f0c926914e9fdb185c1e18fed20353cd63568f34abe718f481755f1896e49eaaf7c5c710a157b624986df109e3d92aebd5d721293fb67f69096ab4b56947e455eb8b8e56baaf4c4b70c3e49eaaf3c49329d55796a89856d281d578e21a8542abc311b42a755dfa8663ed480d485b8c9208c41c5885b22c54a7632385630de12b7e31f864115bd113e42a880d25390936126844ea1eb123c21090f4abbb3eec928914eabb710341f655d9858e40da90fc63d243e2092aebcfe729d5575631e93e8aba7123c2ac8f64aba3156cae7c6ad1049573625e9246ab9717148b44b55858e089c9f84a0f941e2d528fec4351ea941ce011802702f1283e0d48a0e8ed707ec839474b8e961dac8fe55c98106030a9cfc26b273d476e347810d0a6205e23acc0d523b61d6418d55c7817a02fc9f29425004201cc0908afeab8b03b416f55c39f920f0c9264247817a4f94123836cab831c343a98166ab7f12f42af8fe2a54f05842aa92a6a107420c99855bd901a1e6a353c6cb0d4d0f1620083c49f1f1b3c7c7547d8c5a51f2097c065025d561e3569586ab071b3cac1514f8d32453a2d9c6ab0b6545663659158a9bf182ca6f4fc98d323f229ecc2f527b145a63119168a67706d499d50a38c4645a40e290a2ab773d8c06155b38c4256ca91dc231247556e6246846e8faf1f5c22755b78c5653a2ad9c3c32b6556d638d8354ab67123c9c655b18c7e124c32e55af8c761972ad6c3bd0b8a4372ad5d03129cd463e07b918eab5308c41aa50378c3640daad3cb850aae2e1aad2d0890dad568e33a9062ab43124c330559f8932186c330559d8c7a1972931c6cf0b0e193c7c74b09891e498a387c55d1611125624a8484839700d438781ca87bf1edc1ef54b38cba52cc225559b82c20d5aa52c625294956662bf86212b29565e3028470ab2b1b2432482310bed2d96249849916c92c0e24c8b02ab2715747bf5591a0b6219c3ce9015097a158437c85ed8bda14a2ac7c55720c556360b0942e9e8b15747a2558b86a20de2ac4c55d092615eaac3c6470aca1be2134c25904d2184a3d6c57f07861eb2abac7a9031e55d2ac2d3b721fd094e11382c504a5560e2c39480ab030ef49c6471594161c545a95523aa461bc2abec5f92af955fe30c86d6aafb47ec2388411095d48ce176832701fe48caabdc1151c1955e631e8647173d55de026804b033155d621a854527ea55ce33f853aaae312dc25a8bcca20b108432e91050909) (ReplayFast.packedGroup 6 0x162427d83ec93171a2c2c3858b06760a948e2430585c60c12436c2e30e490d162c48585131601dc38285fb0cfa00741a2834b00d6537c1bc86ed07a6018c35d86030c12182c2c5886d05ae03a49448399057e0cd40cc8f770a9121b600e886d159d262e1a286bb069a1c1400e8acf05be21b65c0886d1315301662484d119692e066618a8b074a0e64675486d859632cc3748cbe8f1f4bd468b43458e0a00741a286e910da32cc6628a8b07420e6466943458f1e21b4382801d0b0e161434583450bc2085419c8399151632fa1a2d0770d16161c2c5807100fa4b340998ff5068a0644066925e868b01f496681390f1e106443685870e0a00741a2882d1faa1ae42e286030c162e0465f8d091516065415d4b8197b62ff44288ba2958b16142c38ac180ee01d42f043458b0a17145678589068a4d7456243458b0a161c560834518092b1630485fb0b0e185c6ec8b8108d2123432e86650c760b2c5624dd98c2e37645fe8ac509320b2c3324dd98c2e18ec92e865d09322afa5c0cb8124ba2a62668c5850b124d72572c5870b12582a436c5870b0a1e3c10f904500ee21b416f478f959e2b9443685850cfa1b043c7928b13160b2c6688c8d196a16448d58bf699a30b5c34583991fb20ce4633821105bd262e2c28587295d1e3e6688ae5193e0814436868b0b0e162c0a4898b07460b5c6758283054a0cf465781b103ce1d9c3c7834705fa1ef49644b318b0a162c1328b15842e0772572c68b0b0a162c33e86c10e0a00740ee8f9915ca0cf2588d2f71a2d2b9603c807d02721472568c22b05c60e9c1d195b521952b3e54081a918011e26171869b04560714865878906092b2e64e859119e52b2623783d49523306c63e80db0286420a547c105261121b600e8704900b105c257477d8d4654ec8a546b78a0614142a883d90cff41247fc85b2848b0e3c12294ff215917c6179838f0be204e49138a91048a53fc11e8ff302b619fc35b81a917811ade1c782f30be204e49138a91048a08f47f9815b0d6e2c4c5888557100a3fdc8249015162a3d44a43838915911ade179838f0be204e49138a91048a53fc11e8ff302b619fc899884d20621adc0d48bb28d6f0e3c12282f30be22a4411e8ff302b63fdc9dd95a68cff290451f8a4913de155c34b908b1fed091686482f3071e420449494df0cfe1a7c7ae84c5219e3fcc0b784c7005a07cc0f8815b0272489c36890b926823f0c1099231048a2a441a181e50be213741a886e905ae2b9435b886d022a27441c4877d1d4a0b1c4e5486d8d761af4374886d1b8e37647058e0f01a2011401a8207080e0504391874d02591ade5478ad1159e18f435586b6951f0e243be8ea5058e2a3a35bcacb159a155ca91467f848a0e3c09c92270701091649482f3071e42047e1813920523f148b982450cfe1adc2824ae5952224a4a6f838f05e643247e1834303ca42042f8869f219e3d747f984b3098a131c0ad816f005a07c40f98b3115ca1df47e8c1a913812b965728ae10c861aac2ab8fd10de12cc6552877d15c52a46563892929be0e3c7e18139244e0bcc85c908121921b4485694ff0d3e48c49a090cf22e63d747f984c5098e05bc01681f103e61ba435d8fdb05ae2f1c5488a8b22e22cd45988b2f0b8e3b0a8b8ca8b22e249a2548d0ad071e53fc5638a90a4d329dc08a8de4a2e3071472d4bc7962e2f1c5548bcb28162f12856cac70e094166369870486cb53541b4424582d605bc49490c9071e3f0c1098365048a504caa64ac7871e3f0c09c9449276a15bc35e9505218524a649480a312bb5124382492982720e3c17980a322e23d248648fc304264204a7f83730d3e2574494806d00d601c443888b3110622bca0588b89253028c7a48373125225f60d4890492530bcc1c7908121923f0c10994ff01463d241b9869f12ba04e48b8892920b12576036806b002a18ac9f949299252255c4aa940b12b124a6035803b04260454436c6e91bfe0b7ca81477d8c920e24161877d102d028e1c7801521923f0c10981f7276a0d0c09c922724d253fc051895d12b223f4474895b071242b2051c38f24d253fc56382f30be204e47e190c9042600540fb823d2b4a18d401e92df244e056c01793db12fa21b44bb88a31252028c48053db871e49a4a7f8ac702723f0c8648213002a07dc11e95a50c6a185401e92df02b64f6c2e286bf0b72141c2a891530fea405484788572bee1a647e486d712614f6e1c78fc30d6a49a436882f3071e04e47e190c90426405c00a81f7047a56942fc93db0b7957de4d595df125956960358039007a50ee16e827aa7b73e34b0c52df8c5e17649d35269a4d24f6c34f92dea7b70e3c17985f10a954b7e864838f1f86084c80b8f5d24d201ac00a81f702724b7c9ed86070dd23f1296fc38f0d763f0a934c38f1f8601aca1d8139244e0054864821303ee16a480b84dd05e61b4496f86070b763f141c095210d3e3e74934549f8d6a3e3296fc38f1f8601aca1d8139244e0054864821303ee4ed42d4901709ba4b7c1c0869f1eba4f6c35f85b924d341649409268a7b716f427e9520a5bf3f1430086b50dda1c12563c38f05e604e48bf8ac6a5030b0c16588f4a4d300ec01f8ebd1d6637949348eac958f01ac0088ac6a0b321c40d488d4958f033c0cc4a91a1920e3c09c922724622a4446f94df05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5612002c05d19de038c019810f0112331c0a28005186a010c38e907d04261d0c02681110c06182c2c2858b0b1200f41918cb5001a0bf408b80f5000e03e40168c7d011e306c05582492c463e6467b8ca50572196c14689e2801b02240888323196a010c6638145006616142c5832925b607846528cf704924b42002c05d19de038c1098743021e01340448cc7028a00cc2c2858b05aa32d40028c91007a2a3c63e80f9022e0bf419492db03c233546528cf7049209bc9958c1b20fa0372002c2130e860b5465a805d19de038c087804d0112331c0a2803306023e5408b8c7d000a0034547871d0072000c60d824f038d0b560448cc702220c8c6488f95030a31f2109c05d15ca084a153c211054e405a109c05d19de043c0448cc7028a00cc33e8723009233b4109840d081e1b02109c03300ba33bc0878089198e05143918049219e33b2087c3f308060fdc27d8cf080bb0224088868b0cfa01741928323019332d41d38cc680bb017463e80f90112331c0a2810f022e1d143c980c9068d037604280dd0155043e02e8c7d0112331c0648145022200cc2c285870b1616241808c9119aa0c8c0ef92db03c209bc65a807d19ee092460d80dd265e1cb48f690c880bb022466381450222017407080db01aa32d460d8c35064600e49cf804b031a2a3c8598cf518d24fcc8c7405d8112331c0a280330b0e162c1d183a719aa339465a8b31273e0a946488c1b194a0c040d891c505060b5c124805d0ed503262c2858703f2083467b84190bc1022690e907d0112043c65a82d501c20fe40a180c900061d041d28ce519aa0d84109937121aa092400e8c9106f60bf4413800d022d084e064810f196a33541d28ce506c2038416a8143243a1d0483e860b0bf6306c10980ab23b2001c17e92f504f60de21fcc0ef01d6306c61a8213010602aa087c10f05ab0324044818118364e74679410f8192043c60d8151a73e3352087c0db243a41f408780b1087e0224078821d29aa0b7a087c08904923f0a064cc7d0192306c044921d20fa4cc412482131f8632d2064cc7d01f24c24044921d0e824bec0a1811705fa4bbc648810f0192081c6758cf6821f02242c3858907e6043c35f8cf707f64322087c0ef007233c48778cff07f233dc0a88ced04423e22064c08901de31f407c921d0e824bec0a1811705fa33540648cb5043a09ac16a919306f103260a18c7d006603843908737019230d418d828d051e32941988ce4819300cc0a180e10e421d7497d803902221a24345858b0b12012c046802d021e064c67a81af0aea1af46784089822200cc344868b0b1616240648ca5008e2b940448cb503fa050c1d28ce521da0a3461a804b236e2a4401c808d24be00b2548d1b7019232940448cb503fa011ca0280331836084c54851b7811232d40648ca50066011c57281fd02860e9467290ed051a062c61a50ed99de4ddca0287210e6e18242fd82cf0492084c66a8c1b23c230d418d8c7d27ca0d8423486e906f9084e2c2858b0492093c8db8c908113084c61a80891836020c90e80c9194a2b94023940519de41f4019814325be0604648936b03f61c843ae8737018a123c0d74089842630d410e80c9194a2b940239405006616142c591a101da32440fd8cd504d64e7c16a8c7d050602240a187210e6e030a109c2130192329457293db280a050c30485fb08da43b4a6ac01d0a9e33ca876cc9103f603a410e82d5050643b29edd4d525dd2b9667780e501b2037c65a8c351836084e97b8cd4819350146778213202e032407280d9196a0a9c61a40c981920cd4634813b261200cc391874d263903261099017050616142c593db0e9a1ce4a818cb5054e30d4ae480c9183611ec8d08ced19222b941038cf6aa0716141018c91065253561898cd4a43b1d249ed921ca95f137441e4cff87e61a2c34185870cfa33c41fc92e319fd5016a028cee818f161c2c4807701d203c40768c3519de306c063847b2191501620190750d7e33c29bbc65b28094876652876926ee0ccc90e86bb19ee0804a5781e703624ce464854af99ca180c380838906894876a57833319ca1da499c8c91036248740c98c34a95f0804a02c6bb19ed4dde3a49376a7e713742c3858909c6139c67895db19d94f6e19a9377a63a31a2995c04704021c72984c047008a329419a8c68a38b05241a181e526124712876c04721d94c2699581ff008e4c2496f90ed99224c7c0d890eca65716142c383f3208a0fcc950907489f713ec67643238d1619f4598832326554c261d180d519ca064461a52f984de478297bc08d016d4bd698392ef189e0bf40c08143022d4b7e5988cd499ff434c6764c3381aa03846194cc599fe3312561c63d0c862b0a967c63b237149a601d858b0b12025407f802ca4bf064408751ad958a50128d5cc6318e616b46355173a2e6101c2028d02a2e746b468951718b0a1624967514b8c3e1a4c9bb90b6a1df10042038cf0a19f161c2c483eaa1930fac67650ad8b22326c2688c44a107306c61084d118113fde37483809f8b322497c8c5c9f8708749fc4f51862a4b2a6ecc4d118b932f60b5816f1fe930166028cbc99d716142c3841921dd334e8b49559248532ce0c0817d18852c562c2858b16291f3e3e7885098930774189827c970331d463c824f1819117e13d837c87a3117c1e844fb8b0e) (ReplayFast.packedGroup 6 0x4c840024c81829a00148b89173186a30543a88001192e052c2c285890066018439087d10fda1e843ae849f261e31b60a5800522e2161c60f8c1d094a11ec32d8c07182603a410e82df054e0b7428a8249003a304414183db0ec217548a58bfa893f06040d74001992e052c1a1800522e200fc2c28589103a0f54034807b08ca4c543a2871d00c241f43e8849f19f2307c65a8ac919020604056936b000230ec2728a8f18d932d60be934c8e8b00cc01a80310e8a302264bcca5066a4b9a649c0d118d24c540469356982b00142c28409000a05348b88d0d01c64c140a591731a0201245e88c2700620fcc97f4bd1800a4c840a643f3800a06040be8c5d07e63222564cc5523ae32023a8c75100091dbe0c08005029a45c406d93450ede021401885850b1247b43968ae50159053600292f102991f9e2c285870bc11dae9838c8b1926139419a8c608e8b303c9838c14829b00142c285890bf605343048ac887a308341038ccb260e325a0a6c00507a205340718d06829b2f440a68d168b9728f452283db145505363f38585000a1a243a28409266e0f445e8917325ba343c62c8cfd006601240a68c85083614143b585ca829b16140028745081233f40248c590066343c1e88d070fce4cdc96e8cb5242647b40a68201199e0cd465645cb8b0a161c52985cb14a132d6638876b20fd1f9e0028745103a01dc2c2840917a20f4468b87e7192332140bd8c588fcf106c9b892e719221f9a2e5c5cb26a91f9e96e8d0f266e45cc62c803319be09bc64e820726a91d163a2812517a25302063c04d018d1d163a280048a23100c24f87e70a21329e07080db182532960248047194d32463b58cfc991f05246664c7d83f2405c6454c6981c64cf2627cc891a1a31cca338d13191e340261ac67d0d81306e345833a97a333440024b8d870e283a572c43f07a92a460c5834092c30c7496d48278276463a3b7c585081233e239dc76f0e751e4e2c2858720891e4619a86c08ed7343c2728c708ea31614204474580f620721e8c5850b1210441e8473587160d12399cb8d17a113ee2c28589011e1194895935688370134082800c881b14bc09543f98dd215321f9c0ff103a01ec08f42d58b1200142c283d4821f1cd405540fd88061452044c04b227d017620b851c800b0014627810f07f233c40a5805d011233cc2978c7d01fa147c2b582d5219e33b42728a4f0ea215e4040808519de4c8c60d42d580ba0224679852f18fa03ec1fc8cf101fa0014627867d05aa102c20c8ced19ee1b0427291dd260e293c3a68c91035a335a16ac3f307f233c402e808919e614bc63e85870b1233bc2bc82d507e210721fcc05d0112001462781570ad614740028c4f029e31a48cc82fd18f603d420d8cf707f21af466343f9841a483a07eccf301fa022402e8005189e19f42978c7d07f231ec0be8cd51836118407792ed24121b021fcc05d011214bc63e80fd00424c8c0be8c1a85731ba42a740fd99e60174044852f18fa33540d4817d183633bc0028c4f01fa33c420182b9021e0b560a580fb05aa0d1e28a908525d10b562c3858909ba13949ad8cec85730014627867d1ea21b0207ec005189e1af463d8cc7004202dc97240c988c2153a044c0890e06152c67940c781fa3fd2044c0890e0a00742c285870b16032467b85c9057232d416b8283018e331c1d191c519ca0a9465240c7803a1af47e18cf10af233ba044c705003a032467b808918d200740d382b9196a262c58a8c91040e4c7c16b82830d7a087467890ef05be4ea439b80c68573001462783a719aa3d4466340c9a35a1aec06441c7832614120a8c46127590296988876280bb33cc67a8005189e029402e93470571017602e86890d1619f4a6d81510d1619f434494db18fa029402e8cf5000a313c04282d5082e055c28e84dd038e1af46638149000a313c0a7854b18d21c0c3a8855706890b560528cf5057315d467840a599ea017415c8cf1068e001462786890d1619f405294db07da0b5461a43ed809649a21a3c4dd09be084c67642d599ea161c2c49385171e0fc42418cec8427161c2c4962c83832ab40548b70814b0ae4678805d19ea001462786890b0a162c0a7854b042631a467f8503003a306c02293f3028214544b08a4f17a62ab43f480a50e4607e40e081dd19210ae602e8005189e1a24345867d268e536c0028c4f0426306c0ab84170a3a13749a38c7d038e036c83f810e842711842a441c782fa05462a4846118350176344868b0cfa0174a6d8cd502571ba42a54089800a053c627405d825633bc67a8005189e00ec07f934719e2052c02e80890fc61ccc3a38151009a2a3c7fa8c3501024a4a0a8ccf1029604b4634412b99de15dc67a410f829e31a206ed07d265d022667784030a2a017667a85870b12137426f83f119d900160448cc725ca017400280dd0302306a06ec05d000a054497d405d8112331c0888209040a32d41918c90800b01746778089198e05140028c6901ee043c60d812b022e0374072898b196904ae0448cc70b0a162c17e83011922335413781e0821f001463480f700ba33bc0448cc7028a161406f80dd022e0bf418092eb1921037607b804519de022466381450066161c2c4873f0e861d1c39183f307ee33b409583ec800b0224663814504261e440029367192100362c585890072)) (q (ReplayFast.packedGroup 6 0xf8420783eb1f7a0fdc4a3899d0aaa25fa1fbc3f712e6157449b449f8d324362207d1e503ea1afc19f43f78aae158c49c43e18272140c861868d290d0f1e0b4807f07c21544a2583c7128e15644ce43f391be156c46a43e18aa2512c1f043edaac245a21f0c971126a15744b143d18c5a1a84a7443c78aca156c49c43c5802e4f2a19ac6a305d6520215ec3c31e8d07a635295b6839308e431993328323013c026868d068105a6025804d0aa20e640d0414d842a103c2dc85e0821305ac17d917e812f042406785bb086e025c309410981d6102c65183ea81f304248e68f94818f1b2c368837a81130974887405b8ac657a202cc621249d015e2a795e30a95015602a8f1708f63c4202ac48308fe3c3a029c0390b161624044400f8d12141420592e28007016400080db01aa016c0019315180e0b541538c271822045c60e83ab0b5a003c6058057181a03ec029805507c21d3c9744055822e307426e84e51842105c91040538006036c0078c0b00b24c5406a8c0700b60a9c60882d5184e045c60e85ad00a600041d5804b01a2302402a84e51842105c0a640578002045c60e83ab07da06346048c2509ce01563d7883c801f036c001805b262a0b5461380d5180e0a9c6088117183a16b4029804b151e003a029c0010b0a161c01e80531345003e00180db001e305a029c591181d003e007803b018e000c06d805b01aa301c1538c11262a0b546138117183a16b40008b31181e16440c886030c161a2c2c2858718320dbc5078193019a1c0439a8afa801f036c0018c0d00b6035460382a718224c5416a8c27022e30742d6804b000216142c38c171662303c2c8800f13464c9a007c00301b6016c06a8c07054e304460781b100024c5416a8c27181203e40bd8117183a16b41d5805300b200dc040800f0e1a1edc3a9819324160f840b4855f1849000e02d80e3000631a497b8cd88007162c02d85852342035400085870cfa0b5402a8c41185e16440f482bd0006013c1528791187a30dc0008c2b078e30a495981988007035402a82bd03d230dc000805b05aa31042c58585234230bc2c8805900ae30c42d68c350baa206c0018fc30492072215ec0d500aa07a461b800100b60b54620858b0b0a46846178591007203442c38417066a0af461885ad134a053219ac4170002035402a81e9186e0eac02d82d51882162c2c291a1185e00e4068804d02a601fc1088c310b5a0cd43d883c5087e12a219ac1b100ae3dea15ec04f029907a606a80550816480c61f414da0de262a02ac0550836016c34582a7152101560258039011a3fd402d82a705aa162c2c291a100a60344345814d019e0a0c4208055022e04cc07a80010c121a242c38c5f18c2318c63591ab264606c41d581e9141e150419a8768822f161c2c482bc80ab016c04680d1019e0a0c0a6804b00723fd407a82a705aa162c2c291a100aa015c6398caf1912327c0638c5d02f60f4408b873f0ece4d921e8c58b0b0a4684964880b19c50cd600080370b0a161c0d885910e1205945f442d588321e4a0a6c05b011a012c01c8ff50b1616148d080f5264605320aac3ab07b9053602d82a700aa015c0688c9d195a06c40678283015b1db4094405b81c2038c6198ca7197202349918cbe800b0fdc3914001800a4a2c00285850b124d7461a800100b64ce4056405b800a05342c28589261e000416a820102aa30d4002814d22e20cd4655857900b50cd60aa800105aa081c61a81f904160fcc02b833507a10fce30585850bf6162c6468c4925dd0f462c3858b03ee0a0c1539339188a303c6308c2f2b923d8c98e405b80b6015c0fc85850b16311c6088c8b03024bbc0ee82fd04920f4216ac155000230d4002814d22e24c1462e82d525de0c4c67143d1a3b21d6a16ac057000a322c63e8c9f0506080c19a8cc318e60a9c98e8c410e9a1d6439c8c892b9213ec6134155800230d4002814d22e216142c4930f260e05542048c8b23ae0cd405682d5260a309c1f98c4e85ab4c1c645833500ae081c1e88c0f0ed6318463a857902fa41fa056cd13040e326a000cc35000a05348b891730b0a16240008d03015a4c3c0aa8c2123ae320c90c814f18dd02b6000875119f602b4002814d22e2340c0718d130b0a162499b8c57006647b43ae83d508ca127c61040ad800a16142048c3506862f443a28001184200140a691711a06038c8b98c9705aa10fc40e80ad1906486465a8c6f0e5a1c840a79336815b00140a6917122e600045e88c21186a0d0c3a28c9705aa10fc68180e300f6475c99b93010e3a060483e8741015a02c40038249022e0bf47fb9324800300140a691711926000461a8005029a45c48b98751192e30540a585850b121294019871d20fa0f54002814d22e215e4684814b087e119460f81810ede4dac0c68c3a894b00042bc8c35000a05348b891730ea2325c0a583430b0a1624980930f02aa0f545648745183e10fc030c71d20fa32d2000c0050b0a16245728005029a45c4649814d000a45c48b98c35182a1d440008c9702960d0c6408cc70e8a1e8438e806120fa1f4465a84a518a24c6463f44a5a2e21fb49838155103a2b248eb807700fa129423d8c75185a196c63c82df054e0b741248c7705061d823f6cc55188611ec23c8c29031a316a3d0cc9702960d0c3a280610fa21fb43d08c6c998f) (ReplayFast.packedGroup 6 0x72637481c880b7029c85b876f0472213479e8855101a187c009875100da01ac037807102d20f1482487a1135a47942e2805b2112498c49747a18ea201bc036806b00e205a4824863d2be60e0c1c390551252283a3b7c0a70c2a42dc4268f3d0ea201b4035806f00e20b7c46d8169209257cc46c83870eb6232a02dc0130d321d444bd805b128112a625486d3228a1d4231bc90d022a22e22f9c63d0cbd12a62f980a700261d44036806b00de01c431b89b10c7a05a48f285c50ede218c254902f0d5a0e1c3c8c96f048a24823b7c617007200fc847880d1f921974a0489308c6f17cc0538013007600e401e803f0c6e17143b782390c6609ec35c86bb05823b7c3a8806d00d601bc03881691e661e441d187a10c7a191c4a047a1a05e218c40681a91172185c32f479180261d440358039007e264431e942b12563e2c235476f8c6e17142f98615014e01ac03782df11b6185c46a875100da01ac037807102d21d6c46583872be6218c40695b1119d18de8f285f3814e163403780710bc217cc45981a9131117ce036806b00de01c42f9897d110517ce31b87510d56004c053869900761dbc4d889210c2e171c1c382e30cf617cc3fe8593099e383a3b7c7510c861aac30a80a7002601b40358039007a00fc037807102d24124431885f211e20343b786170b8e3f2432e865f091a0b04235879111991dbe3cb80130d3215fc3a8803b007200fc3b7838705c6439c9f6815b117225ec7238793125d18de12187510c861aac053801300da01ac01c803f00de01c40b4838d2092218c8478819101a12944d886170b8e3fec32f865d1f920794160848d126211cc15b44a58ea201bc036806b00e205a4824886310320e348c983510d5618540538013007612943b782df10e2171c7fd811503ca38440c682b48c2b16c405381c50c2a0924036806b00de01c416f8169002618dc8c389b1038a1d4401d803d0f5e26b4824963d123e3d243d088b88f5f1d448f285c522d220247b9963b123e1d6e121838d280d18de3a8806d00d601bc0388855109a423c79e91690b8a1ec230ac2490ea21bbc035803d00de0b2c16f8e551ea6396a2d8c90500da01ac03780710352220a053c0130ea200f401f80a7121207a435085a50e8a243c48685c511921a5431e926a814f004c3a8806d00d600ec01c806f00e21a7405385b111ae269c11c863d0c2a26ac25288af123a04541c382e32c56259c0b4902f10be1e5c873959b12ee05f42b58d2c8c2b1d4431e806d00d601bc03891e90c322154426880d1e7a05a4824902f0f5e268a2d8c0130d3a1d44036806b007a00fc037807103d21a842d285a70bb21d1430a88d911ba2b0c355875a814f1d4401e803f014e16c44148f3d0c6e07a435085a50bb226bc35584a88c6f26040d488ae8b63029c3a8806d00d601bc03885b1135618dc496879312f226043f6891d0fa24054432893d1fde1db23e8c06d00e201bc035879312f2004c3e889808fdb1d442ab80132c4a1f46a73893c8c6f029c2d886290c6d1d9e2ab96252b1d18de3a889a70c7a0b2c3308499130116c63a8803d007e07a435085a5136217143db40a7807a00fc7ab8855103220342d886a10b4e18b405345b19eae213479e8855101a1d44036806b00de01c44d387b70b8a1d9a053c6010bf21b4c124875100d600f401f806f05be18dc35085a50bb217143db80a7135a0e0c85385b08f6f18f47fe475b82d2441a3a2c03d007e1d123a0c5c50b8e1d6a2f8c039007a197432f849905821d0449844a980de01b4035807102d21d44378863d13610f16037806d00d601c40b48751109a3cf482483c50ea225a4ae789ac8027004c84d806f00da01ac03881690ea223f44ad84a911a23d5c42a884d211e3cf4824895726fe4794ae589548953004c4ad909b11fa1a5c037806d00d601c40b487510472256431e86190dae441c42a884d0d56203479e89570f5e40ba009c06f00da01ac03881690ea200e401e87b70026249431085f111a208e431984a504f6256448a82c10c7a0e1c8178863101a197c2e285c7095117c63db909b11fa1d442f8895723ca25642e2863d22d21ff44168ffc8be31edc84d88fd00de01b4035807102d21d448248863211e45a42e3895880271e4c009894b0be224544a9894f00de01b4035807102d21d4444a89332c4a4a9a009c7b712a61e4c4a7909b11fa1a6c2bf869f0d961d443628013002e137435684bd099a2564ae8886310c2203441d82e10d1e161c00e895724ba23423dbc1e912a91ec60b491e5209226b23d7c38320a91e8608a95248f2718c401c803f086a15142384791847218cc13d476f923e129446d476d9252259a3b5c0a9022a34aa3b4c42527d11d9e0b4904923ca268a3add1e5135d1d463a8874e8eb34aa429147518ea222540d489528ea31d443ac806b2a2a00e401f80712892512c38184af0aa2152c23581a912c62664495869520c91c2630c87088eb35454036806b00e222a4a24851d113a1c0c44684af0a1a22e42a594f28ea3545445181a912e51d3e46081a913391d1635091208e8318d413d473f86e6410239acd2302fa372a384c5592bd917561ed8fbe89f724740f48920895347944ab44a586ea07221fbc61f0c4e235a1f0c08301a6043cae443c78afe20843b890ca82d30e640b4807f002e1544a2583c70272))) (q (q (ReplayFast.packedGroup 6 0x11e46db40978d4648f2036c623078d016e2158fc729cd00be035806f228a07a40368071005e22bc0d48984805f025c051823107121924009806b00de0b740178039007a4514319827b0c0e08b402d82c70952185c053886310be515c3cb91d11215029e04b805b014608c41c486490de620a430b94eb249657cc23a8577127100be04b80a300b60e24017909b0612029c464861723a21e6c82d880d10ce2354a7585772be50c2604b80a304620d4402d82c7228a07a4324861d2132492c3b88829083e4fc4a758441091a0c241df892c861300e401f863108d9028e84d801300d601bc16e9145007a028c800888503522462051c0a3012e016c1638389002601ac03782dd228a232ca0d830910e1028e02d8097058e004c035806f05ba00f40518e55088607142d84443802601ac03782dd012e016c16380a307123a5c017838f09f5028e04b805b058e0e24009806b00de0b748a281e9005e110c05184fb061222ba221c09700b60b1c1c4801300d601bc16e914511f221fc184c03b00721ba4860836115fd028e02d8097058e004c035806f05ba451401e81c50145016e009806b00de0b748a281e9012e19243628039007a00fc4d3805b123e1cfc800890d11b6089c31181c52502350472b8e55078e1ba43738443083e11c4497405ba28a07a44d3869f012e192484d890d0d364744171879b0f32416c1f9908f0faa1e1c43386711172256431b918d06120d0c02d8fc9125e1e4c4bd86f7132112a630b83890c92410c7f2901c87e70b8c8df43bf812e089c32488fb1222432c1c586f30ee1025e84d8096845b004c035806f06ee0b74a264097802623d400988e90026238401788f703d223c4035803d00de0b7404b88c7038a0b2c72a80a38dd2396a04bc01311c201ac03782dd005e23dc0f488f10c2e18f434d806d007200f401f80710c66400413d88e32162089430882e306aa1bcc43b905b0d3e20243c287d31052463408a886706860c247f0867100b63f24ace915711c9016e2e285910d82142c26b402f802612a431e85a700b6025c2f880a311d2426c4708013118e3d5c42a880d0eee423c435806b00de0b6430c86d3007600e4017803d059649ac95886910b8a08b4114859311e207147a38dd71a8237541df934f0226531a051c09705e612a42d3805b014658541a1957f10b20e2416390aa8147025c2d3805b095218f41f982c523721714051938b099e164c30a89771e6a1db22c9c03d007e1f2a267c3f30952186431e82c50b4e016c04b957f10aa2034330848d007200fc26740a38952186431e83f3058a169c02d80972afe21544068661091a00e401f80a31202133e21a846d0c0252d2051c8fd012e004c79a80a311fd0fce25485a7012e17c446483f324e6217a1f9c4a90b4e025c2f886ef099e234c1f995ce899f24a404bc5a700b612a430c85a30e82025c82588ca812f1d042d384a90c32164c48a8097086a245c2678912812f12a42d3805b0c7a55fc42a880d0ea218643a087690b26247448a8635002601ac01c803d007e11b4246865d0cc217142e382c1141e09ec2c3860f0c0e22142df85bd022a025c3c8828f21fe19c433990f90b221e323c8c03b007a00fc6bf85911b051dbe31a8619007200f401f8277289e0b04236848d271255fa3b4c741213623e442d88fc8ea30f442d3474180261d0484d88e08e83004c47184a923d221347b982e30b4e168c463863500d600e401e806f0e820d54112943a8e83004c85845a38952186431e80130b46238c11590b10f291a46009803d007e197c86585c50f9623c22d1c5a700b612a430c863d007a00fc77782c5213623e436b938b10aa2474406862d27c2168a02dc6910d2a1a4c02d89548c2b23f49c589548be3004c0358039007a01bc31a823d2875169e2d383890be212a4009909b0c2a23ec3a0885f1fc21ab405189268e8349cc2544615a136185442f87132036586c47e46158b4e17c425486190c7a1b147f0901d0cce19bc3568615129625a43a8874112bd1d46a5a8607047a20544694741a036215421295df0bee056cb034615925217c22d3d09b002623942f880a30026238425488e90c3201b40358015007e01bc03885a711d612d4a5a88770c0208f487c928f078623c22f8c0130be22394471909b11c242c4254801311d2406c4268f732486231c3a288f11fda239a2f8c4a90c32164c2f884a9122a406c42a880d058e40dc48945f18952186448885938716164a2d3c4a90c7a004c475876911d9164e1189638895312a44ac44cf8d2a158caf844a9802623d48b1884d1e7a3dcca9a86ad12d6426c48684a90146247a254c38b107d12967eb957e878b269c1e8892e839304e419f416990c62034ace40a791ba07a446b4013a136004a02dc03d007e18b42d340138c2a0724464875100da01ac037807102d20b7c46d805b11960e1c17195f310be1e5c1aa8225002651ec46c401380de01b4035807102d218540e488db0ea2016c46583872be6218c84788c905c6029c30b80130d32163401d85a90d56171c2f0958b0cf6164c2678df880b70724037806b05be185402d88dd1192029c2c680710eb6178425288d88393016c25480a7078a07244d843c58ea218f4037806d00d601c40b483c510523cf437895f30d5a0e1c0e48790878b185c3a8863d047207243a085f11331) (ReplayFast.packedGroup 6 0x123d8c6c71e851ebe85680008efb0bb43be47ad8abe41a23d5c621297109362f4824c8f431b1ca5147958d2a57c20e5c04703951e4e95d8000807f012401f47918d0a0dc2143c491050d1e3620c87e68edf162cb2444d98d3213623b6c6212b851da6310924c8b631a742d847518c4250a20c9c651032505561fa81548637035418d474f8c7a2b7a09bc2f7026d1d1635191268e831a8c88b43218d460c82193c6a3064d1cfe2b48d488e731a643d646f78d92511236ac2eb23e11aa63518f688d23187492941cb8362072a31bc6052af918563518fa8892b18fc24a45f18d4648ca2d8c2e32319169e34b93c48b47187492b45938d8e522a20ac6a9082913ee1d3949a899f013c99f413b8c36425a07bc3b326b900160718004801704ec07b84e700164bf2120c39b0ca2456a0c9c2f5073a09040f88193057d12ae1b98f4889531a7c37644878d724372227cfbb24a23f2207cc1b101f10c9635183248327512c0c98340888700448e390208823417c41943dd80223ebc81940c588e211bc20880eb095d00fe1fd803e80c300c4030400b8e721eac062800b07b90fde09c850487db0cfc8b0833a87d31ad408643d1882e48121e2c0db19690efe1fe84051e250dc60ab91ee86070d2c35182f322da0c941b88f98852712f42af927a851318fc40687c709224412143c4210c7e1212142c28f051a3a1212bcda11b360a2c6d941e98c3a089c162825082ff2f140e2869b0c460b8c11581e922d2557c40488131ee61dec1ad825702fe292a0f4cbc50492171438d8ae905fa47945e340718d3608ac1f690a30742334a037c0110d0e418481a406b804a00a40bc40558c6a08fc059827a807f00d48c4403d8932124459f403b8f3a416c80a88590a4e00e62f386da805f0914a5a84cc802f0cec152833c802b1a5483693fe802717e4303827e8023426c0f48013002e01c42d8802f002200542e2803911ee26c44988593007626ac46e85c70e3626bc49094f1158e0fa201cc0110072248c497801311ca18642d891e910aa2034a758493125500e600a85c5002616c42c9803b07ee00e446d88c7119e47a442a880d2bce235201cc5b10d2e004c01c88f511ce18fc958849311dd00e600a85c50b2616c401c86410d2e4ac49c5893d0926260201cc03b002a17142c9801300d601bc16e85b103d200f44d3928107024db200ac0110b62005401c892f0076236c85083c48073005400885b103d200e4498803b11ba42841e889aa8077004c035806f05ba07a42f883be8073113c8f44015802600442d881e911ee23d447388e50d2e18fc93588c70be20dec3b740118026004447389410c8207a44a286250b6247a41638855101a198424c8938802300e400988f50c7e16c40f488f70d2e124400892b1118d0046009803911ea124431f81e911ee1894210806b00e210fc255802f0b62005401e806f0022154401d961b10aa1f1c40684850cba0f642e2805529e207dc47985ad1ca100ee2d8803b007a00fc7368e0306023b5435d802f007e16c401e8e6d0076380c1808ed500021b3400b80711e320a14a78945507d20cb4a4f42858026005400b803f00de01c40fb83eb11e63a1c2d68f0e802300bca48801080ab004c01e803f0b8a1644a494011802600e447a84910c7e07a447b86250b621a5c0358071087e12ac00880cf002a005c01f806f03ee0fac4798055050a0a2424182871d150a26009803911ea124431f81e911ee18942d8869700d601c421f84ab0022033c6cc82878dae16b4938428583d2004c47b86250d2e00f473786d710aa20343a2865d0b2223c201cc28500721244149403980d6004c037828705b201c421f84ab0022033c2d8803906060b14221824f0512346a181c629044e01ac009806f050e0b64325842100e210fc25585b103d200ec01e8cbb1bc6396465b8303104650f441588550cc21b5c4d84285850e07a446d828511b90a2601d8039007a34a46a28d5106020a3c14686d4850f0a241438293891e2642143c1e9051226c431285b10d2e1b0c325806b00e210fc255802f0022004c067806f052630e484a8855109a5294ab782dd123e367c1c882871b610a4e14481e9136218942d886970d8601ac038843f0956121c14782930952555c42686d68953004c035806f05ba32da243c1e9136218940358071087e12ac01785b1007600e482b891f072e22e46b781811bf9110e0f489b10c4a16c434b86c30c9601ac038843f095600bc0088013019e00f464a8d93212a215442694a52ade0a4c48f83971cd10a260358071087e12ac01780110026033c01e8491050a0a2464a8c991b26110c1ce8e688887186c1478293206e555c41442898512004c035803b00de0b741638de2851316c4009806b00de0c0414482dd058e3a3a144c28903d2004c035806f05ba0b1c3a289ab0d76164475d4289802601ac01f806f05ba0b1c75542858c3616c436186970dae124430d864b084201ac038843f095600bc0088013019e16c400a806f10aa21343e3880d0cc219742e28289090e30e41ec955729e20a140fb8d988513124430d803b007a0a3c144828d2aae32a46738c53192a0cc41808cc88883184423643c7858a4f3a1dfc37b28990c261c89090845b06040bd8d3483d31c0c01740a78d364552017c02f0e9d028ead98fb929cd015602a8db91b76)) (q (ReplayFast.packedGroup 6 0x20c6c743ef956e14121ddc3ef077504f609e876092d7012c4b54b919d761004755431f842e087418f4b4981b6038c6a84b3b81b6038c06a8d1a966f3a3c1d18ea0965f2b0c39b4b23829204f46e04b1d873e06823a1cec10aee3ada332c04b01ce01fa08dc0d501c6367a01fc11b007e1d0a331c0db01aa34622f1c6650bc6198a543c2cb058e2a1a58cc57103352b562fe860d08dd254e56a895315ad2bee079807e95cb010c6c6410f821e4d2a56fd44b019d2b6e09e814b1b892b463178ac98d42167a4acc55b0aa629924abc95912ad2b1e02280330e221d1ca57851c8d0f1a1c19d473d8d9a1b2c38241ff8bf61824236415588f648ac39e815483fb07fc563820b03fa39fa563c1ff1cea080474a41ff83fe08341048e7a9587083493a4ab78312140255ace931dba196c77244b98972136a557c4b71215112605084488e6b34dc39a4007851a001a005c48300152aae6ae83e11b492a462ab8a4c8cd31b241188641265253aa325c627044e1b0c215864b0cd217dc3fa88551fc619ac87046698cea19a493d4a8f82f2587c01644e9897a13a4adf4a85884226c24e4c2cb150926c630d880d0f7e111cad6865c935f1a748bd49ad8d46161c39849ab90823e4a4d3c239134b1614317861280df1a2c03749a38d4646124cec64f22b1208e3638499084a1984415900f2b46208a4ccc21704ca0b7a07dc0fb080605024c8c0332625262620c84ae930f1b0c89847f1a21221343f84985ac4a51d24c0c43912ff10ec46c497da482196c474497b827a052c2764775838a432c3ba914e92f31434ae8855b1edd20e629781988fb70f6c41c87db1f7d25de6e681811a7125ce2b08fba92b71bbc4b7895b156125c6527856114b525be4b785570ab62aaa4b7cab50aa62aba4b6c571033925ae074807e92d3585c0bc49679a5a35841808d468def0134027833e8caf02a430e822b084a51a40b087f50ff21efc3bb905b089a510c32b86f692cb41446a14963a91a51822f7c16127ce17ba4afcf6f2be5256e2b08aac92b325642ab855b1631256658f85611635255e5968b230aa62c724aac6990d3a2cba4a9caf509222b624a7c499091e28da4a5ca6b143e124451849478d32165238ac7151689203e6b581811bed029e053880f1e8d251601e8b3b16ad00f601e8b3909262cda0bfcb17155205fc5a44733972a1cca4a0c019268605e2399c73317362f9a49fce0106023b4a49ec4250c864fa2473c797201e05849e085230bea239a49cc6a305da0dcc9be49379cc63b1c1808dee926b1ab488a4933939206a455b49319ac637ba497c36703b924b694a8f99124524ae3d887f2925308c41c58358924f1a9c1bc4925a9f21a8c03c821906323e5a491c2eb06960c92038c2e300e10bee17d816b06d124869b8846c923f37dc1808e66923b12dc21283c3229e577448c88110ae61f0422349198786431c8a745a18c7a08ac1658387213223dc8e188290b41245e34e82e32c55245603d91288443086c11083249227186c24c95ae8c5318a47ee4347870e3f7c7a790e686270c4c0ed414182820d1a488c4252ba9243e2c286a10d1d243635686ab048a294c0d48bd4921723e42ab910092130d0c0f29630920b23e42ab953292030e8cb1b47f18db61b642f186670fe123fe2ab88f90dea40bc80a916e8e9758948a940ad8c5e4e9a004c2eb0641001e0fe874b0e6e030c0038009015923f60ab935091f3155c43286f50aae219481788fd0c8e1ab42ab88652be623e453c8b9323ca07d409c83990d760cfa47ec55710ca57cc323864915b917be0b088650f3a0d5c33c85ee91f719e41ab48f98c8658a22f7c75906b219cc2f748f7845618f4165954127e123c6336957e9163154447894910aa223c42aa85531162512c5c88adb127e09145078ba501b21c0c5d340d9870a036247ac1d1203123ce107949691e3155c2aa81a91475238e17596428f13521482d803b10b2238a2f2d61711b10c1634d81c515a21e2418283a52a6e1e120f3c31b0e76079a06cc5e504621b0c30c8641058e1b6c42a884d10b21e0440685f71ee61c649c1829729d6507ca4283a901b211dc100912e91df03c495183cd095d23b621983ba817b02f405f802122d5094e30e825291d7124431247fb8d2a1fea3ebc031006e109430d87d70ff5112e01880370842186c248844a91d321447fc8fee85b303b416c48e78cf20d6a3fdc4b70ff5239636d8fb52b7d22c645881a9130d238e33586d884a700c401a825291c305040a38dc68023004465e48438022210a375c0110dd5211e008884691bf00444b648dd80224a1246dc0112505236600891c691af00447bb48d5802255a2178c01105e105d6008817491a70044a6f48d18022504a467c0111eb12336008903a919700449c848c980224e3a463c01124d9230600889649173004479b48b3802248b2457c011245d22a6008900a914700448e0489d8022469a44ac01120f522360088f3e910b0044868487f802233a243bc011200521c600890ba90d700447c3485b80223ce2420c011200d20f60088f2e805b0044016407f802201fa40dcd531d6e1114756481586c20dea3f6cfcf1ff2561a3f3c6470d5a15643788f5b2ba51f46328864d03ed1f2e008841720b914460a084e508f61442312c6252bad1b5635186d48d23190434840058092) (q (ReplayFast.packedGroup 6 0x1a3419c425d827a026438186b30d7a1ae404b86ff0df602d48ff8b5f198a201431a86cd131a4ec412e8fcd27ba0f724c6c25b182d1f464658f968a8f04f404c8b5f0d661af435c80b30d9a161456880ad079611640e791c9005a1bf47d745398dfa48da04cc097027a1af463384b101320e748ff8c670e0219447e68c1912a6473c8cb8c311289026663384b10e061acc35e86b9027a025c37f86fb0d9a0264568856d0a8e305c60c93b116ca3bc478185911cc90eee1dd81a0813353bc04c91c8827b319c09e809723fe48dc32882dd18a504f604b86ff0d7a331463388050d9a0dc4381813d04b715b42a5413d98ce1acc35e86fb0dfe025c366813d0c6a48345d38c4104fa4a34267841308660f4c0e783dc827b025ca1f86bd0dfe311c60c409784b6025c35c813d003a4a2c304868918ce47fc29c8157268e047c9b180570042317229cc09704b61af435c813d04de1a2c19285390f1f105c900453984d60074344867d1902152c588425b812e1ae409e928b0dfe319c35e853904b64fec8cc45398dfe1a2c95b833a84b709bc00e86090d1631bc047935f18b904f604b86890d1619f409e825b02ae4d1ca6d801d251618242c285fb0a3a105c23685471a2e341c3c78b6504ca2b2a12dc097003a04f435e91ff18ce161c94586090d1617ec2c5853908da105c28e815304b514e6258854f18b2308c6838181188d04f604b928b0c1217ec37f8c6723fe1af429c81570a3a105c2368157003a092436691990a9e053c639831d00064b8416e828318e232b464e813d1a2d14e637f8097003a4a2c30485fb0fa24adc0c4846d0a711f4604b86bd0dfe306a29cc6bd0d1631bc5988c670d7a12c42a78c1686c71bf440a86a306c509d60228ae484b7512c4c64107800a30bc97f409988264e5a04bcc670d721acc3818099020e09bc1318275239e096c1b18605100a025c1e78c770a62152a1e7c41307664da21b1c6cd0e02184c21a8c6884b71b3408686fb1892184c9ea83632801041e083944b04b647fc63382dd020e02643598703100a48dc36691fb0a9614c46418c8084b747fc366809906e21c0c35986b904b61bf41e78ad1102a248c1388c4518fe14e4634425b98ce47fc16e81070d9a1acc35e86b90e021e0c2fc860704f61f4420994ef0a3a073c80c8153067d041e04c86bd03121c0c37f8c628133096c04c86510dfa1bec969819e8133096c13a82630d9a184c04c8107246e15b49fb80968133328c633825b04ea0262651c7030d7a318a64dc3a51d9d096e8ff86b30d7a1ae463386cd04b617e430386510dfa0b7413d8c9b0fa32b4463f868d067206ce0d987d099371bec37e8c99882614740a9819c98c30e941d38d5a84b748dc630870318ce096c31a8ba70a9610d4402846c974f2014235425b8e06153c64c420984da096a103cba70412394c1038e9499331b3435c86bd0e061bfc63384b119320dc4637868d012f1acc04b4c9984ca305a63fc9a317a1305e27d8c171db531868ff87030d661af435c8c670d9a23f420983cf0a3a054c6309369086647e416e8703124631fa64bcd3d1ba205f46954c618d9a31141d883d3227631821e7c41329de0f3c05683b1188932560d7819e992718644724c8d845a3722644cd6d030237e2641c5f90c0e180c4d1827a99030dec5e2cbc50d16180ca6d83610e012f16366868f178a0d8ca074c7f86f622347c94c0d996630240bd8c0c98fb377c1d38de88ba334cc0c08dc68b9b17442e68a70850b0a1412b4c759f46077a639c3710bf61a2c3058c7518e531de05980b526dd025e38180971eba0dea637c32518dd31d618e827a987f311c57f865b187d31ce08e8c6f86ca0dea636c5fb0c1609fa635c21700be0ca419c4c69821a0d84ab24c63a44e31861c8837a96cb2d945ce8b6509222dda62fd6130f7931769b780b898af37c40bd8e3e98ab17fc8964c538bf25552628c3970341313e727817b1c1d3126366810d0ada5592623c94b129e124c50b4c4584be449204cc6fd0d9a53ec1cf80cf047e0262621c3a7074a3b32620c63508dd30fe69e8e0e987b060468e4c3b85ea0f7261cc3a707463a9a49fce551d1a0c046ef43918722462a139c93f1cd5098613982609867512c1ce83ec98630b1ca2d4c2f88020fec7874c1998323b2260bd4bd0cb6305a1ddc783009a1c0419c88d90c0a1a3485f83ba98170c0476d4c079816301a616cde31d1e0c0472c4c2b95864842614c21727d60b5a612c26505ad308601980370062349a5e8d35900be2f4260fcf1d07ea3c6260cc3a31dd12b960248ae49607550c2498b02982f0e941d38ed2982b47d49fc4ba784122e9a5a4c0e11691304601980350062347a5d2cf270aee3caa5cdcb9b040a0834739475f806600dc701475d8c0258221dfc39d034106be073808d15bd011e022804681c72e94764400581c606bc3ae875f0e4200141df411b81c2046a07cce131c3a36fc70b80f91c35302e1d383a51bd52c8e0a18b22980f37841d18ddc978b1b341af868e8413082c1018209178e39825c8cbc517212fa65f48eaf07ea3ad25f4c40107f63aa25d3cbc7174d2f462c5868e978f07e494c81fc978b0ff42028eae974f08141068e5c974b0e9c74c4047808e010c6c44b9b9cbe081c77147df8c761f7a5cace230602386255bc243072a0afa3b0d32f0156) (ReplayFast.packedGroup 6 0xe7438242079c0e209c71841fd87622fc207cc0f90216001464b94cb01ae2d2438181d586c61ae465d8ab500660e9c615410b81f200142b7819701ae1acc382873d0dce1ae40ea8c7f02163e720eacc3f166d042e025920d23f630ea07cc0052906042c37386cb000a041c3598c97299615bc27884f709f2146435c851b01f230fc25381d5155632e409a8f9c83ab2c8c13a8663192e09247cd81d507ae081c555881b17d23ecc6a841d5a1ba4e6c0ea40f98a16325c2a8851b0a3213e427b84f10d9603e463f846b08de3e741d8835f17e24da4187837903aa26cc44888c5115a2264452962529cd03e664b8383164609d4365866309ba123425791f500c63204442835f026a09247cd809f09e6017c6398c1104f6181c11c85bd03ee33340fe875f01f204b43a4874d20fa1c8c3b085cd1aad1d7e163895f13cd13ce36590dd0796210a09ac35f124d042e00281070d661c142b794fb0dfa409466184f5026a0dec43f923c820f066427c819e81e7063c9134005800a1ae406b80f280171b2c1ba800a81e7062c60b40d781d6201205dc2eb06f100169a380050ad63f2c30493d7098605c436786b30033352442140058d662b5439e836101760014085808f27ca32a4005c10702f1001605d851b0d7214640058ad50e7a061c5918361031e046c0798cad00d6311ca29875f01ae131c279817904ea00640fc8005174a381c6178ac71c61035e623836100d6061c0c7850907d6161c347833701ad081e5e382068177002c56a873d06c231fc086947300162b5439e8361031e02ea56acad50d023f6256ac1390016146435c81a115aa31a40858fd898d332b46238b3695ab13c463f8c6115aa042c39e8f9c95ab31d456a946498c31b448a440b1a3da1cda005c4dd00164adc0c784a7087e105c90080b1174e3182058c0b1074a4302630cd531c4236846f28cd726d5183ea808a8b0aae2a1a2a3c3631871002e00583bf827206821b1ccd506c628ec2ab8a2e86c715542ae8a648163183c630400b8d72129c21f880501a2105c900818701620efc005429586c618d414a43bf877e120e1d38ba6877f0e9c6468ec11b42120c75940b1830e1ae4359880501a2129c20b920123ea13742798117077e0d8403583eb164610fc38286cb0c621a3c63485bb0a8e4da418790fb049202c45d38ce5983617440038cd99a9606046ed40b181620e9c3078d5e8163354c7108de50162335e8da872c99ab29bc518856314b52cbe1638952801738946d38ded1dc63b640058ee088f7368475b8eb308f62cba646cda11bca160c6aa8d2f1aae353c005c3fb001530ae0a487431d723b144558c2a965f3a446d08de51d6e3b0c02191af00662cba307c2cb058e0e9c1f08da688bf0c741b887410bfa183c22f496f991a1d8a403c8070b29256e4ad896f157d334e7928d7b088a3c6a668c26f1f0a01d40ee4ccd94ce282c2e489f513ba332e30b91bc987330e474983a51da133267f08fe50be5331e5bf8b730ac22dc265accb51c91331616982d100fd330e026819a95231b2c00e837092b32a44537895914b12a464b88959152132f66fa817b1c8532ee6f38e110cb6382265bce4d02f6383265ace350cb6393a659c1431bd932be35683f2995b2e9c622865b15f7381c0c08d7687770eec12b41d5815a07541378afa9957489433049338c2e18744994ca986fa0dec1378324994f186430d8a268cc703843314ca398ce201261ecca3187a373a651cc3d02fa34a264cc41708d5126e01e823112a50c9e465832682b3056428e43df8926126c1ef4c1fa17e1472083c01d0219001600292ff020e307a64ac3b30999323631a82630c25320633e868b0d122212639c635047609ea2a3c5f92b2d035e75b854701ae36f209fc0d7027d151e2a38eb698df086487d4c0b84d6509256fc2c727050a167388c0b1c0d095e724817b1c0d04f61428257027a3a92490d4bf06f90fb618790fa84b70fb46ef4097812e053c04b815723ae319c04b815704b6047c0108ade8a8f38c476d8e891b7a04fe09f8006812f0e7404b43ed8302353205dc46b2516104c0868c7502f253849eb911e812f02ec2a38c67100a47fc5af825b012e1c042fc860507da054c03f841312412f163818bc506f902ee04b8c6723fe0b7c40286bd0e06151c63980bb052a31ba639c0970e061acc35e86b904b61c042fc83ed02a61474209859f125a31ca05dc08f01750fb612d87010d7a19448ff878307d91106300844095570b1c16583a71555151e1ce854698ff4a2c5724adf95be066a63ac46b004a10dc9bc454784b6325463388050a8e096c3808c9908e5151e04b8c6723fe0b7c38186bd100a096c05f854718dd31ce63391ff05be201405f838118df153ca1f8c4701c5310e01584cc966f310c59b425b8e061af435c86ff012e096c63391ff05be201460b4c639ad2313e0be8e42988b383c0c08d7c845b3234116817d1a4130f60bd81811a75306e61e8d84974f354c0c08de495cb17ec3048468931b17ec30484708a8f409c1be43bb95fe196c627429586c20df212ec04d02e2236209ec2951cf10266297854c812f0e7409e825d035e151c04c80b5100a47fc38186bd0d7202cc04b87010c0e18143288fcd273206cc4c68ae508ca0eea572cc7708260f4c01593d718ea01aa4c6d1ff1f9a02d44028c1700ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104c64c4401800210041fa8d0083db07b419f45cd8c1223047f840198b9a006435e86b90a32207400289831662175a2e6c6e90b99175e00080370b0a345c5cd8ccf08022b2c0a480031352175a2e6c5cd0032180ca8687048b9b173438245fda0b64dea26ac4b709a917961c982d68b9b13e41bd45bd8732489a28dc1a9148d13d62f2833a8033091400c870309ea00145df8b5700322ffc34a86d9109a3dcca248af523a213e459444f5848a00643818019000a13d45e4873f168e51245738bb527a61e2227ac73f0032001427a84f9873a00f227ad44909ea458c42690311ee613e4a738b4115ba474458644f996a22c848e88aee89eb2d7457e8bed17522ccc278d1d10f3e539a24dc697162511d60d48a3e887b06a450c43ed8d8a1aac87890488197032c8ad4039a7860e1c2ab88ff2c4a217c290871300710ec6a858b3884db0e14ad44207873200f20a2d0110db221348188f3d108904d61c1803d8272489a00cc2450e0a1b2c37486b3007a130c7e5856b087610e400c403d800a04d45358b57177e30045f18161007a1d2a09ac145000a06a452381351421051600281a9150102ee4738387017504d6530855701d35894a738a368177217c47f403d807a155c2b18b9e807b30042aa8baa800b001401e85cd0a3602ec0748c0b0dd2341c62380f92582475c64240e980020ef430485fb0dd211a205dc03d0b0a00142c38519208a173400083bd16621c1405d8c0b0a9e345c6838c23159611145bb81a9144102ee00083bd0c1217ec0ff8469273e1832056c325070100f6056856f0bfa02b407486cb0b9a001405d826d04d60dd413281350d721af428c8fdb07ae0dc412484f909ba051401e8c47040d0c3e1c48385142905160c78197192e311c0a2413588de11ac35986b90762104c9b440bb81d2001405684f90d961a7c7ce86bd09e204d41878c6101750c3e0cc951b067d02b6074870301d21b2c1b8869f0bfa00142e680ad18161b9c35c830f06ee0dd421e803d08ea0fb201ed0c115f6041c1c3803c887b10f423ac4c31a9214ec9eb897f290110f61c183ed188a2bec64b8dfb0cb22c0ca7b82ad007a041c3a78953093620fc1f991c30f3a15dc3388475202a2e5cac68b62861f03a400285fd0d9602b435c86e70d3e146416b843d06e616f410b830f1346520427a84c7221a450c01181791ecd16f6074843d0d960dc449141358d1a04d221ec0e90b9a00142fe86cb06e202b460583792a8a0b5c373869f07260efc15180cd087a13146308c9707db311c1b18f24815b146407485cd000a18c435c83ed04d6099405685bc87db03a435c86310a321b2c2e680050ebe3f6c10b93b113320fb463a80630e7a074444a890e8e7b173400280e90d721b2c28c86310ebe3f6c9d891fb0e7a0de41219231071a30a23afc5bd252258840128bf128451cf661282d7015a09ac2de45fd8dd203a22dec73d08dd033e21b80ce81d325742de854f000a302c2e682d704da1c1435e86cd06e21d7c9d280e9019e1bf404a8c97188e3c141d18eda820f17f4083849316d105165cd8edb1b7a35dc7388f271e2a381c02180d30802051418089908b7b1734002875f12ba03a49d592d3019e02542de8c748ebf5394382473f866a0dea39ec43328e1198e30c8fe924511736002841725410a86284868d2c62066a14ac2a1055a184a0dfc619271248a2002c0050dd20a54344858b0b1217349af854b037e235a306cf550a950a5635c82948bfb126408341ef83de0cfa220c5fd0c1a11b216dc5550fdd0a5633186b3000a1ba42a7854b0d9e130ca40873d23fa15a439f8bc518c20434a8b837b2276268c1778055052a49dc641846525a6421c5474295852a061c13182db08811d262e086528e7b3d4c0024663800a035ca728f528b9b001437485bd8a96153c8fe87048b43236419d45478cb6341a27bc56b108d13ce1088ffe88f71b1c8fb445f8c36168222cc6192b6110261c694fc87bb050c56d431388665542178c219062506ce10781b2856315b4a4a42858dee0f72111c61b2965036e1cc88cc80c3036c03041558d460bc2083cba309222dfa07cc17d1845039e96c896e800b1af4002401f86962052002c0f9000a039c0d7801e800b039c0029482803f007c38240e7803e15bc382401f81f2001400f8107050a053c073819a820f007c07c8107035e5394083c01f000a03e422f94cb0a32146c35c83bb020e055433241d586ee47820aad2d301ce02347c285470562088a083c45f000a1ae41dd801f2996046c0ea401f81f2117c00f8409152231fc05e401f8d7213e427b845f01f20014591801f2692046c65a847b074e3b8c32d8eda803f117c00286b9003e041c0cb8c16820f32d427c8b2309ee137408d847b074e369c76c8ed702aa3b6a00fc6cb08be31fc07c86b90a36146422c801f011a039c33292d323c23e1490a8222803f001422f80f90d7213c436586e318fe1a3c28d8519020e0bac00f435f8b921eda00fc35f06f209bc05a9369003e01fc19b822288bf1e3c07c428582ae46641bb80a481f303e435c84f3050a2c4422f44f381f21ae41428b1108131b2c1b84285894e03e4204828508bf055c8cc811f0206117a204c6cb06e20a16945898c840f0a1410342db97e21024262850883fb11ac0fe8c40821744349a9850881f3001408582db01f2) (ReplayFast.packedGroup 6 0x47fc16f82dd0d3e097439c460d97ae30045f18b570c1a1fda39cc3750c660074365800b29ee0ab4b0b4543923e3b2a243c97702fa05ec692446f8a7a411c3c8846e85df067c199819a839b0dec1be82ef039a0c9212ec1d50a1609745378a4f14d61ab463391ff14820b7425a84871ece049c4b2910b07ad121e520863d02b605cc9a38a0b090e29b430c86952c0109760ea825d18ce47fc16e8f67029e11bc38286e90dd61cd41cc9349033d097649d81d50e0a1acc5af8c6723fe0b7416f863304ba237cb22899927b909760b881730d9e14c429991db052a0a8c0d08153183e0972237d047178d0756237850b0a861ce45378a4f148229ac4ac8a5b0c7a1ab479a90050de229b4430885f0fba40f4093819d03360e0c5208a4f096a29ac35e86b916661ba44bd81d519462ad458883a70e5638da0eac1d523c227d48ca869d1436282a39cc5430d7a1c1439c932d0dd21ccc68a47398e0a1b2c35e854308de0dc439c87050dd21ccc59947398e6632da2a1c46f16be1c1434f8bc517521bac36786bd0d720dc42a146eb8a8a40e22a1ca6f149e1ab452084b50d8a319c5af850b0962287c2a184c928a6437453386eb0a7e25945a58cd28dd71ba439c916511b627d41718a0a8a8714f42a186eb0dd22d2c62a89b297531c142378b5f18ce47fc5d44bc985c6248c5944ba98d3e1b3c5e2837117522f1e64b8b4b0a7d2ea634f86e50dd215145d44bc58d122e925d4c6b90d7a1b3c1b88735017e02e45a5942d004a008c2a1939928a61a347cb935888df4d1c0ad870508de29bc5278a6b0c7a1ab42438a0b16ef05cc2568a5a890f18f41c383471fc227d442f87971062271c1bb86bd22c911be382846f16ee319c8ff84868e8b15248e78dfa890f1a7c36593470d7a1ae429d91cf26e21d1400e9645021a121a5bbc46f0e651d16047800b26e1121e365808f26e211940bc90dd20021d140ef8c4317a111be243893b02e21c1434f934718ce1ae429d91cf1696151423793f48a7737ec374880e890f05c4382869f18ce1af435c8b7727ae121c9fa843508df14ec651843526de104c2374487a68e473c2589453174e311457d84870cb62fcc5df8b7b078635d40c08e0496ef4d1c63386e90a8a473c2588c8904b6038c32d8b6892770d1449d88c08b3b2d345bb8b5a89eb4ff427a446f886a14c426483cf07a643542ce846e9077160441d94590d562f6a5d2c68b1182536a5c1cb5702c22f8a4b7c96f175d2dde2b28b3e9303150c4c094da96d330045eb8565173d1f7e5ed8ba317862ff45fb84b50fbd2d765f3816116b52d2e36785ff0c0a10d4a164b339d960e9c74f4b119aaa0e9c6b04adb95b6129a57ec6f70b4107fe00083bd03fd22e645c8540806700cc0188d2283b708640ed4adb982a545c8f54ad580f601cc2574acba7f23f0c563c21f0d812aae17a833a943312a4382410f9c7238ca041c083021d25964b28a6e92df045458d4965949e159451843d7aaf21bc21eacabd17422df4aa58af680fb0f5c1ea807d1a21118e07793ad221e118a4a7cec10aea3af21aec38b06b924e656881de8ebf311c3af45ed8bda3c32477c63129c1216e47784a682d305a4af9473f820e1cfa3f7c1f5067d1cc635187308bdb15d478445939e1215e4782424d99be1c144a7885b0fde25bc25486310bda4a7c5f38c0117862fdc5bf8abf05960f0c4b2893902b650cc3a887f50f7e09342c94965957e2fdc50c8b2c8bdb1fbc25486310c0225bc94f8ad50bda24e4354802b004e13343a045ed92ca18f4165926502b64f942f64a97897a55c45d7496597c62dec5f98bbf09b645dcaee45ed92ca17b452781c11ad117b62b085ec92cb2f7c58f8b7314b607144b28e9c92232aec5588aad12222a5a2f6c4bd0bda42bc3b8885f201e14a42fa842516ee432c58247ef92de12a431887ef16b62f9c6008bc316fe2afc32b8a6e8fdf2b543f78ac702b62aaa3f7cb4f169a2ce43f78b5715962d1256acabb15622ab4552895b152e2b2e31e86ad20092aae4d98aab1596313c56a8b570596517a56ac16111ee2f8a565c9b315562b1c5a78b4d167224445ab4ac7870e20c482d8867158e117c66395f2958f2f5cac88be295572a545588aad070e1fda42dc85b15550d7e1af8a6a9557253c382896f095218c455589b3197a02f46314ac19f323cea555caab0e0a4a7c4a7896f095218c44d993e5287e053c4734aab8e0a253c4b784a90c6217fc4d98aab0a8232f4265812295574bcc9f2943e9367282c5378a6b143e117c4e3494f8e0a253c4d94a8fa0560a048c84a1b85c6544250cc1c51d3a414473249b38ae223324d4c1a91435268ea6487b6932318f4256494f929e1a7c9fa497f8a1a3c824b7c69f2c89257624c8978929f129c452492795824822473c2eb0696558c8af48d5820e3002466cefd0aea3c02452cefd0af23be2423c8470aea15dc7904899831e22160c4922690b705cc42d487f847600b2423cf250af23ca2413d4ad2982423240ec1cd29f1206ea1c818f22211fbe5a58b5a8f3b15dc786478f872623523c4cdfb26e232da220c44108e653da3b0c56f2a1204e43268c328ebf253c512474f96fe02a455f474b960a2a5c9218b388e7f2e0c2478baa8e7b1cf46e9817d1a591cf60c0817b1a7d1a5e09c946e8c1b2d5c1c38c0089f713ec64d94bc8baf)) (q (ReplayFast.packedGroup 6 0x2a247cd8acc860f1ab4243951d0a8a3f7c433871910be1e5c4318781046224a492c815b0dd654741838f9b069654c4afe8f3a860f547418382c71f6e0ea40f283431e75108e5df8b6d08be2a920d3c6ad2a3a121c382802308461be4431885f211e1ddc3cb81a715c62bd456b84b529420f3c5448acd06ee0bac1a594c121c617147e48af0834f1ab4243951d0df208c40d382d72a623d7c0f2849705d60d2cb18833d029e2bfc374916c892f08c442f879710c61ddc3a5883f28862a320d3c6cb003a18cc0d38f9b06ee1a9c8b684cb099214c4295814f1f3e066c0328427a3024b4c45941a7aa3a121c0d344238aca2b642b286ad2a3a008c39541a784621ab41f98fdf1652241c4818b0510c60b1c8df85eb0f4a186c40682e705d256541d48cc929d6069c0d284270846083424b8fc08e572da45b182c70c360fcc66494c9161513b65d78565170d13567f78b3e894b2c6c58f89571309126e34a849a860f30045ab8af5195e2ca2083c6a12491038e5f2855f1741008e011870301c5041611883851ef9038e08280230ada025c2a8850b14d62f5c5cf8be317fe12f4adf842b0fe640543ea8857216e2fcc5df8695230e13542698abb022a0ef48918b28817f234c93340238046293c52084b514de1ab408285510a1629ac31e86f110c21f742768127017e271c0718a0b071e1af48c540e38d5a18f4378885f0f2e21843ee822b070e117c47b835912f61caa05fc1050046038c18380bf14de293c356855114d618f4378885f148212d41c381071f3627d41e7c69d1435041e53783870492293c35685710aa229ac31e86f110c620343df85451462287c4a584210c3653ac3e483e10899038e011810514da290434a8a6f149e154453584a52b9d02fea188a0a80470c1c01183450e0a1b2c63391ff01c62afc05f8c0105be0b2c1b88afe817f008c0718705020a2afc8ff8c6718020b7c16585711802319c2a28ca30e9e02fc0838d5081c7008c5e18c670e0a1a7c18381050a162a4407183cf2c8a3e6c64b8c01165a1ae4137826b022a3f6c57f82c715f21ce45ae8dd08e730d142a88b4b133a1f7a071d1ff18ce206c1ba860501c655d42b843cf8e0a2a440118307020a2d6c2b88c010d3e1b2c1a28bdb0aa214b429585451746328c0838b7f084230f430d80a1089a1ee47b987c3050e0f6c5fe899d0d1e2be4170826c81f303e464241538d5a1aac5ea4023820a15c4011843519461b3c63383070e0a1a7c2a287a90c62411c7b088ef08d21ae41b88413079e14744cc826f02a62bfc8f08199073254c21ebc3d720921ab45ea4023820a47fc633830700461c1439c80bf04e6055c8cc811f06e6040c8cd47399036038e8cc869f06ea1ae41399217283a02e47e680252002514c9ac4023860e319c082870523fe038c01180bf05be1b3c35e827306e2411c374932c84e7325c37487348047007434f81050d9e154428586bd0d720dc40118bd7177e2e7c3568fef10c21f747df83d907b643f45fc40239946008cb228f9b192e095c6058b0304de251457f83870cb60e641394023803a18cc3678c670a5a1ba439a80b9004a008ca2990dd0e720a54087cc7d02f6043a39ccca323fe30644a28b65070e1b549ac8ee681c7319c382869f19461b3c8ff82dd01c602fca9886b923fe08b40a788fd02ae047c1b88b9102064a6c63c8c13194232e490c8c6481c7319c382801d23fe0b7465195790d9e1af41b880e317ae2d5c5cf8b7b15ea1ab47f78421237e0fcc431959917922ca40ec8bf281c7154439c8383205e217c3cb80e304ae2cbc57f40e38a561ba435380e3160625148e889528e732cdc4a28b2f12a630c43748afe8c0b0dd48cb45d3a9422ab4a3a8ab0890f18f48bc4307860e29bc527815b14d618f45bb8307141629bc31e8a4f0d5a04140c4818f02b60d1c91389f4860f0414183857086bb0dd4b22430796be04140c4818d031e1544297817302e214dc29a88c1268e319c2858ca306ba2f6c6008bc317462d6c25a8487077a43dc183922716590c1e171869d022a360426b83a3060d121e62e936f020e2bea1aecca30d9e4d1c63395790e0a0d7447787630d3e4d1c0ad96451f361af434782e1273e11bc5a28b01022a301a237c3870ba640ba1aed1cf21822bec1c3894483ab3d3c1ae4105820a025c5eb8a6b28961c0c0ea8c6723fe0b742378be30a9618145ab83970d7a13ea237c09714d6319c57a82b108de2d5c02b83850d121e441ce819f25a6121a302c70317fe512c57a8385046205841ac8f8104bb157c5cf41d5820a025c5358bd70e062ffca258af502b6319c8ff9347177e0b740ea8be30a962e7c2af8f811bf61d143c48f012af6521486a8b291f062d5a0eacbff177e1a541588b57070a08c483541058a16075412e8105149e256452d860518ce47fc53786ad14d60b7431e8f67215e049c80f4605820a293c12e8a5b02b629bc4c88a6a820b09740ea870518ce47fc08286cb05be0b7400e8f670472053c30287330e7a32dc23382ad055e067a302c549192e302c65e4105a68e47fc6338b5f0e0a1a7c365825d03aa0b7c00e86330e72054c0c381050a3a1f2ca7f841329ee05e43998605011e11b43a2473998ce07548ff82df05ba08e4382801d268e1a7c365825d0e7259142a48733101e119c15682af03411ce63828c6703aa) (ReplayFast.packedGroup 6 0x2afc165874f16fe072c5f38425097a1b1c59683b102b60f1c37495c72842354a1e3cc01157e0b2ca0e8af905ae32c434843b18e9e2dfc5f3942f0ff21d5c9558182839708d40e541e185ae35320e5cc0116fe300c5d1946b157e3fac3df8855245107065ec8be5286e2e820afc38f0205057624d86d882a71c4c40f401181520d44382801102a62f5c25c86ad06e6506457a848705fa1bc4431885f0eee1e04807838903822f8c5df915327d2056c0af815d0bea179c2179439157654c440b900d039609420e0c37328322bd4351817327ea50e45bd94dd1575054e0548705002200bc1b99419090e0f1c16b953102a62bac1c4941a82a7506481486ad02b617c4256815303762bb40f4953d2a6900be1b9925a80231c14054801117ae2c6c11a93bd155a25bc34f82cb071e0bcc4699267217204940e083b104860424874802f005651f40f0952717a50ec65568bd705962bac16b83d6838315240e09462802302a41a886ad0762004425c8be32af21bc442f900f177e54bc5cf401187621c14054863d078e004458f93e908562c2a008c0110c7a1ab41ea84270ac212f4857886310c21ddc40687d508461874318863d23263fcca9882250c2217cc33093f1219609442e2848d014206ec2368fdb077a26bc5dd4423954a1a7408a914105c20e3c8c990b905ae54c42118a88884f2ecc558811505960e3c179919321720b5c5768423824a0f5e1c48de087ab152448882cb2b8e0e3c179919321720b5c0929434802318f40ad8011095a2c7a008c63d02b6054c979816b0d5a0f5c4c8897500221a7c93384cd076e51f41ea8bdf1e66502c5f043d782b6152448893e5095a2ecc3b58b7287ab2ac45768bdf2a6a54f49e843c78e0a4ef405443b1815208d4382434782e61b442a29047291a2bfa11ac38f11a6499c0f3c191118d069e1ba902883472af457b83d503d2511c1e381bb0b8a52ac5fa4153895a2ac2081c17303462372054c10316ae02a45a78b5b169a18f49f4842b167d02a6081870516ae2d340118153152a02a45ad94c10b8a1edc4148f3d09a902a65a28a9505961a7c3658b0106f204549fa8b390e2a02a42c2896282a7040c382891b003a0f3c0818b4516021a74382801d16ae2d6c34f8b4d096a1ab4365948d02a62d6c5a686ad0d8a0e0ca8e85c30b3a2cfc1eb8a0f07b62184a2c867f0fba0b84a624153822a18cc34f8fe110c6218440687d50f0e26bc1de81530a8a10d49fa84711bfe09ac1cc8de5058e2b4a0a9c3bd022a1a7434f8b390762186c89090dd0376171418583a70be5040e011870502a6079c6008bc317ce0d1c55f865716fe18c40d382cb0d3e2d741a28bdb0d960d2ca6086a70b8a040c3748423073208d47d793f68847547457c8427288d040e1a586cb22da040c36a8f9f031e0e648c08e32868f2d745ed83450c66069c1bb857102071a9c8b68103099a053c0358e151c82138c72241a797862f9c34f8b5d17b62ee41a286cb165a1a7408a948d034e2be41a38bfd0c9e53dc6e886e91b950d1e34e82e30d921604357883b0e4a1e643c289012549079e0a981e7070e18341a3838710c6217c3bb900f0f2e174a0f3c15303ce2f5c5d78bcd070e55c40b0947910be0d1e39995f283cf1c140a986ad03ce0ddc1c3860d0fee0d1c399857107323bb21a3c3871fc2218c3c0863d15da0b1c7e9916d05d60d2c0f293be83cf183425283870c7a1ab47f0834710be05841838bb282a7054c5e187050d3e008c60081e70a8a10d49fa8423157e0de411a861d2a3a2be421394c9283d109e41587970ee65282211c54517b612d434f86c91f362cb4171869d034e2be49318bfd1746160435787250e4e1e1440c85b1284e21420d3c2e30d92424c8e881a706861e6430b883b17ee041c5fe41e798022dfc30d81e7157e1d3c11582cb04aa1de43e08feb1745079e1a289a103ce0f3e1bb8f9b0c661b2c1a586a722da1b5426584c90a6214ac0a78f9f0732109c0cd41e797862cb408a869f068a1b2ca4684a711aa37c43748e06834f424ca1391bc82a71c1401181a703ce2f5c5d7863d0d3e0f3c2a2843527ea108c2a2838724c63e6c0a98b1b068e0b8c34e815b0cf612cc7b043cf8d3e2f5c1c386cb16e2117c556801d171e129c24883cf06ee0e6477443cf870e25bc1cc948d1bf9079e0d3870500461a7c1e78545086a4fd40f3842386f208d61cc82eb2982489c85c9081029e248c496859b115d079e1c386ad003a3e3c31c8fdf10c6206442f85451f36498c21a86310732079c1838b29164e2c2c7e795ef11d2079459285c51fb6099413780c50569079e3568fdf10be1e5c43187c705062e1c5898bbd09da23a43f6834725860f6c10085f5046a079c24543cf834e008c1e78423070e0e64a6092950b8a07940fa962f17f22ae422f8b7888470f3c21184970bd70b8c34e83872c55125e5828b2908be2a32144c61b05110f3e38281a70732170c1e783f386960ddc36a43cf870e55e43568fdf10be0fcc18383cf177d0fce5938b052a8626d458543cf96da2e1c5de849113690c1e25a83ce834f1c1401184872a3a1a7c0d38bd715d60b1c11887a50de60ea441483430d82171432f87b70c36185c5568b7117a615142ec8f9b02a60fcc58d41a78d5a54742438705034e15147ef886310be1ddc3cb830715c62bd425a94a1079e))) (q (q (ReplayFast.packedGroup 6 0x39f2247cb75091e2e6205dc5570175149e0d480108a1f124c5c244ed8d5e1752274c49316c107ce34684b307b61abc3ee8fd503e5139e11586c928fd135624989788973382c0c08d78894b15e477d449b925642d21c5c38b0bfa56a224bc6e91e510f3635085dd0799125626f84e71c59104e35085dd15a2104c360448b8c2e201a243c06b0dee05e409985a088f708ec0e7914688ef3fcc0ad92d687e30edc1f8417d9c6a05f46a944279c7637b2211cded0302357a204d3c71ab10fb61c4952d1f62205a1ebc15b29ad0f56a618922879f19141ed87c71032122caad8fce878f189c47243b18e2644ca1bfc17311b50d7e9ee81f104ca3dc415a42bb8c9e0aea1a3c06b24a90c1e2b1842b070e17ba149c58107d9060e0b0842b0ac6060a130d24b0cc2028420f95b8848f056c1638385290a1e6c7b987810f463edc48483a8841356f4a7541e18342067c099947283af177c81f41cb84620e1456f41a3897a1fc20c1d6252c1e11ba0b5c27b06fd0576093819c820b3bd477984e31c51038e1c3880d0f0208c416394eb2b2a11dc9c140cb8c9e032a008c023149e0044082870314620ac452d855f14da038c535410580220e74381802314d60414505802314da18645278a690d5e16045188a410d2a12d4abf898710aa27d4ac19294820b00441ce80110e06008c00887830ada296c2a88a6b146229b4071c6190f2a2902011c0230e060042017d08b005d02a647d9476805f05840ae85e70a49008e008802f05620e5c0118bd717fe2f8c5df8b9f294e405442b82468047004401782b10152008c5ec899717ca2f048d980e317422fec31f90b508561abc1ed87f50fe613a43d687c710321f742878485092a3f3c42884ef0cb208049d4847b0e6e022c14880c2804700bc054801105620e5c366802305e6234c85c8f9f020a1a8ca60929506961cc449183031f5e4fdc2cc951903ad041600882f30c3202a4158854b072e126c1b286d702b6213442b90310eaa09840828a970a4e50bc291841f08562d8c2a88b8720a6045487c92350305041624d86190dae2134818826110aa20642a58bcd17662e5c5f081e1096a0454af785c521f2553c5ef83bd15a20e02054c011004604141cb87830aa22e8432682b117ca2f0485a87f505122df440687770b0e1b3417990b91f3e072c1cb878308120bcc32689950b0e2cac1b281a302d602a44d541058b0e00441cb86cd00460bcc85c8f9f020a072ea6092950bb20c0a082c0110d9a161c1cb82f321723e7c3c184090c321934158854b09360d940e58293020a05ac0c48115058e0e44aa78de5250e0e049fb8208848f44cc40f8b2922222aea0f9d4c51f9d07865e68b1f172e2f843e7913c81531e0c0f98189068100be0f08011004600bc1ce82eb2982489c1a580a90b8a053c36a83250c2a0df40ec8bd317e62f7c6498b9c83c3004401781c1873a0bac94a92270696544c0a781b3064902a65ac8be502c22f641ce92951742070405481e503ea1fd4aa98bfa82bb1b5c426903102c2149429185f50cf219da017c011005e05745ac8b2b17822f940b082e317b212f407181c10eb21fcc3c3890082bb0044017815d109a40c40f08b4d169e2d14a538b3e83c30044017815d109a40c4130839d0a960784123944b0aa20d1c1bd83071dd50d1e2f3861924c23d045f1430782ba2134818826110a61e1c14983a30b610a4e5d78bb311ca2e1a130cb1b2a1e2c4a123caeb15da2b8ca538ad883c321347b991d0805f15b41ce944b20a61e0c01781e117ae2d5c5948bbf17f20b8caa49162805f0e743c1944b005e2f645ac8b2b15ee2f045fd82e3096a1a74a2c879923a1078630c849b0dae215440c81e1169a2c045a28b3f141e12d442895ef21f217145a983bd1591078624d86190dae21347b9885303c2241c48180d9159907860f091d115d5078617191d115c6533457941c181c607020e5cb1b163e0a4c585416f8c6a098423640a98152038e0718bd8820b2bac57688e515b102a65ec8b5917ca2bdc5d08161097a10ac082402f8d861b245ac401182de1c140088a6f149e1ab40118a6b0c7a072c1b9941913ba00bc4ac8a5b0de202a443189c7101a5324a23402f82de072c0178704839700443828a6b14de18f40b78a4f0d5a008c11a895914b61bc4431885f101a403c9de89c71ffa234c2e28a410d3e499c36089730686287c42e89dd02124794266947d06bd05be0088a0b149e29bc535838702de296c3568fe110be403cadf8a3082df00440b78a0b002229bc52787050d5a29ac1c38fe110ce1c6442f87970396271c16588f708be20c4a6783a8839722b400e83ce82df004450589f514de29ac52786ad070e3f8442f8307148102a6b1a9438802302a438281e106e640a400880a903c21c141b9941915f2072c6008641058e2f6c35193f517722f9c4d0802302b605ac0b785f10376402455f82d7226e07a43b8877b206220d42918ffd09c6171470f88cf030e0d9c35441e1802202a40e5870503c2069c123869f165a2f0c08a8abf18020b2c1a286d10e6615c48c982d7291a379a123c9a1086a1bac2a288b90d3e0e4c2f28a8b068d078600880a90e0a05cc5968bc325e6045439985712af61ba46fb41cb802202a46008705277a2afc3a782cb03960bb41b99419048e07820e5c705015200446008bdb277a) (ReplayFast.packedGroup 6 0x5e7908e0709a23c52005c0330a4e005c0058021011a318c8cc80ef0f7a3e2c56a8121098e1412046c0190f7a003c56a80c72681008600580330a4e32f400c80170066002c64b80ef197a1584293802100963e2c8f0808d2692098c1378455018e1c1400e8029272a1a3444a9215037100a60e385008043005c019800b192e32f42b085270e0a1b9c34f80c701de129c4c48f8b08aa1b0409c800f03320e64198874901cd002e00b80330ac21c14365869f001628640c085fb0c6250fc48a90e480174bcc293856100321c14373869f0d96005c019810f06f2002c00e8081012a026c04e808f2726046c839852709ba129c31b847101a203c45d3827b27461b040108331097223846724021974e430425c88e10ba2306c096828f2b75005e0198561002e008465e87050d9602ba010c017004200cc2b0870514320604365869f0bf618cca1f8f2d21c9005e01085610a4e1c1436586e3003200a400b81ef04e5005e2b087050dc61b2c0f780210ac21c143718527003200a401984dd15f6005c35d8c45080a04e405c818f03160d844238b3b06f209941988c11008e12e466c88e104024d5205cc5270042158401987050dc600640148afb0dce4304122800b280625141c3859c802f149c2b0802100321c1437386cb0172063c0c383610a0641cc005868d0d124e4c03f80168173149c2b0802100321c1437186c10dce1b2c05c8189048a2aac4c5833f1f5653da05cc52700320f92014c26b10162b1cae2402180660084014943f25e6318a014c0290ac2031c38280af8d3e07ba014c527003200840198527174e2bec5a484dd097200a435d8c450cb615e405740298906108a010c561006603940a18cbd0e0a048c0928029004e008403d807900e602e43b1929f2c8a077c09740e58a4e00642b080c70e0a1a7c0f781430066060c35d8aff04ae039429384dd077605ec057c98f177e264c59481151c16383c0d280ae8307050c0198427074e2bfa0bdc5791c1605ec7254143806615840a181818e0a2864319863127c9050e293808f0ac21c14122800b8dc6002c1bc412fa3c6467a067cfad019e11b403b90cc819f033c236411b8272149a087c2450a4d03ee1068408806700cc2a440af8416536203fc5070b6a52ea029c5d9159100ce2b087050dc21b9436581830a4e014c09c82450066023c0bc84c7021a043c28440338a4e04e42b087050dc21b940c1805300660e64b0b811a8067158402985270e0a1ba409781830d961b94370880f048a41cc09c843f09ba102c124801d021a53dc0bc86070c72314c009865301020254b0b91bb058247ac0dd85a90bb2166c2208c89077a00cc03f818111621c3a019c59b167600cc07d80af008a010c6c540fb880a0e0c36583430d7a0cac19883a907d6050c25980470f4e03ec10f878115c62d141008fd288170b5c12d95311516183c2ae85571731060e29381830dd209141bd41838a4e014c09787350272060c0ce43eb8af23bda1f2c13923463f62185c5610e09050e0a581431be5087e9aa94151dfe11fc6d7418382720e64a8f4181961e124c59a40eb81d63e2a09fcec91c563a6409f8dac815f2c8c019859b081210141068ac30e461cb43a680af025a34c209bc28f1b2d046e365824502f2121c263810d0d7a1414087c58707d5014e02985610a4e09140d4807f965a2c2c58f8b012af2060a029c5610e0a1b2c37081ef00a615240c78527026e0e642b087050dd24c6c1398461032e10fc37086cb021e027c05a807f1f9a13cc044834d043e41e432982f5030101fe0c7819700fd043e1cc818f032e158438286cb05ae01fe08d810f031e4c6c0ca81970a4e137435e832b00fe13f408a817b1c7a315c0d48e151b22144472041efa59604948cc92bf2919014e293824500a5060646885c081f71a7408a89af0f160c2a03fcdf11b96370c6f9857901f5014e29385490ac21c1437086e50d9604e40298fd90d161a341f2818d090e53dc04d808f067e1c14374807f0552102a03fc7050dd200cc2048b2315560cfc37b86e10ca616a40f781810b761b046448275217a1464106807f01a2102c16b91eb2376163438f8c188817102449883a104b50f9602986f70a4e15242b0813915563f6417b88410d160cfc38286cb033209cc8f0921525a5060635c85b907ed014e29385490ac21c1437086e50dd21af435d834d069e014c1f283f707d647940c043eb80a201ac36583eb00ee045c0479371003a210a08bc06b07d6102c7d68117088106062b085270d7a1c1437486e50dc2152435d834d069e014c1f283f700a201ac3658181011e05e494d84428303158435e87050dd224c4a8e81810b61045e08b81fe8b63158438286e904b60e9449843e5a0e6158429386bd02721c14365868d0d12064444a834129ee023c49885b105520f922d8d51d07ca06068f581810af2166a0c0cdf30302359a1f2c3a504b5014e09c86cb033255dc139813723c21194230808d0cca4b4c22d8053083a48541f284428b4308ec44a413f827e3a0a003c0071d19167639f88d48b3737c40c08d648b331ef48cc8502825f04940919199025d158e1b3907288cf119caa145618a4e0e7409c94490ade54841ce93b5027215bc03b807521861af43b044e59dfe1394717455f9cee3672233cb03160d0226076808908cd001e6d18e23000e)) (q (ReplayFast.packedGroup 6 0x5784345867d0d120034374854b29b6061c382403f95ca003e96e8136801b4b14091801f0d76003437480f8801b000c0a0800d273a4cdc33e800f007e2b2c99c8c6c807f4cdc00681410006003c9ce860b0bf609f435d8125003e4d7c01f8cdd0aea338201fc5851482299c3d78ce2801f1aec9ce801f0c06161c2c5867d0a96153c9af843f00ea03c410e8b310e0a2b2c16e80a50e02092415582fd06660a94981800f1916084c07b8fb3007d01d69ce807482830504091c6bb003e048a01fc001077a303c8418c09183a00fc6134141803e050437486bb01f105062a586890233060c02b400d801a4b7400680f580020ef4572801f026d003608c80f5001904fe2978001077a18242fd935f0a9200740ff928926e103d6684852f02564c92006c119027e007c456813703fe03d4006413f803e00042c2858b1482299c09b81ff027e1ebc35d8dd91a2504de00085852a7e2902092c001077a17ec2c582192285046635d81191a12007c0d280f88233007c00085850b0e172408c41239a1e345c3c98c5881ef03dc00040f999ba338c3c98c4a81eb03d407c41199f8a344a07cc01f0002337408c8c4a81e7052c64740ed8092010c61b40a58d1619f434494db0c06182c1bd8815099e05da03ac34d0696060200fc01f014a03cc07680f300ea054466f40f3803e02940ab8075082e006428e40a580ea0294985931b273a337a052c01f00ea105c00c80a502b24b04077868b192243541928006814b1ba42a581b7003e0064049c67d16be2f12047c17706f501d600f80930032337c00f80930032023c9a3933502ae049428c814100020ef434585fb0b161af419093a100ea450c00e80b50a9d024e047801f01260294076d3472669029600f808f012600041de86090bf611b415c934701f1024e049808f0282007c344868b0cfa4d1ca6d80a50d7a337c00083bd0d1617ec2c591990a9647fc190801d22850296345867d0d12024c00f808f268e536c00083bd02562b9468a93490e66317c0cd4093800e024c05288992669029600083bd0c1217ec2368007057203e409180f28127001c00f86bd011e1a2c2c2858b268e04dc00f808f014a1af4049856d0e06152c4c140938d121c1400e86e9012615c2052c15701da026613580a4811f007c00381c70132007c00083bd0c1217ec33e808f26164b0423686bd0dd2153483b8bc4811f001c00f868b0b0a162c047801f0132180c344868b0cfa536c98d81b90e661af481287031951071e00c916c81330264003801f0d1616142c581c7011f023c35e8f9719a20c920e3c01f000e1a2c2c2931b0d7a0c941378ac08373321c62d409980020ef430485fb26164b04606846d0131050635c801e823b086c08e413d8d1616142c5801d2c464abc08ec321023902663748098826f0c848d0932c82431184228401f822a30d400f8037829e048200fc0010d1200dc09b801f2582343c20d850318b2345463884d10aea138c5d7401f827a4c2c33e8037026e0504374854b02d61b043018705003e1c020b5c60b0d1617ec16a878d0afa088410d817702d5050609e930b00020ef430485fb08da0ae209ec137006e1a240a8841b1a12140c0114137806e1a24345867d29b64c6c0958c90806f00dc33e86c1022b0d2c0034037836e4b04648841b006e1aec95e878c806f06dc9608c91022a106c0008d0f07fe0ef43048c77239603d401b84dd18e24b740a04037836e4b04648811500020ef4047860918ba31dc0768cbf00ee4d2400e824908360f740018d0f07fe00dc34586830b0e162c33e90d325ce2b143608d17026e151c16782830e0a504437f813c836f06dc0a8930b081a30320a8c0c9003a05420dbc5850b1616240db852f26be152400e86e903fe4dc4047807500c607741938006836f4c6c0d2c6e90306152a0c3c60b0d161bfc1b78ca8830715b438241778c12162c2c4817711910606446838082f753041bd414380364aca09fc26f05e104de10582032672327a056c68b0b0a162cb1180ac8037006c032811e825f0bb4a20412d827215c2091c14f2581048634592cd042a0cf2049cf610125046e19a8548822b00041de93e5281a2b9207dc681252e4cea07bc3f507fe33ea073d1df1bbd0396002809680bf017c2af408d82720914aa390730119031e3468895015e408205cc1f720f10226365801d01da0224a1640af836e538a04ec1491965017e1458136808f3a0474b828d1b55002e77b85750949001e0058527000e3f2c21d86090ad64f5c26186cf0ac21c146a4869f1085001e02380070a4e02748cc80190e69011e005853302e2001c293856b09861b3c2b084dd00be02bc185956d0dca1b849798d49174a5204aa385190d720f4435e8c890b36101405c818703160cdc14a8b23008e14240858b3b01f60b5c61088430e220f9c3a3865308ce04b41348b951b8502e6293856b027213d47de833f03420f9c28b40af80be001c979825b013a1af41d3840880bf002c29380192a8d001e0058561000e4d242a28704800f002c293856b1a92027435984f70a4e002c2b58d49013a00642e686b32902146490186b90d7a130c2cc80af030e0cdc284830b2ada1b948e79353159201d406880ed00be2c8c09f800708ce0e9c49f40af8ad60efa04ec00b2a8e149a046c50700a22272019c1d701ed0086235884118ed) (q (ReplayFast.packedGroup 6 0x56c557430b86ee1c12184c9a916e10bc63cb871311e209b2094c9b11005020604089e502522134922412993a2033c4f389dd1e7a3dcc91c91b08103035c4ed89d1019e279c1c389dd226a21e443a82f105fa075c4ec86ad0ab61bd4430885f0faa1f743cb830913a6151421a86311f3648ec1aa867905ce0ba44bd89d720563de428682810252135c3a683bd075611a4238870d01de02043b14309819e279c4ee80d713b60bc40eb89d90d5a27441c3855b0dea21843ea82eb226a0c241bb89d7096a437c8a689de8613033c4f389d1061226da178c0d713b6033c4f382ff13a2273c34f82f1136e0de49fa89d30613117c4f142f181ae276c36780cf13ce27444eb869f226a27741c382e32c562764261811905ee1dbc31982f102b60d5c82d8867061248e481743098d9e033c4f386390c86060c4f088d11f790bc606b89db10f613da06bc9d5019e279c4ee89d1070e23e480a80d685bf422c29040cfa4fe033c4ed89dd226a1b64426903113aa035ea7389d6819f277438189e513ae15b41ce90530f0627544f1870913b2551c9ba94e51f7a153c0d780d7019d0b5624982da859f143416d42b98aa62a3a155c48f093213a2153c63f10410a9611f887e854723cc19e404381b2010c0e54295950e2aca147c2c713910a361c194fe851702549ca4105820a1254272428583ae001a08dc24514050006000811a84e70004854416f800205ba134c00115b5098e000881c84b70004231425780021102127c0010e6108860009286843f0004a7b421d800230ea10dc00118910856000956484270004492420d80020fa2101c001050907fe000826883f300048ea41dd80021e420ebc0010669071e00083708373000442141b7800252020d2c00129f1061e00086a6830700049c9418180023e3a0bbc0010e8105ae00082a282af00049a0410d800204320a8c0010631050e000830c82830004195413f80023e7a09ec00109fd04de0009214825700048fc412580023e92091c0011f5d04860008f8c823b0004309411980021a3a07cc6192b3903de1228010815b0d2c05640f58182072a079c6f120921ab452940f187120e1c4e840ed8ace128a069d19305fd032e012802b087220f2056c2eb067902a60b080a8814b000418b409d9fce517204cc0011eb9024e31e8647146d023e324838a810719241f6407985a6032a03ac0d30105015e09c9528801f1904007403f8a8a23ba01bc49d07bd007e30d882280371a6448e400f870a3eda006c6991231000e29789408003003c83b801b001e1a2c00180570642003401b8157042e1f2c2c2858b234200fc35c801f23ae00041de90750c1217ec2388d17199e341c6118c8502920834222888900c1015e01b87bd00ad00fe0068037001e006c001803e80af006c007898a807f055c34585850b16466419091a1042e2c543e580a4806f003c00d8323000642cc3458325001a1ae400f92b519c5006e001800f2659000e0068001077a18242fd801b006e000c0ab803f131a4a2404c403f801a00dc598801b003e302c35c83d1000216146838c9d1a2e308c2c884451441000e01b801b001a006400083bd0c1217ec001898d251209ac00ed1ff05bd000e00d85870b12003400c95db006e01d400f86bd0d720f442008c6723fe00745988c0b0005007600e82de80071a2c192800107020924683809d18462e6c0019316806f003435e89830037006c00693470d121ba408c812a80371ba4006801b0032123401b803f0aa2007c33e8097117629ac52a8553178a298201fc48d00321ba401b801f12b2154404940378a16007c2c28037068a025c5358a7314fe15ec42790b6806f161401b8587209229c45348a5314f615ec3568693100100de42f88650e261c5c2bd952a8037003400c86e9003e161400d815b1ea6025c45d8a6b14e629fc52a90b7109a40c496b88c114c1006e0078f530dd21a242a78057030e07fa007c6bd001b007c00083bd001a30d401b808f001e01e43c6801b007d01e634580790239006e0478037001a30d4007813d0159003e0478037001a30d400f8001077a18242fd80ed23ae006c03c92b30f1a11b400740ed801a30d407682d5011e182c3c68215024217ec4b0827b0dd20df4184870481db1ba40478037015b00041de86090bf6050caf0408f801a30d404792c7001a02b461a868b1f2e4b6c85985c5003e182c2fd80ed091a0b54090827900020ef42c2858713ee27e44f789fb13721a646029083126618ec127880681db00dc0478d09001a02b409f932c815b023c01b800d186a4b1c374935f0a9e152c684846102d5023e0068c35003e1a2c0478f9725b642cc4fa408f806e003461a85c5003e023c61a80f50f1a10648f9408f8d161614374935f14ce22b42a58a6d0c2a023a01bc00d186a02b416a8037130502b601b801f00020ef401f40a5803a00041de86090bf6578203ac0ed054e329201bc00d00ea00dc61a4075801a03cc61a801f00020ef4305868b0b0a17ec2c380751f2e4b6c85980a50f1a0b5409081f9124e09e421f89b913ee27bc4408b810782018484140a5801a4cb40068c35235a003461a82c10d163e5c96d90b30b8a007499285850b0e2c945938b1316522cac34c92ce80eb003461a860b0bf61ba403a878d05aa048410d827b001a02b461a40758dd200041de86090bf6) (ReplayFast.packedGroup 6 0x45b21f5c04102550fa6a9c808084c30494875400380060982104c00304110cd60018334854b000c15240cb8006032a019c0030065031e00180c68043000c010437f80060dfa1efc0030f1d0936001824c87a3000c66243c180064fba1dfc0030fa10876001821c80df000c03743bb80061f2a0dcc00303710ea600188de86db000c46c42a18006235a0aac00302a905d6001817481b7000c06d41918006232a056c0030ef901a600188a880cf000c44a4065800621da031c00310e10146001886a8083000c420402d805a000e0208002809f0dd41b640418082001a026c63d1955012e84c88290f6d000e45d8063110e000c1cc808104620e74462864907060144027804b009a0b1c3d283a906860cf417091bf011e1ab42a882a11141018e1c780028083013c02680ac800701049fe819100ca018c0338069000655da020c3bb117a4ff42a88191110e0194031804100ce01a445d8703118a0e1caf9886310be219c3bb880d0f2e1c6403088731f36220c873815b2aed06461dd88bd0d3e064404c43bba0b222ec43480410776020416383bf01b2221a1dfc06300ce0eec16e8063115a265445a8051009601340348c510ade224425788a109260f6c75843bb809e012c3288ab700ca018c025804d00ce01a458e94fb0ada2502143c45908220a1a1dac6192b990eae31f95a0871715547f143718c5a2b22161c2c313950dbe4b4819c86c30b1c04043578ae63b021a2c6e10a8a133408c4281a05606a414042618d46232c08c423b9d3e15d474d422d8c6a08ec08e42098c6a047411f85a0840b186c24c820923a1076631f84210922122209ac63d0c3a0b2c115909911ee20a4130410b901a53ac04040a98e0629bc00881d9010208945358389015215442b595f31462408c52d40a980221c0c537810b14b603dc5058363026a02a2085c70314de00440ec8081071229ac34f8205115a0dfcab681b71416287c22f89c70c6604e417b82f509ee3ef4aa3810b02e20f6446886b9159246920ecc0110e0629bc10288ad045a29a42c086ab14620764a0c83930f1e43a44fa8a5b05c24a7443087b1044907665188a6b0e0629bc1168a690d56190c00882051156282c1c38fe110c6217c433908f0eee203480787970e3201844e3863304720894a9781d914b6299cab68a1f12962a12116ca6b00221c0c1a28a6f06ae26744e38361143e117c11643618e060d8c52d8a310c9e29bc3658631023a0894121952f2c4a282a1abc703068a0d8c52d8a6f1462191c32782050bfe18442548353101a0a2450f845700a6299c30b94d286a71fd44318844868b193c008870314de0814456856b0f1e55b42618a0b143e1a7c22f89c72c8a45642998980845b091450542058e0603dc505820502b60044537801914d60e1c1a2905b10ce551c1b195f2840b00441228a0b040a271c1bc822b002229ac002870314de0e1c31e86f31052268a102ca0b0dd23e6c4fa82e30022532c535800f040a0204163864129060304116420594d6296c008944906c629bc10280a8868b439c41889f506ee271a19ac375114602fa199c1e50105018631e838700c23ff20edc93903b504f609e8340865f0064633431186220462195c00701010c9e0038a80804b00941da8c5c86470434a39430d87060c3218cc6ad10961d9442e4317865e140a185cdef1c4e20fc140429380321b02128c64f1f59091e31390e1270e0942085d353021614642834143921e1a842d29297295a050c637422d870a427a112c225168a29041228022844b2efc1128b1305d60c2c2e2822d073a0d2ca608fd9012d08b618585c5044a2c4c175834b29821c143658293177e0c2c2e283171776171c5de91e515c60b1c1128b130e0a1b2ca608bc30c7a0bac55282d711ee02841238a41038e08b218bc30b0b8a08945898705177e2f0c31e92611fb644ec0dd8aa504560b2c84c90a48617089458982eb06960c2ca7a801086170894589834b177e49845e18387061617cc664882b0ce61ab43cb826d175e015c571430b977e089458982c715c6015c008429386ee09060e38f9680c3117c030422585fa0c5a0a4c0c10481038ea248010801f003c2b5856f0aa204d407180a981522e7c1838a6a81530e1cabc80a914ce55e41c380a92be6217c80782250cd61a640a48520844b185c2bf957914620e1caf988630d9210ac3d085f7044a0e1caf9885f201e218c4068a4101ae12dc29483530526534c53440e38aa215bc2b5800f026a2f8c5ef83872be6217c38980e317ca1a4cabf40e38ad6003c5f183870aa257cc431856f026a2f7c2bf8b970c2e038c576885f0f2e20343bb908f2af20c2c52d94a115620ddc11c863317660764a698be083b3185c35585c71992488c4a34135826a2f8c1c395f310c6217c3cb81d90617001c52d41d98eee296c5f1838729422ac418581d922bd04d6abc8319026a0c8c054d02f10be403c3cb80a8864729ac51883872be6217c807952f14810c660038a6b040b27d41c395f310be1e5c8e88a4101020b8c25b869d05264dfc534400f8ade08142b7856b02722e8c5f3842b1336267c913834b05d60e6483c8af903ca003c60180d91801003e2a881870966300400790f30efd0c5e0038a40840b001c537414988562e1a030c63d0c3a08ac47b82cb1062168c1d48661040a10140a48060861b))))) (q (q (q (ReplayFast.packedGroup 6 0x173c7d98d70829b297c5578a44827f001409ec69f004d03d605c815b0aa201d4054802b29fe18f42a2818901ea020409683891ed657cc5018863058e124c3c087c7101a3dd435e9633052d03d605c81892ada18cc2a284a90a6a10d40ad855100ea02a401594ff0c7a170c0c080f5016242fc0ac832f067605bc25782e108de280c099c493166d04b604083890b2647ac1638ea481eb0624ab685450c66063425485350056170c42480b1062623b41e480f50d0204b436081ed0bc104b61a7832d07a20ad207ac6cb0d3e0462058c17105420db41af4075814a001a015c0a5000e029431986cb0056151421a84a9073202240cb818f013e3d8402884cb0992181c32980750059022621a903927ae0ea40b682a5045a194c03ad3d904de073c2388f4b0c6d00ae05c80a5277a00aa013d009004e02e405293f5000e00ae1c180a906c657cc42f900f0f2e0754015843d00ab0e64040402b8c7a00ac44989ef1456106405886711fc500ae25b90b50a4227b42fa92c2804f4fd49e680b9014a1b2c0f7802b000e0d8caf9885f201e07543cb88630f020924013808100aa15c409c830a80ab020407a81e1033e36d46b9815b00ea4eec21e402b814a001c05c83890102009eb22805508b608e49fa8363279a18cc3658027024651cc15981390ae207840b58b32804f591402a846508c202d411c80a50c661b2c1a686bb0d7a018c1b8841d005609e407d8bd103b60ca409e83b7004e0d12015d64500aa116c9e680b927ea18cc365816b005604b40f0405584724f34b2280a50c661b2c13e928d00aa048c63583cd08f64dfc1e883eb026205ba02ac2390c6609f405c93f50d9600ac099813903f215c41a393f702d60bba015c0550d760d3c1a6863309521a7c9fa86cb014a07bc160808904b200ac1e6847b06e20f444b5845707960474329813f029a001c078414da79a18f44988363010257cc431885f0f02403c0ea8fd303ca0d04170836d029a056c04f41d59412280c85a8a04827f1aec1a1869f27ea1b2c0528141066212cc2e090f700ce027c0ad90090706001c0548081121627cc8498a088057022402a86bd0d761a7c9fa86cb014a4ae4194933b0056009c08c8341099a12cc1c18399275647ac09f85bf07a611ca09fd3ab0ca607fc861841f0aa257cc122800710be020480787970a4210f202ac6bb069a1a7c31984a929560152044c6bb069a1a7c31984a908ca4ec486e805581124fd431986cb2002478c02a939904ee087c095822d25a606640a08067163102269fa8633027e02cc0448fcd055e0ab41548f4906820bdc0bc8198827f4fd431986cb04fe004c11e8239189a087c9d5813f07a60ecc0a0819882df194c15682a9067d04fe8f58fcd2c210296365837705d602948b6834b22be053c0e3813f21c64ab4413414d83aa0fd205cc14d0172001c1bb82eb22da0fcc1a5915f029e0e64151414d8172001c052c6cb0d460ddc175916d030e053c0e3812502a202940d2826329822b5419e948f008216dc0b740b98d9628ec34f80a90926292c05c8a590ab2143416d8a650a8a4fd47cd835d13fe07bc50a869d05c61b240a68a7d0b8611044f382c705260cbc8ff880505ba00fc1378c2c85271b0408385c5199629da0a6c4b50b021abc3ed40b9949602a434f8a3b029a29f405c8f9b06ba27fc50a956d0526299427889e685270b8c2c08a3b0152124c31f956d02720e645328363096e10aca73849b0fea1f1c4068489090a03042d581990bc6056c1d28758817305345258a3b0152124c31f854514ca0d8c21594e705b61fd43f987f90a161f1c82d8489090a0f641fb868d098e1ba41228a15027203045328a7d0b02292c12480b913fe0b8c8e887b101020f842d583991fb20664a39960c81731b2c00483f30696098c1cc80b8829b292c51d80a9092618fc0a6854514ca0d8c363842b29ce0b6c3fa87f90a161f1c82d848507b23ccc1fb824513ce13142638a150462474415293e313fe29dc1bb9360829b1a7c3198f9b06ba12a44ff8a15000a11041498107029a171453b8f330c2e46f44f3444186861aec8498400829b285414981070b8a053453b8617237a1a5c0404419883227ba21ec9f3107e282221cd5732c8908ce34c859709a508bea73930d0755007e30d849929d620ac80782c70c82109400f90630a4a08bc11984bf098257020b4c61b0c7a4fa42ab8499120a05a21a4d1e50d761fba050c80d0f7e186c226866101420b048ae416991f2257c0b490150f82052c2038513035a1494a4e80dd81ba1f920e9c79d1e0d00261a481d30011109e2b6906688470f84862441b89b62fbc2a98bdc883320fc5024417800e2562025c63d0095104621e8224848f08ac12342b387320cfc0cc833b0d0e0876159821c856f04e4a43413783661c02087c10f168625344a882250e062edc5da80d9245218645708855026e203455182cb07562e12087c10f147d04de5da8b850c7e1b342878651047248a40df885505821f1ca24839f175a456c15b855901821224862841f026e2daa205c2fd0815103623a82248817001c51f440983660f52202c5c50803479404043ff870e091450243f58c9257e2047c2e3011d02c62ae86f110ca1c5c24995890296217c3cb8863101a1f1c17192c3035a4edc2fa8237075656c43e4848501860b3405843eda986) (ReplayFast.packedGroup 6 0xc401a4015806200d401480590c3e00540038a3a802b10ac8c9815b002901660038a8280a31b1c21582a68063001c4ff800d150200c4541858d0052255430b86d7109a40c453794e7147500c60188005139900c638d8071281602042e2946c801b00a40068031006b001c50a403180ee0f0c212805100ea08f401a87f50fe640543ea885700b2444c0188a82806b014411e94b100ed00c61ba863321ad006e21784310e0d00360188075001a164400d87d3006a2dbc5148059896e26ba01ac01b0fa61ee4018800d0b2201d40e1858f006a0b8c02882490d36109401484b722fa26bc03684d3088e037c20388c30e3a41f499780ab010e4ee200dc02900ea006c81894691f76147c1b1401b9ee640c45b78a29223617d4a68400d801a17d402c903100362dbca688a288037016400685f50bd201d4171805104921a6c01490310afe1b1c25b83c300361d448a787692bba51a43928233102213843e087d9088e01b406f80dd01f9016603a880900b2453c014400d801a12dc014400d80ea0b8c34d857f0d8e02240068724811301d44048059229e292cac6879f223501663c282e316de5874514400d80ea3dcc88d8a2900ea3dcc88d80310afe1b1c21286211042292c1e1801b229e1da4aee800d1022101c27087c1088e037c32a847d01d9014603a805900a22a641828b3c80a3163402c817f00a201d2042c007139901460288abf01462a82028c621038a006c0288b5a80b301d40038a4b145227340e282bd0ea2204c0ad877b27a2034a018c077006201d434d857f0d8e109401484b70fae0f0c3b6844f1f92127c404881120621f64a1984d9135e0214089805909be13841d6872505c60b9446195c080b300a403a80310d8e12dc3b6849f0d36109402c80df0932100c7e48809206250cc40887d909b201b41e189af0226021424887d70afe14543f187e50f6641f4055809f0e4a0b9404483e3075a252438340899f92202430b8088813f3f2428a87eb1012185c35880898c764e04125942a806300a40188077800e28a2018c4b700ea1a6c2bf86c7084a0f0c310876d089e3f2424f805910122044201857320621f64a1984d900da26bc0428113133e00c43f487530a2a138443681668063037c01887b50e5e128c055847d08f220841d682290e1901d600389fe80db12dc1e184d9028e134a028c22b05c60f0c15e8775014e20241d09536806710940b4402b8056146c112402b80560dd49e4802b0c660dd425480050a9100ae3818027881a00ac0138033044a155c00389c105e6464c1c7824501ae0c6451e4033844a103401580270c7a056c2568051202a00cc47c4051881a00ac0ad85570d3e148c2598098805700a4013c40d004e00ac11281a9149500ae1b9822505da00ac0ad805107060fb2028c6cb121612cc487402b86e604ba013c027044a06a452140278e061034013858d00562ba4028837311ce01760a7916c80a32aa4113864105961b1c58b806d08562e2a015c027095600a60038a4a804f1034112858d0052171c01388630eee171430b81a900560dcc4e089ef148a4f44200402b9e92203414783ab1455009e2ab86cb2be657441c18027000e0dcc1768213125e0692014c5570c2e00a441688290ffa3cf441295f32ba2199c2ca81bb005600ce003802680571b2c1b982ed034900a631e865f2b620b2c54d402787fe28f2012c4930d56157490f4005827a1ba401594ff004a00a43658005004e04e41f2836f041a0672013c075015200940028847091a1b8c05c802b29fe009c1c4808100520d8c31e85c301e62e3443186ab101a00cc160885b0bc601342e385e7146649045284033874a253a002c075017200ac0138389010200940148363000a02a4a7f86cb0d3e1ae435e812306de04c4019803f04d6175c1e8403f956a0e9c3a1403382620172013c02b00ea02a4012802906c61a7c01386e903a617b48fa8ad507761af475383a71da100a605286330d96151421a84390dd64f5c0588088804b00ac31980d1004a151421a80510a821ea4303868d0996132485c802900ee18dc059826f005a4f749ec86528053151421a85410992132c3d486330dc60144303802924024a84062847104f6027c1e981cf005900a626484350a8a00fcaff80b504de00cc9b440258ae204e409f80d1005618cc3658199015e02d405992d30472030409e869f25f202dc9ee8067005204640dc80eb065a486c7d686e90049030609c81c906764dcc10e40af805603442b88139033204fc05c80750152030405781c90676079428b868d0d6e00a451a80eb026502be060802b01a215c409c8199027e18cc365869f015e00a408c876f01d63eb417b804108d902be09c868d0682145c0579411019a031a060c02b01a215c409c8199018204fc2a880b900ea53fc31e813d0d3e03d42828f330d1a02041a0838903ca57cc431885f0f02403c14e823103a903d631986cb01d613f4090876f05ee1ba41e040d18aa200aca7f86330d9603d403585710312063409f80d103922bf419d93730166060c34683f70b76045a068c13f005653fc839815b087e02e403a80a9014a18cc12486cb1f220f7409e869f021a087ca3980410dd204b42388637133a094416982b501a209d40f2814d07fe2e34824885f201e0e1c50494e714050536af98863103205342d9962f07f6)) (q (ReplayFast.packedGroup 6 0x57ac519859f077a018c1ba8a03070e016451c8025137e018401b88630f7e186c40694eb010218f433082c10cba171434f86332bd628cc2cf83bd00c60dd4501913b13da217c3cb92c30bea26c2031c6330892457202cc06300b228ea034c17300d1018e030806314561a543128071a892033a031c097145a1b4c030843f094e28c42a7897f1455018621f8c4680b3016480d8a2a80b321343898f3d004d00de01b8059014a0e1c1c186ef1406020c03040598c7a3f7c3568070806f00dc1c3824500b100de01b80810c7a40bc2a8813900c60e648f287ef033a585c35f808c806f009c3cb95350ce609b401b838900ee280a01bc2452a6a1ab40434027804e00da041c551048a040c4ac406185e618f48b395f30de202041c19641121900de31e806100b20e1c817803710560094377806300f2186c30c80830aba027a041c9bf142e001451c40798cba53ac2024063a03a18f48178a350aba29a202cc0251376280c03b83830712020411c807900c6016203cc64f03ea3ccc15b82bf07ce03341b640778c7a40bc031c55d1415018631e8060806f1dfc31e8027006e018601486ad1fde3f7c1c38a02806f00dc030901d146a124c5344061870e280c2498a0a80b357cc8248b8c806f00942d4803700b2459caf9808107060e1c03b89bb0bb601e409c80630fdd016628f86ef06c500de01b8a2f0926296a01bc03722ce57cc04083830272103caa34037804a0284249849108fe282c50f89c70396498c04040278c7a00dc01390af048a021a01bc037071e49f4043403789ba0222013c245149a573cae88970804b009442f802700960222012c1530049009e0258070804b012c008804b00620164012804b0022187416586ad0ab60134ae888630eee203442f879709260182012c0a700960044ae8885f201e21843ee88630f021ddc30e82cb0d5a156c0268025049218f437780a901020e24041825305361c14100851f004e3de441781ab0b5a10bc01b40a98726029c28f804b0022574442f900f10c21f7430e82cb0d5a156c026849304921bbc51c8571097a147c291802702b6057481540a780960044ae8885f0f2e218c40687810eee187416586ad0ab601342498059014e02040308393145e05cc0f38c472aba28e2030c88f00c2280a053c04b00221264249861d059618f41c482270976160c12a405980961e8c79e80590113574400840598f463cf40258a5700b202a2025c04b0112218c42f88670eee20343cb8719111e018408d4089809602241c3811a811318f4817804b011202862bb8a30811318f47ef86670096137482692b11052027c84c80a08097012c04080890dde028e054870481131874165855d07563f948b3404b804a171430e82cb0c7a479412291450152157424983ab009a20a43559099141d009630e82cb0be620ac4148f3d0112028c0528713105a1ff4025824502720e6491389e923d245a45098a0d26fe02a40128a0e814b3fbc03840a38112187416585f310523cf4025811b140628b412194b52ace28ba050c11b00b1027e0548a6c8113187416585f310523cf484e882b0ee618f43628081071254d411391671e620a6480e866f0dba12040f48b55036207ec9a5873b03d5021e02c8a4e80ef47945c64075a3ca288a036c9ad23ca3ccc15b83b72765003653b800d14c900a652a8089010e281c014808100da295a014ca570c322964a258a4f0052270c11582cb2a2a01d45168a4d0cea491a014c07700510226043870314b1021e0388a54810b00c452a407794ae186444d889f00ee1b6c06c87c310aa033c4068a4f010a270c16583ab14590216a2585510ca21b340958a2d083e18fc24983ab09120b040a4402994ae00a442a880d0c32226c44f830901b202140678a510ca2512c2a88a4f093257ac529828914590216317880d06a2295c04b86cd1136227c06c80cf0ca24dfc4d38a53083e18ec5278913093217140bd80a080ef213401440758ada28b45268051875601444144071949e00c602c885f0e26218c03880810062295c014c619005101c602c8863101a1e043bb863d00e2281c1c7914529fe270c30e82c52b3e0eac1c484bb0b062d52038c89b113e01c406c8a5680e30164433871910be1e5c431880d0eee18f4377889f058e0184acf89c3000a0c2202cc05900e101b644d889f01b10166078863d073201c403680f3104a01648f28f3303ea199c52b8a2d0b8a17641ec92950c32124c809828714a227c452683090916498c0e289c280db1bbc0364071abe61574516406d8aa225640af8387140d016636585c323ca3ccc4e193cb0b8a0edc4d680bf26fe27c4503807114a100c640686ef00620c2400289c3145a18f4249904c806b1bbc0024031901a18f430d8499209a270c11c94d3138618cc40684990c361f1c3df82830c7a294caf58a510d4a28b42ae842103b20f8411140298dbe28f200ac4990c3618f43ff8829109a15ec330865d2036101c0a580e1041645d2006c029006201d4006832700b2005401a4059801a016200ac00723d221348188a3b07ae5142006c015001a00141934015864e005404280310052001c311857f142a0bfc5378641044e28ec02dc6c700b5005603b801500da01d47a48375000e2a0453e940b139901de00680150c6201b412186cb0c9e01bc08e8433071a07d481093ca80db) (ReplayFast.packedGroup 6 0x43c06241138156028c249810f12f203aa087c1a90145040e08180ab0146044c26a810e822702ac08180a30226043a062c0c5142d044e4ae81a9142d043e0d480ea820702ac0878103000e020c1c389171455040e081810f0a8a028c7cd81a9137d043e34f93f506a202ac051855b0d5a209442f879710c620341c3810f0226001c041837908320b8c9618081276e17d493183ab12fa2912089c10f0a8a040c0518f9b1fa1043e05584d50145040e2a28631026a02ae05580a381460162080c005150102ae0d48703015602e65148015150102ae8ce81a90e0628ec54084930c621514254956d14b202ac46188bf0d96285405c89cd06f203dc02f8383070a20b4127808103e601b453e401d98ce007207ec3571d7903e651d8a7d07b6296207bc22b0d9218fc24982cb209a187441587970ee640b4418835527e21084214842d05d20b9ca6383c481c329540708a5880bb0d2c17586a30d96457c02e824111ce0cf4315810711e903d636580c7049903ce54080f1942217ac52340ed8da6451202dc377000e1bbc02d8005144103ae52380150821038e171875881c300944e140df8112299206ec01501b9018e0318a4681bb28a401289bc81af0dcc003802481ab099c16c403b8db21b6c335866d0bd200ec1ad405f8c7e4132023c05f008d034e76383a51d19034625391eb08a605aa067c6a30621033642386e90015031e35e8240818b016c51b40c381fe0efa060c73508c2315a05bc75f00b102d650e801514c102c66d48d8706023652057c43b005902ae2ad9602815315642a98a2e814f0e3c7d140a5870e26ea051c285002102863468316813f3e44875810106d1027604e8b990aa62e4a04ec5590aaa2f3a046c0070105022e12d84708113298401289c4810f1ab40d14083810e02244fe808313fe27ec01280051371022682c808393de016404189f10e0627ec4fe870913d9020e02c89ed010627cc2aa89fb0e0627f430c879513dd020e15889e9010627f4ab6808793d600544fd4083a892020443e888101b227ea03cca27002a29fa03bc08106c20b0a036c2eb00d9019e342820880c3018400840038322000c131806680c3016427c800680b322ac453809f14d603dc505805901b2020202cc0e30145005603b8079006e005402d805900c2218c42f88650f7e206480787130e2e406c04380830ad6130c367861b0f564e3453a83bd011249bc0a183d90b8a17642d78a7a8113142cac4809e810f54bc531408390ca1c5c42f8713002a016c02c901b14ae574c04f401580b60164524803710c6203400a8a3d0aca020caec8080802b225c44980150aba089200ac4dd1e7a0054112407980b6018403c805881070164210863f00c2218c42f87c7101a1c4c24280f920360f642e2808680f318fc30d8a8314961a547f6901b00f24ac453b88550b8a27343df958115a101e630d809d203501de21f805b0a9e016c030843f00ee2924253807901ca3be203cc09f1e42143452b856f108d01de02c8061087e129c03b8a4100f2043c2aa83b51e4a15bc51e4079912e224ca8a82b10102036450240778d86108431f861b1fda406c34a8d0510aa21343df880d0bee40c409d844d0cba198412583bd0b8a01e4a73807711d65454067407994ce2b444e3407794ba2b444e24063804a270202dc05900ee1a7c03186ed0e0610fc25386d3013e01e431f861b00b6009401b88630f7e1f1c40690c52bb2020a043d0fd0b95020e369809f07c23db202dc6d300c601dc04f843f094e1a7c376805b010600642b5884681071c0c03080590da6027c52c8a4b084218fc87a95d3025229da02dc0630d3e01dc38188c3117e0164376843f094e1b4c04f80790c7e018430d8a651e4a34142b881ad0356137400c8f21010618a432e83ab139a101c166835d22ea1c8450a84b700b61cb411b80ab1e99020e415900f29ce292a03cc5510ab2157452c8019108d01de3698059084218fc030861b013e01e4285808300ee15ec40187bf0f8e203422690c50c520f82041c0790da6027c21f8703094e1b2c02c80610aa215642ae836314b200640e3837f0d7a28548b289ff040a02041cc8c1880f31c0c369809f00b201e42ac855d06c6551c52c40798da6027c381806300b2108431f80610c3601dc03c8025006e218c3df87c70846113203cc0810da6027c210863f0c3622fc03c87b90f8240c47b987c31066431458486290cba0eac06a81ab139a082c1d291ed04721cdc18d80c30a4a022c5328359142a0e4c1ba94b680f3186c9c6808300f229da041c61b271a0ef4210844d01021b4c04f863f087e437402985c514fa56c43e2882914b21f0c86283e109ce28541ef854880ef1c0c369809f087e129c0318059084218fc030861b0506576441588290f763cf43e1938d006e43141de807914ee53b486e805311e601dcb028e8b1a160a44a3f40798786292a03bc0590e0657644148f3d006e10fc253806100f201dc3748cda80f315fc2c08a770bb2581203bc70300b257644148f3d006e230c30d842100c220ac3dd844b0da6027c3349557142a007c1138a65066a2732031c6e500c210fc25386e71df1016602c8a3900c61c0c51d406380c2186c31e803710c6203403180791469018e030861b0c7a016451c803710c6203432e85c50cc20b04a7580810f7e00944df86330d3e))) (q (q (ReplayFast.packedGroup 6 0xc0188703000a2992001c70300b2000400480030a1a018a001c0090d5a01642a988f90fc2000481e812700c6016400184dd00622abc0ad896c801301642a9800309ba00040188a81139a0b2c004800d003615c4785401b80020072006cea51d461ba435e800c801301642868a4a8007016400180010012272c4e084d5137d00260018009097a016447c901521b61ab42ad86f510c61ddc010885f0f2e1f8400f882f071e179c2fa80250002460c508835502c60b9c1cc801b00ee1ca41e28254804300044378025116d007e024804509dd005e00080628013000c018800580020222001c39d0002273446188bf00b22a041c78a1501ee28ea000c03100021c0c004815b004200fc02c801f0066005c01584b5000a000a019c28d0041007e0428a58802f005c01f808100b200cc3818031003e29945308a1d0d5a0b1c24c861b0099007e00b803f01020164019802106a200240ad8703097a24d400188c3117e007c51440338e060004018873280430084004800100621b2c1a3824e804300040188009002e056c3818417011a001c0148081004220dc18784bd01c6285200bc39900660dd41bb8016806700d401980090d3e000401886cb041a40241b7834703f100ce3818001006215c41cc803307e60232019c031001200cc1cc8563009e061411c863305fa003416894ff03c204c413f83d10826077a027c031001200cc1cc85630c6612a438180010d960684399804f011a001c00682af01a23bec05b83eb05f6016a027c3992c2e00cc0048031095601ac061836e80670a0c0048703000218cc12480310d960ddc1ba8417011a001c019826b04ca00d4027818b055a085407f8054809f0dd4019803504ca09ac1bb8031000e02343818001082e0a0c124804f055e06843de805592ce0f84058404f80121a7c31980310d96087a019c0310e0600042b8800106ee00c43818417073230e200bc007011a016c00b402194ca023c5044017800200a43818031002e29945048387122e102a00bc0010052170c00b8021140224f450740218002004425e8387122e1d9c20840178002170c01480110e0628a450a8a7d21b60b8c2c086af0fe61ec452540098e0600040188571034e00fc02c8703000200c401082fd082e002401480170a1a125c77f4017804200fc027870314960e0c00b8703000200c417e8417011e015200bc0590e0609240188a09142a28440198016809f00fc01080090c0a00d402c80cd00020164381803105fa105c02785ed0dd23bb2027c703094e013c0804021804200fe003837722da00d41f983771f361c0c34f800100621b2c175834b024a047c2a4814f00e6001419e84f30022106c599402181060004a1c80290696238c0888f9b006215241bb80010e06256402c86cb05d6093c00290e309662a045238a6114e61ab488486990fa6464200bc0211401003606983a3074e3a5a004c6bd000200c400b86330d96319c8ff81c711c6020c01f82dd04720034254854900b600241b582ad00dd016e381800100520084079400d8002319c8ff82dd05821af436581c711c6020c35c87030062256402c863306ea1ba4135826500524e9c079800d0d5a209431e805b10c6185c406804d0cbe567c24685c703fa01d201fc0170d7a1b2c0e388e30106000463386b90e0600c44ac8059006a2ccc1ba86e9005203cc01f8005096100d63818001004f00c42b840218e06001200bc6cb000e0ddc17580c680031c0c00b80050e06019c000808d000e00c40104017806215243818067000202340038031002e129c002802194c22a04027805e802f009c34687030d02591400c83f705ee0bd40338001000e18cc36580170782008405983af0371005e02c86cb006a07bc9a9801701d5017e02f8a4680cf0bcc0134037818232f2013c703000200c40038027006e001453040378002001c0808001011a001c02c8037009e017c0028a46809f0e1c027405f896e01642ab88f911fe405442f85210f2e17d4961804f800a284201bc03106ea4464015830d0011009e01885490002001c31986cb09520dd434f8119096600dc05c80590aae009c50096250716285a01bc0310169009e2ab90630ece40548078a1110ca009a004c23d009d000e018805914c2242c540400186ee3e6c01886cb0002002400184330a9100267cd8031086e1522000c3771f361a8c365824f06960bac000800907e645b41cc907900ce077436082630b6e07da01ac94500620aac2ce80bb016d00c6087805f006a028c0558031014602ac02f956d0ad6129c62380c5002a00dc2ae885f0f2e1a7c0db806914020e1c036808321ce55ac77d406d8ad63c1c4af850b02a9017e087803500be05cc52a94cb0ad61ba41bf405f942200d405180ab070e28dc2ae86471efe218c43287c70e2e2954261956d0ad6289458483d924f23d1201ac0a301561b2c2ad86ad006a017c11a80d7021e272c50883871fde589c43089fb06960bac3ee8a470a1a13b48158a79024e01b419e83330101035e087805f006a028c05580d713f63e6c52385450fce289206bc0ab006a08d4078405f806a028c0d48a36806b028c081803500be06a4501405f806a1a7c08993f50a8a02ac1b9835d01ae001c4df40358226467405184930156156c356882510c6203402f8103006a13545494035822600d405541138226) (ReplayFast.packedGroup 6 0x28540108a110c32124c5028709293200a442a94490215013e0768020809b004c026815f1422000ca89944b073a02042d3808308124a52026c0130d9e1544295856d146e2a047bf824f10be0ec4041404b96a20b8c5904049872e44440034047813a2f8c12e8bd6808b143416a400b8696002c022838f03cd011600586b5013100060008078807f000465340378002073201ac001195100ce0008920806300041b2402b80020df2013c00117fd00960008a628047000452b40218002284a00fc001149100760008a388027000453f400f8002152a005c00106f6002c01080250005002e00080030d6a1b3c13080610a9e003c35e801d0a6214ac005848d019200dca25923723d6004c03b823a803b000c35a80610d7a1b3c0a081f90ada5454af2801d0516002a007c0010e0a1b3c35a800f0432007c35e86bb004614c4297822121f603ec0fc80a121ee041400380288047007c0078023004b1af446680608047086436786b50a6a14dc37d821b0442180487d89a52675003e00780218ada000a007c021003e3e9c29e853f2072132c0079207004600940e78007010600a406e80f2804b1af403e963f000e03aa011c021073a419a010c0010d7a1aec3828021004a078c065839d0e0217e4564845d004500960008705004a1bf4a8940258002008438282190d7a1c042fc86070ca206cc01281af01aa011c195402584fa09a4011c00b00c10086000870504321b3c35a86bb0a5a14ac37d8221036a43ec99d9359134a08fc1b683cb0a9d007e00086b502ea1c1200ec8390341006e000854e802f00049af400f8772132c057400980020e02002ca17002a28da001c705000300040018005048600241b9805c800b00240018373014d000e3818031000a002435186cb0646000c00e80050012006c00b800f287e007c0188551108e0064399400f80020014a06800f0036002400e80170062000c002800105ae2e9c54582950aae007e44c853a801f0074001801b00020014a06800f182a2e9a007c01d0006006c0008005281a005c00f81891bf604e4007401f8b7a002200dc0050036008400e8017000a002444c8846803b00740048187000a00c42a48025068d0076374916d0011005e0018031000a41cc00486a30d96008c191801d002e007c374916d004b1ba4018800500121a8c3658631064604340358c7b2632475c360807b15aa095c1e991d3020e0c84346811707dd007e31880090d461b2c086800300020f0400f8acb174e008656a91d6803b0014001803100121a8c3658023021a05e404a809b064641cc0008549003e007435d802123ae053c7968025253e3a74b1192ad2a620c8415d818f234500960008005000600848eb8f2d029e00c401186cb00121a8c1918549003e007435d806b0dce033c18e821f082a4ab4327807f2a6254740c78ea48043000c018800500461b2c00486a30646152400f801d0d7601ac839943f0dce087c010810700ae194a010c003004600240009623064a1a341f785b52c15007e0018019003650fa00ed4c10011003e000803112b60b2c20d4005800a007400780090006000439a831f2b89007600780050012000c3748c972762248a007c00500023cb400486a30d960542002c0090d46000c00f80050dd205f457f83150036003c8d480ef13121b02007c01f000a1c0c00186e915fe006c0048315000205f48f0801d0d4600c40a7802303361b0400785c5152a2d6c5a78b3f0f6e20341a94005803e000c36580e7038e007c0008003282e039c01086e523c20024351814f033600140cc4021800212a431880bc803b007c0018031003a38cc0d48b82803b007c374801d000600c45ab8be302c238d200fc003003e00940d48020804b007c0128002804300c45f180610041007e1658003035200040188ab1152a018400f402583522d5a010c003003a007c1658c01060e2e7a00fc00300022afc1838a9c803b06a4001401b8d96071a00bc0090006000401182072a61002600380038e0600240018001138600240008031138a016400480011382005c0048001048a029447c901529ce26fa00bc00900022732004c009006200ac50280171496000c51e8059148e225c4499449145600740404017802e002600480590e06006c001800101c2007c025855701d2284200fca810c3a0b2c1178a3a8013000c0008703001100761c280f68037000401880de801309140704005832a0bac8af834b11ce0e640e88f3b020e4062001c703000a002400184dd0036007c01082cb004a2854115801c80432a041c38a10803f000405289cc80371c0c002800900061374000801b010201dc1c489cd1502089c00ec001139a18740188a6500b215c451d8cc100a1006e002875b0e06137401885710012000405f8f4923260fc4374815b1e3e03e40448093095900361c280808013016401880a8800b137438180030002001416b838300621b2c00682eb049e4a541a5829f042215c406d80090dce1b9407a400d80b20e0c0008f2d001a001416b803112b21b2c041815706f2007400d80270016036c35e82170a85006e34f800100362b2a00ec0011e5a00341bc86cb02ae00c483993af0ae200042a18c150d7a002a006c00105ae1b2c1798f49017e090c8c986e70dd2002419c83410d7a3f0c0c4884680130aa40f8806502390016000904e8007)) (q (ReplayFast.packedGroup 5 0x32014c6ef0005009e013801300761a54018802900722fbc1c386d9109a3cf4ac98b98807312dc01d8029004e004c34a80390db22134818838b175500a61ce80310076004c8b188530fba00a45cc803d15de52a4a248551179e14342768beb1e660d241ec8127096a13aa01ec029002600ec8b1884d1ee6214c3ee87d50062009c1a8869504da4744339804b09f22f3c04e8281232100a6009803b22c621347b9903110a61f743ea839d004e1a5425b838b00522b7413691d1291219cc58682b9007a2e4a014c0130076458c4269031096e0e2c4a188530faa1fec42b87170d9a009c34a8651289651242a8802917260b7c88e816502c657d40d58f65083e10bc5b381ad07fa04ac83884a1153e0b243e68247037a1c2a018c02706a2004c01d8003001b0704003800c804f009c0268002804f004c01d8695004e2d4436c8b412b562132013c02702b6464c00186cd004e056c1cb82f9048a0bcc7f980310c021a8c0bb834b1f424a541ea8123029e083c0fb8303192a014a013c003004e013601d82b12c8d009e009803b0d2a010c25b804d096e004c01d86950db2213481892d727fe179c1228026809b1b64426903107162d02021c03b0352298201dc061000500a629292d508562e4a013c01317262f5c9238bce8027009c0d480128043003c27d40199f6a00ea005c003073a008402680290032010c00580250026016400e8555092651242b780811e0e0b1c8f58ea680330e14038400b809a00a4010800b07060e141f4400b809a00a402881d7010615a4380800b07ca072400c81b3009d014602680290ad214e2026c0430026016400e8493009a0094167801e809b004c02c801d0926156426e80972a2a15b4040801f058e143475f91eb1e45010e02c800d809a008430c800d01020e14163864105e21dfc415829b0756222c06c400da0b254540019229109a40c40068005016a539c075400d8c320034010922910aa21343c0880d2062014404082c700860eac4454051901a1f1c3668239073e1944a24812b0052107c054882f145e18fc2498459079e12142e2910314bd0136523802122c621347b9903100060e7451b94e714c254540408385290a01340ad8426801b000c02c80510056008402a9449004200ac001805900a20154014800d012e54540078efd0a1a27041658e9d182a229202ac08100ee0b5ca2d400d8006008402c802b00a2272c51b86272b9a1564530856d2a2a0034776405180060e0c01580210d9a1bfc1cd808100ee0b5c028883f04da020c17080c70475014682d88592452207c4e5404f80161b3caa38fbd0d66071c1398337126d008602c8a03009e) (q (ReplayFast.packedGroup 4 0x158404040018002444400786d1000e0204328812b0212064c0204001a2220ac4009800d000e541c03080b50002001401f80152b9a0c22009c00f0ca2012404040118022004c7a4800f0655004e1b386d10d4605dc7d191392222043403286010c0e026c380802d0766005c045875c802300449ef801b001e003425389531df10046008800f1e924f24040801b0122027ca1f4011801e3d249e483910102006c04887bd287d003e00782c105060b5c11e82b100c20e5c888800d003a0184141800f05ae01241588010801f00341638013001a19040308019001e025ca6085c50cc5003e1cb82b10ade02b400780e501fa06fa00cc0610562003400c823d003b0234003861906a247a442a884d101a40c41d58a2f023611dc5164019801e002474e4013856201840088397000e0d2c158802080230914006801d004a008c022801e801b00440148027044a009c009800d1712512457385550c962a9c0178b470032291a017c0270092291a014c027179600340138013028a2e2200cc42b0aaa058400c93c0802300a4008802f004e291a017c013001a009c0248bb117120f1c5534029801a147c0238013004e002c5a3802f02c219ac00c852280232b3c008800d0a3e106c0098087001a004c0a28b92801b010c01380291796009c00982250562) (ReplayFast.packedGroup 2 0x14006800705d61a8c00186cd000207041ce834b244e00ac00586fb031200244918035006e097c1388c9704060fe2005c003073a0d2c00583d4801b001c1a58003073a1b52004c115029e0022005c003026e479a004c007247e000a002c0030016000600283950022090c8a88001001222140194005801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32314 : (runProg 6 (evenMask 217) (s32314,get4 s32314 0) p32314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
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
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6547 := (m.poolC false [29, 39] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h91 h96 h103 h106 h112 h120 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32314 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R Z4814 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5849 u112 112) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7143,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,(R Z3987 u78 78),Z175,Z175⟩,⟨Z1128,(R (R Z4900 u78 78) u120 120),Z1128,Z1128⟩,⟨Z1992,Z6270,Z1992,Z1992⟩,⟨(R u121 Z2934 121),(R Z7588 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4282,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R Z5333 u112 112),Z1302,Z1302⟩,⟨(R Z2236 u123 123),Z6646,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3263 u123 123),(R (R Z7763 u30 30) u46 46),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4650 u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5701,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6892,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z4843 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6010,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R Z7234 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,(R Z4016 u78 78),Z228,Z228⟩,⟨Z1157,(R Z5147 u103 103),Z1157,Z1157⟩,⟨Z2053,Z6402,Z2053,Z2053⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7654,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4414,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1336,(R Z5393 u120 120),Z1336,Z1336⟩,⟨(R Z2316 u46 46),Z6736,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3353,(R Z7833 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4672 u112 112),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u32 Z1611 32),(R (R Z5736 u103 103) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2608,(R Z6978 u46 46),Z2608,Z2608⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u117 Z1062 117),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z7357 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z281,(R Z4046 u78 78),Z281,Z281⟩,⟨Z1182,Z5182,Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6481,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z7682 u46 46),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4538 u103 103) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5538 u103 103) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2346,Z6794,Z2346,Z2346⟩,Z3413⟩,⟨⟨Z877,(R (R Z4758 u78 78) u106 106),Z877,Z877⟩,⟨Z1726,(R (R Z5772 u106 106) u112 112),Z1726,Z1726⟩,⟨(R Z2663 u123 123),Z7042,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3883,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z4879 u78 78) u120 120),Z1108,Z1108⟩,⟨Z1965,Z6178,Z1965,Z1965⟩,⟨(R Z2883 u64 64),Z7520,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4190,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1235,(R Z5269 u106 106),Z1235,Z1235⟩,⟨Z2195,(R Z6558 u30 30),Z2195,Z2195⟩,⟨(R u128 Z3196 128),(R Z7727 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z609,(R Z4593 u112 112),Z609,Z609⟩,⟨Z1476,(R Z5655 u103 103),Z1476,Z1476⟩,⟨Z2413,Z6836,Z2413,Z2413⟩,Z3488⟩,⟨⟨Z915,(R Z4779 u78 78),Z915,Z915⟩,⟨Z1789,(R Z5818 u112 112),Z1789,Z1789⟩,⟨(R Z2715 u120 120),Z7109,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z4818 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z5958,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z7160,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4003 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1132,(R Z5066 u112 112),Z1132,Z1132⟩,⟨Z2001,Z6286,Z2001,Z2001⟩,⟨(R u121 Z2942 121),(R Z7619 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4290,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1313 u30 30),(R Z5365 u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2241 u123 123),Z6662,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3319,(R Z7787 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),(R Z4654 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 Z1562 32),(R (R (R Z5713 u103 103) u106 106) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6904,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1030 53),(R Z4848 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1883 53),Z6030,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2763 53),(R Z7250 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z248,(R (R Z4022 u78 78) u112 112),Z248,Z248⟩,⟨Z1162,(R Z5156 u106 106),Z1162,Z1162⟩,⟨(R (R Z2078 u103 103) u112 112),Z6425,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2981 121),Z7660,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4482,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1340,(R (R Z5399 u112 112) u120 120),Z1340,Z1340⟩,⟨Z2321,Z6742,Z2321,Z2321⟩,⟨Z3372,(R Z7843 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4679 u120 120),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5748 u103 103) u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2613,Z6989,Z2613,Z2613⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z4866 u78 78) u106 106),Z1076,Z1076⟩,⟨(R Z1946 u46 46),Z6122,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),(R Z7384 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4126,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u32 Z1193 32),(R Z5198 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),Z6509,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7691 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4551 u103 103),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1422 91),(R Z5550 u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6812,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3424⟩,⟨⟨Z887,(R Z4762 u78 78),Z887,Z887⟩,⟨Z1739,(R (R Z5784 u106 106) u120 120),Z1739,Z1739⟩,⟨Z2669,Z7056,Z2669,Z2669⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3894 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R (R Z4884 u78 78) u112 112),Z1115,Z1115⟩,⟨Z1971,Z6202,Z1971,Z1971⟩,⟨(R u57 Z2916 57),Z7533,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4214 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R Z5276 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6582,Z2210,Z2210⟩,⟨(R u128 Z3200 128),(R Z7735 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R Z621 u15 15),Z4602,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1496,(R Z5662 u103 103),Z1496,Z1496⟩,⟨Z2439,(R (R Z6844 u30 30) u46 46),Z2439,Z2439⟩,Z3500⟩,⟨⟨Z940,(R Z4785 u78 78),Z940,Z940⟩,⟨(R Z1813 u103 103),Z5823,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2725 53),(R Z7118 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z4822 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5978,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),Z7170,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4008 u78 78) u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1141,Z5087,Z1141,Z1141⟩,⟨Z2033,Z6370,Z2033,Z2033⟩,⟨Z2946,(R Z7639 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z440,Z4374,Z440,Z440⟩,⟨Z1320,(R Z5374 u106 106),Z1320,Z1320⟩,⟨Z2264,Z6678,Z2264,Z2264⟩,⟨Z3327,Z7800,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4658 u112 112) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u91 Z1592 91),(R Z5720 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2576,(R Z6922 u30 30),Z2576,Z2576⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3830,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),Z6050,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2787 117),(R Z7279 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z254,(R Z4029 u78 78),Z254,Z254⟩,⟨Z1172,(R Z5165 u112 112),Z1172,Z1172⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6453 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7667,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4506,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1372 91),Z5411,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2328,(R Z6754 u30 30),Z2328,Z2328⟩,Z3378⟩,⟨⟨(R u1 Z814 1),(R Z4714 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R (R Z5757 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z7003,Z2635,Z2635⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1098 u30 30),(R Z4870 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1950 u46 46),Z6142,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),Z7495,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z334,(R Z4150 u106 106),Z334,Z334⟩,⟨Z1209,(R Z5204 u120 120),Z1209,Z1209⟩,⟨Z2151,Z6526,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7702,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4559 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5562 u120 120),Z1447,Z1447⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,Z3445⟩,⟨⟨Z899,(R Z4770 u78 78),Z899,Z899⟩,⟨Z1761,Z5795,Z1761,Z1761⟩,⟨Z2678,(R Z7064 u46 46),Z2678,Z2678⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3978 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,(R Z4889 u78 78),Z1120,Z1120⟩,⟨Z1975,(R Z6218 u46 46),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z7553 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4230,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R Z5292 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,Z6610,Z2216,Z2216⟩,⟨(R Z3232 u64 64),(R (R Z7744 u30 30) u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4618,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1531,(R Z5673 u112 112),Z1531,Z1531⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6852 u46 46),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3527⟩,⟨⟨(R u91 Z954 91),(R Z4790 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1817 u103 103),(R Z5838 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2731 53),(R Z7131 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R Z4839 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z5994,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z7205 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4012 u78 78) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,Z5137,Z1153,Z1153⟩,⟨Z2044,Z6379,Z2044,Z2044⟩,⟨(R u57 Z2954 57),(R Z7646 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z462,(R Z4394 u112 112),Z462,Z462⟩,⟨Z1329,Z5382,Z1329,Z1329⟩,⟨(R u124 Z2276 124),Z6719,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3339,Z7806,Z3339,Z3339⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R Z4666 u112 112),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R (R Z5728 u103 103) u120 120),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2599,Z6965,Z2599,Z2599⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3835,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4857 u78 78) u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6077,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z7343 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4034 u78 78) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z5173 u112 112),Z1178,Z1178⟩,⟨(R u57 Z2091 57),Z6470,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7675,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4526 u103 103) u112 112),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5525 u112 112),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2339,Z6770,Z2339,Z2339⟩,Z3386⟩,⟨⟨Z859,(R Z4752 u78 78),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5767 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7010,Z2649,Z2649⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R Z4875 u78 78),Z1103,Z1103⟩,⟨Z1957,(R Z6154 u46 46),Z1957,Z1957⟩,⟨Z2871,Z7506,Z2871,Z2871⟩⟩,⟨⟨(R u4 Z341 4),Z4170,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1231 u120 120),(R (R Z5261 u103 103) u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2161 u46 46),(R Z6546 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7714 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4574 u106 106) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u30 30),(R Z5570 u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,(R Z6829 u30 30),Z2406,Z2406⟩,Z3469⟩,⟨⟨Z908,(R Z4775 u78 78),Z908,Z908⟩,⟨Z1765,(R Z5800 u112 112),Z1765,Z1765⟩,⟨(R u124 Z2694 124),(R Z7091 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3983 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R (R Z4894 u78 78) u120 120),Z1124,Z1124⟩,⟨Z1982,Z6246,Z1982,Z1982⟩,⟨(R u57 Z2928 57),(R Z7574 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4258,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5297 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z6630,Z2222,Z2222⟩,⟨Z3237,(R (R Z7755 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z650 u78 78),Z4628,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5688 u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u16 Z2472 16),(R Z6874 u46 46),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3533⟩,⟨⟨Z970,(R Z4794 u78 78),Z970,Z970⟩,⟨(R u4 Z1827 4),(R (R Z5843 u112 112) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7135 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R Z4815 u78 78) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R Z5852 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7146,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z3988 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,(R Z4903 u78 78),Z1129,Z1129⟩,⟨Z1995,Z6274,Z1995,Z1995⟩,⟨(R u121 Z2939 121),(R Z7591 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4285 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1308,(R Z5352 u103 103),Z1308,Z1308⟩,⟨(R Z2238 u123 123),Z6654,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7764 u30 30) u46 46),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4651 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1553,(R Z5704 u120 120),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6893,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,(R Z4844 u78 78),Z1018,Z1018⟩,⟨(R u53 Z1877 53),(R Z6014 u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2760 53),(R Z7238 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z237,(R Z4018 u78 78),Z237,Z237⟩,⟨Z1158,(R Z5149 u106 106),Z1158,Z1158⟩,⟨Z2055,(R Z6410 u30 30),Z2055,Z2055⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7655,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4470 u103 103),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1337,Z5396,Z1337,Z1337⟩,⟨(R Z2318 u46 46),(R Z6738 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3355,Z7834,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z757 79),Z4674,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5737 u103 103) u112 112),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2609,(R Z6982 u30 30),Z2609,Z2609⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3854,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4862 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z6106,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4047 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u32 Z1184 32),(R Z5183 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2121 121),Z6486,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7683 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4539 u103 103) u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1394,(R Z5543 u106 106),Z1394,Z1394⟩,⟨Z2347,(R Z6796 u30 30),Z2347,Z2347⟩,Z3417⟩,⟨⟨Z879,(R Z4759 u78 78),Z879,Z879⟩,⟨Z1729,(R (R Z5773 u106 106) u112 112),Z1729,Z1729⟩,⟨(R Z2665 u123 123),(R Z7043 u30 30),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3884,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R Z4881 u78 78),Z1110,Z1110⟩,⟨Z1966,Z6182,Z1966,Z1966⟩,⟨(R Z2884 u64 64),(R Z7522 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z4198,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u57 Z1242 57),(R (R Z5270 u106 106) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,(R Z6562 u30 30),Z2196,Z2196⟩,⟨(R u128 Z3197 128),(R Z7728 u46 46),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z618,(R Z4594 u112 112),Z618,Z618⟩,⟨Z1479,(R (R Z5656 u103 103) u112 112),Z1479,Z1479⟩,⟨Z2415,(R Z6839 u30 30),Z2415,Z2415⟩,Z3489⟩,⟨⟨Z916,(R (R Z4780 u78 78) u120 120),Z916,Z916⟩,⟨Z1790,(R (R Z5819 u112 112) u120 120),Z1790,Z1790⟩,⟨(R u53 Z2721 53),Z7112,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R (R Z4819 u78 78) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z5962,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z7163 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z187 1),(R (R Z4005 u78 78) u103 103),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1134,Z5072,Z1134,Z1134⟩,⟨Z2003,Z6350,Z2003,Z2003⟩,⟨(R u121 Z2943 121),Z7620,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4294,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1314 u30 30),(R (R Z5366 u103 103) u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2242,Z6663,Z2242,Z2242⟩,⟨Z3321,Z7788,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z745 79),(R Z4655 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1568,(R (R Z5716 u103 103) u106 106),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6907 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6034,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z7251 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z249,(R (R Z4023 u78 78) u112 112),Z249,Z249⟩,⟨Z1163,Z5157,Z1163,Z1163⟩,⟨(R (R Z2079 u103 103) u120 120),Z6426,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z3010 57),Z7661,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4486 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u91 Z1368 91),(R Z5401 u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2322,(R Z6744 u46 46),Z2322,Z2322⟩,⟨Z3373,(R Z7849 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z4686,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u1 Z1663 1),(R (R Z5749 u103 103) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,(R Z6992 u30 30),Z2621,Z2621⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3868,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R (R Z4867 u78 78) u106 106),Z1079,Z1079⟩,⟨Z1947,(R Z6130 u30 30),Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R Z7388 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z315 79),Z4134,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u32 Z1197 32),Z5200,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2128 121),Z6510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7694 u30 30),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4554 u106 106),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5551,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6814 u46 46),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3425⟩,⟨⟨Z888,(R (R Z4764 u78 78) u120 120),Z888,Z888⟩,⟨Z1744,(R (R Z5785 u106 106) u120 120),Z1744,Z1744⟩,⟨Z2670,(R Z7058 u30 30),Z2670,Z2670⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3907,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1116,Z1116⟩,⟨Z1972,Z6206,Z1972,Z1972⟩,⟨(R u57 Z2917 57),Z7537,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4218,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5278 u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2211,Z6594,Z2211,Z2211⟩,⟨Z3203,(R (R Z7737 u30 30) u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z637 79),(R Z4606 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1497,(R Z5664 u106 106),Z1497,Z1497⟩,⟨(R u79 Z2440 79),(R Z6845 u30 30),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3501⟩,⟨⟨(R Z941 u27 27),(R Z4787 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1814 u103 103),(R Z5828 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2726 53),Z7119,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R Z4824 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z5982,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4009 u78 78) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1143,(R Z5105 u106 106),Z1143,Z1143⟩,⟨Z2038,Z6374,Z2038,Z2038⟩,⟨(R u57 Z2951 57),Z7640,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z450,(R Z4378 u103 103),Z450,Z450⟩,⟨Z1325,(R (R Z5375 u106 106) u112 112),Z1325,Z1325⟩,⟨(R Z2266 u60 60),Z6682,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3331,Z7801,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4659 u112 112) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1593 79),(R (R Z5721 u103 103) u120 120),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2581,Z6953,Z2581,Z2581⟩,Z3586⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3831,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1039 53),(R (R Z4853 u78 78) u103 103),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1903 117),Z6054,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),(R Z7333 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z264,(R Z4030 u78 78),Z264,Z264⟩,⟨Z1174,(R Z5168 u120 120),Z1174,Z1174⟩,⟨Z2083,(R Z6454 u30 30),Z2083,Z2083⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7669 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4514 u103 103) u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1373 91),(R Z5413 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2330,(R Z6760 u46 46),Z2330,Z2330⟩,Z3382⟩,⟨⟨(R u65 Z840 65),(R Z4718 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R Z5761 u106 106) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z7005 u46 46),Z2639,Z2639⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3876,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1099,(R Z4871 u78 78),Z1099,Z1099⟩,⟨Z1952,Z6145,Z1952,Z1952⟩,⟨(R (R Z2857 u103 103) u120 120),Z7501,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4154,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1211,(R Z5228 u112 112),Z1211,Z1211⟩,⟨(R Z2157 u46 46),(R Z6534 u30 30),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4562 u106 106) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1464,(R Z5566 u112 112),Z1464,Z1464⟩,⟨Z2402,(R Z6825 u46 46),Z2402,Z2402⟩,Z3446⟩,⟨⟨Z901,(R Z4772 u78 78),Z901,Z901⟩,⟨(R Z1762 u106 106),(R Z5796 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,Z7065,Z2679,Z2679⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3980 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z4890 u78 78) u120 120),Z1121,Z1121⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z7562 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z384 u80 80),Z4234,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5293 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2217,(R Z6614 u46 46),Z2217,Z2217⟩,⟨(R Z3233 u64 64),(R Z7749 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4622 u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1533,(R Z5680 u112 112),Z1533,Z1533⟩,⟨Z2459,Z6853,Z2459,Z2459⟩,Z3528⟩,⟨⟨(R u91 Z958 91),(R Z4791 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1818,(R (R Z5839 u112 112) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R Z7132 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R Z4840 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z5998,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),Z7215,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4013 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1154,(R (R Z5138 u103 103) u106 106),Z1154,Z1154⟩,⟨Z2047,Z6382,Z2047,Z2047⟩,⟨(R u57 Z2955 57),(R Z7647 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z466,(R Z4396 u112 112),Z466,Z466⟩,⟨Z1330,(R Z5383 u112 112),Z1330,Z1330⟩,⟨(R u124 Z2278 124),Z6725,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3341,(R Z7812 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4669 u112 112),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u91 Z1597 91),(R Z5731 u103 103),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2602,(R Z6967 u46 46),Z2602,Z2602⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3837,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z4858 u78 78) u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z6078,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z7349 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z277,(R (R Z4036 u78 78) u120 120),Z277,Z277⟩,⟨Z1179,(R (R Z5174 u112 112) u120 120),Z1179,Z1179⟩,⟨(R u57 Z2093 57),Z6471,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7676,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4528 u103 103) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5528 u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2342,Z6773,Z2342,Z2342⟩,Z3388⟩,⟨⟨Z864,(R Z4754 u78 78),Z864,Z864⟩,⟨Z1706,(R (R Z5768 u106 106) u112 112),Z1706,Z1706⟩,⟨Z2658,Z7013,Z2658,Z2658⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R (R Z4876 u78 78) u112 112),Z1104,Z1104⟩,⟨Z1959,Z6158,Z1959,Z1959⟩,⟨Z2878,(R Z7508 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4174 u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5263 u103 103),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2162 u46 46),(R Z6547 u30 30),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7719 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z599,(R Z4582 u106 106),Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5571 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2407,Z6830,Z2407,Z2407⟩,Z3470⟩,⟨⟨Z911,(R Z4776 u78 78),Z911,Z911⟩,⟨Z1782,(R Z5801 u112 112),Z1782,Z1782⟩,⟨(R u124 Z2700 124),(R Z7103 u46 46),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3984 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R Z4896 u78 78),Z1125,Z1125⟩,⟨Z1984,(R Z6254 u30 30),Z1984,Z1984⟩,⟨(R u57 Z2929 57),Z7576,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4266,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6634,Z2224,Z2224⟩,⟨(R u128 Z3245 128),(R Z7756 u30 30),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u16 Z653 16),(R Z4634 u120 120),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5689 u112 112) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6878 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3534⟩,⟨⟨(R u4 Z973 4),(R (R Z4795 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R Z5845 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7138,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R (R Z4816 u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),Z5856,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7148 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3994 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1130,(R Z5063 u106 106),Z1130,Z1130⟩,⟨Z1998,(R Z6278 u46 46),Z1998,Z1998⟩,⟨(R u121 Z2940 121),(R Z7601 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4286 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1310 u30 30),(R Z5356 u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2239 u123 123),(R Z6657 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7783 u46 46),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4652 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1555 32),(R (R Z5709 u103 103) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4845 u78 78) u120 120),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6018,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z7244 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z242,(R Z4020 u78 78),Z242,Z242⟩,⟨Z1160,(R (R Z5150 u106 106) u112 112),Z1160,Z1160⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,⟨(R u121 Z2977 121),(R Z7656 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4474 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1338,(R Z5397 u112 112),Z1338,Z1338⟩,⟨(R Z2319 u46 46),Z6739,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3357,(R Z7837 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z4676,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R u32 (R u16 Z1614 16) 32),(R (R Z5743 u103 103) u120 120),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2610,Z6986,Z2610,Z2610⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3856,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4863 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z7359 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4048 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1186,Z5186,Z1186,Z1186⟩,⟨(R u121 Z2123 121),(R Z6494 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7685,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4546 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R (R Z5544 u106 106) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2382,Z6800,Z2382,Z2382⟩,Z3418⟩,⟨⟨Z882,(R Z4760 u78 78),Z882,Z882⟩,⟨Z1735,(R Z5778 u106 106),Z1735,Z1735⟩,⟨Z2666,Z7048,Z2666,Z2666⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3885,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z4882 u78 78),Z1113,Z1113⟩,⟨Z1968,Z6186,Z1968,Z1968⟩,⟨(R Z2885 u64 64),(R (R Z7527 u30 30) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4206,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R Z5272 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6570,Z2198,Z2198⟩,⟨(R u128 Z3198 128),Z7730,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z619,(R Z4596 u112 112),Z619,Z619⟩,⟨Z1481,(R Z5657 u103 103),Z1481,Z1481⟩,⟨Z2418,(R Z6842 u30 30),Z2418,Z2418⟩,Z3495⟩,⟨⟨Z917,(R Z4782 u78 78),Z917,Z917⟩,⟨Z1793,(R Z5821 u112 112),Z1793,Z1793⟩,⟨(R u53 Z2722 53),(R Z7114 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z4820 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z5966,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7167 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4006 u78 78) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,(R Z5081 u112 112),Z1135,Z1135⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7633 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4298 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,(R (R Z5369 u103 103) u120 120),Z1316,Z1316⟩,⟨Z2243,Z6666,Z2243,Z2243⟩,⟨Z3323,(R Z7791 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),(R Z4656 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u91 Z1590 91),(R Z5717 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z6910,Z2560,Z2560⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1033 53),(R (R Z4850 u78 78) u103 103),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u53 Z1887 53),Z6038,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2785 117),(R Z7252 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z250,(R (R Z4024 u78 78) u112 112),Z250,Z250⟩,⟨Z1164,(R Z5158 u112 112),Z1164,Z1164⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6434 u46 46),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7663 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4490,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1369 91),(R Z5402 u112 112),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2323,Z6745,Z2323,Z2323⟩,Z3375⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4694 u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1680,(R Z5753 u106 106),Z1680,Z1680⟩,⟨Z2623,(R Z6995 u30 30),Z2623,Z2623⟩,Z3629⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3873,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R Z4868 u78 78),Z1082,Z1082⟩,⟨(R Z1948 u46 46),Z6134,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7392 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4142,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u32 Z1200 32),(R Z5201 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2131 u106 106),Z6514,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7699,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4557 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 (R u91 Z1429 91) 124),(R Z5552 u112 112),(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6819 u30 30),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3427⟩,⟨⟨Z895,(R Z4767 u78 78),Z895,Z895⟩,⟨Z1750,(R Z5789 u112 112),Z1750,Z1750⟩,⟨Z2672,Z7059,Z2672,Z2672⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3943,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R (R Z4887 u78 78) u112 112),Z1117,Z1117⟩,⟨Z1973,Z6210,Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z7540,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4222,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5285 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2212,Z6602,Z2212,Z2212⟩,⟨Z3209,(R Z7738 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z638 79),(R Z4608 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1498,(R (R Z5665 u106 106) u112 112),Z1498,Z1498⟩,⟨(R u79 Z2443 79),(R Z6846 u30 30),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3503⟩,⟨⟨(R u91 Z948 91),(R (R Z4788 u78 78) u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1815,(R Z5833 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7124 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1006 68),(R Z4825 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5986,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7178 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4010 u78 78) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R Z5108 u112 112),Z1146,Z1146⟩,⟨Z2040,Z6377,Z2040,Z2040⟩,⟨(R u57 Z2952 57),Z7641,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,(R Z4382 u106 106),Z459,Z459⟩,⟨Z1326,(R Z5377 u106 106),Z1326,Z1326⟩,⟨(R Z2267 u60 60),(R Z6690 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3333,(R Z7804 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4660 u112 112) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1594,(R Z5724 u103 103),Z1594,Z1594⟩,⟨Z2582,Z6956,Z2582,Z2582⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3832,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4854 u78 78) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),Z6070,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),(R Z7339 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z270,(R Z4032 u78 78),Z270,Z270⟩,⟨Z1176,Z5171,Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6462,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7671,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4518 u103 103),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1375 91),(R Z5414 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2334,Z6767,Z2334,Z2334⟩,Z3384⟩,⟨⟨(R u65 Z845 65),(R Z4720 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R Z5764 u106 106) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7006,Z2645,Z2645⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R (R Z4872 u78 78) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,Z6146,Z1954,Z1954⟩,⟨Z2865,(R Z7502 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4162 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R Z1229 u96 96),(R Z5247 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),(R Z6538 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7706,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4566 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1469 u30 30),(R Z5567 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,Z6826,Z2403,Z2403⟩,Z3456⟩,⟨⟨Z903,(R (R Z4773 u78 78) u103 103),Z903,Z903⟩,⟨(R Z1763 u106 106),(R Z5797 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2690 u60 60),Z7083,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3981 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R Z4892 u78 78),Z1122,Z1122⟩,⟨Z1979,Z6238,Z1979,Z1979⟩,⟨(R u57 Z2926 57),Z7567,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R Z4238 u120 120),Z387,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5294 u112 112) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2219,Z6618,Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7751 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z644,(R Z4624 u112 112),Z644,Z644⟩,⟨Z1535,(R Z5683 u120 120),Z1535,Z1535⟩,⟨(R u16 Z2461 16),(R Z6859 u46 46),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3530⟩,⟨⟨(R u91 Z961 91),(R (R Z4792 u78 78) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1822 4),(R Z5841 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z4841 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z6002,Z1865,Z1865⟩,⟨(R u53 Z2757 53),Z7227,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4014 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,(R (R Z5141 u103 103) u112 112),Z1155,Z1155⟩,⟨Z2050,(R Z6386 u46 46),Z2050,Z2050⟩,⟨(R u57 Z2956 57),(R (R Z7648 u30 30) u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4398,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1331,Z5389,Z1331,Z1331⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6727 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3351,Z7821,Z3351,Z3351⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4670 u112 112),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R Z5732 u103 103) u112 112),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2605,(R Z6972 u30 30),Z2605,Z2605⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3839,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z4859 u78 78) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1919 u103 103),Z6082,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7355 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4044 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R Z5176 u112 112),Z1180,Z1180⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7678 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4530 u103 103),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5531,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2344,(R Z6775 u46 46),Z2344,Z2344⟩,Z3390⟩,⟨⟨Z865,(R Z4756 u78 78),Z865,Z865⟩,⟨Z1712,(R (R Z5769 u106 106) u112 112),Z1712,Z1712⟩,⟨(R Z2660 u123 123),(R Z7023 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3881,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R Z4877 u78 78),Z1105,Z1105⟩,⟨Z1961,Z6162,Z1961,Z1961⟩,⟨(R Z2880 u64 64),Z7510,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4182,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5264 u103 103) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,(R Z6550 u30 30),Z2189,Z2189⟩,⟨(R (R Z3183 u30 30) u46 46),Z7720,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z606,(R Z4586 u106 106),Z606,Z606⟩,⟨Z1473,(R Z5582 u120 120),Z1473,Z1473⟩,⟨Z2409,Z6833,Z2409,Z2409⟩,Z3471⟩,⟨⟨Z913,(R (R Z4777 u78 78) u112 112),Z913,Z913⟩,⟨Z1787,(R Z5813 u120 120),Z1787,Z1787⟩,⟨(R u124 Z2706 124),Z7107,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3985 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R Z4897 u78 78),Z1126,Z1126⟩,⟨Z1985,Z6262,Z1985,Z1985⟩,⟨(R u121 Z2932 121),(R Z7578 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5308 u120 120),Z1288,Z1288⟩,⟨Z2226,(R Z6638 u46 46),Z2226,Z2226⟩,⟨(R u128 Z3246 128),(R (R Z7759 u30 30) u46 46),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u16 Z654 16),Z4642,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5691 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,(R Z6879 u46 46),Z2507,Z2507⟩,Z3536⟩,⟨⟨(R u4 Z976 4),(R Z4797 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R Z5846 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z7139,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z4817 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z5954,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7159 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z181 1),(R Z3996 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1131,Z5065,Z1131,Z1131⟩,⟨Z2000,Z6282,Z2000,Z2000⟩,⟨(R u121 Z2941 121),Z7606,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4287 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1311 u30 30),(R Z5359 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2240 u123 123),(R Z6658 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3317,Z7784,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),(R Z4653 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1557 32),(R (R (R Z5710 u103 103) u106 106) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R Z4847 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1881 53),Z6022,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2762 53),(R Z7248 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z243,(R (R Z4021 u78 78) u112 112),Z243,Z243⟩,⟨Z1161,(R (R Z5153 u106 106) u120 120),Z1161,Z1161⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6422,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2979 121),Z7657,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z493,Z4478,Z493,Z493⟩,⟨Z1339,(R Z5398 u112 112),Z1339,Z1339⟩,⟨(R Z2320 u46 46),Z6740,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3359,(R Z7838 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R Z4678 u120 120),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z5745 u103 103),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2611,(R Z6988 u46 46),Z2611,Z2611⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z6118,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7373 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,Z4122,Z304,Z304⟩,⟨(R u32 Z1191 32),(R Z5189 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),Z6502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7688 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4550 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1418 u27 27) u60 60),(R (R Z5547 u106 106) u120 120),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6803,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3422⟩,⟨⟨Z885,(R (R Z4761 u78 78) u112 112),Z885,Z885⟩,⟨Z1736,(R Z5782 u106 106),Z1736,Z1736⟩,⟨Z2667,(R Z7049 u46 46),Z2667,Z2667⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3886,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R (R Z4883 u78 78) u112 112),Z1114,Z1114⟩,⟨Z1970,(R Z6194 u30 30),Z1970,Z1970⟩,⟨(R u57 Z2914 57),(R Z7528 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4210 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1253 57),(R (R Z5273 u106 106) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6577,Z2207,Z2207⟩,⟨(R u128 Z3199 128),(R Z7733 u30 30),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R Z620 u15 15),Z4598,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1495,(R (R Z5659 u103 103) u120 120),Z1495,Z1495⟩,⟨(R Z2426 u15 15),(R Z6843 u30 30),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3498⟩,⟨⟨(R Z938 u27 27),(R Z4783 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1805,(R Z5822 u112 112),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z7115,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R Z4821 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5974,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7168 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4007 u78 78) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,(R Z5084 u120 120),Z1137,Z1137⟩,⟨Z2032,(R Z6362 u30 30),Z2032,Z2032⟩,⟨(R (R u121 Z2945 121) u123 123),Z7637,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z436,Z4306,Z436,Z436⟩,⟨Z1319,(R Z5372 u103 103),Z1319,Z1319⟩,⟨Z2244,(R Z6674 u46 46),Z2244,Z2244⟩,⟨Z3325,Z7797,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4657 u112 112) u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z5718 u103 103) u112 112),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2573,Z6920,Z2573,Z2573⟩,Z3581⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u53 Z1036 53),(R (R Z4851 u78 78) u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1888 53),Z6046,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2786 117),(R Z7254 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z251,(R Z4026 u78 78),Z251,Z251⟩,⟨Z1165,Z5164,Z1165,Z1165⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6442,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z3013 57),Z7665,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,(R Z4498 u120 120),Z523,Z523⟩,⟨(R u91 Z1370 91),Z5407,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,Z3376⟩,⟨⟨(R u16 (R Z780 u15 15) 16),Z4702,(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R u65 Z1689 65),(R (R Z5754 u106 106) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6996 u30 30),Z2634,Z2634⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3874,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R (R Z4869 u78 78) u112 112),Z1088,Z1088⟩,⟨(R Z1949 u46 46),Z6138,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2845 117),(R Z7393 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4146 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1205,Z5203,Z1205,Z1205⟩,⟨Z2145,(R Z6518 u46 46),Z2145,Z2145⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7701 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4558 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 (R u91 Z1430 91) 124),(R Z5559 u112 112),(R u124 (R u91 Z1430 91) 124),(R u124 (R u91 Z1430 91) 124)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6822,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3430⟩,⟨⟨Z897,(R Z4768 u78 78),Z897,Z897⟩,⟨(R Z1760 u106 106),(R Z5792 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,Z7062,Z2673,Z2673⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3977 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R Z4888 u78 78) u112 112),Z1119,Z1119⟩,⟨Z1974,Z6214,Z1974,Z1974⟩,⟨(R u57 Z2920 57),Z7546,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4226 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5288 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,Z6606,Z2215,Z2215⟩,⟨Z3211,(R Z7739 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z639 79),Z4614,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1499,(R Z5671 u106 106),Z1499,Z1499⟩,⟨(R u79 Z2446 79),Z6850,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3505⟩,⟨⟨(R u91 Z952 91),(R (R Z4789 u78 78) u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1816 u103 103),(R Z5834 u120 120),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2729 53),(R Z7128 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1008 68),(R (R Z4838 u78 78) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),(R Z5990 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),Z7203,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4011 u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1151,(R Z5131 u112 112),Z1151,Z1151⟩,⟨Z2042,Z6378,Z2042,Z2042⟩,⟨(R u57 Z2953 57),(R Z7643 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z461,Z4390,Z461,Z461⟩,⟨Z1328,(R Z5381 u106 106),Z1328,Z1328⟩,⟨(R Z2268 u60 60),(R Z6694 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3337,Z7805,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z751 79),(R Z4665 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1595 79),(R (R Z5725 u103 103) u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2585,(R Z6961 u30 30),Z2585,Z2585⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3833,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z6074,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u120 120),Z7340,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4033 u78 78) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z5172 u112 112),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6469,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3094 124),(R Z7674 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4522 u103 103),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1378 91),(R Z5521 u103 103),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2336,(R Z6769 u30 30),Z2336,Z2336⟩,Z3385⟩,⟨⟨(R u65 Z849 65),(R Z4751 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z5766 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7009,Z2646,Z2646⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R Z4874 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1955,Z6150,Z1955,Z1955⟩,⟨Z2869,Z7504,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z340 4),Z4166,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5251 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2160,(R Z6542 u30 30),Z2160,Z2160⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7708 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4570 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1470 u30 30),(R (R Z5568 u112 112) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z6827,Z2404,Z2404⟩,Z3458⟩,⟨⟨Z905,(R (R Z4774 u78 78) u106 106),Z905,Z905⟩,⟨(R Z1764 u106 106),(R (R Z5798 u112 112) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2692 u60 60),(R Z7085 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3982 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R Z4893 u78 78),Z1123,Z1123⟩,⟨Z1981,Z6242,Z1981,Z1981⟩,⟨(R u57 Z2927 57),(R Z7568 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5296 u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R Z3235 u64 64),(R Z7754 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z645,Z4626,Z645,Z645⟩,⟨Z1544,(R Z5687 u112 112),Z1544,Z1544⟩,⟨(R u16 Z2463 16),(R Z6870 u46 46),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3531⟩,⟨⟨Z966,(R Z4793 u78 78),Z966,Z966⟩,⟨(R u4 Z1825 4),(R Z5842 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R Z7134 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),(R (R Z4842 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z7228 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z225,(R Z4015 u78 78),Z225,Z225⟩,⟨Z1156,(R (R Z5144 u103 103) u120 120),Z1156,Z1156⟩,⟨Z2052,Z6394,Z2052,Z2052⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7649 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4406 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1335,(R Z5390 u112 112),Z1335,Z1335⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨Z3352,(R Z7827 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4671 u112 112),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u79 Z1599 79),(R (R (R Z5734 u103 103) u112 112) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2607,Z6976,Z2607,Z2607⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3840,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z4860 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z6086 u46 46),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z7356 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4045 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z5177 u112 112),Z1181,Z1181⟩,⟨(R u57 Z2100 57),(R Z6478 u46 46),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 Z3098 124),Z7679,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4535 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z5535 u103 103) u112 112),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2345,Z6776,Z2345,Z2345⟩,Z3412⟩,⟨⟨Z873,(R (R Z4757 u78 78) u103 103),Z873,Z873⟩,⟨Z1720,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1720,Z1720⟩,⟨(R Z2661 u123 123),Z7041,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3882,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,(R Z4878 u78 78),Z1107,Z1107⟩,⟨Z1963,Z6170,Z1963,Z1963⟩,⟨(R Z2881 u64 64),(R Z7518 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4186,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5267 u103 103),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,(R (R Z6554 u30 30) u46 46),Z2194,Z2194⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7723 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z608,Z4590,Z608,Z608⟩,⟨Z1474,(R Z5583 u120 120),Z1474,Z1474⟩,⟨Z2412,(R Z6835 u46 46),Z2412,Z2412⟩,Z3472⟩,⟨⟨Z914,(R Z4778 u78 78),Z914,Z914⟩,⟨Z1788,(R Z5817 u112 112),Z1788,Z1788⟩,⟨(R u124 Z2707 124),(R Z7108 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R (R Z4899 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1986,Z6266,Z1986,Z1986⟩,⟨(R u121 Z2933 121),Z7586,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4278,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,(R Z5309 u120 120),Z1291,Z1291⟩,⟨Z2230,Z6642,Z2230,Z2230⟩,⟨(R u128 Z3247 128),(R Z7760 u30 30),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z657,Z4646,Z657,Z657⟩,⟨(R Z1551 u78 78),(R Z5692 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6887,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨(R u4 Z978 4),(R Z4798 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R (R Z5848 u112 112) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7141 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32314 ok32314)
