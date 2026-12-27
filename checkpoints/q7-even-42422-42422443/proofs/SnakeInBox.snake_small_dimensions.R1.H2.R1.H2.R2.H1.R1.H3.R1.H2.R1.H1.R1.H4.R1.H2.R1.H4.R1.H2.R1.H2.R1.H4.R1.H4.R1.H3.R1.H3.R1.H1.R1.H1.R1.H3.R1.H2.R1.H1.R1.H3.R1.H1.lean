import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s30753 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 139650057355316) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 126450683084890) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909421) (lf 6493947550754970746902) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3539325) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059301) (lf 786522) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 1022420479572934678) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 8560081971703559094304) (lf 974947) (lf 974947))) (node (node (lf 5570224147) (lf 810743599364210734) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 94565517000748) (lf 12550840499) (lf 12550840499)) (node (lf 5973385285) (lf 118759604641880) (lf 5973385285) (lf 5973385285)) (node (lf 9445872513900345131196) (lf 855787295641944124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185853586) (lf 138547391594608) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389107771) (lf 918836586081779770) (lf 8389107771) (lf 8389107771)) (node (lf 6510256205) (lf 1153002877996924942) (lf 6510256205) (lf 6510256205)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 1135033558257041510) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 1153012774138593302) (lf 1941675) (lf 1941675))) (node (node (lf 112711552868493) (lf 442373) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 16912449636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551566) (lf 1022408385615937568) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1859763) (lf 8560181050895361425440) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645284720644) (lf 1035926879402246196) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447589) (lf 1144009971320422446) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 1044959920871243838) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783983) (lf 7969849227131725791292) (lf 17114783983) (lf 17114783983))) (node (node (lf 105014166282395) (lf 10604118046) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150149804) (lf 1144016568390189114) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332287299617) (lf 1153009475066789902) (lf 53332287299617) (lf 53332287299617)) (lf 3391789))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 126457528238156) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 1153035863883120662) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198697611) (lf 1106016) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015105904783) (lf 963857188119035934) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 1022421580024102948) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023543) (lf 828759099599880230) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 102263507845178) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512784544503578646) (lf 954862084565925940) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076770979996205891734) (lf 5903597691702104670220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 1153049060707205182) (lf 3383707) (lf 3383707))) (node (node (lf 7010483411371519295630) (lf 11543642156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 1035940071327170636) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563297027211302) (lf 7674539170375017906196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473719))) (node (node (node (lf 1187973) (lf 3424627) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 14227816532) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1022405086275698708) (lf 6107537483) (lf 6107537483)) (node (lf 17114718439) (lf 1153024869035114522) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436088337) (lf 17046683653) (lf 5436088337) (lf 5436088337)) (node (lf 7583703057) (lf 94565516623916) (lf 7583703057) (lf 7583703057)) (node (lf 114912656949392) (lf 1022424879364341808) (lf 114912656949392) (lf 114912656949392)) (node (lf 1693419988264583272) (lf 1153024870511509552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805780629) (lf 1135023663256404052) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 116554944118838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764505) (lf 8560081960708442816524) (lf 119311441764505) (lf 119311441764505)) (lf 3293455)) (node (node (lf 2617548835) (lf 11677925422) (lf 2617548835) (lf 2617548835)) (node (lf 175926021685280) (lf 1035944469373599828) (lf 175926021685280) (lf 175926021685280)) (node (lf 62129454243881) (lf 855785094202769428) (lf 62129454243881) (lf 62129454243881)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 14227767350) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1135033558256894042) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909411) (lf 7969687076654419230742) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 983130) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1022435872735952918) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 972878685319921696) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1035923580733145134) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 810743596478529582) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 17181728952) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 1044938479991849020) (lf 2089087) (lf 2089087))) (node (node (lf 18144022454295) (lf 1144052852743716988) (lf 18144022454295) (lf 18144022454295)) (node (lf 4094074925) (lf 954865381624414266) (lf 4094074925) (lf 4094074925)) (node (lf 1567320846488993868) (lf 7010438366023221690382) (lf 1567320846488993868) (lf 1567320846488993868)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 12483067962) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 1022399588180606988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859787) (lf 1153018271696814102) (lf 1859787) (lf 1859787))) (node (node (lf 918828891447050372) (lf 12482723845) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 138553901154406) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1022421579755667488) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389599349) (lf 8560262115688654241824) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 7822338320538517733428) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384979) (lf 1022435875957178438) (lf 14564384979) (lf 14564384979)) (node (lf 17249059068) (lf 1153030368875036732) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014166282383) (lf 95669054717996) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341791) (lf 7896161338824648720460) (lf 4228341791) (lf 4228341791)) (node (lf 843875) (lf 1153018271159943182) (lf 843875) (lf 843875)) (lf 3457327))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 139651667968076) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 1022405085873045518) (lf 13490512069) (lf 13490512069)) (node (lf 16980484269) (lf 7010483408616565243930) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600842263877932630150) (lf 15435874311) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 86869472477214) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192783) (lf 1044959919126413348) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 140749837746214) (lf 8121147447) (lf 8121147447))) (node (node (lf 963857191810515078) (lf 112159112429644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416614568) (lf 1035926877187555380) (lf 12416614568) (lf 12416614568)) (node (lf 53332287348809) (lf 5903624713299868942348) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 1153035866970128452) (lf 3260681) (lf 3260681))) (node (node (lf 2214846481) (lf 98967723868206) (lf 2214846481) (lf 2214846481)) (node (lf 140200551866527) (lf 963883577471844430) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (lf 3473723))) (node (node (node (lf 1253521) (lf 3408249) (lf 1253521) (lf 1253521)) (node (lf 33538124898317) (lf 14227996756) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 124806918995988) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 1153025968546758682) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456911) (lf 954849991347306526) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 7896161321232462676012) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 1024123) (lf 8560172052492199690288) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 8926396506) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648939) (lf 117654187327542) (lf 103916399648939) (lf 103916399648939)) (node (lf 977398781112287384) (lf 882806691430170636) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227925)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 116554944217172) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 1044936278552674324) (lf 62129454227497) (lf 62129454227497)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 819254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954875284611965060) (lf 126451354222688) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 811051) (lf 828750302432985110) (lf 811051) (lf 811051))) (node (node (lf 11476885643) (lf 10604306462) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 15435874400) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 1022407285701640218) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 1153024869437767712) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1144009971790233646) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950764785700) (lf 1144009971319881774) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134704738771093) (lf 1022431477239513148) (lf 134704738771093) (lf 134704738771093)) (node (lf 1720444884832075838) (lf 140750240546878) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 34636831121431) (lf 10603642910) (lf 34636831121431) (lf 34636831121431)) (node (lf 11658900734477227950124) (lf 963872580879171642) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 17114456223) (lf 828747003361181710) (lf 17114456223) (lf 17114456223)) (lf 3227941))) (node (node (node (lf 303109) (lf 3318163) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 138550948364346) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 1022408384273760268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1663147) (lf 1153024868766679062) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 13690830855) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 17046683760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730831) (lf 972865487086747680) (lf 16040730831) (lf 16040730831)) (node (lf 8389566565) (lf 6936768495413189017636) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087250813060) (lf 8926298166) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759972) (lf 918833286741590068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 1022435876628267088) (lf 14564384919) (lf 14564384919)) (node (lf 2105598) (lf 1153040264479834172) (lf 2105598) (lf 2105598))) (node (node (lf 10671579287) (lf 112161729380396) (lf 10671579287) (lf 10671579287)) (node (lf 8523341879) (lf 963882477154910284) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 1153025967741452302) (lf 57731139018789) (lf 57731139018789)) (lf 3375413))) (node (node (node (lf 335889) (lf 3375473) (lf 335889) (lf 335889)) (node (lf 3959775267) (lf 13825212494) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 124806918946830) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 1153009475872096282) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 1106032) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 7527055302971760164908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 1022421580158320678) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 855785096081817648) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 113258624122958) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1135006070466150452) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332377) (lf 6493974566855176880140) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 1153035867104346182) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884619280) (lf 113261375242286) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139650796044446) (lf 1144027563506401358) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076843046387410583718) (lf 828752501322055700) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3350935))) (node (node (node (lf 1646745) (lf 3539321) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 14362034262) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1044959918052671508) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 1153049058291286042) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 94566925910060) (lf 14026940557) (lf 14026940557)) (node (lf 97318457376912) (lf 963864884297777196) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 140754334122032) (lf 14295916739) (lf 14295916739)) (node (lf 2072827) (lf 8560181059691454447664) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707987) (lf 8926462048) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 126450683117622) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6107521051) (lf 7969840193544191967244) (lf 6107521051) (lf 6107521051)) (lf 3211543)) (node (node (lf 55528894275619) (lf 117659824472116) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 1035944469373681748) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642281) (lf 7674701299961603538964) (lf 66528037642281) (lf 66528037642281)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3227993) (lf 1335431) (lf 1335431)) (node (lf 783718705347707014) (lf 16912449590) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 1135033558256894052) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 8560009908611962896406) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 11678031918) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 17046683744) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 1022431474957811738) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023603) (lf 1153025968949411872) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 927840488345157684) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 963865984212058158) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1022425979815510078) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304358953151) (lf 1044949475108126800) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636696870927) (lf 10603937822) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 1144016568389943354) (lf 139100905971885) (lf 139100905971885)) (node (lf 17047339166) (lf 6493974567954688507918) (lf 17047339166) (lf 17047339166)) (lf 3211559))) (node (node (node (lf 1351813) (lf 3391845) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 117661435084876) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1022421578413490188) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 1153025968278323222) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723245044522893318) (lf 14362402902) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 774706003769131038) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 1022408385884373028) (lf 13893197967) (lf 13893197967)) (node (lf 7852433461) (lf 1044936279626416164) (lf 7852433461) (lf 7852433461))) (node (node (lf 84022336846697872777953286) (lf 139646903238710) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 7896161325630509187124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134423) (lf 1044959922616074328) (lf 14430134423) (lf 14430134423)) (node (lf 3326211) (lf 7969930293024530235454) (lf 3326211) (lf 3326211))) (node (node (lf 105014031999119) (lf 11543461932) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148527) (lf 1144026463994593356) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 13825409102) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 1022435872199081998) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 1153018271965249562) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 16912449541) (lf 2214731789) (lf 2214731789)) (node (lf 7583703087) (lf 783720899605282860) (lf 7583703087) (lf 7583703087)) (node (lf 114912791199944) (lf 1022435873809694758) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114783959) (lf 1044936280431722544) (lf 17114783959) (lf 17114783959))) (node (node (lf 10268893333) (lf 116557158842452) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 102262634922038) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048106303450790821912) (lf 1153009474932572172) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162383) (lf 1153049061915164752) (lf 3162383) (lf 3162383))) (node (node (lf 10805821584) (lf 11677728814) (lf 10805821584) (lf 10805821584)) (node (lf 4228358177) (lf 963886876006727764) (lf 4228358177) (lf 4228358177)) (node (lf 66527500755045) (lf 7969786154746709934100) (lf 66527500755045) (lf 66527500755045)) (lf 3473729))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 14362214486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1022407285433204758) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312604388730732592) (lf 828759099197227040) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1204243) (lf 94565516541957) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1035922479141044268) (lf 3959857203) (lf 3959857203)) (node (lf 1744981) (lf 124807321944126) (lf 1744981) (lf 1744981)) (node (lf 14020088513050675347516) (lf 1153035865627951152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102815008776339) (lf 8926462052) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227823600260169882) (lf 139646433427510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389402715) (lf 1153030365653811212) (lf 8389402715) (lf 8389402715)) (lf 3326231)) (node (node (lf 88255274378863047984037892) (lf 126455917625396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1135024762163773526) (lf 1613893) (lf 1613893)) (node (lf 128108541313192) (lf 1153035863748902932) (lf 128108541313192) (lf 128108541313192)) (lf 3408207))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 12482723894) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 97926681115943860034904068) (lf 138546787385434) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 893027) (lf 828747003898052630) (lf 893027) (lf 893027))) (node (node (lf 9597722763) (lf 3359103) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 819290) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 1022421579084578838) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 1153018272367902752) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 95666437537838) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1035922479812231212) (lf 12148170915) (lf 12148170915)) (node (lf 5973385237) (lf 124809066774616) (lf 5973385237) (lf 5973385237)) (node (lf 1153060609606975676) (lf 882808893406216252) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102265185853578) (lf 139646903238768) (lf 102265185853578) (lf 102265185853578)) (node (lf 33539064504365) (lf 927843784262795322) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402709) (lf 5682272792713718054926) (lf 8389402709) (lf 8389402709)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 138546787582064) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 828759098526138390) (lf 1958115) (lf 1958115))) (node (node (lf 774698310208405636) (lf 1089590) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 17046683748) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 1022413883174158368) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1728691) (lf 7969930276531855818784) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 98963563118597) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 98963563135028) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022425980218163268) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783935) (lf 1153025970828460092) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805829787) (lf 10604183582) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 927853680135880780) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 7305658328797149446158) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440941))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 13691125836) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1022398488803180558) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 1153049058022850582) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198828687) (lf 1089636) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 9298122870339612098590) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 1022425978070679588) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 1153018272770555942) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 1135009369605242938) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503480342) (lf 954862085102796852) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 6493893502061884063756) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 8560181070686570725444) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 11543707692) (lf 1318945) (lf 1318945)) (node (lf 69823216672815) (lf 112158239916108) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407277777095) (lf 1153006176934510612) (lf 131407277777095) (lf 131407277777095)) (lf 3359035))) (node (node (node (lf 1253509) (lf 3539315) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 14227865684) (lf 12550758563) (lf 12550758563)) (node (lf 6107553867) (lf 1022407285298987028) (lf 6107553867) (lf 6107553867)) (node (lf 16040911055) (lf 7674701303260138422298) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 17046741118) (lf 5436219409) (lf 5436219409)) (node (lf 91882494582086001678942224) (lf 7822257251347178405932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 7674701315354766327856) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416393365) (lf 1144030862511161428) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 1035944469373550646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374647496) (lf 1153018271025725452) (lf 119311374647496) (lf 119311374647496)) (lf 3326223)) (node (node (lf 11208532131) (lf 138550143057966) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969645944864) (lf 116556286345300) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 66527500754985) (lf 882806691967041556) (lf 66527500754985) (lf 66527500754985)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 14362001462) (lf 30239724216359) (lf 30239724216359)) (node (lf 918844288368394372) (lf 138546787582042) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 8559982887014198624278) (lf 909387) (lf 909387))) (node (node (lf 10403045515) (lf 3473791) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 16912449626) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323533) (lf 1044959918186889238) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 1044936279357980704) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 95666438012974) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 837765192095285294) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530389) (lf 17181376635) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884832141422) (lf 140750106329148) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454287) (lf 94568603549726) (lf 18144022454287) (lf 18144022454287)) (node (lf 8389107765) (lf 954865382295502906) (lf 8389107765) (lf 8389107765)) (node (lf 17114521807) (lf 7674521152677973508110) (lf 17114521807) (lf 17114521807)) (lf 3326241))) (node (node (node (lf 1089541) (lf 3195229) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 126456320278586) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 1022401787203895308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 936849887629803542) (lf 1859755) (lf 1859755))) (node (node (lf 918828891648401540) (lf 12483338298) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 139653412798566) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 1022424878290599968) (lf 14027448519) (lf 14027448519)) (node (lf 8121131109) (lf 1153040262600785952) (lf 8121131109) (lf 8121131109))) (node (node (lf 954846693886673028) (lf 102263507337270) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 7896125296833490157620) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249059068) (lf 7969930291925018607676) (lf 17249059068) (lf 17249059068))) (node (node (lf 10805829775) (lf 98967589650476) (lf 10805829775) (lf 10805829775)) (node (lf 8523341883) (lf 954875277229064268) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 936849887092932622) (lf 1892579) (lf 1892579)) (lf 3522863))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (node (lf 3020251147) (lf 116562057658446) (lf 3020251147) (lf 3020251147)) (node (lf 14027399367) (lf 1022407284896333838) (lf 14027399367) (lf 14027399367)) (node (lf 15906480301) (lf 7674566195271317061658) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600842271574581174406) (lf 15436144742) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 1134993975838277662) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 1022413883576811558) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 1153024869840420902) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 112159112495180) (lf 1253401) (lf 1253401)) (node (lf 12416614552) (lf 98963563429940) (lf 12416614552) (lf 12416614552)) (node (lf 66526963769431) (lf 1153002877862707212) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 8560262135479863541828) (lf 3293449) (lf 3293449))) (node (node (lf 6509830175) (lf 11677384750) (lf 6509830175) (lf 6509830175)) (node (lf 140200551768223) (lf 113256409333838) (lf 140200551768223) (lf 140200551768223)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491))) (node (node (node (lf 1384593) (lf 3424633) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 14228062292) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 1022425976996937748) (lf 13893198019) (lf 13893198019)) (node (lf 16040714415) (lf 1153030366593335322) (lf 16040714415) (lf 16040714415))) (node (node (lf 14026940559) (lf 1035914784774340638) (lf 14026940559) (lf 14026940559)) (node (lf 97318457409704) (lf 954857685445673004) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107586627) (lf 140749300326448) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 1153029268558086192) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 8926462042) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 117655797940278) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311374549144) (lf 936849886958714892) (lf 119311374549144) (lf 119311374549144)) (lf 3277077)) (node (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1035944469373648980) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 140749837598740) (lf 66527500738633) (lf 66527500738633)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 15435874358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1135033558256894048) (lf 1630279) (lf 1630279)) (node (lf 1007659) (lf 7010483406417541988374) (lf 1007659) (lf 1007659))) (node (node (lf 13624369291) (lf 11543085061) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884133) (lf 917600) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 1022413882771505178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 7674701306558673305632) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 98964972421172) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950764785684) (lf 837765196256067630) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098997070630109380) (lf 1022435875286089788) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902529086) (lf 972885284000301124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121423) (lf 102265185058846) (lf 34636831121423) (lf 34636831121423)) (node (lf 103916399665325) (lf 102261024571450) (lf 103916399665325) (lf 103916399665325)) (node (lf 17047404750) (lf 7010456380421731205134) (lf 17047404750) (lf 17047404750)) (lf 3260709))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 11879653543) (lf 139650460008506) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1022413881831981068) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 7674701301061115166742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81604190059559036492267526) (lf 13825064967) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 16912449656) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448463) (lf 1022435873407041568) (lf 14027448463) (lf 14027448463)) (node (lf 8389566517) (lf 8560081973902582349860) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 8926396470) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 918833287546896436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 972891876976427088) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105596) (lf 1153049060572987452) (lf 2105596) (lf 2105596))) (node (node (lf 105014032031887) (lf 113261241024556) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 963882478497087564) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304280644) (lf 1153035863346249742) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391797))) (node (node (node (lf 598033) (lf 3408241) (lf 598033) (lf 598033)) (node (lf 3959775243) (lf 13825245262) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 1022420479036063758) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 7010555466210603302938) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 983045) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 1022424878693253158) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 882806693846089776) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 963886877416013908) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 98963563511860) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 7231844329804901122060) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 1153040265150922822) (lf 3244301) (lf 3244301))) (node (node (lf 88521290481808) (lf 116559910174766) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 963886874530332756) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870067985174806694) (lf 7231862348601457147924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 14362083414) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 140754333892628) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488510992432) (lf 6494001599448057430048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 837764097616855084) (lf 11879587985) (lf 11879587985)) (node (lf 97318323159184) (lf 963864884700430380) (lf 97318323159184) (lf 97318323159184)) (node (lf 14295916691) (lf 103366441852988) (lf 14295916691) (lf 14295916691)) (node (lf 2089211) (lf 1153030368069730352) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707979) (lf 126452763508836) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 7517012022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 1153024868095590412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227927)) (node (node (lf 55528894308389) (lf 12080332852) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 9298194957620464107604) (lf 14161600707) (lf 14161600707)) (node (lf 108807456308923179341512744) (lf 8560172037099036901396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 17046683702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 138546787516516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 1153009475603660822) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 11678048302) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 15435874404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022435873004388378) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 7674728328156437577760) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 954862085975212084) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 963865985285799982) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098995421161226388) (lf 1022431477373730878) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249067247) (lf 140751448506448) (lf 17249067247) (lf 17249067247))) (node (node (lf 34636696838159) (lf 10603986974) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916332548268) (lf 102262098362426) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288977) (lf 828750301896114190) (lf 6510288977) (lf 6510288977)) (lf 3227943))) (node (node (node (lf 1613957) (lf 3424613) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 13690945612) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1022425976460066828) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 7674737329858134196246) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 1089626) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458762415) (lf 7600977379558972555294) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 1022413883442593828) (lf 16040714439) (lf 16040714439)) (node (lf 16980549845) (lf 140749837729828) (lf 16980549845) (lf 16980549845))) (node (node (lf 84023517438318590189256710) (lf 954865384510095418) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 954862083089530932) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 140751984681048) (lf 16577650887) (lf 16577650887)) (node (lf 3416479) (lf 8560226103384309628990) (lf 3416479) (lf 3416479))) (node (node (lf 10671546511) (lf 11543511084) (lf 10671546511) (lf 10671546511)) (node (lf 34638576148511) (lf 112156897706060) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 7969669061156398088212) (lf 57731273252903) (lf 57731273252903)) (lf 3359031))) (node (node (node (lf 1253511) (lf 3506545) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 138552290541646) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1044959917650018318) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 855785094605422618) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 16912523388) (lf 3288473613) (lf 3288473613)) (node (lf 3288702993) (lf 9297942734051098345516) (lf 3288702993) (lf 3288702993)) (node (lf 941365585509941392) (lf 1044959919260631078) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 140749837828144) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 1035944471454072916) (lf 10805780631) (lf 10805780631)) (node (lf 32439015923739) (lf 1135009369000722486) (lf 32439015923739) (lf 32439015923739)) (node (lf 103972048137830297584074776) (lf 1153011673955860492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211535)) (node (node (lf 88521290481808) (lf 11677761582) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228259873) (lf 963886876543598676) (lf 4228259873) (lf 4228259873)) (node (lf 57731273498665) (lf 8560081965106489327636) (lf 57731273498665) (lf 57731273498665)) (lf 3522881))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 14362280022) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448781) (lf 1022408384944848918) (lf 5436448781) (lf 5436448781)) (node (lf 958547) (lf 7010555469509138186272) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 94566926385196) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 94565516918828) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 124807724597316) (lf 48933972369477) (lf 48933972369477)) (node (lf 141304224719037) (lf 8560262124484747264048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102815008776331) (lf 138546787418117) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548349) (lf 1144052852273938486) (lf 1548349) (lf 1548349)) (node (lf 6107603021) (lf 7969930265536739541004) (lf 6107603021) (lf 6107603021)) (lf 3162395)) (node (node (lf 99517413499043) (lf 12080513076) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 117655261151318) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541313192) (lf 8560262109091584475156) (lf 128108541313192) (lf 128108541313192)) (lf 3440975))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 810742502000967812) (lf 13690830902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289283) (lf 126450683117658) (lf 117111747289283) (lf 117111747289283)) (node (lf 1007725) (lf 7010456384819777716246) (lf 1007725) (lf 1007725))) (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 15435874394) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 95666571755566) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 1135001672419770412) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 127558584041576) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606910140) (lf 936852088934760508) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 102264984453258) (lf 138547391594616) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 927843785336537146) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402701) (lf 5903633721598635327502) (lf 8389402701) (lf 8389402701)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 12482986042) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 1022395190134030348) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 7010555464011580047382) (lf 1958091) (lf 1958091))) (node (node (lf 918813498284261508) (lf 442375) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 15435956326) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 124806919094304) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224480056518695862450) (lf 8560226086891635212320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136283283) (lf 98964972896308) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 7822257255745224917044) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788998) (lf 1044959921273897028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114718399) (lf 7969876248729490063420) (lf 17114718399) (lf 17114718399))) (node (node (lf 105014166282391) (lf 138549069316126) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341815) (lf 927853681478058060) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 1153012773601722382) (lf 1859683) (lf 1859683)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 13691191372) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022399588314824718) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 6493974574551758274586) (lf 8389500973) (lf 8389500973))) (node (node (lf 6420178585566483398790) (lf 819207) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 86868130267166) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1022431475628900388) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 936849888703545382) (lf 8121147495) (lf 8121147495))) (node (node (lf 963853893275631750) (lf 1144016568860000314) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 963869282344288308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 7674485122781442850828) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529))) (node (node (lf 2214846489) (lf 138550008840236) (lf 2214846489) (lf 2214846489)) (node (lf 105015911243935) (lf 1035940072535146572) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805324288167) (lf 6493974571253223391252) (lf 135805324288167) (lf 135805324288167)) (lf 3391803))) (node (node (node (lf 1384581) (lf 3252619) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 14227898452) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 1022408384810631188) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7969849208440028119066) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 17046683655) (lf 9731956877) (lf 9731956877)) (node (lf 97318524526761) (lf 918828888426643500) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 1022431476434206768) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264484952) (lf 7969849220534656024624) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14563877013) (lf 117656670634070) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 116556286296118) (lf 105016045559987) (lf 105016045559987)) (node (lf 977398781112287384) (lf 846777894411141132) (lf 977398781112287384) (lf 977398781112287384)) (lf 3178773)) (node (node (lf 11476967587) (lf 139649654702126) (lf 11476967587) (lf 11476967587)) (node (lf 175926021586976) (lf 1135023662652145748) (lf 175926021586976) (lf 175926021586976)) (node (lf 66528037642341) (lf 936849887495585812) (lf 66528037642341) (lf 66528037642341)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 737334) (lf 30239724199971) (lf 30239724199971)) (node (lf 954873085387358340) (lf 1144052852273938522) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909355) (lf 1153006177068728342) (lf 909355) (lf 909355))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 17046683738) (lf 130304812916909) (lf 130304812916909)) (node (lf 130305886822541) (lf 140754333909014) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 140749837697056) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 95666438078510) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 95665028251694) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 17181925560) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093884496544902529086) (lf 936853188446388286) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121435) (lf 95668115193886) (lf 34636831121435) (lf 34636831121435)) (node (lf 8389107757) (lf 954865383637680186) (lf 8389107757) (lf 8389107757)) (node (lf 14430101663) (lf 1153003977508569102) (lf 14430101663) (lf 14430101663)) (lf 3178789))) (node (node (node (lf 106501) (lf 3244381) (lf 106501) (lf 106501)) (node (lf 7046766629) (lf 12483166266) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 1022405085738827788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056395) (lf 1044936278686892054) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 12483354682) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 983152) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967751) (lf 1022425977802244128) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131093) (lf 1153049058693939232) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230218758660702340) (lf 116557158711350) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 918833286070501428) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384967) (lf 140752723689542) (lf 14564384967) (lf 14564384967)) (node (lf 17249059068) (lf 1153035866433257532) (lf 17249059068) (lf 17249059068))) (node (node (lf 12819112095) (lf 11543167020) (lf 12819112095) (lf 12819112095)) (node (lf 4228309039) (lf 954875277631717452) (lf 4228309039) (lf 4228309039)) (node (lf 1859779) (lf 140749837549582) (lf 1859779) (lf 1859779)) (lf 3260721))) (node (node (node (lf 139271) (lf 3457387) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 1022408384407977998) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 7969714100451206758426) (lf 7584211047) (lf 7584211047))) (node (node (lf 7600842271574514024582) (lf 1089648) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 1035914783767707678) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 124806919143462) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 1153025969352065062) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 1135019265209892940) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 1144013269855060020) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287332425) (lf 8559964867118130970636) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 102266258800686) (lf 6509830169) (lf 6509830169)) (node (lf 105015844126878) (lf 1144027563506270286) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870068535266394278) (lf 8560009907512451268628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875))) (node (node (node (lf 1646737) (lf 3449251) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 138552693194836) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1022431474555158548) (lf 13893197963) (lf 13893197963)) (node (lf 1144045712428351662) (lf 8560226083593100328986) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 783720902088310828) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 8486457131592242069548) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586579) (lf 140752723509296) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 7674737344151785357360) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 8926298208) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 1135024762163740726) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311240331416) (lf 1044936278015803404) (lf 119311240331416) (lf 119311240331416)) (lf 3326229)) (node (node (lf 8338730055520019054755) (lf 113261777895476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 116555749523540) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 7969840197942238478356) (lf 66527500738601) (lf 66527500738601)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 96218610196643) (lf 917558) (lf 96218610196643) (lf 96218610196643)) (node (lf 47834058006599) (lf 139646433362016) (lf 47834058006599) (lf 47834058006599)) (node (lf 614443) (lf 7674566193072293806102) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 11543814188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 983136) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 124806919045146) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023651) (lf 7969849211738563002400) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 837768495663366196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 9371783754641110941742) (lf 103916265447603) (lf 103916265447603)) (node (lf 972894631594852500) (lf 1044959920737026108) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358953199) (lf 140750643200068) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 17044242358287) (lf 112160789856286) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021045) (lf 102261293006906) (lf 139100906021045) (lf 139100906021045)) (node (lf 14362984606) (lf 7674539167076483022862) (lf 14362984606) (lf 14362984606)) (lf 3309861))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 113263388508236) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 124806918930444) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 7969849206241004863510) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 13825531982) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 17046683768) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967695) (lf 1044959918857977888) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852564565) (lf 1153018272636338212) (lf 7852564565) (lf 7852564565))) (node (node (lf 47830836387863) (lf 8926462006) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002839869819446395028) (lf 927840485325258804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1044959922079203408) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 7674728344649111994430) (lf 3195139) (lf 3195139))) (node (node (lf 10671579279) (lf 116559775957036) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 112158239834188) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 1153049057485979662) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565))) (node (node (node (lf 598041) (lf 3441009) (lf 598041) (lf 598041)) (node (lf 11745468587) (lf 126457662455886) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1022425976594284558) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 7969786158045244817434) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 1089656) (lf 3288473615) (lf 3288473615)) (node (lf 3288719405) (lf 7895990184446622285868) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461164236816) (lf 1022425978204897318) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986667575) (lf 936849889374634032) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 116557158760532) (lf 5972893717) (lf 5972893717)) (node (lf 34638710399003) (lf 954865381221548086) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 7674566187574735667212) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 1153049061244076102) (lf 3260685) (lf 3260685))) (node (node (lf 88521290481808) (lf 117659421818926) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650795946142) (lf 963886875201421396) (lf 139650795946142) (lf 139650795946142)) (node (lf 1908841) (lf 8560027921910960783380) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 14362116182) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996941) (lf 1022401787874983958) (lf 5167996941) (lf 5167996941)) (node (lf 13577312605488510795824) (lf 828753601639006240) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027071633) (lf 954857687928700972) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 963864885774172204) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 124807187726396) (lf 14430134467) (lf 14430134467)) (node (lf 2056379) (lf 7969930285327948841008) (lf 2056379) (lf 2056379))) (node (node (lf 10404224882845061103626) (lf 126452897726564) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150619963546) (lf 8053882934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510305365) (lf 1153025967607234572) (lf 6510305365) (lf 6510305365)) (lf 3277079)) (node (node (lf 55528894341157) (lf 12080382004) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 117654455795798) (lf 14161633475) (lf 14161633475)) (node (lf 15638249672) (lf 8560181044298291658772) (lf 15638249672) (lf 15638249672)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 112162668904506) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 138546787582052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 6494001593950499291158) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 12080685108) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 917604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1044959918455324698) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056371) (lf 8560172043696106668064) (lf 2056371) (lf 2056371))) (node (node (lf 10182981044251920580612) (lf 98964972716084) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996995733) (lf 95665028546606) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098997070629994644) (lf 972881979761164350) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304358887615) (lf 140751985377368) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10551816850933027127318) (lf 10604019742) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198964) (lf 1135009369001033786) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288929) (lf 7010483402019495477262) (lf 6510288929) (lf 6510288929)) (lf 3309863))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 13690994764) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1022431474018287628) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 1153030366324899862) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 1106010) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 918821192113684510) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 124806919127076) (lf 13893165199) (lf 13893165199)) (node (lf 16980549813) (lf 7969840206738331500580) (lf 16980549813) (lf 16980549813))) (node (node (lf 84023517546404981246148614) (lf 102263507681338) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 954862083492184116) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 140753059471464) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 1153035866567475262) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 11543543852) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 1135019264605683788) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 8559964871516177481748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183))) (node (node (node (lf 1384583) (lf 3359091) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 139651802185806) (lf 11745452195) (lf 11745452195)) (node (lf 1663051) (lf 1022399588717477908) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1044936278955327514) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957261) (lf 16912449543) (lf 5435957261) (lf 5435957261)) (node (lf 7583703085) (lf 810742497369554988) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199888) (lf 101166881726512) (lf 114912791199888) (lf 114912791199888)) (node (lf 139654554501334) (lf 7969840213335401267248) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12416393367) (lf 116557158940756) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 1144016568389681206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297449857048) (lf 7674638245168773726220) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3244303)) (node (node (lf 10805772432) (lf 126455514972206) (lf 10805772432) (lf 10805772432)) (node (lf 4094042145) (lf 9298122900026426048596) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642343) (lf 1153018271562596372) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 138552827412566) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167947789) (lf 1022413882503069718) (lf 5167947789) (lf 5167947789)) (node (lf 958515) (lf 7674638256163890004000) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 94566926450732) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 1144008871808548908) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 124807858815046) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304224653501) (lf 1153040263674527792) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 837756402512576650) (lf 139646903238756) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124085) (lf 7600977394952135344186) (lf 4094124085) (lf 4094124085)) (node (lf 8389353557) (lf 1153035863212032012) (lf 8389353557) (lf 8389353557)) (lf 3195163)) (node (node (lf 99517413531813) (lf 12080578612) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1035945568885309526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541313192) (lf 1153049057888632852) (lf 128108541313192) (lf 128108541313192)) (lf 3457359))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 810742502202318980) (lf 13825065014) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 138546787418202) (lf 117111747322053) (lf 117111747322053)) (node (lf 892971) (lf 7674539171474529533974) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 917594) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 1022431474689376278) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 936849888300892192) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 954858787440328750) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 7822230230848925761582) (lf 12550824099) (lf 12550824099)) (node (lf 5704818709) (lf 17181376611) (lf 5704818709) (lf 5704818709)) (node (lf 1139548161054703804) (lf 972880885953790012) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 139646903238776) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 7896161328929044070458) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389304397) (lf 828744804337893390) (lf 8389304397) (lf 8389304397)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 12483035194) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1022398488668962828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958059) (lf 7674638250666331865110) (lf 1958059) (lf 1958059))) (node (node (lf 7527046280383705464964) (lf 1105974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 15436021862) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448523) (lf 1022420480244023328) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 1153035864554209312) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 98964972961844) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 837768493180338228) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788950) (lf 1022431477910601798) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445881521099734106302) (lf 1153029269363392572) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805829783) (lf 139648580960286) (lf 10805829783) (lf 10805829783)) (node (lf 4228341807) (lf 9371873843126332932172) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 7674638246268285353998) (lf 827491) (lf 827491)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3342697) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 138552156323916) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 1022401787338113038) (lf 7047159881) (lf 7047159881)) (node (lf 16980484301) (lf 828750302701420570) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600770206283894702214) (lf 1106020) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 1035914782559731742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1022435873675477028) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147479) (lf 1044936279760633894) (lf 8121147479) (lf 8121147479))) (node (node (lf 963857191877664902) (lf 112159112331340) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 98962758123572) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426882133) (lf 1152999579327774732) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793625) (lf 139649520484396) (lf 53328528793625) (lf 53328528793625)) (node (lf 140200551866543) (lf 1144026463994773580) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108608413863) (lf 828750302298767380) (lf 128108608413863) (lf 128108608413863)) (lf 3440955))) (node (node (node (lf 1646725) (lf 3375481) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1022413882368851988) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 8560145018799807512602) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 17046757502) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 918828889500385324) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1022435874480783408) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 1153025970023153712) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416458905) (lf 8926298202) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 1144030862041055286) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374647448) (lf 855785093665898508) (lf 119311374647448) (lf 119311374647448)) (lf 3195157)) (node (node (lf 12013838499) (lf 12080037940) (lf 12013838499) (lf 12013838499)) (node (lf 175925887369248) (lf 1144030862041104468) (lf 175925887369248) (lf 175925887369248)) (node (lf 62129454227529) (lf 972878684514615316) (lf 62129454227529) (lf 62129454227529)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 786486) (lf 56628540203047) (lf 56628540203047)) (node (lf 954875284410613892) (lf 126450683117664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 811083) (lf 6493974572352735019030) (lf 811083) (lf 811083))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 819296) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697860) (lf 1022405086678351898) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 7969840204539308245024) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1135002772535476270) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 95665565122606) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307415701) (lf 1022421581634715708) (lf 119311307415701) (lf 119311307415701)) (node (lf 1720444884832141374) (lf 1044939579503476798) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 18144022421519) (lf 98966650126366) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810925) (lf 9371900854828492554298) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114521759) (lf 5903651735997144842254) (lf 17114521759) (lf 17114521759)) (lf 3195173))) (node (node (node (lf 172037) (lf 3342685) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 12483231802) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489772093574) (lf 1022407284762116108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056363) (lf 140749837615126) (lf 2056363) (lf 2056363))) (node (node (lf 43433863553039) (lf 13691297868) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 16912449648) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 1022431475360464928) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131061) (lf 828759099465662500) (lf 8121131061) (lf 8121131061))) (node (node (lf 954862087049461892) (lf 8926216246) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6936804533563976614036) (lf 918833286473154612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667287) (lf 972891875365814352) (lf 16577667287) (lf 16577667287)) (node (lf 17249059068) (lf 8560262131081817030716) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014032031895) (lf 102266124582956) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228309023) (lf 9298113888429124780108) (lf 4228309023) (lf 4228309023)) (node (lf 1859747) (lf 1153024868229808142) (lf 1859747) (lf 1859747)) (lf 3309873))) (node (node (node (lf 204817) (lf 3285391) (lf 204817) (lf 204817)) (node (lf 3154468875) (lf 13825163342) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 1022413881966198798) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 8560009910810986151962) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 917511) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1134993975838441502) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 1022420480646676518) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800631) (lf 846777896827060272) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797335) (lf 954876379626373198) (lf 2214797335) (lf 2214797335)) (node (lf 12416516248) (lf 98963563479092) (lf 12416516248) (lf 12416516248)) (node (lf 66526963769429) (lf 1153003977374351372) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 8560226107782356140102) (lf 3178765) (lf 3178765))) (node (node (lf 6509830161) (lf 112161863598126) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044462) (lf 1035941171509903438) (lf 139650796044462) (lf 139650796044462)) (node (lf 8781695141208057757862) (lf 1153009475469443092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244349))) (node (node (node (lf 1384601) (lf 3473785) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 139652204838996) (lf 33538393350157) (lf 33538393350157)) (node (lf 927853687049044106) (lf 1022435872601735188) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454063665) (lf 1153035864151556122) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 810742499852582956) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 954857686519414828) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 140749300523056) (lf 14430150867) (lf 14430150867)) (node (lf 1007675) (lf 7969885249331675054128) (lf 1007675) (lf 1007675))) (node (node (lf 50031738740763) (lf 9060515936) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 6443188278) (lf 105015911276699) (lf 105015911276699)) (node (lf 6107586587) (lf 140749837533196) (lf 6107586587) (lf 6107586587)) (lf 3162391)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1135023662652194900) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 1153024868632461332) (lf 66528037642313) (lf 66528037642313)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 983094) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834057990211) (lf 126451891093604) (lf 47834057990211) (lf 47834057990211)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 11543830572) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 16912449632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 1022425977399590938) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 8560145022098342395936) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 918833288956182580) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 927837188266770478) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109332) (lf 140754334220348) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249067255) (lf 972891881070067792) (lf 17249067255) (lf 17249067255))) (node (node (lf 34636696870935) (lf 116558836432926) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021037) (lf 102262635184186) (lf 139100906021037) (lf 139100906021037)) (node (lf 17047404702) (lf 1153006176531857422) (lf 17047404702) (lf 17047404702)) (lf 3162407))) (node (node (node (lf 1220741) (lf 3375461) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 116561923440716) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1022420478901846028) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 8560145016600784257046) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 14228168788) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 139654889193596) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893198023) (lf 140752723378208) (lf 13893198023) (lf 13893198023)) (node (lf 7852564533) (lf 882806693040783396) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 138547391594550) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 927840485727911988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 140752723771472) (lf 14430134471) (lf 14430134471)) (node (lf 3260675) (lf 7674737351848366751806) (lf 3260675) (lf 3260675))) (node (node (lf 12819095707) (lf 117659287601196) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 1135019264605634636) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076771388835266596) (lf 5903633724897170210836) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 13825343566) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1022431474152505358) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 8560081968405024210970) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 1106040) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688749) (lf 783720899202629676) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858316945) (lf 1022431475763118118) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783975) (lf 972878686393663536) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 116557158809684) (lf 5972959257) (lf 5972959257)) (node (lf 33539064487963) (lf 102260621656118) (lf 33539064487963) (lf 33539064487963)) (node (lf 103971162662587912732344344) (lf 7969714092754625363980) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326221) (lf 1153040265822011472) (lf 3326221) (lf 3326221))) (node (node (lf 10805821592) (lf 11677679662) (lf 10805821592) (lf 10805821592)) (node (lf 4228358193) (lf 8486466160781729382484) (lf 4228358193) (lf 4228358193)) (node (lf 62129454243941) (lf 828759098391920660) (lf 62129454243941) (lf 62129454243941)) (lf 3440961))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 126458199326806) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436448837) (lf 1022405086409916438) (lf 5436448837) (lf 5436448837)) (node (lf 13577312605488242360368) (lf 1153012774809681952) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14027202705) (lf 94566926286892) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 94564443177004) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 104465953480766) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 8560226095687728234544) (lf 2072701) (lf 2072701))) (node (node (lf 10404368998033136959498) (lf 8926396516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224218816401005428890) (lf 126451891093558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305357) (lf 1153029266142167052) (lf 6510305357) (lf 6510305357)) (lf 3293463)) (node (node (lf 88253503491431971867082756) (lf 12080414772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 117655797973078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638249640) (lf 8560226080294565445652) (lf 15638249640) (lf 15638249640)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3342681) (lf 1335435) (lf 1335435)) (node (lf 1035923583082487942) (lf 113262180548666) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 1135033558256975974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 7305658333195195957270) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 12080701492) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 983140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 1022407286104293408) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1859795) (lf 7674737335355692335136) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 98964972798004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 1135002771931398190) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1022435875420307518) (lf 1761367) (lf 1761367)) (node (lf 17249067199) (lf 140753059119208) (lf 17249067199) (lf 17249067199))) (node (node (lf 88521357615255) (lf 126454441230366) (lf 88521357615255) (lf 88521357615255)) (node (lf 138551150198956) (lf 102262098395194) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510223393) (lf 7674566188674247294990) (lf 6510223393) (lf 6510223393)) (lf 3375405))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 13691027532) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 1022435872064864268) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 8560226081394077073430) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 1089632) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 954849989132714014) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040714383) (lf 1022420480512458788) (lf 16040714383) (lf 16040714383)) (node (lf 16443416757) (lf 1153024869706203172) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171532435) (lf 102263507779642) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437512784544503578662) (lf 8486457135990288580660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 140754334580840) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 1153040264614051902) (lf 3547567) (lf 3547567))) (node (node (lf 12819095695) (lf 126455380754476) (lf 12819095695) (lf 12819095695)) (node (lf 34638576082975) (lf 1144026463994642508) (lf 34638576082975) (lf 34638576082975)) (node (lf 108203214782563847118798886) (lf 1153003977911222292) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567))) (node (node (node (lf 1646727) (lf 3391859) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 117661971955796) (lf 12550791339) (lf 12550791339)) (node (lf 5302231115) (lf 1022401787740766228) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 140749837647898) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 16912539772) (lf 3288604689) (lf 3288604689)) (node (lf 7583703081) (lf 810742498443296812) (lf 7583703081) (lf 7583703081)) (node (lf 114912791167120) (lf 124806919225392) (lf 114912791167120) (lf 114912791167120)) (node (lf 13872496543863466164312) (lf 8560136023695180660784) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877015) (lf 116557159006292) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 963886874261880886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 7969786150348663422988) (lf 119311441764553) (lf 119311441764553)) (lf 3260687)) (node (node (lf 1335331) (lf 11677859886) (lf 1335331) (lf 1335331)) (node (lf 175926021685296) (lf 116554675732564) (lf 175926021685296) (lf 175926021685296)) (node (lf 62129454243913) (lf 846777894948012052) (lf 62129454243913) (lf 62129454243913)) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 139652339056726) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 124806919012374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1007735) (lf 7969786161343779700768) (lf 1007735) (lf 1007735))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1135001672419639340) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 124808529903696) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153060609606975724) (lf 1153049059767681072) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86871821664394) (lf 1135033558995271782) (lf 86871821664394) (lf 86871821664394)) (node (lf 4094124077) (lf 918836585008037946) (lf 4094124077) (lf 4094124077)) (node (lf 8389353549) (lf 1153049057351761932) (lf 8389353549) (lf 8389353549)) (lf 3244315)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 117655798054998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638003880) (lf 5903651740395191353366) (lf 15638003880) (lf 15638003880)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p30753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427635281150e2513de315826504c61a9427ac4f509ee00a23ffce911e5a168479847138c5618a404a8fea83b31bac32d84a10e2607643ff509b81d612a484c44a5894a0fc42155099811e031a84bc64303ea09d2606c6ed0dd6303284ac5af0c56080c14d50939b620aa4766509182d20772847c16b068d423600a801702fd422e4d281cb152d421e2d486590da6421a844c24d0f870f043e15087841e16fa3e1c65d0dd21f0a842c6b10c7e1be637486f88f6f1edc3d2c8590f49420e1d888f0a10309348194f6d849a3db27e3c27d0c651f0e37c8fc70f851ff642c87fca0ff22043ed83dea0031ba480086f88f4707d43d1507d85f20c4283dc30b0d4920f6188883d10b21eda83cc24906fe40ca3d1c6b70b4e190c16a8247071216d413a883b10da1e8a83bc2f7067d41d63d487c89ef73dec3445073844a336a5f2cbe500ad41c615982b906f141be02b8be5013941b67bc87d29087210c43687faa0d7216441e4759807a21cc3ac80b487a71bcc37a82b907a541a632a85bc8e8f21943a380568f17202c0e887d10f15419e0ae8074a0cb0ad410d5063902a1dbe439876ea0a3059c828485f90f6217c344505583a241543b94bef902e1d9e43a876697cb414c3a24bbd8af215fc2be8bac976f03ec09d4baf976e2ebc5de857b17dd2ebe2ba8577175d2ede6018bb70b022f927ddc15f02811d467dd8750a0c30d0444487bf90da1efa82fc6b710c321b443086888f6721ec3d9481990ca206282ec78320b721cc3ac505983a2415e40c905590ca1e1a829c8750ea141460798074a09f03d403a496f8ea221d43b8496d92da25bc03a504d80ae07e43c78744a09715f4541474980ae1d2440d50498886055c2d0855d09aa411e40c8865100d411602282d08f2321943c84f5f81d601d2348cf5f07bd060e0b580748303060c00e81808a3b0d8481e85728a2b1454348851ca0870fcc1f68512a08301c426f503f86120c1c7fb4ffb8de619a47fd503d8f9a1f74414503b8de61b5c3308726a02f1bbc1de88329fc303cc0ed4849a02e1c9a407c86d101d185e30b86711fc2212281cc7dd0f993f2e3e0884590b22112441c6ef077a3f2a158c2d505611f0e44187c30e1b1bac386868306b940de7bc8876a06b0b4c16450338dde0e947e5503181ee1384817c07305e540b60d181d69fb318f47ec47f7910a1fda2e0c5a90b8140ae07480c6a05310642de50278d260c1c2898405005140962eb8672a04717dc810c23f06a1407e232848ea03b115403a477b90e61dea80dc74900ad40662748526a02f1a641b850158c9e1c2a426c84d0c2d21e637486cd0e1d1cee39d8878a027131c33a501184be18ca807c6930d46145a410c88510411c463758710a01b01b4805c07103a9402632d87108e0f1bd4383500790f221ec3ea48338d9e1c3a39ec73d1065401608581488acf1aec28b45638ac601c42b342ef89e213cc01442eb85de01ac1754215842a0b42801c65d0dd61b3c1e1870c88d711b42358028a0031eac37586cb0caa1c327ffc5ab0cc6109c36d85d29ffb11947ef4ffb878e1c9a7fcc5ab0b5e086a3a0c7411092185a413c73d104d208e43d88229fef11a4233802889bb13744114ff5804a05fa7f9c6a507eb024c1fa811300513fc61cb864905313fbe15a82f09fdb0b743394feb8b5a16bc0144fe98d9a1c2a7f3c6470e093f9643c887b10a53f8e7ae88509fc322144284fdf8c963eb27eec64f1fb71bac3864fd985ba19d27ebc0c304be0f141664fd584be0b327e9c2d70ce91eae7e388828e7f1cfc3d54fd190da210a7e7c24705ae0aba1a5c34b0c2d170620c85c09f9b211442c88109f970bec1ae4fc9849a0bec1b1470b8dd61c2a7e3c88510ed1ea642c87a89f8b0864332821c8e93213c3a44fc387da10aa19cc0390462078c101432f865e1a4c19c4fc181e607727dfc04904660ad410c40a3806a0a2c0514fbd8ece3eee43a87848213042408386a49f730c041b84fb78a5214bc3524fb5806e058c03a453b8b8e113c29d45c98b5617243194fb383c608027d8c04b07e211942144faf8092095412b821a9d3b3ebc74e843d1d4912de25b83f108513ebe22284411d353eb637a82590c653eae3318fa988ca18ca7cec2551f3914ee024853a9f4f012411a80749f4b04140944fa3820a058c094453b843a009c21645378a7614dc3524fa182ce074a7cfc44b0956137a7cec66505953e6e025844f00e93e66756866f1d4d3e5e14582f29f2b00d47c74f938e3e3a0a7c8c5ab0de61b5c3524f8f820a0c940944f8d9f0a02947c5c64b05313e261b3817c9f0f0d3c03885fc9f0b00d4051478f90ea1e3a7c0c0491f013e0e118804903c608727c0c21d002201d23f5c8730fd53dfe22c80749efb21dc3a087c310ba0d7430886888c07180c303868906ba3dee430886d0f8d3de644287c289bb1cec44344d989b201b426e4f7786020cda383c37306ea1a4c31087068fb71cfc3ed4f7582de0d8a7b9c13703393dc63598645071e1be27b7c8870f8b21ec3e24f6d85f20d727b5c6f10e0d212e1a48e8c869721ec4254349869601bc1a44f69860e08727b3c54b0d8e3d9635786e29ec71bb40b783609ec30b5432e83b507be1c347afc7d31ebb22144414f5b8d761c1a0ecc73d1119075e0eb806903b117de034806f05e517d62fa80730bed) (ReplayFast.packedGroup 6 0x36760ca8d9ca28f0ebc8a35155845a406a8a9c3c704be3fec34c8378a2a31d543b5514f85f20df41af514d80d20bc28a5c25f06f1451680d9144a2931b0c3875147826e1b545c24849878e21228a2c81b0ab1450e32483970e0145060858142970b0bdc1a04b81970a13145c0513f83ae0604728513d8c921c0289dc6bf0d4944e60f785b4884f198c36d84270b9544de22d85fea26b07d435b85b4a2670bdc43051318c2a0d8a897c38510d544b632e8710a2571af43804873877e0934439512984aa0b32893c2550c6544960fa8310a2470e2c1f0512186d61a9288fc0830051421e0ac81409f971b4c10790871f960cfa88ec5d50b99446e41886e29c6b06240c68e34a23301cc037856ca22f118c058865f0941445617d835ea227057c0a351118f721a22887c4650b292126334825f10913fce38e87191fe63eb2886c06d03b5442e30a8572a21313bc28b510782ce0d3a882c4050a25440e03484e0a2030c0419950ff86ce060287ec0690ad943ee1bf824906c143e63358632a1ef20c43e350f584b20dc2879c3010d4943c612f83d4a1df09647dc50ed84c643ae13282eea1d3021c7c25009876e4022873c645071a1be2872c2f51f21438e300870aa1c3075c74c50df8baa104c2e550dd8f561be286dc6650b9543661f68428a1af198436b844d08b6172a86ac6610dae174c2e590d3846e17fa868c4ef0a25433e0c48e388177098405d82cca19b102c28943ff8fda1e5c1ff50cb846e0862864c3fd0fd2015a863cf610981431643d86df2187203443350c184be0b4285fc08b018942f611d834ea177042c85cc15d028142de0b5856ca16b1aac2ec86e0a1670b34167825d043942c61148746a15f058c09450ad84be0dc2855c30b003e05f2066c08b019942a60848128a14f1e5c1fe50a58e6a1d6a851c76f0e71426e045902aa0e3022c063506f81d6032a834c6470dfd419607a81d4a0a314b42b550498c8e1252814cda103223632813c10b02813f3e12085fc9f931fec7cbc80f0a493e3e07480ca9f1b0fb42164f878612409a7bac1b702fd3db6016906e8a3b1bbc28e4f61808a428a302c0351f19180e3028602976f1bac7b0488581c2412243dc6d120512126379884890eb08fc7c348738dde3dd2436c6f520e121ae3778f6c90cb00fc5db48638b5241a242ec04920c9216611f905090af05741a3484f8ca63f3a10ac25d042921361dc8fc890671bac4194131806a04c241fc1631f1d20e60778f9686c31bbc1b045b38b4e16ca08dc02f023516f62d485bc83f300c40fc41f7806207da1ffc03307fd0ff601983fc880300cc2004099805a026204dc02d01350276016809c827b00fc09e413b807e04ea09cc03f0271047e017811e816700f405940b7807a02da05ac03d016902e601e80b884270104109421180820842090c02f0241100e0198402823b00bc08e441d8086107220fc043083d106e021841a8843010c210470f8dd61c3a2dfc5a90b7d1e8643d87a0906b21ec41c474b910a1d2a406c885107d2026442880c8f7722143dd4737909e1cda3f2c84f0fc91e4e42787928eab213c3aa47ad909e1eb23afc84f0ebd1fc642788088fdf213c3f847e390ca1f8a3cdc8650f351dce43287728ed321943b447dd90ca1fba3dcc7dd0f711e9e3ee87a6902720d44094781906a1e02423c859109920ee42c8856906321b443547b590da1ed2417c86d10751f463e8882e8fd31f443f4482b8fa2211a40fc7d1103d202e3e8880a8fe71f443f947af90621eba3cec8310f391e5641887948e6b21d439a47e190ea20aa3cbc8750fc11df643a877c8e9b21cc3cb468990c61a223a5c85d0d11015e3a680568e8b1d2c02b47438e8a015a39cc74300ad002e39c800a8e6f1cdc00547358e6a002a3e6c7cd0fba223c7ed50098dd640221aec6ef06b90d8e377836286bf1bbc1af45738dda15ca2dac5a70b6916de2d385b6894b012c2525099808a42627ddc0471f7540ae022902a9f8b01247e240a381de028a7adc6f11eb53f0e0258fc29fe309647f84fd78cd63f5a802c04720093f9e3788fe69f731bd47dc44b7809612da7d9c2311f653e8e01b8fa28a7708dc29d4fa5806e3e927cac1631f29086602482188437012410d421d80920872110c049044110b6025842c8863012c218442b809610aa214c04b085110be025842e8e4f1bcc393421f8092087a100c03904013da60248f6886f31bd41bc47038de21c0a054c0350151029601a80a483db16bc0f643f78b5a0fda097c037025d04ae01b812a825300dc09440c9808a0322066c0450199174e2d585d28287011c0a14145808e05120a4c0470291051e02381468197011406540c5808a0312063c045018d029e01a80a6815700d4055412d806e04b20a0c04702813fe601b81308ba316ac2e845cf8b56173a2e6c5ab0b99172e2d585ca83ff00e40ff42078072081a101c0390405081601c8204881700ec205440980761022207c03b081d103601d840c882300ec20843718dea0dc21b9c6f506e50dd637a837486ef1bd41bb4f718dd23dc2382c6f10e091c0637887008dff1bc437f4d5b808a426a606c6e9181909be0248ff884d709bc1358d5aa147031404690a1811e18ca58fc05702361d9c3a24b059b6a062c7384adb960a0b6416e8ada960b2c7c16a8b04a13f10b42d683f30d49)) (q (ReplayFast.packedGroup 6 0x5120ffc1e303fd41a635d9068a4fb03bc7c245d1846609042e8518f89d2463a93dc30704c60dc2865c5d32196172a93cc64b053d49de0b28fa4a4731aac91c527581da1252939c0f3212149c62748572a2370ec4419911b1111496e3678fdaa45f48bc43342078476081a373c6e713bd48a61ca91c6a27716ac36d8fe6a18b0e548954fe789de44ea4e4d0dd0e1526a60fa911090f716a443d46e793ae27844ec89c9245227947f389e30dce2754363854b218a26a44e8869f1132226c37a85750aee274c4e790ed0c8e3ea24d4d24d0ca215d42bb89d3139e496c3238f5b0dbe0e5c43789a910763fb2862c6c7249a199c33089d1218a27724e4c9d713923f9c4f152558e76472a872d0e71fca3fb27f3c57913b127264e489d713b243942bb8fe7139d43964e48397072a49544d449c9a45227944eb927113aa276427486ed249a2784363854b24e61bec371886f10d21e9441d89c90c12193442f90e513b949ce4ec89d70aea274c2bb86bb1ed6191c4e7527193ae1b9e91489e50b16163c4ec898d0af2278c0eb81cb13c249c493986490dcd49ce4ec89d1099226a417582dd1cfa13643238f5b0aea274a938d22913ca275c4ec858f131a15e44f181d703960e5c1ca89a905d60b741a48e78a09b08b482650c58ca216a42ee90c4a4df05740a3480d901a21da92cc87f107619c2914d22913b148c62f286dea45348c491489e093930dec1cb83951352272416e863d0cea130c26484cb13a2273c323846524b209e404b8494a453193c385922913c6223c3ed88891062222c41d924d24de0dec1cb89a905ba18f41f386750b421b8a937c64f13b617947f6926f0c9226a2937c6c313b2493436f854f1eb6274a7d5c5ab1f5549b61d88fdaa4d748dc36f52698dbe430c2de46e793b249347ad89d313b6153c2f286370dce21bc434906b10761ecc2d985b507f20fec0f789cf24d20b4c33986790ca2130c80f89d0a4d33d6c4e991c9139249347f889cd05f20df42838312a4cf0bac16e8ee0a4cb3f6c306835ca4c71ed44188861062613f437152618dc2497e4188854a4bb1b6c2e54fed8c7a3fb21b0c57106c1496e2f289da86b718441ad885ea4b307d44ed52578e821e7a92ac2eb05ba0d2476d5111a32e0bdc8885253847a081a928c2f70e95493e32783ab233949364ed86ab13c1492e1d29079249341b41ef524785ba0f7a922c24906b9490e1d889caa1d71a8c90b90eb06ed48ce919888aa4830c047bb833102c604aa41ac83510a548fe8c88888a47b17942da923ba46e1b8291cc5e50b6548de41a8868a27341ac89c523582d24192919c83b0ce548c636789caa45f3d74385522d8d660e1437c522b9fc61c2a914c57913ad489e0ca91aaa44b0ab41085223828a043e087810d0d49488604180e51f0a02948cf80c523cb119433591e4a43f1fcc3b1521d84ba085c33282c8a437482c39c52198a0a03ec08f44998c32189424944918932187c248478b81c21e2c2685217860e098c1bb5215886a0fac08e91e307f9484e0b0812a8fcf1e543f352118b76084a907c0e10f0e201c0e884d1030e126c8cf520d82ba0d3611a834ca4171dbc3a681390422061c15180c4a413121c205520781b200b401f80fb240b1d0c901c767023948063108631092947fe192812ca3fb1fcc3bc51fb8a0a0fac1fe47458e8a1ebc1714b5d876a0e9c1d68b5ca09b010401881e1209a084c3a6878d0e72179c0fc51f387fa1fa43ab45fda3e617f28fcc0f709c147de07884dea3eb01cc8f9c06f0ad547c68e284e0a29b01bc8a651ef82ce07728f6c68b0d2e145a8f5c16923c247a603681dca3cf18643128494a3cb192c89351e38fd21db28f0c1690ad5477e7bc91dd8fa60f82826c0310bbe175c82651db88b617f28ecc16b069d475e039806b09bd1d6603f8758a3ab042c7dd51d381da42428e8c43b0e8d473e07b84df239b01cc1785123a246401c8e5c6390d660e2c37c51c98c92471e35e8f6aa38b120c2458632a387090c89b450d8a12143435251c1822202141b58184a37f044435251bd81f604728ddc1e704050cb611e802302120cb410151b9846208628dbc50f025546d62998144a36701ac2fd51b1820a04aa8d7c0fd023946b604280a4a35701e405a809b2353414c3ad51a78236457409d51a589be468e034856aa34303fc0bb813b0ee61dfa8cfc08301ca031a386cf5d1ef21c328cec6ef0d02211c3e4888b0e191a0634086851edf3f6c7b7835ca33708e41015199847608028cbc2f7062146562bf8a3ca327063c0a7918501fe1d743b9813aa03b00ec80e4c01879e030c1e84be198022fac2bc8be09803160c2be8c00a32320c43704b438d6a1adc3558b42a31f1b1c2a58524a31b1d2c433518b81fe04e28c4c0d501a639f28c3c16306460d428c2c07f0169460e07080d71b31374e01780330062374a8c0c2c307a945fe2218d34a2fb058c19b517b85720f528bccd2919b216ec69c51778a0604728bac07100e60d3a8b7c06b22dd45ce035806906a145c60ae834ea2df01a41a74f8d88923e328b6c831111107de0f081f6a2d70a1c10050f186020ddc8788372a2cb09648b29142a2d305947fc516784b20dd28b2c69306ed458e1848376a2c30b4c165515f81da02aa065c0e7019545763b38770a2b702140bf5159811605fa8abc0e50155) (ReplayFast.packedGroup 6 0x4fce11f914d069d45de07e815522ed4fc607793bea7df03d40ee53eda1aa17d29f5c18b263d006e00d840aa7d34edc5408a610b062a2a9f3c0f521214f960b2856c9eff09047bf53e38126024431953e181ea13822e1c09308dd12b62e184ad08554e76078939ca7bf0c0c01453dda76e2a029edc2410bfd46e60f191b8a7b312cc9ebc0eb09b5413e0ad904ea72b4e541fe50f38dea43ca9eac66907961c9a925c37f24954f4e181830508d54f4615993cf81d23d829e6c2dd21ce3f9433a53cb85b219ca9e4c44b0855468e0b081d2859f01b48d142c7859e189c16353c79f721af49e2c6211ed54eee9dd848ea78716b420653c181da4efe0428f84a76f4edc2ba857914d9272635489c8a77b027c12d8094a777192c7c284909d6307d475853b982ee1dec3b252fb81f64bea9dbca970afa298a8dec14d23794ed6095913b025146fe214935f0859044e08991bea76701e49d9529180de4a429d9c0d1013508460f08210a763005c007816508ae01d296ac0d900f64b5404d53af889a01d29d6c5a103a14eae03f9352a75301ec01680e1029e062401f873920361d0c3bd878920a605dc0e8857701354e9e23d9226a74b06649a953a383764ad29d0c44b095e10a25f7c11d17de15629cfc7f300ad4e7624480a4a737406c3c481d0a733167c0e84409a40a1d4c27c809b08e210221a3c16b068d0a861a48ece852f0a5c31082a0a68705a49a153978b7208729cad2830aad4e4e2e3821ca72305ac22d8568a71f03b47c2538d8912136a9c5c4530ac94e2606e847901354e1e03d809aa70b10dc20d5055829e062482a813aa657090c03a52fb829a4cac97d538380f2034405a538182d63e9a9bfc44d08514df60da9220a6f703ec7de5379810603940525377820646d29bac4570ad518160428604a3a3010c8e85373801e005c03a41e783ce0c2a9b8c00d002a01d29b7c10902550c9e19383170d4947560d891d4a6db11f404d536b821e3eea9b4c3ef08154d9e22b84ab0a5a10a29b2c00701354d8e02183eb219104b6096831906521a929b0c3ed1f1a10a49afc6630b994d7619190aea6b7054c8d7535986463e8a044c087011218ca9abc45508194d5615680b283ff08c40ff5353893a02d29a8c195055202ca9a7c195230948160179204a69b00bc0aa844324090e1651489f7070a2a829a5c3eb0b7610720d9c1b3217d4d2614682eaa36f04148db53478d761c0a9a2c0e51f094d0e01a80ed00e912a625484b50c654d0622b84e0a67f10d41f5841b07fa1e5c3f6486b86fa0e9c43551c98d521be2386c3ab04921c325dec6cf07621a447ed4baf8732472215ecbaf177a0af42c38a3a857b2ef453042b385660af4319533d81fa141c90a533b83624502820c523027509e6034904084e709cc3038278a67311542ff505783a2415c2ab53378062054401f844722a94cd607e933382aa140c998c11d17de155a997c4b9213144360b4910d23c14cb625e9070a657457408e532980d201b42b45327811a0acc0644fbd83a23ef408e5325889212f486c4f7f81ee3dfa991c2b70436007c0645321806610fc80d531f80fe02ca6b3c6bd040535966b283d91acd4c7614c829f01de029298dc52319154c6606c809ca62f08fc42b531587b233e2989c08b1fd54a7e94f8a8ea327034c8c95311808a016416882f0997b32f467a830f18d14c3e0698c56a61b19bc6574bf18bba2fc2985c14d25f703ec09c4bc58bae2f12839d2fb20e63322984c30f03ed4c1e072808301894c1601c8035053d4c0e06c807b01314c0667a83dd19bd466e2d7919aa3d301c48f452ff81c6035462b52fd83560b42961c64925861a3c7b5517d869245f41a752fb845a08a465c52f981b2038461e4c1198222a5297bca410bb228fa97ac163069d2f565ea8bdaa5e70ae417852f1802a016405252efa55e3272976c325252d4bae0b192e9847e0d3a973c03d18994b9604180c8a5c7497c3394ccb999633a41138cda999708bc1148ccaa567113495952e198d6148c62e52df8552316a96ec07125b94abe2d592ae98df053c0a98c89250e31ba961c39906924b0a96ec07306a14b6e09d90630aad4b66082812ea58716ac2fa8d05255f4abc95f92c2a5af3e9402d9294a50f056494352d58ea2074294bc5af252d30462d58c10a5a73de43d84c11951e17642f28c10a5a3123c00e80a4995716c465552cf829e04ea966c58b0e614b2e021803f19094b2628389eea58f141c6374bd58b562f5c2ec8bd4a58b1a5434f85ab0b5a1504255842aa58716ac960caa50bb22a7295fc5dd0bca2a6a95ec1cb13414aee2d585f4a5731c7c39852b78b3e167469852b58966467a959c5ab0b5a14b4216489d913a227c03a489b9132226c03a52b1836e060294ac03725294abe2d592ad953e2ab42eb8aa6a34b16442c7845723494aae0b18ff8a55316ac9528a68a54f015c3f48402a54b299c2eb8a64a54715d454352a188a203c424484e099f732f42d88cfaa53f2a442eb8a92a53b05ac03a823f04760a6a94dc0f109b54a663a68738a52f08ec101434784860d1a94ac105010a3faa949c5ab00e201bc2fc529180d60772947c0f709bd4a3632786c31fb51d263a48556a517186431082cca51307ac18551b582be46d2943c10302514a161f6840ca5071f9440d5281846a087293fc10302b2))) (q (q (ReplayFast.packedGroup 6 0x1bc2ff483d8c1a19ca341c63d03ea179491e85b50d0620f2a2bc6370bca19c2a1bc4c70ce14b8e32885e50c6e0fec2638835a47220d4338511da496271a427c5f725d120a61be8a008f53194c3d4883b109e20a47f651118c9a1774a2b41198f8e0464819507d8c6e17949719422a09b1ea441d82af0ce620a6104911c8f730c0ca1b435b8cc21b5c2e642e1874a0df4a4c83df05c2505c17c86ad105104661d2837d29320f7c170904d0d92505c17c86ef0d5a18441ad868922221ef443487b902314136a0b837d05f21ab41d29499222a0f7c3e382e110531ed43df883120fa0466189811920990d8e37788251052218481c861106c55266364837d05f21bbc3eb87d524c61f143089032a4c71ab4931504d8d924f3482690769e2744e43e44de79e26379aa1bc257286d492e16e924aa92f0b741f151dfa3be4452a4ac039006a0a5aa49c6ad07f6508491b9238a92305bc545548f8faa0f7aa46c2090b9911ce2398674a9170dfc4e2548999ee5032899c6c92265521e037806905d10fbe1f7846e9e27140c2838f129bcf378c2808de6a90b058c8d8548384b20c041c98376a9030e4c87750c389ce118c2b950138ca2404a767c20f2185308e2ee867298430f1c12f8374983f0e247674c1b9846306c2ec8c1e891b17946104485890a1234319514b878e452a91ec637247951fe1cb82590c920ddc3498f6aa8fb3c0476883dd1d0951ee3dd8866a8f32ad43648a1aa63b4c74042829ea8ef18dc2f29239106a19caa3ac0ef015551ce30c8625091d46668cc8376a8e3114c20653c5a78a0ddaa37c6530ce53fd60108ff4a8db0f14a22546b80ae202c26845478d8e151c3715469809610940144eb187123ac281ac2092069519e07893bea8cb3ecc16482d104725142a31c4c3092141c616482c70cd641c2863c6270c5618c486354618bee3f82a2fc11302fd507e5008aa3283e286a76bced707b63a22a2ec0f705e5516e76e83d91cfd430e362864d0bba16fc86186e0a8b318f413b54579fda497c9e65455a4be1b7aa29c34f0669514607482f2a89f0edc43c525b8762496aa26c25f078a0de2a25c3b70e21466692b9198a893021405454478d56508487b9114a4833fb43a0c74110a144e62f2863720d61e9441d923904ee11e433c42998bca1aac31b9233251a0b4c4459139053146661809241020a3ddc8cc8332a4830c04920820100de08ec09583328127024c0bf47c1867e0abc3d487c0a88b097c7dc544385b248ca0a1c10302855106358944124be5082a20c5e5275150fe3678f5d1ef23f6c306903296cb1b0c3678b64a87b223c3ed88890f7e0f840a78340a753194c9d4543b8072019401b8063069e0cbaa1cd17d066150de0fd81eca86b18dc2f2906b107648e423b8670a8671b0ca175431a4ae485aa17c5e5285b48fc94652338c9e18dc94685e524654b4e1be81f507064b4c83e542b8c9e0e2416e8bbca12f0e2416a8247212d50a61c489b4a06f0e041269085206e40caa13c3810df221dc7bc83ab0d9e40cc30690dca84b113c214502585b24092a11c6b7284317949e65257803e008c0bf42d785ae091c92b8276a4c34984339541f8c861adc2f293cd246e44d2916d16d25191e9e84b87a71101437686e8fdaa25f48b481b912e87070be41c1924497e317945f853cd8d921b828f8c0f123e13e1e3518f86a72b10fc9ca537b829e4dea5f7c15517dd4d8e21a9362825b058c096531180ba4c4288dc6c322353ef60a98fbc89ef1bd427b509f8096427a3e6c6cf0f9949261be9248a50710e494153cb8c724f329d4c63927951c361bf870ca0ab03fc82a53a581ae4e924e4c6c313914e9e07f93a8a6a3035c9d3522780fe4d42903c0d1244d421e0a792068c27040c843435b8c260d6a340c24323b517f622d85fc8c13182434050958c364252a0cc2fb2831496e327925aa09f011c82753ab81ae4eaa9a9c0d726a54d2e220934aa6c311249b0504182a24102984c225261131be0ab8c6ea64703a499153c782a604728d5c0d1235547ee21c91faa433054490c5211845248428cac579232942d636290b4a0df12cc837520988b24822256c44f09594ef61ca93c6a72711a49de51b782ca46da99cc23d26714cb611b939283ef08940fb52398c6e48e28ffc1b5265946260b191fe90f7195c43d5165872e45928b5c23922d5460e06b918890cb038c8c14863829a2192365c6cb10c52176119885c909b1bbc426413182c204c241fc037107d20e611f8838939b1b9c4e6534581064d12a0ec16123614c9e0749326a50b112494252e581ca4b92a0dc6471eb5436622490d8894b112c2524fc388923f0a7d9c0391f651f361de87cd1105506612483bd06b9505e1be82d9249150561c582d920fe472a9efc30527bd41f6357907ca66305549985249874e4924435512b873244aa5efd3b717bd504e30086071edd504622d856c830708fc0c1540f8cca173a053c40b0042029a941c15107d6148c20092830ab1503642f87bd067d0ca60b18ff906524dba3f3c0f10155100e22085b1014a3e14238826708061f9ca00540b88ae15a2a04c4550bf541be0dd906ea80f008c0a25405807e05443a3540380e601b41795401845216c40f081f8a7ff03a4064932721414ff613082c521414fee07584b327f306d483853f78cd613029fac4550821) (ReplayFast.packedGroup 6 0xdec36483bd05f61a2430888310f7e1ed42a993cd06261b8c1a080fb088e1484998455386f60ef436482fb06a61ab4304943f0d12184441b87d310ce1efc1f083df299a0d040a780df0aa613ec1cf82fb0d920ef430887bf068200fc19f822728263dbca9282670b6e1ce43a2874d0c9e52b43e68251042516de01885b712f51826356837b077a1b2417d8655287e1a247b786110c12219c27384e50f7e4f3419f85d504122c241cc8a87249652b4578842715f11956356837b077a1b2417d943f0d123dbc308860910ce139c27287bf279a0cfc2ea82090caa2c241cc8afb15ae2bc4a56828915f12c265848b4b168a52b41448b488cab0ef417d86c90c221efc19f82091ede492c12487cd0caa196c5e78bc905122c5aa94c54f0231549e1a9839aaa4b1b24a13c2fb077a509a144c6db0cca173213dc27b051218caa91c66b224d4976332925c821b04340a448358bca20d2a46c6610dae5232a90c7b5062151a6a3485d2aa3f1864a8f5159836a4562a8fd1e7092e114426f54b1847e3ed29cfc047008a0702304c3bd05f61b0c37786110c1252c29c2d39f270952e6a5c928caa3b09243e6551b841e1f1c3df833ea1bf117c33890df093d54660ae8144aa2f116426d526b8bca49ac91c50c5872a3ee431090c4a02b1b0c80a44dd89ba3fa2a8ac64f1fd1544e9f18184aa2316ac2fa8d3c9edf0f0432e824d1edd543e2f286c30d5a48faa5cc5e50b4e1b0c37586ad11162224835883129722182a86c0ad05a1542e39386670b293e5e7cb8888a4cb3d747bc92648f870e1c12486450f8554262f28c0eaa0f1ccc81d532384664c8a59bc0e7018d2cbe59b8b2eaa0b289c5a7c381152d2cde5a784c7166d540e36c86a48f3f1c343cf55018d862edaa7fc03b006e379a18dc31b0d4953f63299476828705640a154f78762283aa77c3b529dd5386a7b89ba8233538408c4b9d8e621c0a593c6bd0e05046608c8a3c95ff2bfc593838b173953ee11f9106823304643568a99141e0ec45499433151d53c6a788a96a9ef0e3454b54f58c8e48a2344c6eb0d11509ea0994268a8f13942a386c58dde1f1436254ef8cba3f6a10dc2310435539e327863921b92ede1c48bb6a7bb191ca7b53b787561b0c37582f906fa182493186118f8e1842344c6090d12218481c861191124992304c6110c1140f681e857296a3193c4e44aff87020df45a84add95ba2d441c48afe95bb0e2c1c68adca39b3cc479385051bdd43be27c93e89807114c2b64b938de619a4808454790d2151a5b7c06d2399046608c8b6f15262a04a7a86ad29dd2dbe08c8a9329ce2a0208cd3dd023213e45b78b93276e191c8628a269727300c5c9864721892dbe5498b6f09f243bc9db4b6f95264f745b78c02a9f3498c43e54f78d7a1bfaa7ac4f9276d53c61c589f4a7bb13e437b93dca9971bdc9f454c7a98e0de2362c68510bd0466a7286c529e21ab408c857513e62a1c4dc8683150552662cf8ef482331ccc133857513e62a1c45e88bb2996275ca4f8a25141a0df408c9499299e13944cc858f14e1532e50694cb1505527e3798669224e0e5ca4f54f195022a4c36294f129cf539c4dd94f3a496283aa73c26709ce539aa78c6c529e2539256cc2dd05b22b62a78c6ad0e6653be51389f5141e53bc4dd8683151d53be46088bf0de60e5ca7789d90cd2527c89354efa9962a3aa4fd03f29ad1b16a72949f0aea2a1c2ba873329de1b12a76c3a529da5332a77ca0d24962ebc4dc471d8e3e0702362c5750a9e1ccc32386ad0e6628941ca830129ae1c7437389b90d8a2a1433086d7141a53341d687a910dd53b643887db07c153ae851813aa9a316444c954a7872a5342a4fd49f29d52dbe5b7924b175e2bdaa4fca9321de1cca87bd0f7294d517e9f1949ea1df283c9258baf13751c7635e86f3258643bca4187190e3a0f249f1945ea9d71ccc27c9199144d5396a7294e98aea160451d54e7941e04644fa54e5a9c228f2a71c39721e953862bd8a80a1ef43dca6654df8b0226c2572c57b15c953761bf89baa3332ebc35e8395277a0c047b583c90c424662a6dd2010599494692894cca9b305a40ed549ba822116ca4d5251a4a2219aa6bc3c7215949463649250a31b1bbc17d86c9231a5332a6ac4c91dc551be33085caa24f19249619126a8ab0b64a37441188a61042362c64d0bba1b14a2a42e185b2535208cc37d05c20462a6ac6530ce9534e0e583af07c91a0e1c48682a9a30f1ca2254cf83960ebc1f054cd8d921b8a85bd2dd216d532e16c865320f9532639b876a9efb0b4c14e46e9811202a2301c3810dd20e9417d86d50c063df437c54c784b20e82342c6110d0a0d72a62c16f1519530e1bc837506020e82a60c445273552fe12f83c506e952f6180944ca97715f454654b98dbe13ec91c54b78092012c2e954b58c620a6a611c64d184552ce3be8174963b2bec16a8b1ca9631b2417b92628b7f19342ee86c50b7d4a6612e81eca00f439c80394aa85fb0d041a182fd00824a64109505da0ba0742a57c0fd023552b62ee86c50dc152ae1c69246a18705bc861507b804a009c83d54a98dde0bec83c86d51ef516ce321906b0f4a16cc13b83f9012e12422d9c6430b65529e1d29114a8ab51547f645478d5a151aa52c08f08dd528e00e812aa943038482a549f82260612a4ec0712937)) (q (ReplayFast.packedGroup 6 0x220a566c5d7159953b6227823d0bfd53262988562a9170ec4788547b8cb61c2aa3bc6370bca51da91fc6c3247e4052a3bc67328ee21542808831112551be5128253141930762ee85d71839515e226842ca88f03cc1795443a2a246f2995c459265550fe35786e0a87b152c7b2542785ba2bf2a11c6c30e15506617b86b910bd504e16c824728b14e967ae926d8d9e49b297ec37b28354b6e1db8a32816701e4059525f85164fc291bc453007601140748182a4633bf46ee85051dd5489e1cb8b40a43705847d251a787b63c4289ac0ef05e5447608c8575151943e6a90887c91cb097c87c48298aee2922040c003223a02043578a008103000c88e882914022ac4546800311ca238455183a505f61b24a10944710d205c436284eb0101447688e9134a2c320ec3e4513580062ac455b86a90c0621a4a108aa2a23b2ebc88e400195da00043a4511d80064474558513181f64812303c5d512f5180e1c086068aa71184423435d8a9653320f8c4e90c050206a1188670f7621a43d987c50d921aac91e81f105f6094c1d2837d288e0d7418983410102154a895c6a9299a21a4303c7c50e7640cc30386f8a24f0e04a455115876a510a87ec07f274943de06a9226a1c31bc489350b58c8644d2851c04124353fce37a8ff2a02f1aac91f42e38bb20b8c85a501382a648127e9c2fb2a3642021f7c08f07dd34ee36b946e9803130c24a4bf98b0228e25e7c06d21f92f262f2889324be19442648670969b17945514b35821e05022a3c0fb234d094e2a381190aea094c1c08a8a962f09341ae4afd8c76404a2a3cafd0232094c58b886f1076151c1bd837d29ca191c7b586bd166a2d2c5a38b498ca21324a2b4afd8aea04622a3c6ad09f21b2417d86ef0a8e0464399854f162e15d4129886907022bf42c585631a76217c2728bf895fb0464129854700062bc61c08ab68a8f1ab400186c905f61bbc08c854f162e21a443387c520f215d4129837b06fa151c27c8afd0b16158c78e8d3b06921d2c35e84e50e0219245784afd95fa09445a645478e62046458b88690f8a41e42ba88710fb61bc4a7289b9150e4b0c8f289d705b2534c2c8899884a715d417d86c9074a2c5c43387bb068221c43ed88690f8a153c3568547299e53b487b835d029e094c8d045478d5a151a001c003202d1eb6a3d833e8a431aec5ce42e3a46e0b8a001c8870f8a41e400185210d5626f2290c889110e1f1483c8003106226f4a1089c08007148400186490f5a1a9c7b547ad8a422ebc5a483bd05f64edc3d64b49969222244188a65284229a25d1c37d13dd0c461be83109693148432480031eb52d063248f5a8a432d041c08520968322244188aa10d5650845574b3f84ae086259cc3ed08152ba63e2882315d12c5e356854f29992c260d692fc960f13247e94af9899219d2577c4cb0c7619d2576c15125b50d16020803f068916d635f85130a2e101c2da4ae9a26215ca569c6ef0cba0934423497b8d5e4f32491d23911260fe42a1851291271aac918487b9062184240ec4c909962e8a3d7c6f12a451eb64fd94b913ed1906229851a8b6b049c03a44cd87f2146a171c6ab0c8216d2128c6492255000e00187090e5a0dec29083bd06a621ec1bd83bd05f61b2430887bf0a423dbc001818704a2405c443888f0f8a1f6c441824513c60cfc1ef866b018608248b0425180061eb41bd83bd05f61b2412886111062203c3df852128263dbc40e90170cb6222c443888f10761f143ed9115287a0d0419f83df07c200fc07f8227039e2a2c46c89e311264b3c3bb87750f5e406c17184cd0bde19c2449c2090a96463c37284130b761754a078aa890f70f4441bd08b21c120761bd85210006296a3e6c4470e8d1eb600183530f2b099c1cf46cb8c1615ca2a9d4c92379148636486a9284d000e38487cd04a21cc400183990aa641a429046558aee26e2001c70904a21cc41bd83bd05f61b2430887bf06a60d240019069287e0cfc78887d304120f3c1ef83e105a619543358c01059609541cd465589b218262cf8f1a8b6f177443d42518f9a0dec1de82fb0d9218444188fd10f7e3dbca1f8341067e1f4c1ef83e1029e037c304860d04a23f6c44387c50b6e4452304c655110516de0c480ff03a2089c3c187890ede1d343d6821305c6177436590410dc9154e3e6855300060e644da400380061abc2a989ee8a4326e42bb89b080070dec1de82fb0d92184441887b50d12138c2db86bb00060c4c37181170a86145a001c37b0d920ef417d86890c2220c43df8f6f0aa61f34a1f94cd279a0d0419f87d3088e08a401f81010a4205441ef83e101be1e541cc8003299e04ec44990a28007155c3a4881d0006182447c4795877a0bec1bd943f0fa60f7c1f080df0d9218443df833f106253341a081510d12148401f93cd0452111c7b785530b3a155c3a4881d0006248c304c79d295a084a2dbc37b077a0bec364861110621efc3da8f6f0e120d4c304830d279a0c4c18885b706921b8c1a0833f045207842a587cd0e623c441e8818710c61ddc3ce8795042642d40fc460986f61b241de82fb0d12184441887bf1ede154c30483990f9a2bbc56994cd279a0d0419f94ad0baa14841048aed05122ba23e6c37b2832195681c888f202d18263648b07168253349e68341067e52b42ea852104122cfc1448b388b6f) (ReplayFast.packedGroup 6 0x1a3c7b5837b0b562954311862b0b4a175c32682d713a2200c2fc8fcf046e0b2a401cd3923a632d2269c62900fe104c31180ad0986130421b80d70b5616b4401847108f6102c03684551a1e4d4c3b1880b09a6293c2bf8a5314aa296c2eb92c301563102687c4711a1e061c2d6840b00e201b452d92c30156074c6164d0f8afe293a401c62902da104c31180ad0986130421b80d70c561a84268880320b64eac87e8d0f06f60ddc50f816f149d343e06b807f09a2200c82d880520a6026c9a788070ed218a431180ad09861304af695ef194e30dc6408d0f01da06960ad81a4abdf18a430d95ef092a28d2af7c1872bde03b4af4d5e903a557be05695a7196645dc630928706463292af6c1870c52186c2d6845308161254ab695a70a6249bc652556d81da53623acc0d7015a16ac7e18f8d0936134429e88032b4e1d6269bcd3d2ada34daaf5c05b03b957a601d869f0b5a01c4037805b00d205a49e1840b0b6a1a7c34784070a2e05849b98128891316b42288488abcf011c0859530abcb068c91a55e183461a7c2d6868f2bc2102c28b86290c3605a424a95e381da0752af0c69f0d1e577e2298516abbb17d498655db8d3e16b4347851726ad57663098540abaf05840d19064833f067c0ea51a9a3520262609c52320a9302634a869f17e7011c025854097c32f846098c0917e5241619d8904a23f011488f55d582ca4dd2692c5ab0bea3492ae9c1031fd54bde2d592f6aba3167c51e54a3a9463e128caca950af22aca523d195152e15dc52355cf891e4de42604fbb82063eeaae6c30d250d28ee54585851475572e0b093eeab4b0114ad2553f8b5616b4a9f55c98aae54a42ad55318b5e16b401a9530ab8f08cc15b826eab8b14c42b54d25a55e3492ae1c0790131570615c81b2ab1b099cac655bf88ae15b2adac0fd2b6956f6187811a961b0ec458655bb808208a43a1519b8d421a3cab5833323352c7e07d8b1eab730a2c17541a983523f82adbc083014556d60a9811a96170ec4585531581a6037c6274cf5a62a33d2ad9c5d90bae2ab2ad8c18f188d569ead395af8312062c62255ad8c4618ac2d58f8323360b227f2c6731fca41d2ad5c33b18fd56a61d28a1aab0f16ac2d7823304394116ac380490c4618ac1e290452b0f1a84ac355a798ee065462455a5806e16bc2d6808b020a00a2a62d4c5134d568e63d8c8b0b763212ad0cab52b3f286c0408a32ab3356646935597ab2e32b2acec49b1f8545fe8bf8447088a34c28bfd17f1a71566e21d84391a71566669a85bb19ad565e65085bb1969565628b93c2ab2716ac2d792809a47348c2d88cc2ab23331c2828c62ab1f05ac1a780730ad9561eac3944cab1b08fca2e558b86460d22955c323255556262d88cc6995732ac65a558782f205ec7f54c6798ce339aac2c45b2b05558e1219562ab07090484055698b5e55a2a04c5ab04865022ac0cc2d194609b464f432184020c8414e4c939922324c1368c2aaaff116c840557d846609ba174c06500c20ba2abdc29b073d1226244840aaaf3167c69355778b5616b4299842c99a732e42d88cd2aaeb143cab7507fa0fe4212655ccab193d3eee0dd8fba99c3039403a4c6798ce141467041a5834a076aab9c23704dd46ce2d5806d236555c6358864d21c955be22993c2aadb19bc676556b8b5e0a14ab4c23904014c3665a930d1945001e00393c6a627042c98952dfa5be336aab3cbcf2acb115c26f556388b242027afc4571ebd558608c8a94a98f19148e44373a98e0dcaaafc11912ad22fe1c7889c917722fc46d8579117555762cf859d1ead556e16a82dd12155566a9486e2aaaf13bc2b35555a0d215b2aa9c65b2845554602d805f0ad550b633086d7296d2c165828eaca3231aa431c864f0d864644a1683d724c150b635486c32859464631c86a923224722158c2470561553e36783b120ed55361598f60aa970f741ed8f22a75f012c9d75549a0d2506c35d87172241551e3248f6aaa1b1cc437f540d8412543235cd17323dd0e0e1d583828cb30bdc35c940c855f1964157554586923c42aa1c395288955063da8610aa7f112c216553d8d9a3f6a2e0c6d10b813f4e27286cd0d111b4e3698fd2a84b0e9c77352418c7a4902840c5ab0bf541d631c86f88ba7174c2e683f128490abe1dc9081041e41d41574263860e098c1bc553b8112028aa9cd27d1ae954de718818f1b5d4b6639890688d973d7441084e90d963fa22e0c6570b81458e2748860825f04bc96c9162aa6b1924a99c7310e0950561d69414aa630214014552f8d7a00e401b8334a8a71af40328039006e018ca2943298d7a0cc41948336a9db3ecc2e994ed0b9930262ba8c089f1709641c98f8aaa5b36b4717818f1d19548e31b85e52a4554ae1298a14a2570e04895552589d205bc2b9552385b2194c930506d86fe41e483694cea4d31b1c20c865724d150de3289436aa4318c4247523b9dd616c475a523987f61b0c2f2923b247148b6361922d1125546e2be8a70a4d3176493454778d86193c2f29191210a51dc1eb9432a3231b0c8c8887ca86f1794a1b523fa1a6174a35fc5e5247d1af635e86bea2db000c50c50158d8640548b68892a25b0ec44194f7b94d615d454447ab876a44b235fc6bf27d11c463d58710962706048d6825905392c3e58783bd1625220e37582fb1ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x328c06d88eb2b0232d42d580b9195a10ec02185ad08a2102c23880eb193e08b401d95752b4a32cc6478ca500f6058c7b6809b1f4e05443a98ca12b2e31dc3cd81e104260a8c83741b3996a23ac64f822d0062011401d85ab0b5e32bc22281b32aea32cc3a68ca3261a329407189d10f22501463b81031fd6020cac09281194257340fb49d181c6201caba8cb30b361354238847b26f230b23a6c1b325d632920d9ccb5195e111463081b3185a03744e8874d02aa329491b8cb28e9b23ac64f95c7194207840208cb5045a00c401d85ad0e86414c3b38a55191e4e1c3a691ae94ab571c65080e9008a16bc2d6808b262600a463b80f921460cecae08ca893a306cc65a88eb0c56186c2d5930d2b020a6c58095b316051d3627c8471081d06ce63081b3029605340aa8c771966114cae241b3808a16b42d7803b010600a407c8c61195e32d44758c9f045a1a7c3478a5501c6328cae38ca103c206cc15182b917e2338408d87650e9a48444e88cac99c30c3498b8ca497e332a464f95c71942078407c808301ca318434f86a118ee045419d925f2416329c3b295bc8367571c65080450b5a16bc01d8083005203946308c9f0d3e1a8434780c5037631dc08a925f0366329c19b8ca9061e0cec4f34a55a6f232d44758c9f045a00c4657844514aa406c40d8747100e01142d685af0076020c01480f918c211c45f8956f09f248125f8cc61088a1a7c2d5868f1966145c2cd850309aa2fc42ae4a558d3e1a3c021803f195a31dc4e8c449250a55dc28b48eb994a23ac11d92ed13a232cc6308cb50d3e1a3c28b850325512746022803b0c52186c2d6845302d6102c670849491d7011401d869f0b5a114407593c30816329411d929700ea05ac2da4835aaea16b42058471278613e4616803b106a1dac3aa809d01b6328c42cd237194920d663080450c56186c2d591bd18ee3294abb815f253a3e9cacb89be8fbb090c7da45a5aac63292210c40b0c52186c07a9274817312bc7e140b79a4a16ac2d680b709363f0c05c842127864d5c22885a48ec318dc41a44219a4a10842d5849b1f8617d42d2d2af1a6a12746954571915a235c00188a68843572c07a842089a705342a344218d3e1a3c8488516817316ac24d8fc300761a5434f85ad195a1274657845109124f0c2058c2d09f211c401680d127661d4c3b48819017255d46598439084231dc2a08523280a054453b82230ab2178c8408cb4884302b402381030e2606c430940b989f21a7c3478c610a2e46f463b815f2b8902de69280b7017232b421085ad0892102c238928500961a7c3478caf256632cc22184d30a2e4a542cd8759191d134e314861b0929108665682d78b56067e2558fc28173349405c85ad08a2102c2d58471091203d4af48187235617d40add2af188102e6692815b0c52188c05684c11a4a02e422a85ab0bf602b4311862b048208dc6718cd505960aa44e840b9815a188c31485ab02b6130405c8d2a82b718a42d58fc31f1a16342d684490816186c93a95e8816f02b469286230c5216ac20982d708424aec05b84c11a6a02e652a85a514a502de34f85ad0d1e114407a93c3081611c405b91ab030e02e4a6c85168173058405b85ad08a2102c23891ab030e419205bc48901ea00f4620843b017230cc06a822f016e134c0ad819e89a711449e184f9091230a4aeb8c27034b053489840b781aa11449e184f9091200ec61580b7185206549a7875d0ed21dcc26940b7985601fc06a80f5209e056c61a8fa7047630c461782a903c202dc908879d0ec102e62448c4108a24f0c27c803b0ae230ac03f87dd0172013c05a875d0ed21dcc2698c29008e216461a40b9891203d401d80b9054655f461885bb055a30e40d28c2b0fba02b434a869f0d421a6c2d5868f035a23ac7f08161213915c60d18570817311449e184f9091202b401d8c2b0fba01fc05c875d0ed21dcc2698c29008e1c4c07c8103023a309a3eec0f50332065461c81a5185115c622893c301ea1a7c34781db234605a428b44d3a37a03fc61390412aea30fa210c5ab0b5a32bc22884892786102c6168471005a01e4068809b23561d4c3a7818720b602dc15184212ae632841548fcf194510863b487dd09f232d42698cb32aea31848de8c77194a564c65a843b0826565c210851f24dd134e21d869f0d1e150c28b8ca525da327c11694050c2631da16bc413086e349416b857109a5200e34f85ad0d1e103c321d5df081515c631484130c4602b426184c11a4a186c2d585ad14a629542b88495081628d422a847b0b4a31022b8cd250c52104c31180ad098613042b885ab14aa294c64a8a592812176464e45a58bb229622b8c6290826188c05684c1116a1a7c34793c1252a4b0c52d85710a2e292c2c18a508ae33494af0956e89a718a431180ad0986130406b803d0b56323c26995e718ee294c52a88b5252a54c463080f9029a15c4229956f09f2481411185db0bf232d22b8cc610d3e1a3c28b8cb30a06292a269c0d7098618a430d85ad092a30b4205807908f6026c22987571966202c2cd84d085af18a42098623015a130c26084d305ae15e452742d78c52104c31180ad0986130452784d30b361bb42b885750aee0b5a203c71f0b310b5e31484130c4602b426184c10c3628d45258495080e295c5298a5b258626cc32180970c36) (ReplayFast.packedGroup 6 0x4aec16b821b024602dc2d585af02b601ac07b80eb118a08740ac82a882b702dc16b81570b5a349410d8451081611c434f868f2786145c09185ab0b5e16d461989bf043a088c0ad88c9033e4b147c693012596206cad287e0833f02dc091821b0b5a3494228840b05ae1a3c4df815b0b563e0c82785af043a088c03782210b6a30cc0ab84710d3e4f0c28b803b0206343c0a08077017a026c40b819e937f16d4091815b02b3332c05b812318660b5c0ab85ad1a4a086c228840b08e21a7c34793c30a2e13e401d85ab0b5e00b40ac92c51f1a4c0489887431eda414c133809b276601dc03d89bf1fd604940828205192526fe2d7805d008a080494945b585ae048c2d595870b6a011c0258c091196231c45c95a311d6148c2ed89bf187516d6ac38d25043611449e185ad0816048c01d85b502b626feac380b705ae055c2d68d250436114420584710d3e1a3c9e1851709f2048c2d5802d01b205649628f8d260244c43a18f6d20a6099c04d93b32ad201ec94995a5193a167452a4159816e03640ab8d250076040c0ac8d0f028201dc0c3809b20a61e14467c59d03a123269578ce8918b16ac07b8ce90b3a4a7a0cfc19f17c916d634f85af044641cc2da8202903700b47b6874704ce09b43a98fb3270e324240bc5ab007a23144648c5b0bae233a3f0c02d0e8e3db43a9826704da4ecc7d98c4a881f08bc1158cc925da34120cfcd250b56067c98042a98c56188c16982cb0b5631046128c310552276c4ee85d713bd0b5e16b8d252812340a16bc69f0d1e349410d84512786145c2d6840b08e2048c61f80b701b2205c82982d7005a34e4207930122f233643f095ba902f026c9d9807b18b2569464d47e1987e18ac30d85ab18de417419192ed053e344c6638271137d103e10d8123187e0b5c9808d391a52010c05b80d9005a16b46928451081611c434f868f2786145c01d80490fc2316407595a52b8e326c673807b045e026c94e8753250e103c2da47e181b200b42d585af27661d4c10e840f844608d482e91d085af0b5c692421b82463494314861b0b5a125420584550436103c69c8d27187d103e05b821b1a4a16b430d81230c521254205844908aa10cc20784f910064adc0ab8d310aae205c40d90530fc21fc480e87f101c2290423d8c3b0086304c9874a418b56290451f85d709a9407605b80e11a4a16b430d8629092a102c22a8433081e13e42d58c412146290451f809d0b1255c426a4d31816e055c10d8d250b5a186c0918629092a102c22484550866200c95b85ab0a3e4abc69588eb2146050c520818708321e2a693c47b25ee2912609d2ed1869086e69285ad0c36048c31484950816112422a843300e2017c20784f9100602dc95b803b1a6230f469a8d2702ae00b406c8043043640743a4851f0a46304c643933b0e2540761168cff25da3312609c51f0a46321c0dd8142843704140818c131931048e05b8d250076122410d80cf01c2037c6708ce5008a020c7f581230912201e9578d34824716b49ab95db0482048c80e421b816e349424492b70d3e16ac34792bb22fe086c401851708e24f0c942805f255e34e469a8d2b18e2140c533904b11d61064af384d1193a201c3b4935aa097140c998933501f254c464e4fb594ca412c5504b778376051a442c18b16ed086e96b92bb1a4a122405b821b2362579c94a84f925e211c4604804b009216ac46588c7117245e4acc88eb0bb2175c4424a558b56326c6488c75006208b401f87490a3e148c7c68c9684374aec977821b25da349424492bb016e4adc9578a549a1f011cae94a559a4a12248bf80b7007616bc2d68d3914aa055c02381031f6a00a40418c5a8437349424492bb22fe02dc95b803b0b5616bc2d6905d20aa4abc0238103193a00a40418c5b1a1e3ed4151916b19d2086c96f5055a5de4abc52ac0b71a4a16ac6458a5520aa147c7c652d79a4a122495d917f016e4adc01d869f0b5e16b4347807100de016c034814b2786102c2da851702464b5c101802901064abc64e8fb518b5411e22184d1208e155a98bc18b2755420602e90809827304c643530fa09e310461f8c2f02ae16741168748a5d706243a64c3381be0364619529da5d64a743a190530136167461f5301ab3634a42238d2aa5d7055c0a78c88a53b406c3a1878920a6074404d8c29031230aa949d04f2596316c62c8c4b184a311462a844702ae167411680d92503148c3a45275830e063c85d8c8aa263010c0208cd4a14734d423d8c40a0bb055c681504f806200b46174fb5807a02dc69285ab0316343c0e882a30f061e2482d918509363f0c137901b006233149d58cc284df088c13790729a1f062c82e93ea99c303849874c638b5616bc3a1907319ea21749804beb988631ac6368b77893a1e2a5bac02f0062318a581cbeb0bb22fa2580c1bf0189295664e8d35191623aca5049d196ee175c5ba48eb9a724c6c6954859999a56ac67c4791991610ec64244219416000c51140b79a4a02dc3c8842103ba1a7c347807102d256523c8c4210f2120d6a8d8a7c884316b403684208f2305840ee474d81fe2bb20d9d29303b902de05b8d25189206cca048ca4836701140d9845101d61d343c894b119491e460d9874d08a24f0c34f868f10b2145a3a6c451278603ac24488eb0d3e1a3cac0874d106a145a3a6c489185a)) (q (ReplayFast.packedGroup 6 0x48466883d9199d04862d7916b006a0144067833b198233e40f0823f2ac6058c10980751a42112c2dd8d1881731e7405c83d91982084466840b9999e084465f40b781be4c540708ce50966037c6199315019e020c311862b233e03240df82c92b26337a02ac1872569001e69280b700aa001c61984891035001e05b8d250246090440b815300aa55bc27c85af000e1e4411180b90b6a1d4c3b48121061a080c95d90732b26341205cc223045e08b416b8cde800f090440b8d25024655d440184712ade13e405b80070ec64acc61d4007816e349409195750482001c3b8861b100618a424a881708e255bc27c85ab0172201c07d91bd031e1dac96787550a3e4ecc7c68c3a900f048c9598c8523aa325a3c8c0b71a4a048caba8241000e200c40b8153005e11c4ab784f90086104c3a1843b100e1d8c2da87530ed246f495d8c9d23aa1e422dac0b71a4a048cab784f92aea200c23888170c3618a424a88070ec64ecc95d85b4900f16ac2fa8c408483090405b88171a4a048cab784f908a6122440395772bce55e4464804326b61dac2cf88c4900f349424488070ed6090405b81230b3e321c01f92b32af2231667f80b7102e054c0178d25281234d449088c4900f090440b8d25024655bc27c80b70b3e46f464340079a4a048cab784f9102e02dc3b3935b048255d44018471000e46f440384891192579c2cf8c869193090405b859f1931201e0918c2b23aa30a2120cc110b5617d468280b71a4a048caba880709120154619881702a6200c238956f09f2558c6208763193a001c3c281d124ea0902003d0530ece001c04d48078c364aec40d8d25024655d44018629092a201c49092af1192010c21b8918924301542d585af044608746654919816e205c0a98d25024655bc27c8159034a3274af38c8a9193048c442d2b31a55201e95d88069037015405b80e101be339240bcd25024655d46349409255e31c205cc1231a4a16ac40b80b927f6325a40bd2b318a916d664e8241a7f6316a02acd250246114c30d9575100618a402a8495048203dc2a3c4b309bd090605b824100aa34940919575100611c4ab784f9256616d42a38c25188e1d8e06c935b0eb345449c345479a4a186c0919575100618a402a849508a6560c05b88170482054c07b84712ade13e401d80d30a8e011c0af871300ea03e4111811d240a1dac3aa93b3188210ec61d45b58482349409184530c3655d4401862900aa1254ac180f72ade13e405b803b256647542a38c2518b63154622843b210e08a462893811899151e1208d250246114c30d9575100618a402a84952b0603dc238956f09f202dc06985470b6a46ac24d84de8b6b4b2c6208c3b185210ec0d282292b0e30c22a3c0b701a6054c0178d250246114caba880300aa560c23885ab0b5e063c0c98c290f22322c64193b310ba414cadd8c7a8483186c69281232aea200c3148055092a03dc2388453016e309c26f849b0966310c8d5818f031631748ea8c5e80ab34940919575016e122402a82410b3e31b2120c055016e167c05b8d2509120904670815300aa151c92f85af22d6048cab784f908a6331462b8c99007a4accac195791a6a08b421d8158848302dc0a980550a8e497c0778d250912048cab784f908a655d401d869f0d42011404195c71fd603e408a815f2aee01d48989579044609042da9205086e10ec69a45b5903601562a3925f1a4a12240919575016e00ec34f86a100aa338402280831fd604540af853116ed01562a3925f1a4a12240919575100611c405b81c30b6a31b462f88851886062c464876320b6202c3c181d100aa13443ac849d18d5232605b818b1a4a048caba85ab262e4614ace8c6a910b349409195750b6a48dc63445b58a8e497c69281232ade13e4aba80b700761a7c35085b5008a020c7f580f9022a3ef43f0c15f030e14c40a345b58a8e497c0778d250912048cab784f908a602dc01d85b5030631443e88d25024603bc01d84530306151c92f8c948fa303f40c58fbc8b6b02dc0a98d25024655bc27c8047009623242da80fb1f7a56bcad845b59a4a048caba880308e202dc6428c4518ea10dc442454781de16bc8b58d250912048c2299575016e00ec31186290d421a3c19b85b50fc248dc0c18ce1008e012402584c10a8e23243e88c85188a31e4640849d061e24623e8c0b71a4a048caba880308e255bc27c80fb237a3ef43b5876d031e1e4c3e88c4b189a314c984838d0b11232605b8ce11a4a048cab784f918ae321c0c7937a8a8f18a4311804b0982011c05b81531a4a048caba868f0d420cdc2d59579119233146888c57190e0c3c0c785471242106448c48c98b3e02da3f0c0b70fc2167c46449bf886e406a464cd25091233fa462c43b2035206e0e780b68fc3349405b84890fc2038467f47e19a4a048cab784f90b6a02dc0a985af22d655d465e81210ece1da424484530b5633d442e8cff1f9e02dc6828d25024655d45ba880308e21114add8c63241e4b9a2dacd25024655d40778453007616d4023818318d116d669281232aea317463480b7029e34940919575091231b42cf80ef100611c4229803b246e060c621804b031e31ac21b8bea864316bc665916b20e50b5e315861b0b5e32ec1909296855303a4ae0421b830e42e20cfc74320a64e1a0adc0e927f1056607e92048247) (ReplayFast.packedGroup 6 0x4efc05c800b009e001c1fc869f0d1e42442898211242654fc64a8cfd267a31a2091c00b019e424400383f90d1e1a7c28992c327d102be0058055015e001c1fc86290d3e186c347848f0a36457c96182bc815f002c02a80cf000e0fe4314861b01724b440b0800707f218a4350861b0b5e1a3c05f8129015e45ac198828b091e51d205cc00b019e47ba057d2ff189e035c672400b80aa014c00383f90c52186c0058caf01ae3124026c48f26f1002e0298123191e03fc0d486f700aa033c34f86a10016005c08a804d1946035462480b9015e11643ee8053194902be029800707f232ac05740b98dee12cc8cf92e527d206fc09295ac815f2a0c2bc8a8e809b007400383f90c561a842d7916b0172028c6558ca706ee3ed409283848017014c64780550b5e02fc62480d500fe328c8b580b9193e561c120800700a632b41f58cb5009a01440198ca12b2e078400587350fe61e649a580af0425048e02a8053000e0fe42d585af03f232bc0919531017e01240258c4901aa328c8b580b91956565c4ba412380a607e465780550b5e04140918c4901aa328c8b583548247001c029805503f232bc0828c610a0e03e406791ad08e2013c091921519590d560038c610a0e0fe4347869f0a3602e46558a6483f30154029804f00a2033c2d780d701c6312465180bf2b4a45acae08bf08353015406781a9277e4b0c029800707f21a7c34781f9020a318428d850714d907e602985ab2a6202fc02f8049009625fc624959701aa560c65141a980aa014c00383f90c3616bc34781f906aa02fc62480d5194645ac05c8cab03523dac41c8ca4835302e412081a886ab1a7c02a81f9003a1a8408a8053019e3e149618aa106aa4bb4652435580a6001c1fc85a5195507e60298c8f00aa033c31586a1195e035c0718c491946571c9a295b719424b0c653837703f232a419d835516b506a664795a70b5616bc5658c1903822174acb40bf806a16bc2d6911e80ab02fc06d840300aa0844a9f81a919c631f406d8ce70a46034462780531946033c05b80db000e0fe434f868f0a32319c52f41a980aa100c108953f00a616ac05c81a92b0e53ec63b8cb32b2e32b42918a7683ef141497d41a980aa100c05f80d100a606a4652958701720844a9f84892b9607da244d56925861ccc68441a9994a1224ac38c5103522162108c6950d3e08442a04489ab0e02e4347800707f21a7c0388161258a14648cd953f03ee31fc68184890b6a316c62a852317a9122634f800707f21a3c28c8d030b6a34145ea8489026e06ac55f45b5800e5644282952918e24b842d88bfe83ef1a7c00383f90d1e14642d581f72b221ddc8bc85b51a7107de2d58b6116c607dc6824777800e1414a9492e116d5015605f80d101ba014c0678caf18ae33fc0b38054880702fc20180dd00a632bc06d927319c916d62d88b708807033c84884028913001c1fc8cfa8807115c05f80d100a6033c2a38c4885af18a430d84968423112c96241d58356075a05fc053185a033c0ee8167186902de0b0805583560752029c053019e001c06c80d3016e015497c8c250172571c6208c31024630ec1f585bb017e30a49fd8c2b01fe0624108841f23fa4b3a108c1231876148c61f84b32ac902fe06c8055016e4be405c8c4101a63094ae38c31024630ec2dd8211008a4c4c05f4211800e16ac01c89730b6230ba05fc0d900aa30ac05b80d3184a4be406780bf2ad6015406c80b701a63094ae38c31185e001c97c80b9188216c40918c3b0b7616ac16b8c39031a06ec56340bf9856571c61880b9188218ac3508c3706ee084405f8c3905af0ae483740bf8b560d540c68a2b132616ec05f82d718750846ae38c310172310402285ab042230e41aa818d115628ac4c98feb0b7604fca9f8c3a83f3020c201405581c2015400385af016e45ac66281f90b6234d42d5887519fd07e607085af016e45ac02a8cc519c2571c66b81e1008a00d40418feb01f256dc688804f0912346c0fc878d0f261dac2da8c871a1e56f463645b5809e0144067833b241507e60f0805103f2099c93e4489816e01546708083019e100e15c8b0080ab034c02a80b718a208fc2d7916b0d421a3c41c917c848312ac16b405580aa048e25782d680ab02dc02a80b90d3e186c05b925f0d1e3dac00383f9008a4a5428d86a10b5e45ac19b80832b8e033c0918489080631c412092c88807001c2dd8c6b1986141c2014489800e0fe4347869f0a361a8419b8c651972333c18792c883ef001c1fc8d230b76334a091c5ab17c10156022803501063fac05b95c7017216bc8b5804d019e1a8402a84b301920a8c43681f705ae4e8c07c80070b5631d463c8c7b190a568c0f083eb242228ac091879885af16ac2d693c883ef02dc0418055008a00d47f580f92b8e02e42d7916b009e322c66d8cc91a1e31c4120811b0ed61e4c0fb958d1a09090663885af22d633241878d0510723452108c1b905720312091c007006616ac0f085b10e6a05cc60240b988b2560a02ac0550106033c05c84b3019104861f5841a817302dc0418045006a3fac34f86a10266045415c80b901f202dcae38045009e033c96781390a3e54fc090833b1a3233e4820823f02c63d7c68f412181f233548208ccd19b208fc9d840b9816e0ae4151808301460114ae385af22d601443bb879d0172))) (q (q (ReplayFast.packedGroup 6 0x13fc4a4892511f6192c4bb863f0d2219cc3618aac8d23003448583c3126519ce359800d1216197489790dd127e0dec12c93048be713fc006806100ca252447d82f1007225dc3588793001a242c01a82971f160dec844893e89ff003401b803909fe1af448589770d621f0c49f8f7706f60b541da907e89ff00344858925048e0e2c7b882d50f4e25da27ec2f70fe513ee1d882dd0d22496a244c64f0ce509063278fec834b15fc4b4402b807e0692006c00d10ba090446a86a909fe00ac244892d000624ec41c891b1ee20e3c0fa82f721f1122624482410afa24ba244c4ff0482018c030806500ce122445f883911aa003400188aa891323540158241001a421443e88310dd61b0c27f85a709121aa437184fb10c20bd427e952f0afa247227ec06300ca0d3a27dc063006e00ec03284fd09f60d3c6f144899ee20e3c17b94f885b712244ac402b801a090446a84ff0d52439c44087db10fa20c43df838d0c8a1b0c151802b0f3a24cc1d893cd299a205c80083e1088e055c11782db0be60bf4415803f00ad1e760328063069e003412084ff04ce1bdc384806105ba1cac1798eda89ff090446a86a9001a21d427f879d28ee23da3cec8fb09ff21d400682410dee1c24031803b00ca1cac27f879d0c9625244bb83fb069e3c523cec4ff001a090412a803500720a6c98282d306f625dc84288810fb6205c49944ff84aa003412088d50d521b0c01a80390c9e18e427f829b260a0b4c1bd907521ba21fc41d86730bca0ec449844ff90ea003412088d50d52192ca3b88750482161c4a3424191aa22ec27f879d10362314464824111ee23a427f88fa91d31abc00686c3210650ba464c85d0f3a22ec27f881b118a22ac0068003276e24b2462c00d006a00e448f88ef122e0954325829b0482249416988831229206e3ce84ff001a50ec1ca8399103623ca441c3ab24651e7600684ff11fe00d412a88bb129a192c01c829b1302193c169927906f62ef449b44ff801a220c4c2885d12c2099c27f8943276e1e7449444ff910613fc41c892889ff220c4c2885d12c2099c0318065061a0e241a883a10d5a00343758037007633cc7818ddf126e141427f92509107230c032806311060c341a881f510ba00dc01c803b1d6e374428388b69107169c42e800d118a257c49386b528760e541bd8941049225ac27389350d9e220a462c8c5287623a2462c8c5119223a600686ab0d86244c1d8942f12492326355800d0d860e5449583b1285e24fa462c26710ba00340019527125a0034a29800305ea0eaca5c89329177236c46188d510ea0fec0328063069e003403088c51176099c1798035007200ec75b8d6904da3b4a462c6b5247224ca45dc253292624fc12088fa90eb21740068b6512be256449686ab076250bc4ae486d923e1794492485d806e00ec28a854311aa230c00686ab10ba446c499485da02a003242cc035007635fc7a684791eb120e618094529037000c478481787620f7a403c8030af225a42f289669007100c54a89850af225aa2d2c063006e00ec03385a48807018c01b803b00ce1aec2d2400d880600322d2c5a50a29003e00784968fe7169c82f479d873e50ea3ccc4ef0a351e4e31f863912ed1e4601b803b0a351e360e58e8c8eef00dc01d86bd2a5e16d6351851a880700dc01d851500c6019c20185a58a3614a42b544038d7622ea1c2c68b0d2e146a1bac3af2245076e38f8e48802739246ce8e12801f119426f400d86ea0e141ba8013001e00340c2401386ea018c0098067080616944af893b0ada255c0ed88e90b1e0f2c4a9903b0b22152c4ad842d0b6a253a0edc95700c601840c3895502de076c0e58e508b4b169454a88ab04a6228a2d2c06300ce15b42d245b588323d4a2d2c5a50a9e018c032834f1e3916962ba896a88070dd420185a5128224d44b885b512e219a439987770b1625923bbc9790d6a169c27285812952252c47e846521c116d64a8806300c2019c2b684df155a13241d2871f006e00ec79a8f390a0a37c22d2c3750806169449f8253126516961ba84030232019403385ff06ea100c03180670ada153c01b803b091217946fd85071e95146649b82531285122649882531279100e38f893b125a018c03283a5069e257c032806712ba25642ff85e51e1d0dd620183c704be0dd437b851909121bdc39945198e66454a1bac4030cd20f1c12f8061006a0034009803b00ce14641ba837922a61a8439986fd0b4a2e4c16684b909be124423745a580c201941cb82f28a33097c20183c709121c5c46d851904830e5c12044898cd2018c030806500ce40ec7c0848905a1146633480610022019403382f30bfe0b3416491ff0b960872244c00f22b1100e4b1911d130d0e1649c8963130e094c4a2435580f203448d480b28483095432493048423112459c41f982f20c24a26408d811a18ca0d9cfc5225208620d4d1690d7a4dba091c6f10dea0e7205cc50b0a221a92057d56114c501360268a2080ab28c4027c579144901362ba8a2480170134029800b18ee033c0d9404d8016015400383f90c52186c0268053001631dc06790910016322c0298c7700aa013c067800707f21a7c3478c890422144c280953f27d2321496187e7277e11c463a8bd52b964cf4970404d990e035c0268c448017015405781230fce11c40678f85003a) (ReplayFast.packedGroup 6 0x247600690ea89eb003427a491b801a3fca27bc00d09ed24660069094922f003484e4713801a1c4a1fac00d07e92456006903e922700347c3446b801a11aa488c00d1fed0bbe00682ee921f00347f5490d801a3e9a485c00d1f3500a6006802880eb003403a49098dea0602483c15125010f0e4e682d5136109b66b9826d1d7d0f0658783c307822d62266c69f099a001a481c6f32a05240616793408d6f169c35b82f710bd1c4638890748e03359c38048ffa052066c0c98e1a9137010c44d41a982ca06a247ec47b2ba123ee31b943691cb1aac93443418d920d02471c62f11c5236e31b88da8c4b1bd447245d38c4a174a45bc14d116d048621a812089270c04249409588da0252031c6bd00c523de1c694c68023113400848f581a64faa059c0d1016523ce35e910091e31af487943318d7a0cc219bc6bd066d0cce35e833291df1abc92848eda7c63dd2474c6252a3d238e31090c691b71934812431185f20c4246ac6ab24d51a0e3578682919f1abc89948cd8d5648f2464c6ab2865231635594209187116482848bf80664d8a45dc049262122de07d811a8b13162427c9188915f22ac2e3909e91571af419c48a3850e4fc244dc0e1137d226623c8776912b191c7d548938c32187c26048818a0e03ec0a6921485270a041498875897e12e4319486d873e0e841b583358d7a0cd2430d0592b9121760ab88ce828305740a081470a7e043a42cc497092a1144421c0eb09bd20e6006932a8173059405c81a8833f00b40cf482b831204ea40dc0d30fa11fbe1c5838d1355106e3af87ef016a002420d481787d610d420048078a1e0594601480381b203846be47c3897a467a147c7e7014a0a3c0444551808615442a293848f4f1bd4180913a8f4710648c745bd8d8e194420c85dd0b7a1e76421849e8f27030c33583c521811e4622b91f88eef03649c34729887a11147a146d3805e00b46a446918c6e1b1c2a58bc88c0f1b1c2a588928b4b194441d87fd098e437a19fc8310f7e1b244bd833f0baa5232299c4f302fd1466006869d207e404227fc021004a0612249c6bd07260cc2216d1a71d190bc621f83fc85d3022c0c241af835e42ea16dc03122a903060a8813a812b0984060809480cb132c2638b8280c70e547bb4039852e0a740f28202806b00340239066802314cc8da8025085900360068899002200e44554011807200d4008806300ca0e041d382e928a60d3c17a8b1720722204842877705b50ba64bc8035206e24d201cc839002100de1d694d4806b004441c803712860ba401a803905e20dec1bf829711fd0bc601b8943126e0bc4006890f049a40cc7bc87d307720f7a178c037001a243c16c898085d30044174803728760e4c4c286bd28a61464351879112c10ba600682e8834b186439340618c62124a008c011034a260c2d2897d034a003448880371312472c43f883b275217944c34011801a0184008890c80c313fc03040118b4a1abc4668061006e0034008806505b2243c8e5887d106252b448482191206181c1ad406180ca018c1a8800d00c20bc401b87331db5169601b800d125224044928913124e510448f454f874640ea033cee11ac609c475a4037806e00340318061006a00e40328067287617fc1788351052e153c47e88f711da23ec16c85e51db1153e01b943b00720034030806505e2556c2a789791d62249a2a7c03700ca019c2ff800d00c20bc4a1d955b0a9e018c1a88c1f10d9153e01a80391d6635841388ede806f018c03380370d7a0e642d2856d0d22019403385ff001a0ba446a88991186225446688b70bca0b542a78efa8d23557c4b845f3874a1b4a2e6c3a721263b6a2c3c6ff080719241cd42af8852435201bc587001a004403280670432173401b403b849a0aba01bc403006e0194031835100ce15b4466806700ca17ec78f94ff254900de0068065006e018c1a880670df616942b685f329fe241c48d941712b900de032806306a2161c006801100ce0e5c01d86fb0bfe16942b6821906b600dca7f92a512b900ee032806306a200341cb82e900ce1a442fd8f1f006a00e401d88951ade09b475d403b807200ec7698eaf0b62230a348c065001a004410c858700ce173633086d70bfe173201bc0370076145400694ff120e256448d87a311e919ce35b91248b0f0694471420f841e170227fc2d9119911d61bf951c834b233427f81a5222a230a0d2c4ff034a400c49a41a5834a25e4006806100ca0bc427f803911161e9423a89411fe223f484b8927072a50ea23acaad09fe0b640d28979001a018403282f1007200ec31b888b1076515491d88870f8a1e942d3824d10d62b4c4938587287623f41bd86fd08ea09da31fc2f91edd11d622e80350076125c23a88ae834b069446d45f380ca018c1a880370076379c49d4587801a0184032839905e2525227fc00d00c6018403280671135069600688991146069416c84ff034a18e432780350076400c445883b28c619d227fc4ff0b0e22ba27fc8b7034a1bdc384806300c2019403384ff08e2138439485ff10b216142f98a9489ff13fc0d285a512961a9c35f89468be717944b644ff80c2019c01d80350922137c24d80370a2a150c27c86f70e12018c03287290ad617fc28f84ff1e9a3e7c99f8f5489ff0694031806100ca019c4018807202a25b20d2c1a50be6)) (q (ReplayFast.packedGroup 6 0x320e6418a94929f10f44a74ca582a605347084ca382d608d41a745e18be217a42f08c16994335f4ae18db2813336846ac8079013129060228a40913339646b188991dd5327e0178445005656ec70e4c1f809201d20c9c199183e064c0c88d828037146c320801b00e9327664e8f5908763d4264ec445086e3d5264dcda92356358a64cc3f31a75325e64b80d901c2357264bcd5101ba39f263dcc7b1b3203446a84c95992a326464b4abb8996132455d4c9981ba035c6a04c979aaa03446cf4c9581b203840698d44992739446d081951c3532467068e411b1a4c5c71e467988ae3a0c6ee8da91ac638a445b818f0ed630dc3aa867912b9323e73e8e811c1e11140154c899b66063c7204c87829e36e20f2c6bd066a1a9417781e303ca0b2a642c59f1e7921968c188651b4d320e2ee950899032e942f2881c98ff1674a4c4c7d847208fc19a4c7b81b2034c6a1467988e24eca33bc45b0ad5180633c86010ced31e62cf8ef898ef18e43548fe490373a0c77c859f1b523a0c6ee881b1cb12b5e16e82d915ad02666ac8dcf0132386a007c00f09c131d630e862d0929319e99c83350bea19946334c4d9bca35ac6d58c4d1c5531be6f58e2f1ade31346d64c6d98d23c2a635ce6f1d4e06247204c6987ba3a32633c69908aa52dc49283ed247d05560a9815498cb37246e0818d1be1318e13090a10595318606a8d9e98bf012c224807498bb063c7034c5b81be36f46ea8df31bea053c11588be98b3062c9c14c5781aa036c6a04c55a3524e0a09ec0fb0279314e21d802a87e7436421483f30a35241e01f890698a30114064929905dd313e721818f1b69313603c809882ab05540a68e169897053c0ab8dba989337f461b8e42988f3ab41ee8f32988b0b0c8dc4c4382be051261fc51b07da249261dcdcd0056386261cc579151930de2b5856d0a3e13e461ac86322ba46f2619c033219130c60b480e703b930be21e83eb129d30b624e93ab243e0482615cc2b045e089c7634c2b9d8208a476c4c299d92089c76d4c27a3c6205a612c15f12592fb6ab08bec974b2ab426584c91749307e7028e49031e364a0cccc1f033206340cb8d84983f004c0c581891b11304e4c781cb13e90266a2180989807141c23e8a3697ff1bfc32482f297e32fc423d84771aed2fc67a4847d1af909b60d6872684d736a424e8ef280cf019c135826c8dcb2ebc3724beb80062ac2372cb7d142a27045498aad00061b24558907920da1f1c4d0880f1062163c2c88a79150e295c2a5918f0f461b942098aa50baa34ea3a0c6ef049a194c3a082e097cb33743a04bd581022ad25bec301145a0c045f28a1d140628bc51386c916fa28c45098baf135e2f5416e886f10ce21c441d8f5d0fb6509c7ee94d3143e53445194bd58602280c5ea8a2e97cb0c045018a2f16fa28c450986930c8e2ebc7b589af06f60b741ef87d710622f564628a28979310140144b7d8602013c5134a1394260c045be8a03076228cc2c88a1f145a289c2c78a23145e2e6e3488a28970715e45064b7f874a285a509cb7d16fe0e945094b81874a0e9c4e54a138b22281c50b8a150b1e282c5078691142124be5038a0f142a282c5068a13099224ba4e7c577139d2dfe1d283ab14350efe5bf83bf0776272a5bfc98d077226425becb7d07520e944c84b7d8602264c1d78a0296ef0c647d14b7582de20847bc910b1ec51ade89686cf0d6e221a006c00d0c492dc60b380f510711466350851886371af418d4b6b8aee4eca5b2c66521c12d8e082915a96c311448fc455b81fe110c3a695290ab52d6e31486230981107624e90fd243e1072048c08b01220b325acc0f108a24e3259fc15720ad2ce6206840b09f211c43b14b0f856e4ffa580c1690ac92ba61f08ad3829e055c2934acb8daa286a4c1c66b1305261e00f898683d707ac10e43bd940a29241de8a1c957f3a6c23e8d5494db186c37f4a5580e204a43204a4181d201d24eec99b137f289c0b78a8093133a3478e85a11e35261e00e830a930b012411b80749307030c85949818996131452b497f952628f42638a5092fb0874168497b80da01cc176497980ca2e045cd406580ca2dfc2648b7c92ef3964737866f1ce125d6061928a92e70094013830a92e34dc49b9818485830b046ad863292db1af41808395278925ae361943e92d30c0c1004967a00a38e24b2c1d71c911966273865892c72ba43de49618d7a0e545ce495f8d4a144c1fc80068d5b1ab4aac44738c9e092416e83ab06fe1c343cf919d10a211ca4aec0712205256e72084791a9d256611e82430669255e17c87f28c83190428b4955837a184a4a9c255167d156e0a8855b20c603021aac19906a92546a1a888a929f4e2423c91f2929b03fc0ca81769297045c28b494982ca143c9c54947835a3f824a2c2390661250e22584af27ad25062968592927f22344199149142d1a1e343835e8f3f092432782dd0f3e516249ed4b30eb524ee0f788cc927309341c0865305b218e482687c910fe2c5c49bc67d20e917162e28f828aa71bb42a947dd808a03943ee4935805a00c416e8272926703fc0cb81749263087c1108073004e10aa497c6d10832195c23184e91f92127a006c00d208924b600693ae92570034a344929801a527a493c00d27a5249600693de830700340c14921801a3dfa48fc00d21d9) (q (ReplayFast.packedGroup 6 0x243a2e4cd110b92332a58fccbf18c22af401f8b1e989b05948d84c3b958e1722602c07300de15a2002c0050ac51c5686b87151a75003e007849097970a347e34bc1946a344248cc39d12323f7a493c9271a4d00ee01d80b8977734c469040a58de616ac36b8f9100770c746934005800a199c01d80a50d1e186c3148007256613341fc95d52b9d029616786670de61ccc35d86491ed602241418fa901490a4e0c681911c1500ee00285910e2e1c7c8f586f30e661aec91392c3175e19247b5818126d60dec5ad8d270526119468c91e508ae33f425993ed1a76004c563803b19ce3a2a5adc16b25ba15aa149ccdf0525238e4ca89990aee266a149c901000a164439986bb0de61c5c961936b244e06043248f6b0e3e47ac27c8267052609f443a8c9500262b246264293920200142c887330d761bcc38b92c326d619247b58baf244e0b3c38f91eb0cce13e41498d1305361ebc12d825711c6012c10882ef0a350a4e1bd818105260ce4009912926be00ec5648ccc965f4acc5ad4ac9932a132c4cd4abb9332266c2bc89a493a323f46b2481d946a2aec7434373866a0dca2d8ca350b611c4e8ea8fbb0e250dce1b9839c8b6334d40058c3d198a323c2d84005800a2d04399471586b610a401382188bdf28d466c892e8bc330146408cd913a1133e40e8bcb103a131c5dd44859e120f7476c43f3879205fa1f7d3bb014903262f285dd178100163798717000a14440b280c902520424961873281932ebc3994005859e559438d84f90de63374064828b052a0a0c1488089014a11c4242859519be374c0c383f1085e17bc1f787330d762ebc28d909109e6310c1a485e1056e34c466d8b2f099e30ec0028ac887df032414a8cdd0e361c5c1f7873287e3435c1f843ef8d76489c6a142b7990e3292064c7330d76032486b83f321a90a061f7871c81931c5c38d8cdd0e661aec91386491a8635041679091175e559437982b70502114c286856b00de46ec064871d0b290a0632486bb19ba1c6c37984910a3613c42ca871d050203263248d130536438412d80c8856f1ccc35d92270c9235045d7828504fa165469285fd0e2e1c6c66e8d43059e424438f85430e3a0adc05e8c5108a648dc38a84051a6224bc66b8d6d1cba2ce46f44cd79d2e335c70c4c518b6a314428d4d438de6517a6a0c6bb19ba1c5c379815f244528d64bf8981099228d2698d2bf255900ee4c68993133e00ec4c84c539856314a140c281294a18ca284c4530a1110be226842e9a5314342484d2782ca42a2692d14d16de15aa691c485070934866738d1f8bea3b622e4cce71db10fc6379835b1a760fc42e44d1b87b63c3268cc64b0929333666c8e8707b6333268ac52d1a75344e30f94b48b5b0eb476845098a1216b42054ba5974a2a521fbc02905de0fda688cd111d0d3016641848d0bca17742bc8c049a233c341ec8f04800b167c002478782be4cea002c1531f7a00143c34cd58766072c73d4c1d99aa375a60cc63924b2343a246cc1d091a30620acc15302b1343e35990749a07010c020803d1b4533fe0a788be99a3080c8dd8cd098a7325c6294ce19906072c563408da65e0234063489b99e6226c79d83db1ded325e64b8ce08bdf177c2f78f4f086a3d1a2a3c0cf0a8e31ea67ec52d059e3e7a67dc9010b161362652cca51b8d33e667c818d0312389267cce530322380267ac043007e38ea679c71d00262b1a673c3db1e1d337e22d85ff27da01bc60b4c99a1ae3262667d1d728b933262fb8cde91371c74009889a8bc317d42f0471587f2001c379936919921c5431945e1999e178476c4ce5991e053c711866f1c59338e2d595dc992f037c64b4ce1992e038c06d8d5499bf0b3c817856a99570dbc352400f88ae003a62dccab2b0226f2568ce970cde3a4a566cad915ae0b6416e857715a12b2662d8dda958f2b3456485dd158d305e22690508e5338fc0c88f3a8bdf10dc39445df8bce17bc2ef8c1699bb1a3c2664cdb9dee3d3c6fb8e6d1d4a037c6678043194a056266ccf0d1c560cec7624cd7867639d20c9d3070b224b92009c19300252b362f28acc8b6b1a4c2da4ccd9be24bec7194cc78c425482647c14f1c55243e08a890e8b5b16b483d497b92f6521c2b54b2f9dd23bc46ed933d1cad2ae616e8ab8957b383c3378e1895773c141ee8ed491372aec55e8b2f152a1a0c55c478781c207443c387890e8e226c3944865807e331a0cdc0df10c9066633490b28027004c0cc8d8f033637fa267c0e3099d31866668dc8958b31844324ac1952a2b043638a9511aa2b12629cc53191d33561ed8de0990f054c6434c5398763a7c70a8dc918a63a9238ac7150a1930ee3378c3a98c3038c6304ccf845e08ac6678eb899a71c7c742400980661d1c3a9847d26da00248644c3b987610dc7504cd18b5e1a92667c33918552af655e84cb1589327e0708445193e00ac3b3935b1c0133366e2866f1b99332e73c866f1d150fc61f884288b63001c23e80310b6211049534cc992e6102a663c0430082387a661c477177533060709398997f130c74e8445086e4d847504cbd84be0f1c1684cbb9d0636a40c78e2899733a0c0c48e2899671d8c6af48ff91fe36c474c818f1c7132b60d885409953097412a8200994f38240c88e64991f37147398e810452323a267c4cf01c2320c7404c819902) (ReplayFast.packedGroup 6 0x2eea647ce431c5219bc7204c879d8616ec7794ac584ae0a6a0cdc19b158931ae2668c6b190e3bfc6ee8ec302a608a464f4c878cde311a640c05d122131b607a80ed23cd317619d8f10903b2074636818b18b931b66ca81891b1531ae7538f2d07ba3be2630c1951cc1050e0a1856298a7313c1ad8d30980b0ae47c74b0f98da3b6a0a1c14312b700142f0d347147509b62668977031231ac2fc866f1c85050e002826d02ca256c0a18c0526523fe415e825105e50fc63188e511c36065c74c42d185263a5c70c81971ca1050e4ad826d05a205942b5900d182e55440a18511120200143798cc91a4a0a3433486ff0b2a0fc4048872300260a02168c95b120209b42c881650ad6435c33b91f5059e144400286f3199234948c3828d27aa19a41e586ff0d2a49fc84882d1161e178478f4bff8a2200ea4adc005120209b40b2867712ee158c51d85110dfe19245ff8143059e150ca6c895b09992ffe51d826d0ac6144400286ff0c9205942b590d712022ffc0d5915702ca19dc2668c3b23ea461c61f4c4397e2167c96a4c3f91fa34c478c4bff84da158c002927f120247d41678bfe9877358c6bf866f1af92ffe4ac851117fd30762cf939a97ff1bcc01d90910e4607025e0c6952a1518c63188e6903223832318c18d219d0fc633391f5059e1bcc66492f3051a542c34a863085a347d46648d25051a09f433483cb05a20fc40e0821d02be501a597c99d1592268c2f28f58963f34c47ac4ad195a2377240dc159183909b613685628c6312e4aa6426da3ea0b3c002826d14761aec5ff426d8ac624040028a3b0d761bfc30c826d059e47d466f8631099a1a5c36b8723003605ac5dd463194761aec00286ff0c321c9c136864909f2240466f8977099a206c2ca8b1f2226435c226889322ae238c69881891a9a23f43184b1f800a28ec48084f90d761bfc324861904da1c9c66f881b12ee133416785430ad6057c4adc0ab11c606240e58a9514e628f454786c712b6235240dd3d5037e2b3440d426da3c20b3c229838504da5362568cdfd0cde37e255ec28b28e9249e64989271b2e063c70649d1a4763bfa4b4c66921c118c6318897692b316ac8ed8d36924f062c0c48d8c91370bac7fd839e903b38546cf81951c9516c61d0839f11e20c042d585b08c63062471f45f9997239622d8cd3712b217e2286d4c3073d13367cc8e8288d7488c0e0431999ba34a2007c5e5134500162b1800f2baa003c0b28677103a075c28880050de61c7c38b8733059e47d4664856b21ae11ac7ad861b0172349c18c941b015634444e88cca88d71bcc01d91871136338a048cb2f0982249c05c408f91e2349a007c563011e1c5c007881d000a1bcc0c08091094e1ccc1678cfb277e506c323849706d633742864091811e003c40e87170e3e00143998cc90121044e0458b2f27c502468fa86bb211a495c7fa86670de63374089817f22b211ac04884c10432113466f91be85270a4c73381891c6d07960f282b79d2638540cb8e4a83cb2af40f2866f15a2065c72741e59cf6065c722408f8ac6023c22b800f096612ac40e81d70e3e0014664856b02be05ac66f80131a7633cc61d8e8a811f47d48ec8cdf001e1ccc40e8cdd2226001466482cf03ae1c5c38f86670de625a40f284bd1a7613349a284b9056e337466487330dfa189443a839b057e0c340478c2b177616c20f2ccdd0d760b34163928b1faa18c4130825d00923d6c1cd93f705de30fc0f249698e661c7c33386f312d212f47b08d3b0c8e2b346988d1e92d3075c009898d1336170c16c859f1cf120762c8800e8e27119482440618c420182369d56f18a117be2cf94c08b873a1c68d8ed48b63325c3698b1e801f158c00780050e3e16541678f85003a4efc9a29091188607020a2d24b1321003e2ca8145001e09be28795d50921003e0a2800f059e559435e86f30e66191c248849508a61014234856b00b624942e14145828a09ba004c14f001109be8fa8901000a47ac66491d91039051600786bd12d2059433b832b06460b3c848831d23ea24b4092850b120213e400286f3199217bc38c83cb028a1a94137930d259616c22f7c00f0d7a25a40b2867706460b3c18e856b00be47d44968d3b024a142c48086f30a861c5c35285af0e2608742f749698e3e003c8f591f5120200146648cdf23b21af451a8c99011f2eec743400f801e143caea8491011d226e6708d04811f2404007850b0a22059409481071f221bcc38b86771a4e28d46988d34801f023c00286f30e661aeca0d8647059e0e6c007956508a612542b5805b122a170e38b8968899b34c42e44281934a266c2c28994811f0b3c8488b5b0e3e24045e087330d76133416790910e361c5c38f80050de60e6c37e85c308a614342b5836b06d2057c319889b011e0a04063489b800a0e6c38b87330d761334379871f0e360b3c84886fd0b861434183836921b2332444d85fd059a432a2e1c4cd0b6a146c27885950b86098c1bc939f04ca0bba2e1c36d0b8618ca44dc00507361ccc35d84cd059e42445ad8cc90e2e1c7c8fa890109f21bcc22990d90a1a15ac69d836b1ed2057c44d8c5298a3186c314848e865f0cbc1994bc98fde27141c489fe948f0b744c5491192222f241fb4969899a34a2197c969065d28ee5238a3b15010fce379811307e6517a487c6a10d3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c7e7429f870a158a142c39f073a0a4419a40e381ae038c6d4426f85823d820bfc17f02d60cca0bfc333217a0cda089c1130d760e72089c587073902f61428c7a803f054c0a78dbe800b1bcc00f80bd000a044c8db8165020a04a404282cf2aa257541f793bf252a51cc30f832f2902544a089c005017a05941378569281617f2002c01f000a0b3c8d64005803e02f40b291b11202007c05e810502ca001460b91590b22199c08286f31126044c0bf4005800a0a7c95986430b5634c469e429f853e1b5c2fa829f0dae256c00f80bd10360594082812926b224040028623073228ea14fc0bd0a161bcc28886a5007602f428585111202007c0b280050de60b3c8fa856b0cee165486b81b703464f5439386190c4e0c7c14f82ed099a2b3463c8c831dfd0c7e18f8cd0890b11ec23b8d52832754dc74840bd803e00143798499017a06d49fd91f52442064c5e040bd99be02f2197c64b11d9052e0cd84cd15a217249bd8c8e817b052c24c801f0ac633742f0910f017a115c8fb86671092519a05ec0bd0e4a052c2f0910f0ac600148348cdd23ea0b3c00f91d50b2a43fc260844d182e47840b5884905e60cbc24284cd0b923c6c2cf8ab89093192c7d68180817b158c2f080050296007c8ea8543207602f41fc845323c223fc5638ac11d5a167c7ac464188a608449b484c08297007c00281b7234a158c2f080bd000a114c2b5816b2076052a2f0c01f059e46b424cc01f09324fec2f08005036a1244229808b0ac60b3c8fa910f0ad641a40628d1902d6060492b8849040221b22fec45309211266002801f0bc2158c2fe910f0c8206047fa886508ae15ac0b590691036475455d88ff06ce0f1c692849891d3313c75648658cce1bcc260945720761b5c1b783188c8316542fec5e1000a007c2c881b720760b3c47487270d161a5c2b185fd0c8215ac0b5814a8c87116c9f645e1803e17849588005003e178451d856309fe1aec37f86190c861c9a40dc1a32219200e71481911dcd1c566ac847b1d4d19e63918caa8bc3007c33c80050ac63fd438a83670bc11c56a85868b0c871a5c32183848cf3007c00281b70cf22d6c8628a3a8cf3001400f81b72076068c48085fd0ac628ec35d91430c47332461d8c3f099917262668c4f197619bc235454781a603646a344999e1631a465d448b82f60c1c0144485899a31e456e8f0a88d7322475344679346265c4c882531325066681d819887ef19bc7a443058516226a14ec4910c8e1254233840c84ab449c4d7838d1461050e6bf8ead1bfa2ce4738401f803e158a08ac14d1c5d026623293f68123321c77f401f8286007c2ca86670de60954391955101320594aea850f0a22305c0488c512442124204cd551059e050c00f859508ca199c37983f708ae33f42b5815f01324a842458cdd0b6a0c14279811481330fdc22b856b02be050c00f85950966554412a87230de6126423583f708ae050c00f85950966443414e86f304aa1c8caa8856b02be1264242830d19fa05ac0028679013254b452340998ad6057c88691f50b2a1194333800520d213e437982670c9602643198cdf21aa2aec7d78c5289331a3c350869f122d12160a1801f0b2a1bcc23583f708ae15ac0b5815f0286007c2ca84b3221a47d42328667000a41a4242952d131e26941c58f0a890b24641d043f787ee050c00f859508ca199c002825523ea064c26082cf184a4434493801f028600148348aba83271bcc910819305722562235cd2523ca33221fbc01f221a47d416781430b2a119400290691a320bcc8898cdf04da2aea182d1f1011243a412b83f6853b151c142c0df18ad020e02292210106243a12ac143003e00148349113221a0fc455d40bda8e60e14393401f803e02f41e58d24817b47d4002903b0bfa02f40b2834f029734c478f40bd8286001481d85fd003e0b3c27c84710de642446928cc9029619a412a84990d2a348a00fc01f234a47d400280bd02ca15ac33b90d71a620a140d6834f090a1332142c0bd02ca15ac86b91a51a62007c33b91f5059e42441a785c8817b00148fa91a5003e164427c80bd035a06f41e5828519be1c52142d1f50bfa087c63540bd803e47d4002903b0bfa02f433490b3035634c46238efe817b001481d846a814b192c14e401fa34a47d40a186f3017a143c288850b18a2331ca398491014a00ec391828501460a2c00f808312fa25ea142c6f3017a14440a191a50a1e314401d8723000a142c05281650cee47d41679091230e2eec26640bda3ea050c0029069060a1a6405e8d2522a60e7c1ce828523b20cd224ccd3106e735fc6fe8ead0ec639c205ec143060a1b5c2c8842f0e461c8434b86992aa247d40029069093242cc0dd80bd022a244412e82c91f06328c1b94499860a1b5c391846ba3ea087c00285fd234a25dc0a18591085e0b3c27c84712122133464e846b032630ec3b18d311bf911ae2fe84cd12ee47d427c81c10336340c0af834f1856206a182d1a52aa247d42c88005028641a437993d5029606fc1e48d25073e0e744ac93930d7a337c38a842f043e1ee41778911060a1a920a5d1eb0286001481d85fd0b2210bc39393d5234a47d42388d25193a13344bb8c9308d6052c0af816b0382064c10f880318762194615819e88d71af431186f30ad6114c24c819308d5324e2fe91f5211e) (ReplayFast.packedGroup 6 0x3ffa05ec1d709de158422b80bd254247dc28d84270d1a34c49108ead189e312205ec1d708e213e422b84ff06e634c421384df11c245bc05e41b9814200ac9f480bf8de2115c05f81650ada04962978bfe817f115c0eb80bf09de158483486bb09b24d0428d806b01d6102c2ff8ff5084e34c45828c48817f075cab3949b084e045469884b311d100ae05081d700561cc439992c30526337495c858b0a6202fc0dc9276817f337400383f90b5617d4314862b0d42186c1bc839b024a0c8c19582bd002602fc470885918b628d46708728857b16ac2fa8ac71a090a4e015873325861cc405081d70b5617d45e7858b2ace1b4c67180ab03cb338415e402b8e62337c39880a1122e075c2da891b0e3e34542c5856109de13e436c86f30df600ec142851b1f862cd40f28cf90526037c117866f0bbe319467a802b02b2381a046c1d70df61ccc14286fd0119246e39886d90b6a02840eb86fb0e661bf438f858b0a520a14046cbcf0de6532438d808d002524664d189a71326000c4c84917922e13bc2da80a103ae1cc437d86d9050a162c39886d90de61584470871f166a004a48bd2cd2acd16d605085b5122d189e31380b88b6b13bc2a187310df61bcc36c8903007616d41fc89a3133a23543648990922f028408a47118c9e1c42313c6930c4d122e0bc848a915308cc7f744738c7611ca415c14f105504f60a6813c90930584af147d182a6312a3b1c65320991a761b7891a8003054400046418dea55220cfc0d9033d178636d892a885b2f342638bbe870b39dc710818f1b490c561368640850b22840c041b9872a06020cdc3a925b504564cb80a7933215d44cd40a18142562c05080a709de337408a8cdd0142061c1a4830d0d7a0c5428f85311f6e31cc2698c8c822b1bec3988903062a0d22053d58f01431d8c08a82850a5e1d8c05085110a1e21941c28a3b0de2187401d40a1822a474c05088650fa21d8c2af856109f2061c053869d030e10b46f581b9186e38ba053c0a110ca1f443b1855f0a86029c0c384f90d3a066c27785f50bfe163c36d82370b623e742f040a78fa21d8c2af84ef09f2219408a80a120d21aec37f851b052a029c035913703350a162af82848ec72f3c8488865022a1d8ca4d8609899a182405747d1822a1d8e22b82858b1a47da0a1c16522d20e64a514115828628ec08a828510ca1444378861d122119062668977187633946218f1a857b34d447e8c40850b050c15e8285022a1874378852f03510a1608a81652822050c45482850b563414317d2a929d24a7a30ec68f14d90a1637881a88287050c08a81650922114c287856c82871d8c14281150286143c39982d70a2234344884285822a115c9f241dd8c3a18b424b414388ae1bc49f285110a1e41a416b88a9007504560a18865050a04542af93e10ac2077403580e71476157c2b084ef030e1aec37f851b226e1864108864115a228d461b852f0a62172c6988e3e822b050c432828509f20284238862f212201ac067913712ee30ec568807b01361d4c3b491af034e0452317d3e70287163c2c680a1050a157c432862f028628d43e881bf0b851f4605082850abe2194317814309de28ec35d851b0816008437f8649027e1f441e289188fa313e408983cf18ce066a0a1c4ef09f211c42489069080a13fc78d866f028615a42fa86db0b6118be2c780a110ca0a1431787638b1a1362317c4f9030e150c23884ff0c5e126c3e880c30bc310b416c83a30bc2276a317c4ff11c214c405e44ff9d06358c6ee87631cb10a169f4884910ca0a74248949b0c460fda0f6c0f509bd04fe29881c0814306d409f886509fe028435d90690dfe0a54a2440a18b1a13fc042813f0abe15848fb80a1020a46dc7d28511030a0e4c054814b8a5e0e12050c4ff1476474c09f855f09fe47dc27f8085238204fc2af856109de13e443291d50a5e14b42d8828505220a0c050817903da052a27fc58d10ca18bc09f86bb0dfe186c37884ff122314bc01d44ff827e157c432862f20d21aec277851b0816136437f86490c32245c27f83671faa2b3233bcd31189118be09f856109de219429786771f4a1444684862e8cef068c8ea84f9017a3b6a09fcc4d10ca2f3c48893e90cee526c012813f212251c44248ad10296141c1fb49118b1a4fa40d1956710ca0a745f881870a5a06dc216891092332b3448bca351df1244677c826b1935243e2168eda91db171c49848e181d65592454c6d90e611bee37d873291431bd489048658b1e1cc2424c58d2acd0fde7a683f71dd5206e03f894c8fa336b48d58d6e8eb336848d58d588d3b3be472c8e831bba31e407e80e11f7919de04293bf072e061205ec0bd05ba31ba0a5c4cd0c12052a0cdc4cd12ee066c5688f1b1b5a167c3e8464381ba1d62317c32b007623c430e862f2af5189e34e86a100750a76229829d0821188e5688c03187507b64c2913703da32021e0c8e11142000c45443b98782188c5d083b916f1188e1e08b20863f15c447340c981920c7a2fecfdd1fc61222164c6190c420b22242c485157d17864f0922d13c915a6325849124024ce414d450b891e263224cc2d905ba2b52173c2e705ca01d2247c98f282e264a22dc9a5134e268c1f7c63916a10e16628803b0c3a18b42474335a45619d2197c6370c7a26f218fcbc517850bb607a95648583)) (q (ReplayFast.packedGroup 6 0x71e4c08a4282b72a640a1ca0f0006289a09fc3c305aa1952092cbc7098a2f4208ad195151103a6003847d08ee30f2064c6c307560be443d8f648153061c49384b30b31023618581c7158901967018d91031e391a01dc007088210d4695401f874e2c5a007c00f003e16ac00383f9007649cc16080650b1e314455e808d196a1214064408d800e0fe462885ab03c9019639883f68077003c22b928f0b16003c22b928f23f2007c314803b096a1cc4aaa403b8e5e0fda00fc00f07a6007c3788065011a157c27785610d7649cc05486ff03ba186430f86490a6214bc296858d084e1304175803b050a34c433b82b905a102a69668064811b01942c58065003e1bc41e9800f0a861cc409284ff051647942088bf1149228fc80a8a4480cb007c37883d3001e14a4298852f00ca163c046855f0ac21aec5ff851b1f6e0a1493980a9146a045437e871b11c62074074909927a1045651a93db08162cbc010902b103902a637884050c8e41a40f3871f2a76480424a88bb08d22454492902b0736004c173850a811b01942c78531003e1bc41e9800f24e602345e7812509fe0a3413e83970cd218cc0c0932f146a207408a408d801e007c29780650b1e14a437883d30c8e079ca9d80a90e3e023408a40658a5a14bc00f83d3001e150c032855f0d761cc437f906927b6186409f85cb163d019600f83d3001e0b4c216828b07320e5c0a18731216e019478d41438e6202a209fcba506e6405426741238aea265a032cba506e6019444184ce803f003c00f93e90abe13bc2b087330246011429784bf097204fc17383a111e20e7a091c15b003e1ccc2c5800f0246050c1bd85310999056e00f858b001e048c8bd801f0e66162c007812302860dec29890ff124e116a09fc0e9008a2dbc175841d1795048e2c6801f801e4fa42af856102460a4c091852f0a62003c939873307a6007c47f873305021664393830523cd007e09190ff024614c400792730e66249c14093e90e6614c40079273024614b429783d30a3e11c42cc86f311360c145ff8267003d048e296852f001e4fa439985610abe163c091804501d24c9c0df815b1482143417285d1051a0e72091c52f001e49cc9f483d309ae141c09f8a3b09de479c09186bd11e20e7c1468d190c5a517a26bc00f0ad2135c51d4569851656e41e2839e89af11c40db852d0a5e14c4007927327d21ccc1e9851f18ea2ffc18c801f06ca1e52149c045180a4c9c84d8292873b107433693fe82471584091839d1f4a0dac2978318885b049400742939f1e0b9c28641e78cd256e48f3414382d23f82092c5f7179e40bc2b6401f924e3254092801f0526050c3a781d109ae079a1b9c373085a13245d34507a4be474c09f44ffa29a2dbc2b644d79942027421b84c91a96353c0a58d4687a7003c22b928f23f211941e9858b096a1cc422b9554896b17dc3d7914c87a714c40078457251e0dec1e9858b0e5e12d491a80bd099b23fc22d43d3801e115c94783d30b161cba1e9d3e7001e115c94780f711523ffc298849b0a3e12d41e982c121fe34c415ece431d5a0af473844b5801e115c2c6928e87a70ae41e984b526924f3a20ec1831a190fde2d58d312a210dce265842c86bf424c15382ab1b490c6e3b98862862b10dc20e429d952a04645d64293803e416c3b78c910276218c07f8dc284db0fac21a841e83cf39ac9c38d78838f0c6c0f341b9a34e3b6a0a1c7830f0a1dbc82981b92766050c6c641b99a96218c6a741259b9e356472881251c35052e431841b0ee9050e3c187850ede414c9b2813a824b218c4b79386814303fc415402b85ea2df4509835e801f00ac00785ab014217d469b40a1801e001c1fc802b0142115c092956d05ae4f82092c61d000e16ac6768cb72a2208bc0298c11158e12340e385830b0a22fc2968d2c817f172c69840bd89662382007c531001d02a6834829d0921003e0548a3b0152003c05e80a103ae00ac378812502ca2f3c8d892ab0286504420883148153003c05e802b0152143c288814a81534fa483493dd22d1003e0078a3b001e02f405081d70056028405f84f90abe13bc35d86ff0a361864324840b0422008401280270152325c0dc84cd15a2323c64e8c3b11fa00fc07d90131df208bc7ac41b9a26e17d411b85e0817f2f3c208949b07ee2b443118507235a09b44cb400f837215842af802b0142075c05e80bf03ba13345688c8f084e30dc670800f032206041b38f4083bb44dc14985f4817f06e427785610abe13e401580a1017a11c405f890903020d9c0ee8cdf0b3107760eb84cd15a2323c8de8c370ed617240c8880305ba1d5491093191ae902fe01580a103ae02fc00791c30bea1b6c2d88569233e249c78d899b0b3e3a32007c26d001d06e601580a103ae02f49f480bfa0d24f74a4d90b70c1102f6050802b017e28ec05e845702ca15b428880a10372242448841b9817a115c0b2856d014200ac0eb81dd09ae06e41b985f5130a3ffa1b9c49b0a3e109c6988d3f1c863ab47389221057b464c6da41b98a1e06e20eec0bd08ae05942b6850f23ee06e60ee8124817b06e401580a103ae02fc51d82bd06e6158422b80bd030213fc47f800e89ff0db422b88e101d612d485f8ffd20e25194486886c801f26740078c4886e706e415e80a1005643fc05e42bd8bea44dc8eb8293846e) (ReplayFast.packedGroup 6 0x137a35ac161215100e632580388d4f0164af546a38eea04e2350c6c305f20eac93291dc801b191c006469f92ba4fba34ac113268d1a361d291de8cfb194458346778d5e53320fac4e903e919b61da8b0c8caf0b5457a462d8bba0eb431645c18d524442251c65708321ff442284a3281a1702331c6650599174e9278675012e117460045c9a2c20b82165c25d059512362468c1a8b6f0b6431d85dd0bf916c60ae92228b0b0ed45854207840e164453982070ba62a4c2c283c9152a02bc91393bd0b9116165498a511502118c2748a970b622a4454a85b70d522104411873b0ae641d40b685848bbf2a5454086a90bbd174e5288a73152619442e98a910da2198c54a85b70bba3f44422885510de3fb4a1f866c8cc72a4c54b86390ba62a445138a5114e62d3c54a85b7101a47222e9ca93144e081c33086d70ba60f2c50789d90cc6492ca0b866d93762ebc4fa46638cc62a5a2e9c2070dae19845498a270dde29cc54084e90cda2a543638677141e0bec92583a513762d945d785d313ea0d2410486af291119de54989d905b2505c1d389f5175e26eca6e87a90fb20f7a336d507040d198e1d389388c5b3f2c33e8ece8c4713a4231903d10990cfe17b833e8b630f24a83428d89c6252c189420782b616c4103828c8b632a04146862306022a6453986cd0b6226ec31688771eba1b2ca77816d289a2762316ca9711ee2a522d8c623051a23042d8948329020e4c0d080548c47289c54b8a7315322d3c1d58879110e1cec283428d93ea2a6453986cd0dd60a3450782f715021c3c27488890fe62a3a30fc4f122090036232800c8c13179485a4601872e54d22d2c63b0b49130634a84c08bff177463b45e1898618022d8c5b1000a2a4a2efc1f1141d174639d88f68b970e5c1ca85c9937627d42dac683151d16c654a854315322a4c80a8a8e8b0b53c4a4194e08ad30f144ec408f8dea023a285c3972a8d141e8428a8e899f1a8c26744ff8d7644f226ec7d102aa372a26bc54701a23682267c91f06f1130634786a10d3e257a15bc4c1056d12fe25f8e4d1d2a065c70b44cd80f601fc6a344c581fa4ee4a5743d9aa963b841ec8ee6898313040c681891c65130673181911c0d12fe71a8ca6897301e462a44b585de441401444858bca405a0adc15b152911a62a28a7a88b729ac2a58a5e884303c421087e6885b270c2a589b6884343a48e2441d8d2e144a0e3ca35038d02fe2ea80be8823108453d43d398fe0f4c73e44058d9a0fde3678a0a87a7166c73f437381e246b2092c37302490e761ce859b0b3a3a4a1e1cd7b0b3e355a1cecf390b3e3a52165c2170595077651881dd156504fe361922f0dc1015602a868f0c363dac34f86a10d361a544af93e880ab015409f83d32a66191ca9a839d173a2a54ab08bed0d7a2cf43418be8873b2bdc5728aea83eb193c26e8572827f01540fa84052a66191c32486210b2e081c09f83c307ee29ba09fc12f027e3a3c1ce827c827f0d4c20894bf05d61b9c13e813f073a3b72208c1b72892167c13e839d1ae23cac6f68f2118060f6c7928b611db90e761ce838929bd10162cb8f5b0c421aeca0d8593080a25b4383891d06ee06fc289851706120844094895d112510160bd81791eb61aeca0d8593036e06d49de927b00520bbc8218517112625747d243f7936a28244f7942b14d10f0e2a28bf8873b50a44f74383a8562642103c96d036e4ef20fac05507a60e0c0fa8b990aea2e3a0fac39d07060f0c0fa8575170d07d61c183c307ee15d45718b2517162e340fa83890a963af41038f0687ef551c3538575171a152c88d8b5487872e545c88b890d6a15145cb911b16ad0e0e1c183c30aea29ba1e1cbe70b020f0c5dc438387060f0e3239532870710741c1839d8d7a2e721c1c39d070615dc5d48bb10d6a10421c1c3ab0d9a13a42bb870f1112221c3e28383078610121cec39d07ee2fd21cec3ab0d9a1c3c44387c5073a0fde5a183f6883b551c5d786a707ee15dc208c41117522ecc9db8b2a88230eac36684e90e1e221c202840b85f20df436244058aea2ca21fbc3f7080a2f4c5a293b717ed10161d586cd0e1e2224418840505f20df4a1e8fd317c510162c08b3a87ef2eac5da93b716590f4e290805487871bbc4ab438387062cc21cecb4707070e0c4de42e786e6305212bc2570051027eaae8eab0b363a9a02ac39d05ce01549f48a3b21de1cbc04f859713762a4c93383c5051a3c8a04fce910c960964798815708e21bd42cb859310ea126c7fe8daf096212ec0698f2d23ce3ca4823809f0a46244c71881b106ed0e76173805514762a5c1c6838b13762a0454c89f514e62a4ca4184e92a2a05b4547888b110e20ec411857308ba118c7ef8a510cd6198c4ec88db15210b9e1e1805505ce165c2bc838d071626e408a89f285cf29f45458ab709d201543978597181a2abc17389ff14321adc55042e786a651b44e682d9022a0bac741859d1df90456a4181b729010156173805505ce0e7453e8ab70d9a0eac3878889106204542a58aa10d561b8a1e1c72d06150e761738579144a1cb41c0830b9e620c162ce8e9085cf541454b8a27152a1aa4168ca9907561c4454942c18702289a149c99d134617644cf428185022ab2146d4f715310a065168beb142909f64f5857713e5079e52281e58aee2a220eed16d156d))) (q (q (ReplayFast.packedGroup 6 0xdf430887b50d5e0a3434449178d521b0ca734485890a4a320d0c1a12905007e3e2873b126e007a30bc5a70bca185a1dfc9e103e2273404089ca84a70ea40e5896483e3275c4f0825313b2245c0f89069139d07c61df81f0922f27841df89df000a27644ea854b139a2e044e5924d1226275c274918c877f163c12dc9cd077e26344ec86e7079a075c0e589d70302096c72449138e3e347237cc6450df124463668fe909d23e5a484c5a709d21bb41bd8909145a0e544fd89a91429242627494a91429241e2028acb14fd240e913959e866f186437e94ed066d096e0b7898c84af096c12b4487890e1204319441b81ae127420d48fda98a28ca478d5a9146523ae35e943891c32b5c58e48db945a28bc501862d145522ee4fe808113cd000e0018a1c91632ab44e18a17285627f2457c9b113d650ac50248a1a28e286a449c39704711c068d888f2847350c4324825922ca4c74380806b04722c4a0f8c9e313aa273492689cb03e2275a129c9d3139a094c4e5480d94f6282c52f82531445001e003880c8d6b001c35a45b1800e16c2442c0072151023e003808e8843001c2104627800e189a046c00701190a1600382849103001c450426f800e09ba43dc00717950fce00383f290f3001ca2f4875800e350a430c0071a4d21360038c628283001c0a0428f800e0a3a3f3c00710e91896003862484f7001c13d479f800e240a05cc007017106a600381a88c83001c3204329800e0ca23cac0071ff91e4600393e28dd3001c5c946a5800e4792350c00727f91a7e00388f08113001c04444a9800e12a2159c00705651a76003937c864f001c193412d800e04b234dc0071fcd043e003810e8d1f001c910432d800e0cb2346c007238919e6003869c8213001c0844537800e14da332c0071f6d18ce00386328c5f001c35244c1898229aa2e0cbd70b822f6227bc6bd060213da20fc3eb083d18ae00386f5290247941ea4629876a490a001ca050006291230ec6c30d9e285a30dcc7d28a117ee23185bc8b5f001c379867886830ebc1a045ab800e1bd447890a88b073fec3734551875e3dca260ca090006288225cd11d14dd103e1d58a0287ef3f74a9e83f686434f3450442d78756264a165c64f0cb6295a14ecba314410a5600382950dd10a6e1be86a0847b0df4346415f872e1e520a1c0d1097103261be80c882570dfc3cf41198cca0b2a088c4370aa103a60ab886080a7113c457400b8872241a004c1112155001e0058009000e0fe4314861b0d1e014c7b591d327ce47ac24b80e9001e290a029c00900164f9c00383f918a228ea01dc1431529002e004869b09824fa48f485ab252217ec30e81d725861cc4005803b0d3e457c69c8d350b36224a005c00707f2314416b859123ed00262d580530092012c42680092b2e232a004c0530b56002446388d70bb2232a004c053023204ac27c8047001621340258049000e0fe46458d2b029e002423882d7064222fa08cc05300b6017c66e856d1175014e02992bb255e32d2029d2af00a6001c1fc823d18a20b5c078811908ae11c40af81652baa15b403a84f904464aec95985311a5633fc645415f800e337488c856d2afe057c6388c8b1102221211ed2af001100ee2d5862e8013046414e84f919ba08f495d8cb500a65754003829b188211f44588791256614c4674803b1916103c004429b8b061f9a11ec879196a0464abf823d000e32bc23b95850c56186c2d79581053626c243cc007257634d423b95d08b5f46cc0558583a58628ea14ec119223255fc65a829d1a6a115c2b6816b1a090a7600384770b3e0a7208cc00707f21a6c30d85ab0d1e130443d811911b60b5c47085830aea140443c88eb1ed616bcac48a8291d716ac6058be10bb2301a470c69b09824aa443d48db8b561a6c260862f10f74aec34d84c1196a21ec05748bb9812213402580470b5622e446b88c7119617644754893800e3044449829c915326ec1bf8a26830703dc22b81829127224c69a489b87e2246243cc879000d16be2d7829106560812449c4791881220e5508381145121ee2ce8d3890f31404963486d837a49ba282c3b11411047e282811e82332a5408c8b028257005c02d812a90b31c8c1ea484d80be4202420ceed0a46389a415c59d1e2d207690c91e323f5203629f853911e11fce4ae809e8e9347d48ec87488fa306dc87f47af89661362369c6d31c5d1ea60b591f5069d1e568b3871f22c9063e6df818f1b01065e3ca81970322391a3cace11031a380a032c0650f2a366c0ca8e108f2b062c0c48d868e9347d416782f3121d1cb607a8f9e8e533b3462e8e388df741a437d47119e62166c79644b1896207b237dc6bb21991b8e00780048dc303cc8d144f789ee0de2369c33b1d91151e0508e6089af151c26b8d588da31b4477c435f86be3b9c76182ad1b511b467798da91dd630b472c4585887210fc7a245418b36167c74442118a8208442894495a402125448a8378877316141dc8b5d1622020458a46b789de1502215c7d108550a5614182950c6507aea26825f058e198c0f54001807e0002092c9790756049226ec6490c8e5122257c0eb095d10ae0aa84dd02a236da011c027004610ac0388128895f12bc35b46cb87621b3c830926c8b0b0eac2c2455b846a3f12173c5a10ab5049609282e68d8b110c3a446b78896) (ReplayFast.packedGroup 6 0x1d74a028edb045a156c75a8ca9059902460d681ab0022068c72c8da91dce115c229844d1df23bac77983eb272e0c52030c0110432068c0d6826300c101be03f845708a63be477593ab07d64292030c1ad1dce004410f903b0771012e0d18e59035636a403f811b1c5203fc0d68ee7030e012c77e80c10eea1d7c0308ef901c64eac9aa931f016a3bcc76182a3093623b40d18e59030e046c71480ff00963bf406087750ebe06ac6d480611df2038c0d68ee700fe4d54761931f05463bfc99b91b91d6901860c381a31cb2012c0488efc8097046c71481a3035a3b9c0d58da90022061c0b4819f009603d409c404b830e068c0d5819f02d239640d6811b1c52004477c806f009624b42969343265212dc6b1809d1dd611e451c8d1900c241a4a61850d04aa3b8204ec52d013a25243ae831b1bb901be0d58ef901c6046c71481a31b52061c77986d100de10dc0a581ae833f115c229844d0da104e660f80751d860b1c15689048123046c71480ff01821dc43b395cb22ee3772039c57714c100e60d1803880df06ac1354011844601bc0358073030e3b6c486823b04864a4474180110272067c0dd81e101223be40708eb500623b0c0208c792736055c0a98efd1bba201c4e894730b9e303a0f0cef901c2090c09c823b1d6a00c4035807300de24347618041044631e49cd815702a63bf46ee88071dd6274466141bb9db64a44741819f1df203841218011027208ec75a803100d601cc037890d1d8601041118187183a053c0ab81531c523bf49bb8ddc833f004403991f71db608ec12180112542274477581391dfe01ac039806f121a3b0c24d84e108e2067c77983eb07fe4d2a0cfc06b1f3d04e677f844508823be49508eea80233b6c9488e8304763ad4018806b00e601bc4868ec30082090c77f8d63002204e40de81b7037e38a472c8da9033e1114223844108763be477e8eeb1de614b403e419f81b2088c03580730e724e9c0cf905b1df211c462c849b09b504e6741814f00cf06f47144011a5223a0c6b1823b1d6a00c4035807300de243476181e10486088c0c38ee7002236a403381bb1c51019e0c3822300d601cc037890d048608ec75a8ec303c200c49488e831ac63b9c0088da901b23bfc0a780671dfa4cdc3ba8139037306d472c4067829e3b9c6b180d904863bfc035807300de2434761823b0446019c61b8ddc80cf3ad40188041100e3bac220901b0e861dd43c78139280239649ac8066835f201c6ee4079837636a2008c0d91d86010477f8079055a4d543ae879b244a084c19d85b9012238a40088efd02ae1f320c6c4b31085062e90187ec8237069c0eb403980723a0a063c3251d6903161928338813b4c9486c8da901c6022e24d934e810b00e472c407d8956436201cc07d018a31e404e803902d633c435e8085036e3b9c509866526e9021604e80c518f2115c01c816b004a22440458d63010a03c49ce80751072267411d89d0811700940628c7927f636a4069809d23aa38a4045803919e201e4063875b01660a8c08d87530ed222dc6ee935916ee02e442c83d882372dac4cc40c7a0a61d9c9b688b71dd646dc6ee40c5818a02740458039004a33c44fa82070d7a147c0638ddd09a638a40d7852b0a6a3b9c509862e818f05ac6788105107e2ddc9da91b70d022744547409d818e02747148efd0b3a055c0458039004a06dc0da8da901a607443c28767116e37749ac83d8818f3bf42ce80c5804a266a04ec08b00720094678809d0d7a06c40a0409d8362263a045c30d00fb0d2401cc0c5037100960e5821b1ac606340c381c3004a17e465d818b1c524fec77c80c70116256c01f880312b211ec04e8ddd0072406ca35876b093622dc9fc830d22e500e60128187038617e440190ff004a200c0e18cbb031a0d1c714818712b217e401f808b12b6072c10d809d1bba03ec6b193fb1df211ec0638cef19d63b8401c807d0ed64f1a04ecd6327f63be423d818b018e022c0829359290a20fc857817d1dc214cc75a86bd0b5e027411291811d8502763a38f6d105a019c1c6858880730d1c77f8ee11bba03ec6b18cef19d613e401c811b0ed6103403ec7550fe2027426884d5013609a4328807d24811036238847927ea3baa1a3c22d04520d1c75a40399dc2088c6ee830f1d6a00e477f8229068f311476140399dc237741878eb5061a13e41a3923124a600e49fa421b804a070c4a68cba831b00940e185f9018a200a0c5ccf1005a1a3c6b140c7888610dc21e8efd1de63bac25e852d21b1009676d8025043503160e187d1161d00963f08efd030e009400e80f90206042c72c818b031a36a4773895b018e12cc25e8ef91de61684021895d24de051c6ee8efd00e201a406282c318524d3427c840d2461257677e84430206377407c851f2665031e0858e59031636a40818ddd003a1f8477e8187018e01a40758ef90b42110c0a3851f2669256e06780e1018e12cc77c4959829e054c71486131bb9255e3478da8929b061c678868e9217090c485494b87121fbc4ff493988f64b5209cc0ff067604e249bc0891f0924c60c089268293043c0a447b789de1aec3cf46738712425c3db86728a5314a400246879ef205bc1d4868716e919362c782068bff19342ff492b878e259c8a9491b82de258c1a0468985ba26c2308c37f248d0a36064854305f2)) (q (ReplayFast.packedGroup 6 0xd242d640b5816a219410340b5952a1cc44cd80af1526038c07289f50d5e1b8c1bd81d70d7602d454086f1018e0bd434c900f022e184c0848313215e1ec43da81970d0e1f5c51383df072e0b744dd40c7952a1cc44cd8a9301c603944fa80b5150204644ee8397018d046605787b714e62a4c54a8119072e452c17581f115b20ecc95c8e52823313a436389f50d5e289c1cd83a905f2505c1b189d924e219a422e90e081cb0e641ca89bb29e6289a071ca93133602bc54a80e513ba038a072c731152602bc54a80b5118224746108a0f04b60b64329862d15221b5c34f89f520fa2a3a071d41b147a1aec51383a9144e551c54789bb115243ec12482dd1e2502d60c08a951526172c05a40c78b6a26ea05ac99b015e506c51e87311526075c35d8a9524ae060446086f1018e26ec32480b504b24c7433c8349141e0dc41d7830928fa024c38d827a818f2a04230818102da038c2b9927109c629cc3cf8a8f0602031a071c8251062283c4628a8e818f1a0c4fa40bd872a43c205ac395047202761ca94310c925204a41908d0cf102461d58610810b11840fa4079840e266a037c68b0839019e613811c80c3081c424404b864a07fa020c041216100f681d842e804b0094741801103ad00960128084807305ac61b40258072004401280a680730044678803901b2034c0254039802200944cd80391dfa00f463c95d500723bf401e816500ce143c77580611b5201fc0088959004a147c298852d1c523bcc07f813b23420fac21a87710aee429a033c0391dfa298cadf8c7880c300f40308ef900723bf40088959004a31e449c8a631ac6143c8cf8eeb093610f423b878a80c300e405e8efc807b00946ee80fd26b63ef43b2905b0ef600f2025c9571ac500f601c8efd004a004463c8457031a36a403f88f502ea0a8c1d38353079a3b9a01cc025002200c62ce899a802300c47418085007a36a401c8ef901d600c474180111ac6036401680670efa414c05a8efd00de38a40a7803f030e03fc03d877702ea11c44a18ef3087241043ba901b037e12cc9ec83d91dce545c22883a51dfe3bac0fb82db0452377475a80911d8500e6008806720a602d477e806f1c5200f46d480311d06061c01c8e5911320b9c28f8523264a3bca008c0b51dfa00c474180111df216840254011807a36a4008851f016a3bf40378e290a463bcc9928eeb00ce1e5c4a193a108e20fa428082f080970184008c0110ef2207c05a8efd00623a0c0378e29029e061c01c8e5905ce3be49508eeb087e1674ae44011807a36a407280b51dfa01bc71480311d0600440c380790096030443180a11dce3b6c19d80f91bba3964761935d1f2a18144a9934480cf02d477e806f1c5200f46d480311d06061c3b8806701ca027406380c110c6028407c8ddd1cb246b47d18f9505d23e2c9a240c78ee201e4773806f1c52012c19d8ec300ce1e1405a8efd00623a0c0a7803d1b52061c67885231de612f497282bf058a031c77c80e12759031e3468942809700c4741806f1c5200f46d48187009606e2033c067013b00c404e406780623a0c6b180d90ee21e140378e29029e00f46d48011030e07440da81bf1cb23b9c1ec804b00f60e948c3893300ce1dfa05acedb0022476204ec90f00f300f40df8da880df01e401ec0311d0600f404240618a3e081a01ec06f00c201fc0c38ddd01fa00f4714809d0eca1dec0ba81bd284902760188e831bba054ca57830d007a38a40de80310022215c487403d9bba03f40188e8302a600bc0b6806100fe034c01e80ad030e04cc0e083a3018e1e0c3c4905b0ede1dec05a80a1009605d432f86d505f6027412687c0818f377407e80311d06054c03f80d3030e0744033875d0efe02d40ba8177018e1dc43b3857526b5031e030824d0cbe05b40568031026607041d180fd1d06054c017807f01a600f40c380a100961b5417d92492b6a1dac3e0809d8a3e126c105820d20361cdc219841507d210a4779406780623a0c6ee81530ed21dcc9ad94af014213e42a2830d0a3e3bf476d816b25ba1592030c16d00623a0c056818719de33ac47a875d0eb61da43b9877d00c208240338e290382053c050804b07461b540378ddd26b652bc32c881a81230cac0ff826705224c0c6b14067837a019c0188e8311ea416c3c180d3121e040c0188e83030e5464298885d1df9019e03080311d0623d43ae87691bba054ca57830d037a4834487406180623a0c47a807f015a3b0c1df82c700de019c0c38ddd0eba1dcc985833d00c101be00892f51db501863ad877d0eba1da40188e83030e33bc6758ddd02a603f49ad94af02ea05dc273837d28320e94a47404b829e462a018c1ab035a36a477380311d860b1c15683be8063012c28f811b1c52068c72c80ff035a3b9c0d58da9007e00440c3804900c20664048802703be098c08c81e903c60b344c18eb5086200c477985231dfa05a4176806f00ea3be463681248123012c28f8091013a478477e409d8096046c71485231de6147c00882070a9215140a881ad035601841518da9034639640c3821d03664cb43318eff04c21cb49c78ef91ac6038c01680b30eba1da4a0291af1db608b46ee8167018e0d32048c0610546012c08d8e29034639640d58da9035a00440c3843301223bf42918ef30896113c2248ef91dfe3bac0718033263e) (q (ReplayFast.packedGroup 6 0x443c870411b9316046c0a28992823702fc4d183530236263c35e8b7d294e3e441df89910c5a267a08dc9a30d06267204ac9a3012a262c16e802505d626449258993294e3fec4c786d70d5e44444cf4095934609444c7899106921b2404a9143072e096435d812f1e1626746f5830f1199025612883490112119c1df906909fe19a48708ac90dc63c6c2538094817f02fc334811a817f26641df86530de614a42ba899709e213bc27985950aee199c4ca864720d2506c887863306f605f40ef899313160e9c05f411b8de6266409184ef0aee2654323910f0c66097413080648027004c08d408d802602320efc01304ad060e009818283a7004c27b41c180262dc20ddc013092906e600984ce80ab004c02a41b38026122a0d7c0130a3106960098838833f004c4944185802624820bec013123d02ee00984f480eb004c1fa406580260bba014c0130051017e009807480bb2e0c50c405babaa0a7a02cc69b150215f45ef4049990a3a62023c0b90665011632783348033191c05d40178d760a3200ac70d10a20902009c013002a016402d81ad03a500560d288df002a005c3248705114e004c1d188d111ae01141df862d119650b400c404591ae234400983a30092006647388c9118d005e453801711ce225c00a805b00ba234492d942b111e227c3ed809116fa0d3c00c805d04020cc200bc0130e3e017402d834f002a01641798b0e802b005400b88ad06f6229c18f8013285a0f2c46585f3077d005e00981a511be016c02c805d00be0f241e28397072a239c1df8897113a540446b40158026005c00a8f89008e2244022801300ca239c38f892680cb069446f889100ca0e542b8406580b60114023805d06a20192009c17d002e00543538185008a011c009939f112105f60be8891117a23440cf88e7285a163c2c888cb118222e445a8463099216f446b419f91ae193c02c805f00b601740d288df277a2274357813f0bca231a0bec045008e061c0cf817d0025069645e85791181067e02d805903a505f60c3908c809301240228669197a005c00a8045008e067c0be88910e3e004a0cfc05b00b20114023805d00be25c438e41978ca22be20bac3bf133a268488a89a282d70e6c36489c1150e28b43728a9d0dda0bec83c87b70b4e1aac3e3916314f1057e16a89c082a7195c58d413985b20efa099c9b72496288a095c5770d1104961c08a02822f119408b411b8d7a24943174119899611843a041178c9618ca089cb7d0d350426a948468820f172443540e38ca2117c26384a0817f0b7431e824901c619d442987c50d0a02fa071c63d0492166c2cf8913292e1f5405fc6ed0f8a0d841a540bb8c9e18f416e82490e1a0dfc09588510ba502a64588ab4812b075c26c89888113123c4d0402381120252007c0a901761bf435d800f2212008c00d81d70c260f4444d40bb8d76008ca8640b1802612fc259859b056d003e01186bb2a1a02a437886bb0cca003c372801b080502a635d80231739023e07391a280471aec36c8023283602a48848613011d02a635d858b00461c0c20387b70db2006c277852d0abe15849f686bb1ed61864a0d86f101521424442851a815313643728a13017e28d479d40238d761edc36c801b00461c7c83480a90dc61b9435d8586815344244aa808e811b136422884df251e02ec25a40238d761b64071871b0dfa162c00d86bb0f6e13bc37880b500460c7437286e30acd008e04680230dc62a1c50a89fb13424af4516816f0479008e4c386d909de44245f981072bb204a425a9289004652741ad408d930e0e6c4b986d909de042423786e3052a21ec88481070119006e35d801b0db21edc05483650162038e0d286fe8163006c35d80a903ae1edc1b28369061213bc36c869f02be162c37886fd0e360d2431980b50162038c084ca870aee290a071c4d90dc628d488485c30bee04a2058c915118e235c44b889f0d062342054c7070e3e1c0a00dc599093613bc35d851f0de225b4a3f801b0c5e199436d853f278a038c0eb80b106f2042432386fd0bea027c3d780a905260af2084c3d50692075c2cc86250fce119403288e281631884a86401b80361482047c4ef0421006e00d82650b3211b4010830912da13bc35d86f1011e295425d852d0c661bf437d401ba5b20c1c18486990b3213bc00d802908461484047c69909de1aec1b281d70e62023c2b38531001e0fc44d0408f811e576200dc6bb00ba016402d85ab003500ee01d807914e6081c0588a27075204244fa8a0f228e1ef43e289dd229d02d60588109016a044c05740e38162038a084c0b1016a0944071c9bb007601e45138a73141e04dc17d90790f8e1efc1a08a94816302c454c803b040e29cc03c80b5141e0ebc09b892b01c600ec10380b5112626ec0588a9903e20b54072c2eb0049038e05a9069015d02c601d82070e12165a01dc0b5015e1aec01d899b01622a641db86ff0c922a3c54989bb05ba48cc54a40b1815e02d42c590690f6e0bd435d86d900762a04528899b016a2a4c4bf84d90ca202c42c1818113ba39ba058c0b5076602c488b87f910021f1439f88730562289c8a189ba8077163c54c8a950d862a5405a956114c641a451e86bb1532283c01d83b1228626ec07190c50f4e0f145498a910b6e0efa071ca95141e0ec401d89f5069254042b48f10818f) (ReplayFast.packedGroup 6 0x245a046c2670e121cac0ba863d0c9e51141bd89c9143102168c88a19140618f416e86c30bfa0e8caa1863d05ba1b0c2448855106250fc4f34019810a28a42398019147d021631e82dd010a27dca158a10810b1b0c327922912da4ef4323816d074628fc2fe8fdb0baa34c4445883b15fa294c2138a75010a2a0a031cab1011a271c16e947900c502364818ab480c72ad455895a106a6489c0468b7d138e48a44b68395277a191c26e83a3154629242f288cd01d607bc1388063066223ac09392e904863582046ca01244e0234551409d81c217ba01bca79006e10441084037882229fc53c8a73141604cc04e81af14e629e42088a7f1446282c099809d12d20e944068005149a132401b820d20d22ebc037871906921204786403794e629e452684c9082229fc5118a0b0266027440683a5025219a44b486490d7600143799069175e21e41a4803701120f2c7868279090206e64428514835f1bcc3528128818f29e4539820114fe031c0dc81af107626dc31e867c840329e453984c90cbe08044db8fd910760812100c2a3013904663338794813b0efc3848a7b0402084c4f88399013a046451c941b101904661df87090402084c4f8809d14460e9c31d820b14ee16a408c8a7084270b643298a0b20fa29d2108ca7b040329fc53e821110fa20c410042118c72472c8e489f106f60e045118b7d29ae29d45059441077d08161028a7a841b04a4539420b8cc21b5c1df82d9049a1d8c102c86f0403282c4628a7483b3005c0eb8cd4837705bc12941af882229d4a4083a30e1229ec4838484818f27c40d780c714f906be0d79255110d06e644581afa4b6282a063c0c7025302d451c40e3872a51b2063c70914e215d496c8a5e816b15dc53840b18e96219c35640a9a82a286a046cab1156a1a0c4e34037830e075c0028037030e1c7c0588594806f0524889861323d9004603980ad002252fc01b83c916822ac437382d905d625b44e38a0107120a8201bc707002300445438ab1072a28541cb89c113f62ab435786c90b1e2a744848a7880230e541cb801107920f1450089c714361b9c17b86731545004605a8011006e513434c81f904c606e41ca83970d761bc42c8866922a60d2437186fd0a2e144c0d781290d6a023451a85f70b8500de1ca8397283e02a2008c0b5072a1b9c123839702720bac31e80370022130c1a486530b5a283450386ed08c62f9433a40378b22031a008c1b9072a1aec3788011007600dc371851707a61c5c35a4037943600dc52e40c7869216b450d40b5872a0e5c4e389ad016a1b9c1758139018d02d61ca83970d7606e42c889b304c619a42c781f9069202d4371842d0992144c0468f16815b01cc4b6820106f60e5c102820d078a08444dc89ab135a082c1d886cf24b60b4c44588891fae1ff43df89b320ee118c10482c9058e02b49a280e303b222bc26181ba842325b4102839705ba08448348011115e17dc810803b2062132c78d42118e121cc2106c205072e25b4373837b0272082c10684fb13cd083638495010151082e3278bbd135908164b68a87072e27044fd86eb142a0ec410589df078a0d2467b8e5b0ade20cc44488cf155908064b68187297e0804336807313be485ca0d86bb1eb62d049e2863505d6081417a820d16462b845b982d51d61083632e86eb0d9e400c4458889111e1efc3ed834504222bec56f88f915ce26f483b8b8508c2169c27e820d108e13ac27484ed054a093c1f287350ee24b3a108d00311161974123820b16962d4c59985a70aa5082e3678bb6840352fc1df896d0c9e01cca0d803b16820b644578aef0aee21449d28a0c80e701cc53440eb8bca0b7431b83df0fb220ec41e913880e7298c03980ea83ff119431241f78d561afa0faca270aee28920f9c51f0a96072c75591131c3507c62a58e8d0f523aaa0f0c5d90bba2e7a0efc58f0302003a0bac2dd01c9051614192008213132450f40af815e042422d40eb81d628dc0a28a6f14c627bc535817503e2194c16c81de82eb29ac4f786f10cd205d40cf86a521c20a745108a4b08ba19440ef82d3141213243288669074a07843eb87fb299e128404480ad079644a20f0c6af10620cfca568a6683bf282483e8a6482eb29ac4f789b50d0629920a2ca37175e26d432392291442492c50440eb946e13040a28a6b0c8e48a44f786af0d86193c075832f24c21794532414594d60b744da80eb8c8e09641cb8a650a0a0a62064c0eb04dd00563278014817f1aac36183ab06fa0be414d80c925a618fc93280bf02ae1f4c43381f307be50fc06f85eb0e89007e31c8381074e0b6400f87d510a60f8c2cf82e0803f0e0400f412f83ae0d24744412391c2039208dd4812a8902fe17c83ab06fa5504188409d8d7a520412883c90139005e55d89a10112269c05f898f002e0e0c4c54017817e263c04489a70c9226844d1801716823dac4cb8693133a543c9db928d13260e8ca7140178112269c36180bf131e0e5c4c982d7276e005c4cb40bf817e2ebc4c540bf823626540918089134e268416e847313260e544d189a10112269c4ce8175017e48ca091c089134e1b945be864f08ea264208dc08929ea246205fc3a32159029e3c883f2812b0b640124089957626844cd80950e2e238c4cd80950e36029c4cb86bb017e046ca0d9227175e0a14044800f077e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d943b5876d0fd61f9440f841f08020b8c2ac41298c8646ba07bc3eb086a0ff202cc59f003100d61f684ad24124cb42e381e9094a18ca015c23f08a203dc01a40198032081401588770a0d00ae0ad81f90b1e079436c86f3025200ec00c8f7900560162102c125058200620fcc01914e604942ef8a2683cb04944ee415b824a056a094c12500762bfc4fa8a27152600640f281291a1e21dc7bc83a9137e453a0f2c01913ea1acc092803b15fe0b4451341299336163c03c4125941e2a4c01d8019152a1aa43998129137604944fa9415239602441df887d153220c41e394ad20762a42094c0190d522a4c0149111200e2a642a78a90824b04941df8a95152652041d183c7151e232454c4125952a283c549801928822a3a071c0e30ca21aa49e581250bca26f2092c6a9279618e4338885510624f344d640e38ca21aa431c808d025204945a680e30ce1049632886390dee04942ea85dd0bca2a6c51f86d70cc2192c0538883239221fc3fe81e4814f1bcc35e9481014e520a092c6510d5218e4338885510a6214439d87f720ea0dec41886a9279a0e045be81252902535c1e483bf222e005a094c6510d5218e409481f90ce2215442988310e764f348e589e683f317942ea86511a6207943fc873b239627da0f2c4631a76104c24f412994020e2c05a8c1881c7215441893cd143502d65a68ab481371a7c1e8408d811a11c451d408d81c61bdc0f2801903f21aac2f285811692215441883210d76079407186f7013604a4046801903f22d2442a8831105e19443b083f90de2117c31d8b41016a1b643db84ef21a21e6449188610cfe1b245be89ad0492185a05ac1e50dee038c00c81f90d2202d20fcca830dee15dc00c409789de1edc36c858f03be075c007869f06de0d24688408d8252038c04d81f9156a02345358b410401023654f85a7156a1bac22f86510c760fec046847f012e00a404289c31116192441d88470cea09147be42018052270a046c08d0fe907e607181290dee006429085810ca229bc53289512aa504a609486bb03f229ac2bd8a8883f304a435d80e303f21aec47d92e310aa20c44628a0883f329942bd8a8283eb29bc0e9c029136904a637b80e308be194404d847109b200640f2812903a607d43248baf0a161bfc2c0857703f200dc2de87170e3615dc238827d150a3d9c2d2886e83f3077c53041f58dee195400c41d38ca204a437186f70032074c37b8019284e21443fb885310aa20c416e82670dc6117c328863b0e2e127c20981f907a617dc37b80190aee160453081f514e2163c0ef801b204e1ada0fac4710a963d9c6998d2f04fa0d2c1ca824903e907e6328942710a21fdc22f849f0826216c39e82dd04ce070c0eb9291034e168c2c79447108202d20e9c2dd04ce1bfc04f8ef90c321884099412983a61cc437f86491546271c3b082dd07f204a20e9c70900520214398888b286a074a0f2c6f703ca00620e9c6ff0c9226f20d7c8c513cd05ee1ca8fa5002105d60b6801082675184175944704662c22094c47117e251d477c40eb937200a454640e394a215dc527409d8b1e005a048c0912395026e2388a34812321dc046cf5d010b0214327944b002d021692d864f1fd2282c92d861d28f601462c68a06805300a4443808480530244099802901d602441c682dd111e1f6c1f382dd0c7a02340948091071a038c36681330f421cec49a888f0fb6193c445883b1fb222940288889101e439c33d8ad280a30274028822d04ea09cc1f3824b08f6026c3a88cc0813b02741f34133871a13ea071c091071a00a427d8a0a812300a4048801514f5024609980e302ea02445184175805204a403c863d05ba1b3402284cb2a2a222c3d28175099205ec26181af0c8e1bc4232863d06f61c4c04b8277282609141df866b0c6506be014812900f218f416e86cd008a132c0ba86470e1254ca0bac0911439038e133870902ea00a409480790c7a0b7436680450996132400b82670e1206bc06187931fae08cc2fb91351f82038c397859f0eb1038e00680e3115d06be094802900f218f416e86cd008a132451a8a5b0c8e48a44f6942b140d05ee0488a1e82eb1cc40ba413380521f4c7ae925b01d504a6014864f076e04a43e98f5d07ed04a60998129002a2aca099c3b7295504a600a83b70c9e00a42028fdb012228bc046863d05ba29ec0228445111a1e0444487bf030e1c246988a9f0bd204a41c489fd060204cc15183d5277904ce1bd85b911a60efc12f8377142e05b42a88137038a072417e4129876e491a014c08d005216e46984029805202342ea801514b2109c55341278762285a014c01500520efc54a863d05ba065c7f187aa8053005431e82dd0052005c804888b1076065c54a4029805200543278a2f08ea285a014c08d0baa00541338029024e175c54f4127802a2a9a014c3c503f21b6c86d8289084a085c014817b03a622c2075d5151415023631e82dd091221447ae8085a4b6005450b401980762a5a00ac63d05ba1b0c00c80150bfa0ec41da8085077d006604685e5003102362ee85d505ba099c384872b02ea00942fb80eb011a0ec427d884f1e220dec1c6894b078a0ad415c8aa911e6005c7f0828924fe54b2075c26704aa13ec20789171431023616e87090e56009413380eb011a252c1d090231e1503ae1d18a19071a) (ReplayFast.packedGroup 6 0x8bc1138f291e6614ec765403d80663984000801d01ce03b42668d731b5e01b4261800b005638c4580894909f23c9c5f89207093612744a78f2907d24dfa00ec01d0002012c6d780331cc200ac718803d26a2474c6b9403d800200740258daf0016126c24e85950b263ca40d6803c809702dc000401d9e62110c0158e3102a200cc73084c30002058401f8711009635cc016847b01ba4e1c3a9875710321d1c405822309aa017c00e84f90aae157429185f11e52113c799401d9e62110c6b980dd08f6130c38880331cc24e1c3ab880b09a2126c0158e310ea61dcc07f800b003a061c8208f2921b23c9c2488501146d007600e8e6080af301416180e100490076000802b1c62484c00b801d032a2cdc6d7404b89861c440058061000100ce81680008017000400580330096486c074941c8097398402b802b1c6203fc0058f2700663cc421f851f0002012c57695cb0e21015e0198f3100161404793403381fa1444381800b000200cc029d5cb1e5900ce51d84c323a61242005c0010016143c22981610ad9002e029800b1ae63cc428f80010066006438880572bae398202bc001005638c40b080ff00f603043ba875f20ca00040b081ab035a36bc79180d101664d541558ecb1dc203cc1198c1f18be114479493531e5900ce798802b1c62061c02b808b00663982045c02d005638c40a88001007e486caeb8f2d0dc2037436280251e1608ac1928ebe80af00040258e612bae1c42029c00b1ae600b40158e311e62054428f800102c200fc27c941d1cc203fcab0854d00a603d4228805f023e088c39c876f018206540874053805638c4000941d1cc203fc0168f3102a2147c0b0803f1e5a037402580c10eea406c111834f1e15012e000802b1c62061c0ca91a301ce36ba019c1951b5e023c00040318866110c0c68f2c80173cc4000800b006600c427c8131164e43ba018c0310a3e00040158e310e9a2bb473080f90346456a019c00102c21c44832858d16b100c60158e311a2e061c3478daf16c63182005c44325423cb2000ce91020613e406c80530002147c0188f2d00163c9c2878f310ffe110c59f400b80623cb40008e9101b2028408184f9005638c40a7803f00163cc40b2852d0abe3ca42cf847707d6055a018c0010a3e3a4406c80a1020613e40158e31029e00fc07880311e4e00cc005804b1e620594296855f00be3ca411188bf0e7211c43b783730a8d00c600080530142040c748850f16b23cc42c68030809710fc21a8f310a5a3ca2000c1031d22000479881650a1e3c9c025859f1e5a015c22084351e66230c794405780023cc40b280a11d22040c025859f1e5a03c422b805f0446143c793803301b213e40158e31029e00fc3a380570eba1fa4045847101ee0ff479483e926cd022e0008f311d22012c2cf8f2d08ae0364050802b1c624de41b9929b1b5e022c730404b80a601e2000c0531d220364050810309f2150c0058f2700aa1674025899b000216442218b591e59014e0508e91005638c468b818903261a747304001805638c44cd80010b22148c86c8f2880970284785804b00a63cca025c22f045a08a47708ebf1d960a1c025405380163c9c7858e910b3a028401584550fba064c03c400b8a863a4406c80a1020613e40158e31029e10fc0298ee101de002c7858163018a242c0d28f290ffe148c1f592eb272a398423891ac818b3ccc11682291d7e031476540539d22037c00580531e15002e050810309f23a442ce802b1c623a440a7803f26421e24019800b03a23ca40c387c30325014e117822b044e3afc765832500a642ba050ce91025a040c9a384f91d2200ac0b2850f1e4e00642cf8f2d08ae02840c6819281433a442cf8f2d1ae611f40158e3102b2398407f807b0eee1d4c3a787730fc61dec05080f702ee147c7948579095625040028aae82b34fec6d793b30ea61f8c07b8c171e5101f603e8f2682af10f41fe8c330f2e088c402805f09aa03bc16f80248207040c748812d9e62167400c41038ac603f668b852f0351036606c81e31ae503a635e90d081c3089c765402b9e1600ac0d3917100d63e82021cf27239a30ba015ce9100563c2c4368f2302ba0f6c9748ee080573c2c0ae81031bde14c4798853d1e5210e40218e9102ae147c070812d030e06c40de8e611e4603a407e83db0ffe3b8401581851e4e4734799806702b217b45f7412d8a3e14c429e8f291e6210e40818def1d223cc42ce8503266203e485c4103820614e429f8d171d22038428f85311e6214f479484391e1604b427c8613030e167459f40e181c203640698f2d1ae64e8c6d740db82a2148c7938f33087600b401f80db1dc207a440b92830fbe1fa43f5826d024216e42dd85e309363b2c0f2805683d300fc7998f270a46054406d8ee1087600b40f487eb102a156478585ed0e720364a7d8e9083d3036c770843b005a09b409085b90b7617642ed849b1d9645140f2d32301a236ba06dc43b005a036c11787430e7245143cb87eb102e176413641e39a2e038406f80d31e5a3b846d79379268a192c241827f09520acc972411f81ba0344796810f831a36ba05dc439087e3ca41f68f2680a7078c79982370406345c2e2832d1bde22ac0878e31029a03e400e81e303de0fe41868317064e13cc05d939100a63cc48e68f290b0a047c40e83eb0a46)) (q (ReplayFast.packedGroup 6 0xec4de803f0096271201fc053138e164400b866708ca0064379803b0d76191c834941b0c661b8c4e1803f135e06040b7871f04a500fe0be86250a260efc1fc803e80a726f402986ab1385014e4e089bd0d7e270a01dc9b9150e2a2402b8a8d0de6014c54586470076016453886c70a962a0c34888d5149e0fe42328667203e108424b4059a8361b8c3db9557063a007c3418a8280a7015c54686f315122a1c4dc86a900a629c427786d900b221fc43b906b1ef2017c030801f0c122a0a030c4ef0d3e1a6c51282f51426491202fc387071e289434f801e80b33dc437c801f070e044a029ca87151226e400c80530ba221a202bca87005226e2029c607150501264d984c901c5009e2bb8018803f006401389e9009227ec00f8a01005218044d540279176007e4fe89fb0032014c4f8854b003e16444f6869113ed007e00f8053000a005c0eb8c130e3e3a541d789e6803f279c4fe89f3003e005c01389e907760bec02989f1026e13a448d402793f61c24013401f803e16444f6401f830e014c03c89e700ae0efc02989f113f6132424d8651003e27e402c846313e5007e1df89fb011a27ac029800520760f244f482d9003e00944ff8b6f251e41a40578f5680b310643ce820e80af014c4f889fb09924f5436b89fd13f217ec4f940538032163c2c589fb011a27ac4f986d90af227fc2ba89ef0d7613bca0d8285001d012e2bc8018809327fc2bc89f2804f27dc50089fd0bca009c02485830dae0d242fa8f1e804f009c4fe83bf0093012442a8831035d012631b89fd0bca5152013c637140227f41e3825f0cd2279c462886f108a20ec01389f90b7e40d4611402793fa279c462886f1076097c399803b169227b4013827c807f0b64a7e4039964e0e549ee8baf00720054140815b0aee03aa01cc039175e1af402183cb03ae0064593839527ba1bc401f858b09b2027c37186e50cc900fe04481d7003200fc025809f059e02ac024404b8f5e24c2024c1d700321b8c4808a43257a1c52021c2eb007a009200aca45148626c400a8a48807b0efc09c815e80732c9c5d793dd072a1af437f803d02b6010c01c80488087014c0eb40398502056c01c858d00850126140815b009600e40218749013e40c401289750271010e0ad84d9011a0ef4024403d964e0e5402181810079014e5d79291288e4f740218b27072a0a04012812b01d5012e948944723d6441c14080251e3a0b7421640438d7a1bfc3108619164e0e549ee8baf2076164400c858f09b2010c04f8133252206ac0cc9107043e0efc2e688da8087150c3718563125e05ac556403d8d7a1bfc30c93dd03ae00f439386d9002e00641f8803f828e444c3f9403d83ae2c9c1ca80190073005c0e5819b1d3100d62c8950a8063249c00b402d8932054a015c6af232d008e3c88022804f1bc444a4021878a07aa00ec6d30e51000e04680028003000400e80d91d21007600080cf1a2e07546d780d701a203547968d731dc200748f484b0803b1084147827f0d19000600e802d0e2200b400e8f31060a00043968f28800300d4010801d1e6200ac71880011bde03ec0a6803f0872148c0139205007203d40188f27003a3cc40158e310a4610e40008def01f605345f7921500ce11c42f695171e6500e60008def005638c40c98c34806b007479880011bde140c010802b003a3cc471884ab1e52148c24d8daf000237bc01a814b032603d407d814d007e48140188f270316048201ac01d1e6210e42558f288063114402b4021803a3cc4018802d003a00e4794803d1e5a1ffc0d5902d01ce00ac0008d171cc2008424d80831ae6012c01a802d003a3cc40008def005638c402b80fb029a00bc01f807b240a014c1f481108043039c00e8f31005638c40008def166e467c01080771ae6010c025805300af088c785816700bd014e07d814d005e00fca0284088097039c805403d803a3cc40158e31000212cc01e81ab233e06346b9845108b2473406d403d803a0c2a01cc4af005a00743884035803a00ac71880011bde053479391cd08f204a2016c01d1e6200046f7802d0a060074798802b1c6200046f780fb029a345c998811d186a110c21f8447087202ec3b281871e5a3c9c7998f2924121dbc256813d006a3b2c19d8f231e1603240e08192805b0074798802b1c6200046f780fb029a00fc28f85231e52009c08e876b005a4d34990807d1e5900b60168e910446441c785402d804e00ac71880011bde03ec7de81c3003a3cc40158e310a463ca40c381930312064425e8e611e46015c0664027803a3cc400085031bdd007600e8f2d004e30c46d781d7030e00b43d48f0a8067072c00c402d805638c40008def01f6053428f852d02763ca43ba84370835009e00e8f2d00b23a4200ecf0b004e3a4422b801d000239840158e31031200e46f74027a46a05a422b802b1c6200046f78187186d00769fd802b2bca3a440c98017036e3c2c0c183d8801729f42bc8a7080030004029800b0066398400e80cf000203cc01280e71b5e03b46b9802d007a3cc4221804b093601b424e8f290852009c0158e31032a01ac030931f21ee0a8c10c8eca80c3000400e80ed1ae6002c0198e61019e03cc01280e71b5e00b401e8f310886012c24d849d1e52436479384cd0eb6414c9c4404b805638c40ca80ff269e1d743b994052082) (ReplayFast.packedGroup 6 0x18c00c851f015e41a40f340819e7e0014556406380ae006428f800f0a963cfc8f5874880af006402b8577001e018c034c575007d018e02b80190aea018c384801900ae15dc0148a430c8e54cc1bd86cd0e1e01a444387c5011e02041b380ac8103185401480811459023e03187090032015c49f88270aee00a452186472a660dec03486cd0e1e221c3e2927102da00445168249010340cc50a403f807e26c2034c0630e12147c2cb405780c6003c02b406380c62a3428f86f10e3e1c8c0348a890006007c35e8081078e0f2c15c81d70302005c0a489268103003c09140698e461c7c00789b90032009416a83bf0b060f2c5128a0d20da005a031c06302da01a40408ab50006007c4b683ce8103018c0348ab502da000c00f8081017a23f2040c3c52b3d01a638f80810032003c02183cb03ae005c0b78a03026e07cc517406380d2020403183cb01020efc1e68591011e000c00f871f0071023e50b8a2f0c462962040c00f07920f1c0eb803305d600f47c94069803215d42bb851f149229bca0d806914660d9c008859680d300642bb8a490aea29bca0d837b001e271c27490fb04921f247bc851d10761f4c3058ab1292e167c7ec406380661c7c89f400f975e0064007806280cf0064031c01f0006079a007c00f0006023a007cbaf00323dec35d850b145e2dfc03186bb00ce2ad40078aad000a29ec52c90690a1628bc03483bf12d2020400c84c9012e075c8f483cb1f623cdc86a8419154d025e95c839c81031aec378848104f201bc0dc4069a82e007a031c067156a1bc433381190d4a045c51783bf175e007c031941b028a2a7c55684c30c6e041a033c0190e12019a007cbaf003e000c00c81e7175e007c00780030032019e544857525b229aa007c58f001e1a4c034914300ce1cc2034c067175e007c001801700322a24517818102de0f441294067975e019c0c0801f0006005c00c8a89145e05bc129858b0e3e028452c4067801e1a4c285400f975e007c001800f0f6e018e7bd801880a30f2487a400f975e007c0018a890032003c2ba8a6a801f006400f800315121cc42bb9069148900362ba80188013136400c803700ce03442a28ea2800700240018591001e293c2c78a4d003215d4001800900323d9c434882309d2152c376800f001a00440b692710c1e23bc2c88a06801f000c0048019001a163c0288f6710d2208c007830d0165014624d80030032003453c8a71018e02342ba83bf1472067c070803e801f118c2ba817524e100360068019145a003c01b80511736287a028c0090b22000a007c0090b1e000a006c019001a54ac00480030b2254a417c86ef06a60c34357858f000a00dc36384e50162340496e91730d72137c658859f1a5d00361be86af05f20c3400483530006163c01b8f6710d21ecc18988671012152c3638187001a13a4059400d8816149c1d292fa8007002400786c3000650fc4338f5d00c60d4caa986af027e44b4028800c80c701848a44003801e000c1a980810782229405f8a10800700240078003001a1634165400d8032003c357800d006e280c2a5911a801b0c34004800f0cba0efc32d83490032018c5068a070aee003450240638cba0efc1e287312915000e0048019001e1b0c0c386af00d254a4001854b015e29c4505870b05ee222436587b50aee30d451c92fd0625000e00780692a521754001806303c228aa031c0630b1a0022034c6c31eca219c7ae942280c701cc27786bb001200440bc830d0692006400786c30e1622244188f650a862e7452a856702f6486c2a0806909be0362001c009001e1b0c37886db0e1622244188f650d5a150c001801100e61aec277862f195a10940d94003884e288439890690005003e03184b88013006406e800901aa0c3400780730aea035a007c4ef0d761b640ef800f0b1619044408a3509b2025a06ec0170012072c06e830d01aa00142a5812e81bb00dc00b800901aa0c3406e952900e61aec06f89b701c31a0c53a40df8396450c0eb8a0b06920ebc66940dd802e072c00480d5000a0c34097400981ba2a1c06f80e10012003a070c37b07122d04a0d857715cd002606e86bb01aa037c36c80170f6e13bc1868349142a00241d7836f11023c0206fc01714f23d9c43387bb228e285206ed2a314d1036e2a080d990563a1a06ac033061a075c1a487311d1902ce0598019151a2a0c54480d501af28341a480170066075c1d78cd3109503562c88a87149e163c3488a7081a329a40468a36817f07dc05f40cf80ae2a32064c1d314d102ce5418a87141a02cc54440c585d60252060ca49005226c205dc07711d502de0468a4481670ec446440aba3322582019c033002d02864fe8353075205bc8a787cb104e430c34a8a6a80d70954035402d805a0092047cbaf003d022e18187b903f60cc411a88ea81131aac3649522810731340bf407180e245d4380403f807e26d2033c1c70031000e0018067050101f61eb8e8e80f308d4118833080ef08fc4a2400380060a02036c3ab135d01ae1cf800080cf0234524406191e20ec4207405f877e18a41d68a1a80b3098442686a10599014e69892c1155901262228040807f270400c803f1366194426489bd00920fe43b089c2809326cc00c8053007601644e280491385016600c8053138e1aeca0d86e31386434434889b6807f))) (q (q (ReplayFast.packedGroup 6 0x20ec4188a7905ba248c6118bfc80171b640054015801e0052001c01b0006000203bc03d0716007c1bd80ab16fa01dc5518ab51562286c47586c91275030e361887d1112438c8e440bf85ee0c4a05ec1a12901007610f801c815b30e401e4097812e039201dc019015a15e401d40bb8052019a001c003179102e6001950680bb000c02e40b380060772058c003091902be0018a3a815b000c9f440ab80062bc2051c0031069028600188368133000ca48409780062b6a047c0032115021e00188d880fb000c397407b80062db2039c003158501b60018ab280d7000c567406980062a2a033c003138901960018a1880c7000c53e4061800628c202cc0031551015e0018a5a80a7000c557404d8006237201ec003156d00e60018b7a805b000c550402780062f72011c00301460a2c043850c8037000c1d0400f80061cca006c0bb052d002e001800a801301ac001c0190012000c00785750aee00fa004c003001e26e2001c00d00e6008c0138067003e000c004800f28360e6c53d84ef0b1e190400d4023804e007c00180231569009e0118027143600b4323922917aa28ca016c02700462a344148018804f0064004802709de1b6434f81de8047008c00f800300522ab2013c03714e20e54a0d85771471008e38487310071004e2aa94ea801b00345448003002651ba00ac2eb0059004e27c80ab003d004641d85e10b650026009851f001e018c00480150046010c01280111fae164a008c01105ba009a011c01300c6002400a83a3007a4a4401181ab033100f6009800900c600941ed83a30a3e0064007890f00861d241a48eab294e152c02b40158746005c1d483af0029009e55883ab14590046007806d138d0026008800900d2004a008c00900c6004c00c851f001e2ab454489c3004e13a431e82dd148a00f42c88a59032e118c42988230aea15cc0b6801100ad00f632383a30032005c0ec83a9077e28bc88786e88013000c00f80190a96018c009851f0012191c37e8731007a014c2fa804d000a2a1c0138a42809b3bec1eb8f2e807b1cc41d186fd0c423ee430c8a130d7a003c37886d71f220cdca7680b9065201f405084f123d2164415740098026000c00f83a30a3e018400493bd0131002603080130006007c35e804d0032152c03183a3277a028400983a30006007c35e86d70cc221d40078591030e284c7c880190a96018c28f86f11ed6023c76b8323007a016490e916f22ea16c40328f8509be10ac1e183d307b639340048dcb1d4601ec23884c50aea04a201ec0630032152c009800f0de20efc01e83a71caa0f4c73f8dd9144a108401385751965023e00785910006007c50986bd1f220e8c00c91e903da023c1df803d074e3bd40848a2c811f164433086f100b24874056806529ca0342026c0610006007c35e80190a96018c009851f0bea025c1ca809901421644047804c815b003c8f481ab271e07b4a6d404d803224bc1d2804c811f004c001801f072a284c35e86f1011e1c5c31740a187461bc40eb801703023b5c0a084be811f13c428f801300c6026400c854b07461bc42c88431014219a402c806504ba0b340d58053011d02860318013001e0efc01e83a71dde28ac20c8a1e80b319a402c4099800a28b41d28a14812f000c8e3801e80fb516c1ed807c811f3bec1ed8ea880c3018400940638026018c0304081894620443d140618746017c03080690006550c00f4069824e2ad2031c51f001e17dc031856b1f820bac00983a30032213c04094a700ae152c0348591002e06040a384be80d3003c2fb8fc100d20062040c00f109e147c2fb80630ad63f0417580130032007c0018a8900ae009c522864703fe01a666780da80c7003ca01405796fe28ba011c3bf074e0eb400aca03142e4314001801e8027004c00a800f019d0056009800f1372015c00c851f150e001416e80631512152c04b8ee48027015c00c851f002a0204013808f00262ab4001801f0dca008c2b182cf277a28b4034845709be164400b8181037501a6a0d8647001e1bc438d87170c4e24dc18c4023802a020428f8057004e023c0098aad0032152c0078099002a020428f8057004e023c0098aad0006007c35e86e50de200642a587170c5e1c6c00786471dca00f402c94a7145a21e4732816f002e16442ba8a5714d2019490e8a9d11ca2a92009c019001e001403480af085a0b74009859d0b3639ec77181d723d216440f640138d76187ca0d8647001e1bc417585f70cd23f041ce945d199e12cc38b821503fe008c0328013073502662fb8fc11d2a00cc2c88ccf073901a600c800f012e3b9416e8068812f006400785f71f823a540198591199e025a047c0150102009c02b80190a3e003c4d88a43148a0b74002854b1dca17dc8188fc1012d020639880158032003c03180810a8a005483480c914dd0056031800f004e0052040c05700c6003c021851f0032164c2cb80c31b62061c0478081138e0b740128099018240c42658f3c813319ac24d800f0de211c432391ab004654e2040c08f00ae018c00780430a3e00642c98597018636c40c3866b09361bc432780291222050c2bb84131aea0204060408f80ae018c00780430a3e00642c98597018636c40c3866b093613a43788ab10d9a24fc40985770a4a46ac52184131aea0206210809880c7015c28f80630102) (ReplayFast.packedGroup 6 0x10a015c003002a001453f801b801e006a004c01f012202a2001c0030066008c2bf8015000e00a40154003801e002c00a8007000a271c55a80030046003c027805905ba17fc55587a70071000e0198015000e00140118009156a271c50d86a900064444555857d0f4e07d2004c015030e001c011800f00060024021944506f60fbc1004033802a001c00280ea805f001c00a402b807e15f44dc4023802a001401e8007017500868ac81050c35006e00d8058803b007c8a380648017002c00a4003802a001c0078002801b003400b8a1b289e282a00dc0150052024400f83930039006601a801c802701940068017009e286c1db8917142d003600280148017000c003c00b000e046405740078dea002c00383bf0d4a02ba003c00b0936001c1a982a3069201f402f811b07aa061c0db81ad037a06fc72f8e8d1c5e36b407f80d300fe24f49a7400b801e00bc003834904ce00140058e8d034606b40d5929122ce397c7888dad00be0a8c0108355004635ba005c02f000a001c1a48d071a160064009801f140e015c459800d14ba29641d882f70d92006c02981cd039e498c005911b0f6a20c43b5855500560b6c4b54013800a001c1a48d071a16006405681cf039a061c00f861d0cb61c2c44487bf106200cc032808700da013417b86cb2a9e233c357813f06ba19dc0808229002500ce00f85790b3a3d94544402f800e0d240eb800f006500360278056800f003c00380bd03ad001e08a80170726012c000800504b23ee41d1830129060c3437a835304ce0f54045800705a60b941548fbf057623ac13d88a300ea024c26b809b020a042c01b808100ee1b044798067070a01143e785fd23b200bc0aa8048800f09641c98fb90096001408a83d507460c04a4186f5000e015434782c300c2003402881fd097a44dc8ec940f0dba011a02ac1152906001c80280170096017408a9483000e40141c9804b004a09647dc800507aa005c18086f51f3a01e402a913723b223a447980470cde252402d846a80ab0e4c0028054800f09641c98fb90096001408a83d5002e0c04a4186bd0dea14dc332800700c201743d3925d1f3a01c48694061a7f6027c00c4051814a014202ec5f51a6223a2028c08d016e28fc4648a488013002400780c5077d002600b800f078a0022019c0331d19004616e804f210a21fc35880110c1a439201ac2dd28c2009200dc6a90d6627f2005c7bf0f6a1b3c5c291bd017d00160078073077e003c0058051009601bc00282a30032006c1e480b9006a098c1a482211e223b2415682a71b5a009402e91cf131100d600d83c900de012c151800b0172006400280610346027c15191d7239e087c1af401b801601bc2ca400b80360144025806f000a0a8c00585910cce1e5401a834905b200948a6894716de051c8fc807b00d2266a03dc3491311006e02882a30036025a028c04b00f60c04005869f00de012c15183932906022c02880750b2a199c04a86f527e609ec2494081809e0e4200dc7ef003501be15180190b1e075c2c5800b0dea0d4c021825901022df434d8393290601c4041806f013d020600b81d706921e3203dc2a30189014e02780c28047497c011404b950e012c029407380163fea037d1cf09b247dc052406b80c604dc03240699c5e3a34a9681890552397a033c18f1b9d01860da80cc80bb06ac0654059809e0002018c015297a051c018403980ba016401c405d802e2ad4037803d075e1aa41c9801d200e2ac202cd4bb16cd007600e89b88037006c000404f815e0054027805900ba0454315859880bb192ca40800b0e4a029a02cc015071a04942bc89b8809f0e2c00f403b838a04d40ce40378c7218dc0164015802a013c01b8069007601bc033801500ba163c035404f80320054027805700de01b401d854b0d8e018402c802d0d5601cc2ea835b0412019417d83a50f5a0d72039c01500da006401686ab0b4e013c02b86c70a960134043803b0dde1b7c434886710e2208c40487db00d2118c274918f24e24064a92918d10be105c0b8817306ae0bfc1ac873715d21a8a030c8e50059013e02780170b2201ba027c03b002a013c0c381d7002a023c01d83a900de01a40c38060809f061c027406f802a02ca035c017011e075c030406787520272030c16f0302076a02ec0150076163c00b804f811e026489f4015803200ec2bc8a89002a283201dc019009e0182013c9b900ce00762be857f007d005689586a907020e9430187d50b3a0f82005c12500ba002ca65800b0db21a6400a825f229640b401d80050af22a1a00ac72300161a6400e837904b2005200ec0270e2e1c8c36b86d906da40b401d87a923ea1e1c00e403b8e2e1c84379806f013e121c05740278e2e1c8c34c94d721ea010a00ac03b015d002e00a85910e461c8400586d700d6009c1b6807300da0164034805708c60202013c7170d320144013407380da01640348057077e083c7e687a280d71c5c391869922960de412c8096804f535c04b40158e2e1c8c00586d903ae023c05081f1075e01aa005c00b0db2081c38b800b152a1b645b4801515e61b5c4cd83af02360f1c58c8bfb0c5a02245fe401584ce1b6400a83c70016193436c800f0dae1b0434b868b00e6028c5ed8b5f0b82009a039c5f5015601ec03980b1075e3d02055ca7b0c8a23dc43f887d20d6)) (q (ReplayFast.packedGroup 3 0x14006803d010a22243df801700c60074001801506a60014006803d00520c3400780bb072600041c887cf002e018c042888d0f020edca41816d007600b401b88890f7e222c41d86cd010e004c035855103920f7424483430bce0102006c003002a003c02c800d06ce006c1c98043004e006416e80250bee0ae4018401b802a001400d802b002e007c8e5887d0f7e2282006c00f00060054002801b00b2005c0068301021a0dac00f8a1b0c620dd2006c0030056005c010801f239621f443b87bf1eba451c00640218006005400b800f2902010c013801904be0b741bc80250bee450401088fe8067005400790f5215a) (q (ReplayFast.packedGroup 2 0xbc075857f018200344e380111545000e00a8005001e008c00183bf008652040044003801600cc1bd80230002000c00a80050dea51340b680132902007c687809110ee29fc54688210afe2924352927108c62972009c01500460014075857f016a0036014857d007d002e00a800f0602002a000c003002a) (ReplayFast.packedGroup 0 0x960054007800100060f1400380428007008c0018015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30753 : (runProg 6 (evenMask 217) (s30753,get4 s30753 0) p30753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h28 h32 h46 h64 h78 h91 h96 h109 h111 h112 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30753 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),(R (R Z4798 u14 14) u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1736,(R (R Z5818 u109 109) u112 112),Z1736,Z1736⟩,⟨(R u53 Z2721 53),Z7176,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3879,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1107,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1107,Z1107⟩,⟨Z1951,Z6194,Z1951,Z1951⟩,⟨(R u57 Z2920 57),Z7432,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4190,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R (R Z5179 u114 114) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2147 46),(R Z6513 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3206,(R Z7688 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4714 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1504 32),(R Z5528 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u46 Z2359 46),(R Z6900 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u91 91),(R (R Z4816 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R Z5866 u124 124),Z1790,Z1790⟩,⟨(R u117 Z2741 117),(R Z7226 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z270,(R (R (R Z3989 u14 14) u78 78) u91 91),Z270,Z270⟩,⟨Z1128,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1128,Z1128⟩,⟨(R Z2001 u47 47),Z6298,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2943 121),Z7472,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4296,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1325,(R Z5311 u124 124),Z1325,Z1325⟩,⟨Z2193,Z6594,Z2193,Z2193⟩,⟨(R u111 Z3254 111),Z7736,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z734,(R (R (R Z4747 u14 14) u78 78) u120 120),Z734,Z734⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5585 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2472,(R Z6945 u64 64),Z2472,Z2472⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4844 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z7282 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z323,(R (R (R Z4024 u14 14) u78 78) u112 112),Z323,Z323⟩,⟨Z1169,(R Z5022 u112 112),Z1169,Z1169⟩,⟨Z2026,Z6366,Z2026,Z2026⟩,⟨Z2999,(R Z7567 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R Z540 u91 91),(R Z4410 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1364 u28 28),(R Z5378 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2239,Z6716,Z2239,Z2239⟩,⟨Z3341,(R Z7796 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z752,(R (R (R Z4764 u14 14) u78 78) u120 120),Z752,Z752⟩,⟨Z1568,(R Z5693 u114 114),Z1568,Z1568⟩,⟨Z2639,Z7062,Z2639,Z2639⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3837,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),Z6110,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2843 117),(R Z7361 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4045 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1202 32),(R (R Z5098 u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6462,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7651 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4582,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R (R Z5467 u91 91) u114 114),Z1471,Z1471⟩,⟨Z2272,Z6827,Z2272,Z2272⟩,Z3388⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z5763 u109 109),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2673,(R Z7119 u28 28),Z2673,Z2673⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R (R Z4803 u14 14) u78 78) u91 91),Z917,Z917⟩,⟨Z1760,(R Z5830 u109 109),Z1760,Z1760⟩,⟨(R u53 Z2726 53),Z7183,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1115,Z1115⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R Z7439 u28 28),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4234,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5200 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,(R (R Z6530 u28 28) u64 64),Z2164,Z2164⟩,⟨Z3211,(R Z7695 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z706,Z4730,Z706,Z706⟩,⟨(R u32 Z1511 32),(R Z5543 u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6908,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5962,Z1813,Z1813⟩,⟨(R u117 Z2747 117),(R Z7237 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z3993 u14 14) u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R (R Z4896 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2007,Z6314,Z2007,Z2007⟩,⟨(R u57 Z2947 57),Z7481,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4306,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1330,Z5353,Z1330,Z1330⟩,⟨(R u111 Z2216 111),Z6634,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z7753 u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z739,(R (R Z4751 u14 14) u78 78),Z739,Z739⟩,⟨(R u32 Z1556 32),Z5663,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6981 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3801,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4848 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z6042,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2788 117),Z7298,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z330,(R (R Z4031 u14 14) u78 78),Z330,Z330⟩,⟨Z1177,(R (R Z5044 u114 114) u124 124),Z1177,Z1177⟩,⟨Z2038,Z6394,Z2038,Z2038⟩,⟨(R u57 Z3003 57),(R (R Z7587 u28 28) u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4498 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5392 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2247,Z6733,Z2247,Z2247⟩,⟨Z3355,(R Z7807 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z4768 u14 14) u78 78),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1595,(R Z5721 u120 120),Z1595,Z1595⟩,⟨Z2658,Z7076,Z2658,Z2658⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3859,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1084,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1084,Z1084⟩,⟨(R u117 Z1907 117),(R Z6126 u28 28),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),(R Z7369 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4082,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),Z5148,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7665,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4634 u109 109) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1478,(R (R Z5474 u91 91) u112 112),Z1478,Z1478⟩,⟨(R Z2292 u124 124),(R Z6831 u28 28),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3415⟩,⟨⟨(R u65 Z849 65),(R (R Z4785 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R (R Z5768 u112 112) u114 114),Z1659,Z1659⟩,⟨Z2679,(R Z7126 u28 28),Z2679,Z2679⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114),Z938,Z938⟩,⟨(R Z1764 u114 114),(R (R Z5843 u112 112) u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2732 53),(R Z7191 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3976 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1119,Z1119⟩,⟨(R Z1972 u110 110),Z6238,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2933 121),(R Z7452 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4250,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1310 u28 28),(R Z5221 u91 91),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2178,Z6546,Z2178,Z2178⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7704 u28 28) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z711,(R (R (R Z4736 u14 14) u78 78) u91 91),Z711,Z711⟩,⟨(R Z1525 u14 14),(R Z5551 u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u111 Z2447 111),(R Z6921 u28 28),(R u111 Z2447 111),(R u111 Z2447 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4824 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z5978,Z1817,Z1817⟩,⟨(R u117 Z2751 117),(R Z7256 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,(R (R Z4003 u14 14) u78 78),Z301,Z301⟩,⟨Z1153,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1153,Z1153⟩,⟨(R u111 Z2011 111),Z6329,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2951 57),Z7502,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4346 u91 91) u114 114),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1336,(R Z5357 u114 114),Z1336,Z1336⟩,⟨(R u111 Z2222 111),Z6654,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R Z7762 u64 64),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4756 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u32 Z1560 32),(R Z5674 u114 114),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2576,(R Z7008 u64 64),Z2576,Z2576⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3826,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),(R Z6058 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),(R Z7306 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2052,Z6414,Z2052,Z2052⟩,⟨(R u57 Z3013 57),(R Z7634 u28 28),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4542 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5401 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2255,Z6781,Z2255,Z2255⟩,⟨Z3373,(R Z7822 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4773 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5749 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2663,(R Z7084 u28 28),Z2663,Z2663⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3864,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1093,Z1093⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R Z7397 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4130 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5157 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2117 121),(R Z6492 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7671,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z618,(R (R Z4662 u112 112) u124 124),Z618,Z618⟩,⟨Z1495,(R (R Z5494 u91 91) u114 114),Z1495,Z1495⟩,⟨(R u46 Z2304 46),Z6843,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3424⟩,⟨⟨Z873,(R (R Z4790 u14 14) u78 78),Z873,Z873⟩,⟨(R u65 Z1698 65),(R Z5774 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2684,Z7139,Z2684,Z2684⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3727,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u91 91),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1782,(R Z5855 u114 114),Z1782,Z1782⟩,⟨(R u117 Z2737 117),Z7200,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z3982 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1124,Z1124⟩,⟨(R Z1976 u110 110),Z6270,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2938 121),(R Z7460 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z456,Z4272,Z456,Z456⟩,⟨Z1317,(R Z5278 u112 112),Z1317,Z1317⟩,⟨Z2186,Z6574,Z2186,Z2186⟩,⟨Z3244,(R Z7721 u28 28),Z3244,Z3244⟩⟩,⟨⟨Z719,(R (R (R Z4743 u14 14) u78 78) u109 109),Z719,Z719⟩,⟨Z1544,(R Z5565 u109 109),Z1544,Z1544⟩,⟨(R (R u111 (R Z2451 u109 109) 111) u112 112),Z6934,(R (R u111 (R Z2451 u109 109) 111) u112 112),(R (R u111 (R Z2451 u109 109) 111) u112 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3776,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5994,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z7264 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z307,(R (R Z4016 u14 14) u78 78),Z307,Z307⟩,⟨Z1163,(R Z4914 u112 112),Z1163,Z1163⟩,⟨(R u111 Z2018 111),Z6350,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2956 57),(R Z7520 u28 28),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z514,(R Z4366 u91 91),Z514,Z514⟩,⟨Z1340,Z5373,Z1340,Z1340⟩,⟨(R u111 Z2228 111),Z6682,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3327,Z7782,Z3327,Z3327⟩⟩,⟨⟨Z748,(R (R (R Z4760 u14 14) u78 78) u109 109),Z748,Z748⟩,⟨Z1564,(R Z5686 u109 109),Z1564,Z1564⟩,⟨Z2613,(R Z7042 u28 28),Z2613,Z2613⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3830,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4856 u14 14) u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6082,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R Z7342 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4041 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1191 32),(R Z5066 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2077 u112 112) u120 120),Z6430,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z3037 121),(R Z7641 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4566 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,(R (R Z5428 u91 91) u124 124),Z1459,Z1459⟩,⟨Z2266,(R Z6792 u64 64),Z2266,Z2266⟩,⟨Z3382,(R Z7842 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z4777 u14 14) u78 78) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1609 32),(R Z5757 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2668,Z7113,Z2668,Z2668⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1102,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨(R Z2885 u64 64),(R Z7423 u28 28),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z387,(R Z4173 u120 120),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5167 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2136,(R Z6498 u28 28),Z2136,Z2136⟩,⟨(R Z3180 u64 64),(R Z7677 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z637,(R (R Z4682 u114 114) u124 124),Z637,Z637⟩,⟨Z1499,(R (R Z5507 u91 91) u124 124),Z1499,Z1499⟩,⟨(R u46 Z2351 46),(R Z6868 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3430⟩,⟨⟨Z887,(R (R Z4794 u14 14) u78 78),Z887,Z887⟩,⟨Z1712,(R Z5794 u109 109),Z1712,Z1712⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7162 u64 64),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),(R (R (R Z4799 u14 14) u78 78) u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1738,(R (R Z5821 u109 109) u112 112),Z1738,Z1738⟩,⟨(R u53 Z2722 53),(R Z7177 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3880,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R (R (R (R Z4877 u14 14) u78 78) u109 109) u114 114),Z1110,Z1110⟩,⟨Z1954,Z6198,Z1954,Z1954⟩,⟨(R u57 Z2922 57),(R Z7433 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4194 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5183 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2149 46),(R Z6514 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3207 u110 110),(R Z7689 u28 28),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4718 u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1505,(R Z5535 u112 112),Z1505,Z1505⟩,⟨(R u46 Z2360 46),Z6901,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R (R Z4817 u14 14) u78 78),Z970,Z970⟩,⟨Z1802,(R (R Z5869 u120 120) u124 124),Z1802,Z1802⟩,⟨(R u117 Z2742 117),(R Z7227 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z6302,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2944 121),Z7474,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z470,(R Z4297 u120 120),Z470,Z470⟩,⟨Z1326,(R (R Z5323 u91 91) u120 120),Z1326,Z1326⟩,⟨Z2198,Z6602,Z2198,Z2198⟩,⟨(R u111 Z3256 111),(R Z7740 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u111 Z735 111),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1553,(R Z5657 u114 114),Z1553,Z1553⟩,⟨(R (R Z2479 u47 47) u64 64),Z6964,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z6030,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R Z7292 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z327,(R (R (R Z4026 u14 14) u78 78) u114 114),Z327,Z327⟩,⟨Z1172,Z5027,Z1172,Z1172⟩,⟨Z2030,Z6374,Z2030,Z2030⟩,⟨(R u57 Z3000 57),(R Z7577 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,Z4414,Z541,Z541⟩,⟨(R Z1366 u28 28),(R Z5379 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨Z3351,Z7801,Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R (R Z4765 u14 14) u78 78) u124 124),Z758,Z758⟩,⟨Z1571,(R (R Z5695 u114 114) u124 124),Z1571,Z1571⟩,⟨Z2645,(R Z7067 u64 64),Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3841,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4861 u14 14) u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1885 53),Z6114,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2844 117),Z7364,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4046 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1205,Z5105,Z1205,Z1205⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R (R Z3075 u28 28) u64 64),Z7654,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4586,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R Z5468 u91 91),Z1473,Z1473⟩,⟨(R (R Z2289 u112 112) u124 124),(R Z6828 u64 64),(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3390⟩,⟨⟨(R u65 Z840 65),(R (R Z4782 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5765 u109 109) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2675,(R Z7120 u28 28),Z2675,Z2675⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R (R Z4804 u14 14) u78 78) u91 91),Z922,Z922⟩,⟨(R Z1761 u114 114),(R (R Z5835 u109 109) u124 124),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2728 53),Z7186,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1116,Z1116⟩,⟨Z1966,Z6226,Z1966,Z1966⟩,⟨(R u121 Z2930 121),(R Z7442 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4238 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),(R Z5208 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2166,(R (R Z6531 u28 28) u64 64),Z2166,Z2166⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7696 u28 28) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z707,(R (R Z4733 u14 14) u78 78),Z707,Z707⟩,⟨(R u32 Z1513 32),(R Z5545 u114 114),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2444 111),Z6911,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3475⟩⟩,⟨⟨⟨Z35,Z3743,Z35,Z35⟩,⟨(R u4 Z982 4),(R (R Z4821 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5966,Z1814,Z1814⟩,⟨(R u117 Z2748 117),(R Z7242 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3994 u14 14) u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1137,(R (R Z4897 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u111 Z2008 111),Z6318,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2948 57),(R Z7482 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4314 u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1331,Z5354,Z1331,Z1331⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7754,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4752 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨(R u32 Z1557 32),(R Z5664 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6986 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3803,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4849 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1851 68),Z6046,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2789 117),Z7301,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z332,(R (R Z4032 u14 14) u78 78),Z332,Z332⟩,⟨Z1178,(R Z5045 u114 114),Z1178,Z1178⟩,⟨Z2044,Z6402,Z2044,Z2044⟩,⟨(R u57 Z3010 57),(R Z7596 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z546,(R Z4502 u124 124),Z546,Z546⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5393 u109 109) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2248,(R Z6747 u64 64),Z2248,Z2248⟩,⟨Z3357,Z7810,Z3357,Z3357⟩⟩,⟨⟨(R u32 Z768 32),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1599,(R (R Z5732 u112 112) u114 114),Z1599,Z1599⟩,⟨Z2660,Z7077,Z2660,Z2660⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3860,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R (R (R Z4865 u14 14) u78 78) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1909 117),Z6142,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2848 117),(R Z7382 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4104,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5150 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2100 57),(R Z6489 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4638 u109 109) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R (R Z5478 u91 91) u124 124),Z1479,Z1479⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6833 u28 28),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3417⟩,⟨⟨(R u65 Z851 65),(R (R Z4787 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5769 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,(R (R Z7127 u28 28) u64 64),Z2680,Z2680⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R (R (R Z4808 u14 14) u78 78) u91 91),Z940,Z940⟩,⟨Z1765,(R Z5845 u112 112),Z1765,Z1765⟩,⟨(R u53 Z2734 53),Z7193,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3977 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1120,(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),Z1120,Z1120⟩,⟨Z1973,Z6246,Z1973,Z1973⟩,⟨(R u121 Z2934 121),Z7455,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1311 u28 28),(R Z5232 u124 124),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2183 u110 110),Z6550,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3237 u47 47),(R Z7707 u28 28),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z713,(R (R Z4737 u14 14) u78 78),Z713,Z713⟩,⟨Z1531,(R (R Z5559 u109 109) u112 112),Z1531,Z1531⟩,⟨(R (R u111 (R Z2448 u109 109) 111) u112 112),Z6923,(R (R u111 (R Z2448 u109 109) 111) u112 112),(R (R u111 (R Z2448 u109 109) 111) u112 112)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z7259,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z302,(R (R Z4007 u14 14) u78 78),Z302,Z302⟩,⟨Z1158,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1158,Z1158⟩,⟨(R u111 Z2012 111),Z6330,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2953 57),Z7510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R (R Z4354 u91 91) u120 120),Z493,Z493⟩,⟨Z1337,(R Z5359 u120 120),Z1337,Z1337⟩,⟨Z2224,Z6655,Z2224,Z2224⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z7768 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z745,(R (R Z4757 u14 14) u78 78),Z745,Z745⟩,⟨(R u32 Z1561 32),(R Z5677 u124 124),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2581,(R Z7026 u64 64),Z2581,Z2581⟩,Z3564⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3827,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4853 u14 14) u78 78) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6062,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z7334,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4037 u14 14) u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,Z5063,Z1182,Z1182⟩,⟨Z2055,Z6418,Z2055,Z2055⟩,⟨(R u57 Z3014 57),(R Z7635 u28 28),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4554,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,(R (R Z5404 u114 114) u120 120),Z1447,Z1447⟩,⟨Z2256,Z6785,Z2256,Z2256⟩,⟨Z3375,(R Z7826 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4774 u14 14) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),(R Z5753 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2665,Z7087,Z2665,Z2665⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1097,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1097,Z1097⟩,⟨Z1928,(R Z6168 u64 64),Z1928,Z1928⟩,⟨(R Z2881 u64 64),Z7411,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4134,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5158 u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R Z6493 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7672 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z619,(R Z4674 u114 114),Z619,Z619⟩,⟨Z1496,(R (R (R Z5495 u91 91) u114 114) u120 120),Z1496,Z1496⟩,⟨(R Z2321 u47 47),(R Z6847 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3425⟩,⟨⟨Z879,(R (R (R Z4791 u14 14) u78 78) u109 109),Z879,Z879⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2689,Z7150,Z2689,Z2689⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R (R (R Z4812 u14 14) u78 78) u91 91),Z966,Z966⟩,⟨Z1787,(R (R Z5858 u114 114) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R Z7201 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z3984 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,(R (R (R Z4889 u14 14) u78 78) u114 114),Z1125,Z1125⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,⟨(R u121 Z2939 121),Z7462,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4274,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1319,(R Z5281 u120 120),Z1319,Z1319⟩,⟨(R Z2187 u110 110),Z6578,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u111 Z3245 111),(R (R Z7722 u28 28) u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z722,(R (R (R Z4744 u14 14) u78 78) u112 112),Z722,Z722⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5568 u112 112) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u46 Z2465 46),(R Z6935 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3778,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6002,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z7272,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z310,(R (R (R Z4018 u14 14) u78 78) u109 109),Z310,Z310⟩,⟨Z1164,Z4991,Z1164,Z1164⟩,⟨(R u111 Z2020 111),Z6354,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2978 121),(R (R Z7521 u28 28) u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z515,Z4382,Z515,Z515⟩,⟨Z1358,(R Z5374 u109 109),Z1358,Z1358⟩,⟨(R u111 Z2232 111),(R Z6685 u64 64),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3331,Z7785,Z3331,Z3331⟩⟩,⟨⟨(R u111 Z749 111),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1565,(R (R Z5687 u112 112) u114 114),Z1565,Z1565⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3831,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z4857 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6094,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R Z7344 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4042 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1196 32),Z5071,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2078 u112 112),Z6442,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3039 121),(R (R Z7642 u28 28) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4570,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1464,(R Z5429 u91 91),Z1464,Z1464⟩,⟨Z2267,(R Z6805 u64 64),Z2267,Z2267⟩,Z3384⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4778 u14 14) u78 78) u114 114),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1614 32),(R Z5758 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2670,Z7116,Z2670,Z2670⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1103,Z1103⟩,⟨(R u46 Z1939 46),Z6182,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2917 57),Z7425,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4174 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5168 u109 109) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,(R Z6502 u28 28),Z2138,Z2138⟩,⟨Z3197,Z7680,Z3197,Z3197⟩⟩,⟨⟨Z639,(R Z4685 u114 114),Z639,Z639⟩,⟨Z1500,(R Z5508 u91 91),Z1500,Z1500⟩,⟨(R u46 Z2353 46),Z6869,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3441⟩,⟨⟨Z895,(R (R (R Z4795 u14 14) u78 78) u120 120),Z895,Z895⟩,⟨Z1729,(R (R Z5798 u112 112) u120 120),Z1729,Z1729⟩,⟨(R (R Z2716 u114 114) u124 124),Z7165,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z915 u114 114),(R (R (R Z4801 u14 14) u78 78) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1743,(R (R Z5823 u109 109) u114 114),Z1743,Z1743⟩,⟨(R u53 Z2723 53),Z7179,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1113,Z1113⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u57 Z2927 57),(R Z7435 u28 28),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4196 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z5188 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,(R Z6526 u28 28),Z2151,Z2151⟩,⟨(R Z3208 u110 110),(R Z7691 u28 28),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4722 u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1507,(R Z5538 u120 120),Z1507,Z1507⟩,⟨(R u46 Z2362 46),Z6902,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5954,Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z7229,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1130,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1130,Z1130⟩,⟨Z2004,(R Z6306 u28 28),Z2004,Z2004⟩,⟨(R u121 Z2945 121),Z7477,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z476,(R Z4298 u120 120),Z476,Z476⟩,⟨Z1328,Z5330,Z1328,Z1328⟩,⟨(R Z2210 u47 47),Z6622,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u111 Z3257 111),Z7743,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z737,(R (R Z4749 u14 14) u78 78),Z737,Z737⟩,⟨(R u32 Z1554 32),(R Z5660 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,(R Z6970 u64 64),Z2507,Z2507⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R Z4846 u14 14) u78 78) u124 124),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z6034,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z7295,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z328,(R (R (R Z4027 u14 14) u78 78) u114 114),Z328,Z328⟩,⟨Z1174,(R (R Z5036 u112 112) u114 114),Z1174,Z1174⟩,⟨Z2032,Z6378,Z2032,Z2032⟩,⟨(R u57 Z3001 57),(R Z7582 u28 28),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4418,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1367,(R Z5382 u109 109),Z1367,Z1367⟩,⟨Z2243,Z6725,Z2243,Z2243⟩,⟨Z3352,(R Z7802 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4766 u14 14) u78 78),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1593,(R Z5699 u124 124),Z1593,Z1593⟩,⟨Z2648,Z7070,Z2648,Z2648⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3854,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4862 u14 14) u78 78) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z6118,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),Z7365,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4047 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1209,(R Z5131 u112 112),Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7655,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4610 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1474,(R (R Z5470 u91 91) u124 124),Z1474,Z1474⟩,⟨(R Z2290 u112 112),(R Z6829 u28 28),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3412⟩,⟨⟨(R u65 Z843 65),(R (R Z4783 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5766 u109 109),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2677,(R Z7122 u28 28),Z2677,Z2677⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z928,Z928⟩,⟨(R Z1762 u114 114),(R Z5837 u109 109),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2729 53),(R Z7187 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1117,Z1117⟩,⟨Z1969,(R Z6232 u64 64),Z1969,Z1969⟩,⟨(R u121 Z2931 121),(R (R Z7443 u28 28) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4242 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5218 u91 91) u120 120),Z1288,Z1288⟩,⟨Z2176,(R (R Z6532 u28 28) u64 64),Z2176,Z2176⟩,⟨(R Z3233 u64 64),(R Z7699 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z708,(R (R Z4734 u14 14) u78 78),Z708,Z708⟩,⟨(R u32 Z1515 32),(R Z5548 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2445 111),(R Z6916 u64 64),(R u111 Z2445 111),(R u111 Z2445 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3745,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5970,Z1815,Z1815⟩,⟨(R u117 Z2749 117),(R Z7246 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z281,(R (R Z3996 u14 14) u78 78),Z281,Z281⟩,⟨Z1146,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1146,Z1146⟩,⟨Z2009,Z6322,Z2009,Z2009⟩,⟨(R u57 Z2949 57),(R Z7488 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z490,(R Z4330 u91 91),Z490,Z490⟩,⟨Z1334,(R Z5355 u109 109),Z1334,Z1334⟩,⟨(R u111 Z2220 111),(R Z6650 u64 64),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7758 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u111 Z741 111),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R u32 Z1558 32),(R Z5665 u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6991 u28 28) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3806,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z4850 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6050,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z7302,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z333,(R (R (R Z4034 u14 14) u78 78) u120 120),Z333,Z333⟩,⟨Z1179,(R Z5048 u124 124),Z1179,Z1179⟩,⟨Z2047,(R Z6406 u28 28),Z2047,Z2047⟩,⟨(R u57 Z3011 57),(R Z7604 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4506,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5396 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2253,Z6762,Z2253,Z2253⟩,⟨Z3359,(R Z7817 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4770 u14 14) u78 78),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5737 u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2661,Z7080,Z2661,Z2661⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3861,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R (R Z4866 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6146,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2857 u120 120),Z7386,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4122,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1231 u120 120),Z5152,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2102 57),(R Z6490 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7667,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,(R (R Z4650 u112 112) u114 114),Z599,Z599⟩,⟨Z1481,(R Z5479 u91 91),Z1481,Z1481⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6837 u28 28),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3420⟩,⟨⟨Z859,(R (R Z4788 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z5770 u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,Z7132,Z2681,Z2681⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z944,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z944,Z944⟩,⟨Z1770,(R (R Z5849 u112 112) u120 120),Z1770,Z1770⟩,⟨(R u53 Z2735 53),Z7196,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,(R (R Z3978 u14 14) u78 78),Z225,Z225⟩,⟨Z1122,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1122,Z1122⟩,⟨(R Z1974 u110 110),(R Z6250 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2936 121),Z7456,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4258,Z436,Z436⟩,⟨Z1315,Z5234,Z1315,Z1315⟩,⟨(R Z2184 u110 110),Z6562,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3242,(R (R Z7711 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z716,(R (R Z4739 u14 14) u78 78),Z716,Z716⟩,⟨Z1533,(R (R Z5560 u109 109) u114 114),Z1533,Z1533⟩,⟨(R (R u111 (R Z2449 u109 109) 111) u112 112),Z6926,(R (R u111 (R Z2449 u109 109) 111) u112 112),(R (R u111 (R Z2449 u109 109) 111) u112 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5986 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,Z7260,Z2753,Z2753⟩⟩,⟨⟨Z303,(R (R Z4008 u14 14) u78 78),Z303,Z303⟩,⟨Z1160,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1160,Z1160⟩,⟨Z2013,Z6342,Z2013,Z2013⟩,⟨(R u57 Z2954 57),(R Z7511 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z500,(R (R Z4358 u91 91) u124 124),Z500,Z500⟩,⟨Z1338,(R Z5365 u109 109),Z1338,Z1338⟩,⟨Z2225,Z6666,Z2225,Z2225⟩,⟨Z3319,Z7770,Z3319,Z3319⟩⟩,⟨⟨(R u111 Z746 111),(R (R Z4758 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R u32 Z1562 32),(R (R Z5684 u109 109) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,(R Z7036 u64 64),Z2582,Z2582⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R (R Z4854 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z6074,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z7338,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),Z5064,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2056,Z6422,Z2056,Z2056⟩,⟨(R u57 Z3015 57),(R Z7637 u28 28),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4558 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1450,(R Z5421 u91 91),Z1450,Z1450⟩,⟨Z2259,Z6787,Z2259,Z2259⟩,⟨Z3376,(R Z7832 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4775 u14 14) u78 78),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5755 u114 114),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2666,Z7093,Z2666,Z2666⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1098,(R (R (R Z4870 u14 14) u78 78) u114 114),Z1098,Z1098⟩,⟨(R u46 Z1933 46),Z6170,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2883 u64 64),(R Z7412 u28 28),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z4150,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R Z5161 u120 120),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z6494 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7673,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4676 u114 114),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1497,(R (R (R Z5496 u91 91) u114 114) u124 124),Z1497,Z1497⟩,⟨(R u46 Z2349 46),(R Z6855 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3427⟩,⟨⟨Z882,(R (R (R Z4792 u14 14) u78 78) u112 112),Z882,Z882⟩,⟨(R u65 Z1703 65),(R (R Z5790 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7156,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z4814 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1788,(R (R Z5860 u114 114) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z7215,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3986 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),Z1126,Z1126⟩,⟨Z1984,Z6286,Z1984,Z1984⟩,⟨(R u121 Z2941 121),Z7466,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4282 u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1320,(R (R Z5288 u109 109) u120 120),Z1320,Z1320⟩,⟨(R Z2188 u110 110),Z6581,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3246,(R (R Z7726 u28 28) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4745 u14 14) u78 78) u114 114),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5570 u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u46 Z2467 46),Z6937,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z6006,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z7277 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z321,(R (R (R Z4020 u14 14) u78 78) u109 109),Z321,Z321⟩,⟨Z1165,(R Z4996 u114 114),Z1165,Z1165⟩,⟨(R u111 Z2021 111),(R Z6358 u28 28),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2979 121),Z7526,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z517,(R Z4398 u114 114),Z517,Z517⟩,⟨Z1361,(R Z5375 u112 112),Z1361,Z1361⟩,⟨(R u111 Z2233 111),(R Z6710 u64 64),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3337,(R Z7786 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u111 Z750 111),(R (R (R Z4762 u14 14) u78 78) u114 114),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1566,(R Z5691 u112 112),Z1566,Z1566⟩,⟨Z2634,Z7051,Z2634,Z2634⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3833,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z4858 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7351 u28 28),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4043 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1197 32),(R Z5081 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6449 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7647,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4574 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R Z5430 u91 91),Z1469,Z1469⟩,⟨Z2268,Z6823,Z2268,Z2268⟩,Z3385⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4779 u14 14) u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1620 32),Z5759,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2671,(R Z7117 u64 64),Z2671,Z2671⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3876,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1104,(R (R Z4874 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u46 Z1942 46),Z6186,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2918 57),Z7428,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4178 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5171 u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R Z6506 u28 28),Z2140,Z2140⟩,⟨Z3199,(R Z7681 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R Z646 u78 78),(R Z4690 u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1501 32),Z5521,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2354 46),(R Z6873 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3443⟩,⟨⟨Z901,(R (R (R Z4796 u14 14) u78 78) u124 124),Z901,Z901⟩,⟨Z1734,(R Z5802 u114 114),Z1734,Z1734⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7172 u64 64),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u114 114),(R (R (R Z4802 u14 14) u78 78) u91 91),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1749,(R (R Z5826 u109 109) u114 114),Z1749,Z1749⟩,⟨(R u53 Z2725 53),Z7182,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1114,Z1114⟩,⟨Z1962,Z6210,Z1962,Z1962⟩,⟨(R u57 Z2928 57),(R Z7438 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4214,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z5198,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2154 46),(R (R Z6529 u28 28) u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3209 u110 110),(R Z7692 u28 28),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z705,(R Z4726 u124 124),Z705,Z705⟩,⟨Z1509,Z5542,Z1509,Z1509⟩,⟨(R u46 Z2365 46),(R Z6906 u28 28),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨(R u117 Z2745 117),Z7232,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z277,(R (R (R Z3992 u14 14) u78 78) u91 91),Z277,Z277⟩,⟨Z1134,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1134,Z1134⟩,⟨(R u111 Z2005 111),Z6310,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2946,(R Z7478 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z482,(R Z4302 u124 124),Z482,Z482⟩,⟨Z1329,(R Z5333 u112 112),Z1329,Z1329⟩,⟨(R Z2212 u47 47),Z6630,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3259,(R Z7747 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4750 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨(R u32 Z1555 32),Z5662,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6976,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3800,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4847 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z6038,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2787 117),(R Z7296 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z329,(R (R (R Z4028 u14 14) u78 78) u114 114),Z329,Z329⟩,⟨Z1176,(R Z5042 u114 114),Z1176,Z1176⟩,⟨Z2033,Z6382,Z2033,Z2033⟩,⟨(R u57 Z3002 57),(R Z7586 u28 28),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4490 u114 114),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5391 u109 109) u114 114),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2245,(R Z6730 u64 64),Z2245,Z2245⟩,⟨Z3353,Z7806,Z3353,Z3353⟩⟩,⟨⟨Z765,(R (R Z4767 u14 14) u78 78),Z765,Z765⟩,⟨Z1594,(R Z5704 u120 120),Z1594,Z1594⟩,⟨Z2649,(R Z7071 u28 28),Z2649,Z2649⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3858,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,(R (R Z4863 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z6122,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),Z7368,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4048 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R Z5134 u120 120),Z1211,Z1211⟩,⟨(R u57 Z2089 57),Z6474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7659 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4626 u109 109) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R Z5472 u91 91),Z1476,Z1476⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6830 u28 28),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3413⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z5767 u109 109),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2678,(R Z7123 u28 28),Z2678,Z2678⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),Z935,Z935⟩,⟨(R Z1763 u114 114),(R (R Z5838 u112 112) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2731 53),Z7190,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),Z1118,Z1118⟩,⟨(R Z1971 u110 110),Z6234,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2932 121),Z7448,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4246,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R (R Z5219 u91 91) u124 124),Z1305,Z1305⟩,⟨Z2177,Z6534,Z2177,Z2177⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7703 u28 28),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z710,(R (R Z4735 u14 14) u78 78),Z710,Z710⟩,⟨Z1518,Z5550,Z1518,Z1518⟩,⟨(R u111 Z2446 111),Z6917,(R u111 Z2446 111),(R u111 Z2446 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3749,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1816,Z5974,Z1816,Z1816⟩,⟨(R u117 Z2750 117),(R (R Z7247 u28 28) u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z291,(R (R Z4002 u14 14) u78 78),Z291,Z291⟩,⟨Z1151,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1151,Z1151⟩,⟨Z2010,Z6326,Z2010,Z2010⟩,⟨(R u57 Z2950 57),(R Z7501 u28 28),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4338 u91 91) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1335,(R Z5356 u112 112),Z1335,Z1335⟩,⟨(R u111 Z2221 111),Z6653,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7761,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z743,(R (R Z4754 u14 14) u78 78),Z743,Z743⟩,⟨(R u32 Z1559 32),Z5670,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7000 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3823,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z6054,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z7305,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R (R (R Z4035 u14 14) u78 78) u120 120),Z334,Z334⟩,⟨Z1180,(R Z5054 u124 124),Z1180,Z1180⟩,⟨Z2050,Z6410,Z2050,Z2050⟩,⟨(R u57 Z3012 57),(R Z7633 u28 28),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4514,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5399 u112 112) u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2254,(R Z6763 u64 64),Z2254,Z2254⟩,⟨Z3372,Z7821,Z3372,Z3372⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4772 u14 14) u78 78),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5743 u120 120),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2662,(R Z7081 u64 64),Z2662,Z2662⟩,Z3601⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3862,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z4867 u14 14) u78 78),Z1090,Z1090⟩,⟨(R Z1919 u109 109),Z6150,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2878,(R Z7387 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),Z4126,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5153 u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2112 121),(R Z6491 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7668,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z615,(R (R Z4652 u112 112) u114 114),Z615,Z615⟩,⟨Z1485,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1485,Z1485⟩,⟨(R u46 Z2302 46),(R (R Z6838 u28 28) u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3422⟩,⟨⟨Z864,(R (R Z4789 u14 14) u78 78),Z864,Z864⟩,⟨(R u65 Z1692 65),(R Z5772 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,(R Z7136 u64 64),Z2683,Z2683⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z956,Z956⟩,⟨Z1776,(R (R Z5854 u114 114) u124 124),Z1776,Z1776⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,(R (R Z3980 u14 14) u78 78),Z228,Z228⟩,⟨Z1123,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z6266,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2937 121),Z7459,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨Z1316,(R Z5264 u120 120),Z1316,Z1316⟩,⟨(R Z2185 u110 110),(R Z6568 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u111 Z3243 111),(R Z7718 u28 28),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z717,(R (R Z4741 u14 14) u78 78),Z717,Z717⟩,⟨Z1535,(R (R Z5563 u109 109) u124 124),Z1535,Z1535⟩,⟨(R (R u111 (R Z2450 u109 109) 111) u112 112),(R Z6931 u64 64),(R (R u111 (R Z2450 u109 109) 111) u112 112),(R (R u111 (R Z2450 u109 109) 111) u112 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3775,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4839 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5990,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),Z7263,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,(R (R Z4010 u14 14) u78 78),Z304,Z304⟩,⟨Z1161,(R (R Z4903 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u111 Z2014 111),(R Z6346 u64 64),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2955 57),(R Z7514 u28 28),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z512,(R Z4362 u91 91),Z512,Z512⟩,⟨Z1339,(R Z5366 u112 112),Z1339,Z1339⟩,⟨(R u111 Z2226 111),(R Z6670 u64 64),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3323,Z7776,Z3323,Z3323⟩⟩,⟨⟨(R u111 Z747 111),(R (R Z4759 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u32 Z1563 32),(R Z5685 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2585,Z7038,Z2585,Z2585⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z6078,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z7341,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1186,(R Z5065 u109 109),Z1186,Z1186⟩,⟨Z2060,Z6426,Z2060,Z2060⟩,⟨(R u121 Z3036 121),(R Z7638 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4562 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1453,(R (R Z5423 u91 91) u109 109),Z1453,Z1453⟩,⟨Z2264,Z6788,Z2264,Z2264⟩,⟨Z3380,(R Z7836 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z4776 u14 14) u78 78) u109 109),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1608 32),Z5756,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2667,(R Z7107 u28 28),Z2667,Z2667⟩,Z3616⟩⟩,⟨⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1100,(R (R Z4871 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u46 Z1935 46),Z6174,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2884 u64 64),(R Z7422 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4166 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R (R Z5165 u109 109) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z6497 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3158,Z7676,Z3158,Z3158⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4678 u114 114) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1498,(R (R Z5500 u91 91) u124 124),Z1498,Z1498⟩,⟨(R u46 Z2350 46),(R Z6862 u64 64),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3428⟩,⟨⟨Z885,(R (R (R Z4793 u14 14) u78 78) u114 114),Z885,Z885⟩,⟨Z1706,(R (R Z5793 u109 109) u124 124),Z1706,Z1706⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7161,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3732,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u91 91),(R (R Z4815 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R Z5864 u120 120),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z7220,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,(R (R Z3988 u14 14) u78 78),Z264,Z264⟩,⟨Z1127,(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),Z1127,Z1127⟩,⟨(R Z1998 u47 47),Z6294,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2942 121),Z7468,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z464,(R Z4290 u114 114),Z464,Z464⟩,⟨Z1322,(R Z5308 u120 120),Z1322,Z1322⟩,⟨Z2189,Z6582,Z2189,Z2189⟩,⟨(R u111 Z3247 111),(R (R Z7732 u28 28) u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z732,(R (R Z4746 u14 14) u78 78),Z732,Z732⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5573 u114 114) u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2469 46),Z6940,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4843 u14 14) u78 78) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6010,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z7281,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z322,(R (R (R Z4022 u14 14) u78 78) u112 112),Z322,Z322⟩,⟨Z1167,(R Z5015 u114 114),Z1167,Z1167⟩,⟨(R u111 Z2023 111),Z6362,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2982 121),(R Z7530 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z532,(R Z4406 u120 120),Z532,Z532⟩,⟨(R Z1363 u28 28),Z5377,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2234 111),(R Z6712 u64 64),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3339,(R Z7790 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u111 Z751 111),(R (R Z4763 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1567,(R Z5692 u112 112),Z1567,Z1567⟩,⟨Z2635,(R Z7052 u64 64),Z2635,Z2635⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3835,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4859 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1874 53),Z6106,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R (R Z7352 u28 28) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4044 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1200 32),(R Z5084 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6450 u28 28),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3073 u64 64),Z7650,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4578 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R Z5464 u91 91),Z1470,Z1470⟩,⟨Z2270,Z6824,Z2270,Z2270⟩,Z3386⟩,⟨⟨Z811,(R (R (R Z4780 u14 14) u78 78) u120 120),Z811,Z811⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z5761 u109 109) u112 112),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2672,(R Z7118 u28 28),Z2672,Z2672⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3877,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R (R Z4875 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1947,(R Z6190 u28 28),Z1947,Z1947⟩,⟨(R u57 Z2919 57),Z7429,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5176 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R Z6510 u28 28),Z2145,Z2145⟩,⟨(R Z3205 u110 110),(R Z7687 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4704,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1502 32),(R Z5525 u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2356 46),(R Z6883 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3445⟩,⟨⟨Z911,(R (R Z4797 u14 14) u78 78),Z911,Z911⟩,⟨Z1735,(R (R Z5804 u114 114) u124 124),Z1735,Z1735⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7173,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30753 ok30753)
